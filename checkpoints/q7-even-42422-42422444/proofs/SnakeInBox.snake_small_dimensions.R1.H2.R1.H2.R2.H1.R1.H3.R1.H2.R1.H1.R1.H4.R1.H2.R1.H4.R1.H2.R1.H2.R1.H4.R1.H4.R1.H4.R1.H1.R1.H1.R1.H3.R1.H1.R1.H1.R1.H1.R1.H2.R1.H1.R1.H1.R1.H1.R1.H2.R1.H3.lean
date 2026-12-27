import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s33599 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117018061242564708) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 9150539925943575281722) (lf 1400875) (lf 1400875)) (node (lf 1486246156249423938) (lf 134700240945174) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 2007253) (lf 828744804740546580) (lf 2007253) (lf 2007253))) (node (node (lf 1207006483456303108) (lf 1080980466318344216) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 1466419) (lf 1035937872572366920) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 1130507971215212582) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326241) (lf 101166210138138) (lf 3326241) (lf 3326241))) (node (node (lf 954862087519248516) (lf 1026906483659030556) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12685107373) (lf 14227947604) (lf 12685107373) (lf 12685107373)) (node (lf 123160269373598) (lf 1130525565817438282) (lf 123160269373598) (lf 123160269373598)) (node (lf 9329000472) (lf 792726999885283370) (lf 9329000472) (lf 9329000472))) (node (node (lf 106113677893777) (lf 837768493851426868) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111747322053) (lf 1103458883646619656) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642341) (lf 7969876220142187741192) (lf 66528037642341) (lf 66528037642341)) (lf 900825487919087680))) (node (node (node (lf 1335435) (lf 1026906483658555416) (lf 1335435) (lf 1335435)) (node (lf 26391299309604) (lf 12483117114) (lf 26391299309604) (lf 26391299309604)) (node (lf 130305886871749) (lf 137998776467478) (lf 130305886871749) (lf 130305886871749)) (node (lf 1121531563521802424) (lf 8781370836397368541204) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1187975) (lf 15033171992) (lf 1187975) (lf 1187975)) (node (lf 29140413874196) (lf 13690912844) (lf 29140413874196) (lf 29140413874196)) (node (lf 66526963769431) (lf 1130511270018580522) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211591) (lf 999900283084193824) (lf 3211591) (lf 3211591))) (node (node (lf 48930482233353) (lf 10469851164) (lf 48930482233353) (lf 48930482233353)) (node (lf 1581121) (lf 1117018059967332438) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 7969660047360073564168) (lf 1859683) (lf 1859683)) (node (lf 1026906486276390940) (lf 972878686393663536) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 12013838499) (lf 112162266251316) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 134702523547656) (lf 1630279) (lf 1630279)) (node (lf 15906480301) (lf 6051198665889813790732) (lf 15906480301) (lf 15906480301)) (lf 1026930675263766600))) (node (node (node (lf 4630814725) (lf 1008905279020367896) (lf 4630814725) (lf 4630814725)) (node (lf 103915460010125) (lf 126456722931776) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510190665) (lf 1103475377931894816) (lf 6510190665) (lf 6510190665)) (node (lf 3318163) (lf 999900282278887444) (lf 3318163) (lf 3318163))) (node (node (lf 1204243) (lf 6641602571436743295004) (lf 1204243) (lf 1204243)) (node (lf 12819259543) (lf 9150666036628746534988) (lf 12819259543) (lf 12819259543)) (node (lf 103972048137830297584074776) (lf 1103500667773452336) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3227993) (lf 792723701350400036) (lf 3227993) (lf 3227993))) (node (node (lf 17594132414476) (lf 109962706092076) (lf 17594132414476) (lf 17594132414476)) (node (lf 869299194036617376) (lf 126458467762266) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 55531914428452) (lf 891787497707880456) (lf 55531914428452) (lf 55531914428452)) (node (lf 94567328989228) (lf 972885284000301124) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 12148121765) (lf 1116991671688151092) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964805) (lf 1130534357481406472) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129789796400) (lf 720652908340920332) (lf 62129789796400) (lf 62129789796400)) (lf 13691347020))) (node (node (node (lf 1122313) (lf 1026930672914726936) (lf 1122313) (lf 1122313)) (node (lf 909351) (lf 1026930672914841672) (lf 909351) (lf 909351)) (node (lf 14698569923) (lf 1103478676735262756) (lf 14698569923) (lf 14698569923)) (node (lf 3326229) (lf 828759098526138390) (lf 3326229) (lf 3326229))) (node (node (lf 46732801187861) (lf 105563585773596) (lf 46732801187861) (lf 46732801187861)) (node (lf 2039993) (lf 8412724220483030745172) (lf 2039993) (lf 2039993)) (node (lf 51683154083866) (lf 1130511271360757822) (lf 51683154083866) (lf 51683154083866)) (node (lf 94567328481304) (lf 972878685722574886) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 14966579351) (lf 9150566939844758159404) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 9150621013826612281444) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 765686710423339016) (lf 131407143526567) (lf 131407143526567)) (node (lf 1080962875676033076) (lf 1071961172301643838) (lf 1080962875676033076) (lf 1080962875676033076))) (node (node (lf 11879637157) (lf 126455917625396) (lf 11879637157) (lf 11879637157)) (node (lf 5973286921) (lf 134699570495500) (lf 5973286921) (lf 5973286921)) (node (lf 2007267) (lf 7969759128750899150860) (lf 2007267) (lf 2007267)) (lf 136348502523990)))) (node (node (node (node (lf 548899) (lf 131950724382826) (lf 548899) (lf 548899)) (node (lf 7181131819) (lf 102261695627322) (lf 7181131819) (lf 7181131819)) (node (lf 120410416439491) (lf 1130494776001740822) (lf 120410416439491) (lf 120410416439491)) (node (lf 8121147479) (lf 765693303332225044) (lf 8121147479) (lf 8121147479))) (node (node (lf 112710479126669) (lf 125351037157400) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550840499) (lf 1080973869248757832) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 1130512369261789222) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260711) (lf 122058139484186) (lf 3260711) (lf 3260711))) (node (node (lf 152837887811602) (lf 9150566931048665137180) (lf 152837887811602) (lf 152837887811602)) (node (lf 12953559197) (lf 1008926169741606998) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 134705073422430) (lf 1843297) (lf 1843297)) (node (lf 136348770959384) (lf 101166479114282) (lf 136348770959384) (lf 136348770959384))) (node (node (lf 864779649745649808) (lf 7527172400960118521908) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 117111478853765) (lf 1130485978969063432) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282196226605860044872) (lf 8191246156226359771144) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 1026926277485690944))) (node (node (node (lf 1597603) (lf 10469212184) (lf 1597603) (lf 1597603)) (node (lf 97318390292645) (lf 8486403099391829803072) (lf 97318390292645) (lf 97318390292645)) (node (lf 129756131049668) (lf 137999849668634) (lf 129756131049668) (lf 129756131049668)) (node (lf 2056379) (lf 7453232284685629177876) (lf 2056379) (lf 2056379))) (node (node (lf 1695883) (lf 1117018059967332376) (lf 1695883) (lf 1695883)) (node (lf 9002857885867424759972) (lf 9150593979034708475980) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426882073) (lf 1130525563669954602) (lf 66526426882073) (lf 66526426882073)) (node (lf 3342663) (lf 891800694129475616) (lf 3342663) (lf 3342663))) (node (node (lf 50031738724379) (lf 8412526040109193527340) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738289045536) (lf 15435874390) (lf 35738289045536) (lf 35738289045536)) (node (lf 7181492323) (lf 6124994647185017716744) (lf 7181492323) (lf 7181492323)) (node (lf 1116978478823964700) (lf 7305793455477668479024) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 15235113123) (lf 8412670159695316156468) (lf 15235113123) (lf 15235113123)) (node (lf 1468229559387750471) (lf 1103489669972656136) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 7584211047) (lf 828743704692031500) (lf 7584211047) (lf 7584211047)) (lf 1117002667811340360))) (node (node (node (lf 13221568645) (lf 1080962874132037656) (lf 13221568645) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 136352327729216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 184724396539976) (lf 134702523744288) (lf 184724396539976) (lf 184724396539976)) (node (lf 3227913) (lf 891794097059708948) (lf 3227913) (lf 3227913))) (node (node (lf 3422740499) (lf 774704904928591900) (lf 3422740499) (lf 3422740499)) (node (lf 16577257623) (lf 1026937269984608340) (lf 16577257623) (lf 16577257623)) (node (lf 136903762026697) (lf 1130534360165761072) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211615) (lf 1071957877390688292) (lf 3211615) (lf 3211615))) (node (node (lf 103914654638229) (lf 954857684774584364) (lf 103914654638229) (lf 103914654638229)) (node (lf 5033730115) (lf 136354072559706) (lf 5033730115) (lf 5033730115)) (node (lf 1099008066820260036) (lf 7969714090555602108424) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 864790093830291508) (lf 108864000032838) (lf 864790093830291508) (lf 864790093830291508))) (node (node (lf 15369412773) (lf 9150566944242804670516) (lf 15369412773) (lf 15369412773)) (node (lf 7047028807) (lf 1103473177566429196) (lf 7047028807) (lf 7047028807)) (node (lf 132507124990128) (lf 972854491231764492) (lf 132507124990128) (lf 132507124990128)) (lf 1026937272333533268))) (node (node (node (lf 1188989885655097348) (lf 13422362648) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 7583834161) (lf 13422477384) (lf 7583834161) (lf 7583834161)) (node (lf 48933972254741) (lf 1103486373316771876) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277079) (lf 7453367393773962166294) (lf 3277079) (lf 3277079))) (node (node (lf 99516339626131) (lf 109961632350236) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711688377) (lf 9150593983432754987092) (lf 16711688377) (lf 16711688377)) (node (lf 137453853434058) (lf 134702925938750) (lf 137453853434058) (lf 137453853434058)) (node (lf 109960223064088) (lf 7453340380972290916390) (lf 109960223064088) (lf 109960223064088))) (node (node (lf 35736342732825) (lf 9150593961442522431532) (lf 35736342732825) (lf 35736342732825)) (node (lf 55531042086981) (lf 15301689444) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720846534) (lf 7969786148149640167432) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 864793392365174842) (lf 972885278631592004) (lf 864793392365174842) (lf 864793392365174842))) (node (node (lf 11879637129) (lf 131953475846196) (lf 11879637129) (lf 11879637129)) (node (lf 110514274869385) (lf 1103472078591655956) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023651) (lf 882806691430170636) (lf 2023651) (lf 2023651)) (lf 1026940571136852058)))) (node (node (node (node (lf 1204357) (lf 16107266160) (lf 1204357) (lf 1204357)) (node (lf 102266125508746) (lf 9150566947541339553850) (lf 102266125508746) (lf 102266125508746)) (node (lf 981896882577490058) (lf 1130500273559961622) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023655) (lf 972858889278275604) (lf 2023655) (lf 2023655))) (node (node (lf 112711552835717) (lf 704536) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466531) (lf 131954818023496) (lf 1466531) (lf 1466531)) (node (lf 65427317907479) (lf 1130525563401519142) (lf 65427317907479) (lf 65427317907479)) (node (lf 3309873) (lf 122052770775066) (lf 3309873) (lf 3309873))) (node (node (lf 13745439023113) (lf 1026906484061798428) (lf 13745439023113) (lf 13745439023113)) (node (lf 7084401006900703232156) (lf 14630469718) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6510288929) (lf 5460866824533992112136) (lf 6510288929) (lf 6510288929)) (node (lf 837755301926486044) (lf 7453376411968333201450) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 1008911880453062800) (lf 8265042163909842763828) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125907840311429) (lf 1103472077786349576) (lf 125907840311429) (lf 125907840311429)) (node (lf 60480320978986) (lf 8191327221019652587528) (lf 60480320978986) (lf 60480320978986)) (lf 918844284206678088))) (node (node (node (lf 1409359877) (lf 1008900880973791256) (lf 1409359877) (lf 1409359877)) (node (lf 103915460059301) (lf 116561118134336) (lf 103915460059301) (lf 103915460059301)) (node (lf 129756131000460) (lf 16845832218) (lf 129756131000460) (lf 129756131000460)) (node (lf 2007229) (lf 828759098391920660) (lf 2007229) (lf 2007229))) (node (node (lf 927828394321723526) (lf 1117019159478976536) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 9002857885867424645268) (lf 8855464088253328293964) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426865737) (lf 134702523875376) (lf 66526426865737) (lf 66526426865737)) (node (lf 3342667) (lf 1071944679627227168) (lf 3342667) (lf 3342667))) (node (node (lf 1270064576834273307) (lf 7084387488397454164012) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 106115691389105) (lf 1117024657037197398) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007363) (lf 7305586267904576503816) (lf 15504007363) (lf 15504007363)) (node (lf 864785695783780396) (lf 8781623053369664536624) (lf 864785695783780396) (lf 864785695783780396))) (node (node (lf 55528894341157) (lf 9150539922645040398388) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486189767) (lf 1103492968507588616) (lf 127007486189767) (lf 127007486189767)) (node (lf 16108085454) (lf 7453151215494289850380) (lf 16108085454) (lf 16108085454)) (lf 112159246434380))) (node (node (node (lf 11074183301) (lf 1116994970222805016) (lf 11074183301) (lf 11074183301)) (node (lf 401451) (lf 9150503904843137646664) (lf 401451) (lf 401451)) (node (lf 1513271053890715720) (lf 1130514567882424352) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 3178765) (lf 828750302432985110) (lf 3178765) (lf 3178765))) (node (node (lf 14161191059) (lf 7527082315773431414812) (lf 14161191059) (lf 14161191059)) (node (lf 1107986675349635222) (lf 1117009263874195540) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 136354476007636) (lf 138001998348358) (lf 136354476007636) (lf 136354476007636)) (node (lf 3228009) (lf 828755801064947750) (lf 3228009) (lf 3228009))) (node (node (lf 103364831715476) (lf 8855392013067104190508) (lf 103364831715476) (lf 103364831715476)) (node (lf 14161584323) (lf 126458870415456) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820014244) (lf 828753600028393480) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 954862086377865268) (lf 111063023288394) (lf 954862086377865268) (lf 954862086377865268))) (node (node (lf 125905692565637) (lf 123157382692916) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259986953) (lf 1103478675124649996) (lf 57729259986953) (lf 57729259986953)) (node (lf 974931) (lf 7969714092754625363980) (lf 974931) (lf 974931)) (lf 14228217940))) (node (node (node (lf 13490069641) (lf 1080976068271767576) (lf 13490069641) (lf 13490069641)) (node (lf 16174686381) (lf 1008916274808094792) (lf 16174686381) (lf 16174686381)) (node (lf 48384216432660) (lf 1103512761596231716) (lf 48384216432660) (lf 48384216432660)) (node (lf 3195163) (lf 8191246163922941165590) (lf 3195163) (lf 3195163))) (node (node (lf 117108525670533) (lf 9150503880653881835548) (lf 117108525670533) (lf 117108525670533)) (node (lf 105016045559979) (lf 8855464092651374805076) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690034775) (lf 1103500669115629636) (lf 53332690034775) (lf 53332690034775)) (node (lf 9060401176) (lf 8191264187117543702566) (lf 9060401176) (lf 9060401176))) (node (node (lf 1297071879269613592) (lf 9150611975841031946284) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 97926681115941660810297348) (lf 1117019159479009382) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720617126) (lf 972878683709308936) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 102263910219834) (lf 999907975907491910) (lf 102263910219834) (lf 102263910219834))) (node (node (lf 12416491657) (lf 7822320309438543102010) (lf 12416491657) (lf 12416491657)) (node (lf 972888033719779464) (lf 138001058529300) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2056403) (lf 101164465848332) (lf 2056403) (lf 2056403)) (lf 1117012563684425818)))) (node (node (node (node (lf 1204359) (lf 900805692213133336) (lf 1204359) (lf 1204359)) (node (lf 26941055131685) (lf 125356808634426) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167996941) (lf 1103489670912180246) (lf 5167996941) (lf 5167996941)) (node (lf 8121139288) (lf 828750302298767380) (lf 8121139288) (lf 8121139288))) (node (node (lf 7527046280383705464964) (lf 1026943867054456856) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482805) (lf 8855392030659290234956) (lf 1482805) (lf 1482805)) (node (lf 48934106603593) (lf 1103478677137915946) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227973) (lf 7453232291282698944544) (lf 3227973) (lf 3227973))) (node (node (lf 48929945346057) (lf 9150620974244193681436) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691405471) (lf 1080987063388209238) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709958062240) (lf 666607513386516488) (lf 123709958062240) (lf 123709958062240)) (node (lf 954848892238331932) (lf 909820590197129258) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 3422855203) (lf 7822338320538517733428) (lf 3422855203) (lf 3422855203)) (node (lf 8412634141899923931268) (lf 1103475376321282056) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175177933) (lf 1071931485487693832) (lf 16175177933) (lf 16175177933)) (lf 109960491614280))) (node (node (node (lf 2483134469) (lf 11543085080) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 9150593972437638709312) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972615) (lf 138004682096666) (lf 14966972615) (lf 14966972615)) (node (lf 3187075) (lf 882806691967041556) (lf 3187075) (lf 3187075))) (node (node (lf 10805715081) (lf 868376) (lf 10805715081) (lf 10805715081)) (node (lf 16577454265) (lf 9150621000632472748108) (lf 16577454265) (lf 16577454265)) (node (lf 53332287234073) (lf 1103489672657010736) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260753) (lf 7453250307880231714852) (lf 3260753) (lf 3260753))) (node (node (lf 18143888236557) (lf 9150449846254446313516) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557105825) (lf 123159932829786) (lf 106115557105825) (lf 106115557105825)) (node (lf 55531981545509) (lf 675614717875765256) (lf 55531981545509) (lf 55531981545509)) (node (lf 981879286095626284) (lf 972881985465417790) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 12148056227) (lf 1026919677798563892) (lf 12148056227) (lf 12148056227)) (node (lf 1035941177416278150) (lf 1130525561388253192) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7584211049) (lf 8781316788803793485836) (lf 7584211049) (lf 7584211049)) (lf 1035940073810214988))) (node (node (node (lf 1122439) (lf 954873077803057176) (lf 1122439) (lf 1122439)) (node (lf 352295) (lf 8855392028460266979400) (lf 352295) (lf 352295)) (node (lf 6107619411) (lf 1130534359092019232) (lf 6107619411) (lf 6107619411)) (node (lf 3326221) (lf 7969741119849947774998) (lf 3326221) (lf 3326221))) (node (node (lf 1220629) (lf 8855247889082935050268) (lf 1220629) (lf 1220629)) (node (lf 1515701) (lf 981901274113589332) (lf 1515701) (lf 1515701)) (node (lf 1794139) (lf 138003608961118) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 855785095410728998) (lf 3187075) (lf 3187075))) (node (node (lf 10805829783) (lf 94565114232876) (lf 10805829783) (lf 10805829783)) (node (lf 15235342531) (lf 9150666047623862812768) (lf 15235342531) (lf 15235342531)) (node (lf 57731273252903) (lf 747672311913824264) (lf 57731273252903) (lf 57731273252903)) (node (lf 1026919680147488820) (lf 1071975470918910040) (lf 1026919680147488820) (lf 1026919680147488820))) (node (node (lf 1368227) (lf 9150611980239078457396) (lf 1368227) (lf 1368227)) (node (lf 57730333745221) (lf 1130507969470382092) (lf 57730333745221) (lf 57730333745221)) (node (lf 679987) (lf 7453232280287582666764) (lf 679987) (lf 679987)) (lf 125353654517846))) (node (node (node (lf 1663115) (lf 1008922871206674456) (lf 1663115) (lf 1663115)) (node (lf 16174817457) (lf 1026930673317609544) (lf 16174817457) (lf 16174817457)) (node (lf 119311307415701) (lf 1130500274633703462) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178785) (lf 101165807435802) (lf 3178785) (lf 3178785))) (node (node (lf 954848892909928580) (lf 954848890023739420) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1126003273486450858) (lf 9150621005030519259220) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123710025195727) (lf 1103500669249847366) (lf 123710025195727) (lf 123710025195727)) (node (lf 123154631229464) (lf 8781650069469870669862) (lf 123154631229464) (lf 123154631229464))) (node (node (lf 10625756967207516209176) (lf 11543593004) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 125907571876035) (lf 1117024657037197418) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273498697) (lf 7305766411889671651336) (lf 57731273498697) (lf 57731273498697)) (node (lf 1035930178205564986) (lf 1071975465952804952) (lf 1035930178205564986) (lf 1035930178205564986))) (node (node (lf 96768164659336) (lf 9150485882748046737466) (lf 96768164659336) (lf 96768164659336)) (node (lf 118760746287240) (lf 1103500665894404116) (lf 118760746287240) (lf 118760746287240)) (node (lf 1728691) (lf 8191327223218675843084) (lf 1728691) (lf 1728691)) (lf 1080987065200279648))))) (node (node (node (node (node (lf 286725) (lf 15301959780) (lf 286725) (lf 286725)) (node (lf 3959791659) (lf 981886979388653626) (lf 3959791659) (lf 3959791659)) (node (lf 113813212455107) (lf 1103469879702585366) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007221) (lf 7305586274501646270484) (lf 2007221) (lf 2007221))) (node (node (lf 1207006484530044932) (lf 1117009263874179096) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 3959857203) (lf 8855473093253559795784) (lf 3959857203) (lf 3959857203)) (node (lf 1098997070629994644) (lf 1103489671985922086) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3178789) (lf 909818389160312858) (lf 3178789) (lf 3178789))) (node (node (lf 1237015) (lf 85769021210652) (lf 1237015) (lf 1237015)) (node (lf 12685107357) (lf 9150666041026793046100) (lf 12685107357) (lf 12685107357)) (node (lf 1008928926708908190) (lf 1130534361910591562) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 131950455947288) (lf 909828291207708714) (lf 131950455947288) (lf 131950455947288))) (node (node (lf 123705863938193) (lf 9150422829054728552500) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840344261) (lf 1130480481410842632) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454227529) (lf 882780300735184904) (lf 62129454227529) (lf 62129454227529)) (lf 918839886428602432))) (node (node (node (lf 1597579) (lf 1035913683047514136) (lf 1597579) (lf 1597579)) (node (lf 26391299309580) (lf 9150666026733141884986) (lf 26391299309580) (lf 26391299309580)) (node (lf 112713566560397) (lf 1130534358420930582) (lf 112713566560397) (lf 112713566560397)) (node (lf 1121531563521802424) (lf 6493992585651732906004) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1302673) (lf 1035953265466703896) (lf 1302673) (lf 1302673)) (node (lf 3557064724) (lf 9150566957436944203852) (lf 3557064724) (lf 3557064724)) (node (lf 53332287348761) (lf 1130512369530224682) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227975) (lf 101165808025632) (lf 3227975) (lf 3227975))) (node (node (lf 396330512580509704) (lf 9150666010240467468316) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 35738356162593) (lf 15301640278) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 666607518621007880) (lf 6913040483) (lf 6913040483)) (node (lf 1035913685531148316) (lf 101166881767472) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 15235063971) (lf 954862082821095476) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 138001058430984) (lf 56630687899719) (lf 56630687899719)) (node (lf 1080994217999302828) (lf 6124985642184786214924) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1026930675532202056))) (node (node (node (lf 9463472261) (lf 1026919677798285336) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 1116998268758081600) (lf 130303739076749) (lf 130303739076749)) (node (lf 7583932489) (lf 1130496975696117792) (lf 7583932489) (lf 7583932489)) (node (lf 3326211) (lf 101165002719252) (lf 3326211) (lf 3326211))) (node (node (lf 1543675923) (lf 7527046286976412385308) (lf 1543675923) (lf 1543675923)) (node (lf 12819161239) (lf 131955086458956) (lf 12819161239) (lf 12819161239)) (node (lf 103972048137830297449857048) (lf 1130525564072607792) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3277145) (lf 972878685588357156) (lf 3277145) (lf 3277145))) (node (node (lf 15944663597068) (lf 918828889097732140) (lf 15944663597068) (lf 15944663597068)) (node (lf 869298094524989600) (lf 14630600794) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 57181383196708) (lf 6493974564656153624584) (lf 57181383196708) (lf 57181383196708)) (node (lf 1080958477897957420) (lf 999906881764573252) (lf 1080958477897957420) (lf 1080958477897957420))) (node (node (lf 11611185285) (lf 12080300084) (lf 11611185285) (lf 11611185285)) (node (lf 57729259987013) (lf 1103463281961631756) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507192107185) (lf 765688905285713932) (lf 132507192107185) (lf 132507192107185)) (lf 116557292945492))) (node (node (node (lf 145137145552900) (lf 1035937872303685656) (lf 145137145552900) (lf 145137145552900)) (node (lf 909375) (lf 1035937872303800392) (lf 909375) (lf 909375)) (node (lf 14698569875) (lf 1130500274499485732) (lf 14698569875) (lf 14698569875)) (node (lf 3162391) (lf 972878684648833046) (lf 3162391) (lf 3162391))) (node (node (lf 83417800140907063963435012) (lf 900805693153017884) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953526453) (lf 8486511196778003169364) (lf 12953526453) (lf 12953526453)) (node (lf 50033282596890) (lf 1130512370872401982) (lf 50033282596890) (lf 50033282596890)) (node (lf 98965375057944) (lf 999900283486847014) (lf 98965375057944) (lf 98965375057944))) (node (node (lf 14966841503) (lf 119858310889516) (lf 14966841503) (lf 14966841503)) (node (lf 46734412161093) (lf 126459138850916) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805726941383) (lf 8781415865796572561416) (lf 135805726941383) (lf 135805726941383)) (node (lf 1080962875944468532) (lf 7969885260326791331908) (lf 1080962875944468532) (lf 1080962875944468532))) (node (node (lf 12416508069) (lf 1116991671688314932) (lf 12416508069) (lf 12416508069)) (node (lf 7047028745) (lf 1130534357749841932) (lf 7047028745) (lf 7047028745)) (node (lf 2007251) (lf 765688909446594572) (lf 2007251) (lf 2007251)) (lf 1106006)))) (node (node (node (node (lf 1161964990027153412) (lf 136348770959466) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 102815948431523) (lf 12482953274) (lf 102815948431523) (lf 102815948431523)) (node (lf 8043708269824413548682) (lf 1103475377260806166) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986798679) (lf 101165002080276) (lf 7986798679) (lf 7986798679))) (node (node (lf 112711552868493) (lf 126450683002904) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148170915) (lf 1117002666804592712) (lf 12148170915) (lf 12148170915)) (node (lf 52232641470487) (lf 1103492970520854566) (lf 52232641470487) (lf 52232641470487)) (node (lf 3309863) (lf 12348882970) (lf 3309863) (lf 3309863))) (node (node (lf 10671546515) (lf 1008892085552283676) (lf 10671546515) (lf 10671546515)) (node (lf 12685058221) (lf 1035947767908483158) (lf 12685058221) (lf 12685058221)) (node (lf 6510338137) (lf 138003608305758) (lf 6510338137) (lf 6510338137)) (node (lf 1138712) (lf 1071957877793341482) (lf 1138712) (lf 1138712))) (node (node (lf 1008894837821505680) (lf 7822320306140008218676) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907571875973) (lf 137997836304392) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282196226605860028488) (lf 891787499989942280) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 1035933476740448320))) (node (node (node (lf 7158066364012550996100) (lf 810742494416699416) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511147) (lf 109964048269376) (lf 103915728511147) (lf 103915728511147)) (node (lf 112713499443340) (lf 138000118136858) (lf 112713499443340) (lf 112713499443340)) (node (lf 2056429) (lf 828755799856988180) (lf 2056429) (lf 2056429))) (node (node (lf 1302663) (lf 15301640216) (lf 1302663) (lf 1302663)) (node (lf 9002857885867424759956) (lf 123158993305676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287332425) (lf 134701583761450) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162443) (lf 8191327234213792120864) (lf 3162443) (lf 3162443))) (node (node (lf 50031738707987) (lf 810742498040643628) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362469408) (lf 131948912394326) (lf 4362469408) (lf 4362469408)) (node (lf 15504023779) (lf 6272568599774962565128) (lf 15504023779) (lf 15504023779)) (node (lf 10470121500) (lf 891809490222497840) (lf 10470121500) (lf 10470121500))) (node (node (lf 8338730055520019054755) (lf 8486457135990288580660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1468229559387742274) (lf 1130511267736879112) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 7449960551) (lf 7010429357724455305228) (lf 7449960551) (lf 7449960551)) (lf 13422878792))) (node (node (node (lf 10000375941) (lf 1116991671687872536) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 918844280918343752) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 184725470281800) (lf 138001058627616) (lf 184725470281800) (lf 184725470281800)) (node (lf 3260681) (lf 7969903248337021779988) (lf 3260681) (lf 3260681))) (node (node (lf 5570256915) (lf 8855211860285916020764) (lf 5570256915) (lf 5570256915)) (node (lf 855785096216887446) (lf 1035944469373567060) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 136904298930377) (lf 138001461477438) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244383) (lf 891802893152731172) (lf 3244383) (lf 3244383))) (node (node (lf 103914654638221) (lf 8043735273822407524396) (lf 103914654638221) (lf 103914654638221)) (node (lf 5033746499) (lf 1026943867457142880) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820260004) (lf 720650714149552136) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 900818890849321012) (lf 1071965575314260038) (lf 900818890849321012) (lf 900818890849321012))) (node (node (lf 15369281669) (lf 119858847760436) (lf 15369281669) (lf 15369281669)) (node (lf 4899528713) (lf 1130494775330652172) (lf 4899528713) (lf 4899528713)) (node (lf 16175186096) (lf 6272613637970259607564) (lf 16175186096) (lf 16175186096)) (lf 1026937272601968724))) (node (node (node (lf 145140366901257) (lf 112155958018072) (lf 145140366901257) (lf 145140366901257)) (node (lf 62126769446957) (lf 8855419050058031251528) (lf 62126769446957) (lf 62126769446957)) (node (lf 48384216547396) (lf 1103490771363348516) (lf 48384216547396) (lf 48384216547396)) (node (lf 3293463) (lf 8781532967083465801750) (lf 3293463) (lf 3293463))) (node (node (lf 117108525670547) (lf 7822338307344378200092) (lf 117108525670547) (lf 117108525670547)) (node (lf 1531963) (lf 123159530176596) (lf 1531963) (lf 1531963)) (node (lf 137453652033738) (lf 138001460822078) (lf 137453652033738) (lf 137453652033738)) (node (lf 109960491499544) (lf 7453367402570055188518) (lf 109960491499544) (lf 109960491499544))) (node (node (lf 53328528777241) (lf 123156845821996) (lf 53328528777241) (lf 53328528777241)) (node (lf 46734412128261) (lf 9150666049822886068324) (lf 46734412128261) (lf 46734412128261)) (node (lf 1108016365720846502) (lf 792708308187611144) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 900822189384204346) (lf 1071964470836527172) (lf 900822189384204346) (lf 900822189384204346))) (node (node (lf 12416508041) (lf 136351522422836) (lf 12416508041) (lf 12416508041)) (node (lf 119310502125705) (lf 1103473178103300116) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023635) (lf 909828289194442764) (lf 2023635) (lf 2023635)) (lf 1035947770391609434)))) (node (node (node (node (lf 1335429) (lf 16644104312) (lf 1335429) (lf 1335429)) (node (lf 837764100167843978) (lf 119859250413626) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 981897982089117834) (lf 134702523662358) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2039929) (lf 1071938082556821524) (lf 2039929) (lf 2039929))) (node (node (lf 112711552966797) (lf 1035947767908483096) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466515) (lf 136352864600136) (lf 1466515) (lf 1466515)) (node (lf 4353854988144777773078) (lf 134701315325990) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3350935) (lf 130849266532378) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346069) (lf 9150611967044938924060) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564735) (lf 1026943867054456918) (lf 1564735) (lf 1564735)) (node (lf 53332622901280) (lf 7231754255613330292744) (lf 53332622901280) (lf 53332622901280)) (node (lf 864776899690758172) (lf 891806191687614506) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 1335331) (lf 8486403092794760036404) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 1130493675550572552) (lf 125908377182341) (lf 125908377182341)) (node (lf 60480320782378) (lf 972852293282758664) (lf 60480320782378) (lf 60480320782378)) (lf 954873081225707592))) (node (node (node (lf 2483101701) (lf 1035922479140667416) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 1116998268757917760) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 138001460477978) (lf 13893198023) (lf 13893198023)) (node (lf 1941693) (lf 7453277320681902964756) (lf 1941693) (lf 1941693))) (node (node (lf 9731940489) (lf 15435874328) (lf 9731940489) (lf 9731940489)) (node (lf 12819308723) (lf 9150611993433217990732) (lf 12819308723) (lf 12819308723)) (node (lf 48933972287513) (lf 138001058758704) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178833) (lf 828753601907441700) (lf 3178833) (lf 3178833))) (node (node (lf 1270064576834265106) (lf 8043618180232095678508) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 106115691389089) (lf 16107044950) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007331) (lf 7453160220494521352200) (lf 15504007331) (lf 15504007331)) (node (lf 900814492802809900) (lf 999895881279586352) (lf 900814492802809900) (lf 900814492802809900))) (node (node (lf 10773348923200854310916) (lf 116560312827956) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 927851487757353094) (lf 1130514566271811592) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131957436235982) (lf 7969660049559096819724) (lf 131957436235982) (lf 131957436235982)) (lf 981896878281670732))) (node (node (node (lf 13221666949) (lf 1116998268757737496) (lf 13221666949) (lf 13221666949)) (node (lf 401447) (lf 112163608428616) (lf 401447) (lf 401447)) (node (lf 1728595) (lf 1130525562998865952) (lf 1728595) (lf 1728595)) (node (lf 3195149) (lf 7969714098252183502870) (lf 3195149) (lf 3195149))) (node (node (lf 12013723795) (lf 8412526031313100505116) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974287171734) (lf 14227783764) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 136354006204616) (lf 134703731900490) (lf 136354006204616) (lf 136354006204616)) (node (lf 3309929) (lf 7453250308979743342630) (lf 3309929) (lf 3309929))) (node (node (lf 103364831715468) (lf 9150539918246993887276) (lf 103364831715468) (lf 103364831715468)) (node (lf 15235326147) (lf 1080987063388291168) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 7305658325498614562824) (lf 1892455) (lf 1892455)) (node (lf 981883684142137396) (lf 1071967774337515594) (lf 981883684142137396) (lf 981883684142137396))) (node (node (lf 125906229436549) (lf 8486529193584326639668) (lf 125906229436549) (lf 125906229436549)) (node (lf 5973286981) (lf 1130500272888872972) (lf 5973286981) (lf 5973286981)) (node (lf 974899) (lf 7969732107153134878732) (lf 974899) (lf 974899)) (lf 123154362794070))) (node (node (node (lf 900799099506311300) (lf 1117004865827602456) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 132504104607917) (lf 9150593976835685220424) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307530437) (lf 1130534359360454692) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244315) (lf 891795196571336726) (lf 3244315) (lf 3244315))) (node (node (lf 117110136348821) (lf 954848888681562140) (lf 117110136348821) (lf 117110136348821)) (node (lf 9224227824150620029098) (lf 9150611997831264501844) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1576312652513886294) (lf 1130525565414785092) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 9328836632) (lf 909818391173873702) (lf 9328836632) (lf 9328836632))) (node (node (lf 1297089471455658008) (lf 125355869110316) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 97926681115943860034904068) (lf 15435907174) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870067985174806694) (lf 999900281473581064) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 981886982677020730) (lf 8781650087062056714310) (lf 981886982677020730) (lf 981886982677020730))) (node (node (lf 12416589961) (lf 8043681238323460374586) (lf 12416589961) (lf 12416589961)) (node (lf 110514207752328) (lf 1103486372243030036) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056371) (lf 1071957875780075532) (lf 2056371) (lf 2056371)) (lf 1026943869671735392)))) (node (node (node (node (lf 1335431) (lf 918820090991050776) (lf 1335431) (lf 1335431)) (node (lf 26941055131661) (lf 126456320278586) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 1130514567211335702) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121024600) (lf 7453205263087864905748) (lf 8121024600) (lf 8121024600))) (node (node (lf 7527046286980976582794) (lf 1035951066443415576) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 29140480991253) (lf 9150539935839179931724) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426882133) (lf 1130500274902138922) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260741) (lf 7453250305681208459296) (lf 3260741) (lf 3260741))) (node (node (lf 18143619751945) (lf 126454307012636) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953575583) (lf 1117015860944044118) (lf 12953575583) (lf 12953575583)) (node (lf 15101313184) (lf 6493920521460625080328) (lf 15101313184) (lf 15101313184)) (node (lf 85771235803164) (lf 8781559999676346351658) (lf 85771235803164) (lf 85771235803164))) (node (node (lf 6644080675) (lf 918833285802065972) (lf 6644080675) (lf 6644080675)) (node (lf 8412670170696942895236) (lf 1130496974085505032) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175177901) (lf 5534689831825006821388) (lf 16175177901) (lf 16175177901)) (lf 981894678989979720))) (node (node (node (lf 4630618117) (lf 900818886352863256) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 123158187999296) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 1103472079396962336) (lf 16040714439) (lf 16040714439)) (node (lf 3195139) (lf 891813891221798932) (lf 3195139) (lf 3195139))) (node (node (lf 11879456905) (lf 1117024657037197336) (lf 11879456905) (lf 11879456905)) (node (lf 12416508055) (lf 126457528238156) (lf 12416508055) (lf 12416508055)) (node (lf 66526963769369) (lf 1103490772168654896) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293521) (lf 7969759141945038684196) (lf 3293521) (lf 3293521))) (node (node (lf 15944730714125) (lf 105564659515436) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115288670369) (lf 9150612001129799385178) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731139018789) (lf 747672307484540936) (lf 57731139018789) (lf 57731139018789)) (node (lf 1008900883859898412) (lf 999903583229689918) (lf 1008900883859898412) (lf 1008900883859898412))) (node (node (lf 15369281699) (lf 1035926877187522612) (lf 15369281699) (lf 15369281699)) (node (lf 1035941177349128326) (lf 134699302060040) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856913457) (lf 828744804203675660) (lf 62129856913457) (lf 62129856913457)) (lf 112159515033676))) (node (node (node (lf 1237127) (lf 109956934729752) (lf 1237127) (lf 1237127)) (node (lf 516139) (lf 9150539933640156676168) (lf 516139) (lf 516139)) (node (lf 14698586323) (lf 1103473179177041956) (lf 14698586323) (lf 14698586323)) (node (lf 3178773) (lf 8191102048734865047574) (lf 3178773) (lf 3178773))) (node (node (lf 29139004497941) (lf 9150395794262824747036) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622837) (lf 8855419056655101018196) (lf 16711622837) (lf 16711622837)) (node (lf 52232909840411) (lf 16443179112) (lf 52232909840411) (lf 52232909840411)) (node (lf 3219847) (lf 882806693175001126) (lf 3219847) (lf 3219847))) (node (node (lf 12819112095) (lf 1116987273641639980) (lf 12819112095) (lf 12819112095)) (node (lf 14161633475) (lf 131956428636256) (lf 14161633475) (lf 14161633475)) (node (lf 65428391780423) (lf 7305676339897124077576) (lf 65428391780423) (lf 65428391780423)) (node (lf 1026919680415924276) (lf 122058139566174) (lf 1026919680415924276) (lf 1026919680415924276))) (node (node (lf 15503515811) (lf 125356405981236) (lf 15503515811) (lf 15503515811)) (node (lf 48933166948361) (lf 1103489670241091596) (lf 48933166948361) (lf 48933166948361)) (node (lf 64877763379250) (lf 828755799320117260) (lf 64877763379250) (lf 64877763379250)) (lf 126452897726550))) (node (node (node (lf 1155085) (lf 1026937269984591896) (lf 1155085) (lf 1155085)) (node (lf 16174686353) (lf 8855464086054305038408) (lf 16174686353) (lf 16174686353)) (node (lf 1098997070630109380) (lf 134702523793446) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3211553) (lf 909815090625380378) (lf 3211553) (lf 3211553))) (node (node (lf 954862087519248530) (lf 8855392004271011168284) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1126004372998078634) (lf 126458065109076) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123710025195679) (lf 1130525565549002822) (lf 123710025195679) (lf 123710025195679)) (node (lf 125353654517784) (lf 828759099868315690) (lf 125353654517784) (lf 125353654517784))) (node (node (lf 106113677910173) (lf 9150666019036560490540) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111747289283) (lf 16107044970) (lf 117111747289283) (lf 117111747289283)) (node (lf 66528037642343) (lf 7453340364479616499720) (lf 66528037642343) (lf 66528037642343)) (node (lf 102263910383674) (lf 1071978764487688286) (lf 102263910383674) (lf 102263910383674))) (node (node (lf 101166211170440) (lf 9150503897146556252218) (lf 101166211170440) (lf 101166211170440)) (node (lf 1663051) (lf 134700107366420) (lf 1663051) (lf 1663051)) (node (lf 9224480056518695862450) (lf 999876090070286348) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1117015861950873696))))) (node (node (node (node (node (lf 548869) (lf 126453166194790) (lf 548869) (lf 548869)) (node (lf 58827831877675) (lf 1008908577555529786) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416455883) (lf 1103472078725873686) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023543) (lf 7453160227091591118868) (lf 2023543) (lf 2023543))) (node (node (lf 1207006484530167821) (lf 14227767320) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 3557187619) (lf 9150620998433449492552) (lf 3557187619) (lf 3557187619)) (node (lf 52232775721031) (lf 1130511269750145062) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227941) (lf 909820588183601178) (lf 3227941) (lf 3227941))) (node (node (lf 152833727062034) (lf 1116978477548617756) (lf 152833727062034) (lf 152833727062034)) (node (lf 12953559221) (lf 131955623329876) (lf 12953559221) (lf 12953559221)) (node (lf 123160269275294) (lf 134704670769240) (lf 123160269275294) (lf 123160269275294)) (node (lf 131950724382744) (lf 972878685991010346) (lf 131950724382744) (lf 131950724382744))) (node (node (lf 123708011454621) (lf 9150449850652492824628) (lf 123708011454621) (lf 123708011454621)) (node (lf 112713432342661) (lf 1103463281693196296) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500738633) (lf 8781532959386884407304) (lf 66527500738633) (lf 66527500738633)) (lf 954868683447631936))) (node (node (node (lf 1335443) (lf 1080949679992307736) (lf 1335443) (lf 1335443)) (node (lf 24741830492172) (lf 131953878499386) (lf 24741830492172) (lf 24741830492172)) (node (lf 130305886871693) (lf 134700912082970) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905573990584) (lf 828752501322055700) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1695889) (lf 125351439925272) (lf 1695889) (lf 1695889)) (node (lf 99517816152213) (lf 119860458373196) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882121) (lf 1103492970789290026) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260743) (lf 8781505950983259668512) (lf 3260743) (lf 3260743))) (node (node (lf 396334361072533512) (lf 136349911810076) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 4362584112) (lf 126450951569494) (lf 4362584112) (lf 4362584112)) (node (lf 7181475939) (lf 675614712641273864) (lf 7181475939) (lf 7181475939)) (node (lf 85771235967004) (lf 1071957878195994672) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 11476983971) (lf 8043735278220454035508) (lf 11476983971) (lf 11476983971)) (node (lf 1468220762355195970) (lf 1103486371437723656) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1957999) (lf 6272559594774731063308) (lf 1957999) (lf 1957999)) (lf 1035937874786959432))) (node (node (node (lf 10000343173) (lf 1035926877187244056) (lf 10000343173) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 12885770304) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7584096333) (lf 1103478676466827296) (lf 7584096333) (lf 7584096333)) (node (lf 3178761) (lf 1071957876316946452) (lf 3178761) (lf 3178761))) (node (node (lf 1812111379) (lf 7822194192156302082076) (lf 1812111379) (lf 1812111379)) (node (lf 16577454247) (lf 136353133035596) (lf 16577454247) (lf 16577454247)) (node (lf 123709622493385) (lf 134701986414640) (lf 123709622493385) (lf 123709622493385)) (node (lf 3342681) (lf 999900283352629284) (lf 3342681) (lf 3342681))) (node (node (lf 17594132365324) (lf 9150503889449974857772) (lf 17594132365324) (lf 17594132365324)) (node (lf 1597507) (lf 9150666044325327929434) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 828750301493461000) (lf 125909316706469) (lf 125909316706469)) (node (lf 1116987274916986924) (lf 107764488405060) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 15369347237) (lf 8412697181293080428596) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 1130484879725854732) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175186156) (lf 101164465209356) (lf 16175186156) (lf 16175186156)) (lf 116557561380948))) (node (node (node (lf 1188989885655097348) (lf 1080973869248479256) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1450033) (lf 109958277021768) (lf 1450033) (lf 1450033)) (node (lf 981901281160872082) (lf 134702523777060) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3211543) (lf 999900282413105174) (lf 3211543) (lf 3211543))) (node (node (lf 83418980732527781374738436) (lf 8486403079600620503068) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136902151184565) (lf 1008922871877861460) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610245066955) (lf 1130514569895690302) (lf 122610245066955) (lf 122610245066955)) (node (lf 102263909990424) (lf 101166210678822) (lf 102263909990424) (lf 102263909990424))) (node (node (lf 999903581619609750) (lf 1008900881645305900) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 55530505183301) (lf 1080989262411546724) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941351) (lf 7231916385199915925512) (lf 135805726941351) (lf 135805726941351)) (node (lf 1116991672963498036) (lf 891820485338775620) (lf 1116991672963498036) (lf 1116991672963498036))) (node (node (lf 11208532105) (lf 12080463924) (lf 11208532105) (lf 11208532105)) (node (lf 57730333745161) (lf 1103464382010146836) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007219) (lf 7969786150348663422988) (lf 2007219) (lf 2007219)) (lf 1138774)))) (node (node (node (node (lf 1106053) (lf 1138794) (lf 1106053) (lf 1106053)) (node (lf 837764100167843978) (lf 8486484160886587736122) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 927853687049044106) (lf 1130496975025029142) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16712130791) (lf 891794094777647124) (lf 16712130791) (lf 16712130791))) (node (node (lf 95118293049477) (lf 131948912230424) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148170899) (lf 13422641224) (lf 12148170899) (lf 12148170899)) (node (lf 47834326425623) (lf 1130514568285077542) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211569) (lf 108858631045146) (lf 3211569) (lf 3211569))) (node (node (lf 86871553228934) (lf 9150593952646429409308) (lf 86871553228934) (lf 86871553228934)) (node (lf 12685058205) (lf 119853881704534) (lf 12685058205) (lf 12685058205)) (node (lf 53332690018337) (lf 1130534363252768862) (lf 53332690018337) (lf 53332690018337)) (node (lf 774704907143184412) (lf 7453340383171314171946) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 1008911880453079196) (lf 900818887292551220) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125908377247941) (lf 1103469878763061256) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076604459) (lf 8781541966586139164680) (lf 61030076604459) (lf 61030076604459)) (lf 105562445267008))) (node (node (node (lf 1089541) (lf 954857684640038936) (lf 1089541) (lf 1089541)) (node (lf 97318390292621) (lf 112163071557696) (lf 97318390292621) (lf 97318390292621)) (node (lf 129756131049612) (lf 138000520839194) (lf 129756131049612) (lf 129756131049612)) (node (lf 2056381) (lf 7453250299084138692628) (lf 2056381) (lf 2056381))) (node (node (lf 1695879) (lf 126450951569432) (lf 1695879) (lf 1695879)) (node (lf 9002839869819446395028) (lf 8486529206778466173004) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769429) (lf 138000118644778) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195211) (lf 999887085186564128) (lf 3195211) (lf 3195211))) (node (node (lf 1270046982634954770) (lf 9150395803058917769260) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 106115691421873) (lf 136347495776342) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789635) (lf 6493929528659879837704) (lf 15369789635) (lf 15369789635)) (node (lf 810742500255236140) (lf 8191327243009885143088) (lf 810742500255236140) (lf 810742500255236140))) (node (node (lf 1351717) (lf 954862084163272756) (lf 1351717) (lf 1351717)) (node (lf 113812943986883) (lf 1103490769484300296) (lf 113812943986883) (lf 113812943986883)) (node (lf 132507192058063) (lf 7231790286609372577804) (lf 132507192058063) (lf 132507192058063)) (lf 954875280248963148))) (node (node (node (lf 11074117765) (lf 12080021528) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 8412634141893413404744) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 184725470445644) (lf 1130507970812559392) (lf 184725470445644) (lf 184725470445644)) (node (lf 3293449) (lf 972858890352525332) (lf 3293449) (lf 3293449))) (node (node (lf 10134659219) (lf 9150359765465805717532) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974287270054) (lf 116555346788436) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1117015867454554312) (lf 134703329247300) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3318163) (lf 7969903257133114802212) (lf 3318163) (lf 3318163))) (node (node (lf 103914386137229) (lf 8265096202707324796972) (lf 103914386137229) (lf 103914386137229)) (node (lf 13356277955) (lf 9150612004428334268512) (lf 13356277955) (lf 13356277955)) (node (lf 1099004218327990436) (lf 738665112659066888) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 918833289358835764) (lf 972888582535184458) (lf 918833289358835764) (lf 918833289358835764))) (node (node (lf 99517413499013) (lf 1008905279691817012) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745223) (lf 1103475376589717516) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175169712) (lf 828750301761896460) (lf 16175169712) (lf 16175169712)) (lf 116557561544788))) (node (node (node (lf 9731907717) (lf 1008918473160097816) (lf 9731907717) (lf 9731907717)) (node (lf 1369155863667154988) (lf 9150566955237920948296) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 48384216547348) (lf 1103500666968145956) (lf 48384216547348) (lf 48384216547348)) (node (lf 3326231) (lf 7453376400973216923670) (lf 3326231) (lf 3326231))) (node (node (lf 117110136283283) (lf 8412634117704157593628) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638576050203) (lf 8486529211176512684116) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126021967331868874) (lf 1130534361105285182) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 112159514787864) (lf 8191246172719034187814) (lf 112159514787864) (lf 112159514787864))) (node (node (lf 53330676293661) (lf 8486529189186280128556) (lf 53330676293661) (lf 53330676293661)) (node (lf 97926090784102505085681668) (lf 131956697071716) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1071983720075411622) (lf 891813890416492552) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 918836587893719098) (lf 8191327255104513048646) (lf 918836587893719098) (lf 918836587893719098))) (node (node (lf 12416589989) (lf 9150449853951027707962) (lf 12416589989) (lf 12416589989)) (node (lf 119310502109321) (lf 1103478675661520916) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023603) (lf 972878683977744396) (lf 2023603) (lf 2023603)) (lf 119856096428122)))) (node (node (node (node (lf 1597573) (lf 16644137080) (lf 1597573) (lf 1597573)) (node (lf 102266058326154) (lf 9150593969139103825978) (lf 102266058326154) (lf 102266058326154)) (node (lf 1679437) (lf 138001058545686) (lf 1679437) (lf 1679437)) (node (lf 66528373178456) (lf 6272613642368306118676) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 6346382602072256233604) (lf 1117012562409111576) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550824099) (lf 954875276960628812) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 1103512761730449446) (lf 1777753) (lf 1777753)) (node (lf 3178821) (lf 8781388857392947822624) (lf 3178821) (lf 3178821))) (node (node (lf 18143619768329) (lf 125354795368476) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362592315) (lf 1035951066443415638) (lf 4362592315) (lf 4362592315)) (node (lf 123710025179297) (lf 7453115184498247565320) (lf 123710025179297) (lf 123710025179297)) (node (lf 900805696709787676) (lf 8781541985277836836906) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 2617548835) (lf 9150485879449511854132) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167502018) (lf 1103473177297993736) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 58830449360938) (lf 8781623031379431981064) (lf 58830449360938) (lf 58830449360938)) (lf 954873081494143048))) (node (node (node (lf 4630585349) (lf 1080958476085461016) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125925) (lf 12885606464) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966972619) (lf 138002265882650) (lf 14966972619) (lf 14966972619)) (node (lf 137455329968316) (lf 792714905257377812) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 10805715085) (lf 131948912394264) (lf 10805715085) (lf 10805715085)) (node (lf 12819308711) (lf 125358016593996) (lf 12819308711) (lf 12819308711)) (node (lf 66526426865689) (lf 1103486374122078256) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211601) (lf 7453232293481722200100) (lf 3211601) (lf 3211601))) (node (node (lf 1286173) (lf 9150422824656682041388) (lf 1286173) (lf 1286173)) (node (lf 106115691323553) (lf 16643981398) (lf 106115691323553) (lf 106115691323553)) (node (lf 1035953273856082082) (lf 7969669054559328321544) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 954857688331354156) (lf 1071953475720249392) (lf 954857688331354156) (lf 954857688331354156))) (node (node (lf 10773348927598900822020) (lf 981883680853770292) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486430125394151096454) (lf 1103500665089097736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040902862) (lf 8191020978444014092300) (lf 16040902862) (lf 16040902862)) (lf 1008918476045942860))) (node (node (node (lf 13221798021) (lf 12885426200) (lf 13221798021) (lf 13221798021)) (node (lf 516145) (lf 954873077937373256) (lf 516145) (lf 516145)) (node (lf 5839167571) (lf 134700912672800) (lf 5839167571) (lf 5839167571)) (node (lf 3244301) (lf 828753600967917590) (lf 3244301) (lf 3244301))) (node (node (lf 14161207443) (lf 8486313007608072929308) (lf 14161207443) (lf 14161207443)) (node (lf 1107989973884518550) (lf 8265123246295321624660) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 136354476007624) (lf 138002266783818) (lf 136354476007624) (lf 136354476007624)) (node (lf 3285391) (lf 828759099599880230) (lf 3285391) (lf 3285391))) (node (node (lf 103364630315148) (lf 116559775957036) (lf 103364630315148) (lf 103364630315148)) (node (lf 13624729795) (lf 1117015860944126048) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 7453232278088559411208) (lf 61029942616135) (lf 61029942616135)) (node (lf 1008905281637974068) (lf 999917876880851032) (lf 1008905281637974068) (lf 1008905281637974068))) (node (node (lf 8412526040113556504708) (lf 1026919678201331764) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028805) (lf 134702523580428) (lf 7047028805) (lf 7047028805)) (node (lf 811091) (lf 738667311682322444) (lf 811091) (lf 811091)) (lf 123154631229526))) (node (node (node (lf 1155211) (lf 13690830872) (lf 1155211) (lf 1155211)) (node (lf 132503030833297) (lf 123158724870216) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307530389) (lf 1130496976098770982) (lf 119311307530389) (lf 119311307530389)) (node (lf 3277083) (lf 7969903249436533407766) (lf 3277083) (lf 3277083))) (node (node (lf 117110136283269) (lf 8412670146501176623132) (lf 117110136283269) (lf 117110136283269)) (node (lf 1126004373065261234) (lf 125358553464916) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 192420978090074) (lf 134703328591940) (lf 192420978090074) (lf 192420978090074)) (node (lf 119856096296984) (lf 8781559997477323096102) (lf 119856096296984) (lf 119856096296984))) (node (node (lf 1297089473536073756) (lf 9150620983040286703660) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 112713432342723) (lf 9150666050922397696102) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129454243941) (lf 101164197412872) (lf 62129454243941) (lf 62129454243941)) (node (lf 1008908580441292858) (lf 8191327257303536304202) (lf 1008908580441292858) (lf 1008908580441292858))) (node (node (lf 828759099600830600) (lf 8265042167208377647162) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 972888033719779464) (lf 1103489670777962516) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1859795) (lf 891789699013197836) (lf 1859795) (lf 1859795)) (lf 123154362876000)))) (node (node (node (node (lf 1597575) (lf 85767678558232) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 1080966172667363386) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167947789) (lf 1130525562327777302) (lf 5167947789) (lf 5167947789)) (node (lf 136905708437720) (lf 7969714097152671875092) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 7527046286980775231620) (lf 1080987063388209176) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3557179428) (lf 116561923440716) (lf 3557179428) (lf 3557179428)) (node (lf 48934106603545) (lf 138001058709546) (lf 48934106603545) (lf 48934106603545)) (node (lf 3342661) (lf 8781415878990712094752) (lf 3342661) (lf 3342661))) (node (node (lf 48930482233365) (lf 1080949679992946716) (lf 48930482233365) (lf 48930482233365)) (node (lf 12819325087) (lf 15033172054) (lf 12819325087) (lf 12819325087)) (node (lf 123709958062240) (lf 828743704423596040) (lf 123709958062240) (lf 123709958062240)) (node (lf 981870490002604060) (lf 8191327239711350259754) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 11208532131) (lf 918833287144243252) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 1103478674856214536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676941) (lf 666609712409772044) (lf 15906676941) (lf 15906676941)) (lf 981894679258415176))) (node (node (node (lf 2483200005) (lf 954862082686615576) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511117) (lf 9150611986836148224064) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 1103473178908606496) (lf 16040845519) (lf 16040845519)) (node (lf 3227907) (lf 909828289731313684) (lf 3227907) (lf 3227907))) (node (node (lf 11879587985) (lf 16107044888) (lf 11879587985) (lf 11879587985)) (node (lf 16577405079) (lf 1117004865827848268) (lf 16577405079) (lf 16577405079)) (node (lf 66526426767385) (lf 1130512369932877872) (lf 66526426767385) (lf 66526426767385)) (node (lf 3342673) (lf 765702103586127908) (lf 3342673) (lf 3342673))) (node (node (lf 18143888187405) (lf 8486403088396713525292) (lf 18143888187405) (lf 18143888187405)) (node (lf 869299194305118384) (lf 125358956118106) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 57181383442500) (lf 101164196773896) (lf 57181383442500) (lf 57181383442500)) (node (lf 1026915282369413164) (lf 104465953521726) (lf 1026915282369413164) (lf 1026915282369413164))) (node (node (lf 125905692565667) (lf 98963160743988) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 137997836943368) (lf 1646665) (lf 1646665)) (node (lf 7584210993) (lf 7231799293808627335180) (lf 7584210993) (lf 7584210993)) (lf 1080976070084001868))) (node (node (node (lf 1368199) (lf 981894675969933336) (lf 1368199) (lf 1368199)) (node (lf 909355) (lf 116561655005256) (lf 909355) (lf 909355)) (node (lf 14295916739) (lf 1130494776941264932) (lf 14295916739) (lf 14295916739)) (node (lf 3195157) (lf 7453250300183650320406) (lf 3195157) (lf 3195157))) (node (node (lf 46731190542357) (lf 98966515908636) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581241) (lf 9150566961834990714964) (lf 1581241) (lf 1581241)) (node (lf 50033349713947) (lf 134706147819630) (lf 50033349713947) (lf 50033349713947)) (node (lf 85771235328024) (lf 891813892429758502) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 14966595743) (lf 11543429164) (lf 14966595743) (lf 14966595743)) (node (lf 15235375299) (lf 136354475212896) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 7453250292487068925960) (lf 61029808136231) (lf 61029808136231)) (node (lf 1035926879670681652) (lf 1071978769453793374) (lf 1035926879670681652) (lf 1035926879670681652))) (node (node (lf 1892519) (lf 8855473082258443518004) (lf 1892519) (lf 1892519)) (node (lf 57729259970569) (lf 1103490769752735756) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023669) (lf 7305676342096147333132) (lf 2023669) (lf 2023669)) (lf 131950455947350))) (node (node (node (lf 42334217805837) (lf 1035944469373550616) (lf 42334217805837) (lf 42334217805837)) (node (lf 132504104607889) (lf 9150611991234194735176) (lf 132504104607889) (lf 132504104607889)) (node (lf 1098997070630109332) (lf 138001058676774) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3244321) (lf 972865486348091418) (lf 3244321) (lf 3244321))) (node (node (lf 954862087049461892) (lf 9150539909450900865052) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953559227) (lf 1080980466318524500) (lf 12953559227) (lf 12953559227)) (node (lf 123160269373646) (lf 134703462809670) (lf 123160269373646) (lf 123160269373646)) (node (lf 126452897726488) (lf 7453277332776530870314) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 123705863954589) (lf 136350985551916) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907840311491) (lf 16643981418) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243913) (lf 7305793433487435923464) (lf 62129454243913) (lf 62129454243913)) (lf 1080966174479351866)) (node (node (lf 101166882275464) (lf 112162668904506) (lf 101166882275464) (lf 101166882275464)) (node (lf 58829979623499) (lf 137998642249748) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040053) (lf 1071933684510949388) (lf 2040053) (lf 2040053)) (lf 15033524320))))) (node (node (node (node (node (lf 548883) (lf 15436177510) (lf 548883) (lf 548883)) (node (lf 3959775267) (lf 1035930175722405946) (lf 3959775267) (lf 3959775267)) (node (lf 120410282221763) (lf 1103473178237517846) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121147495) (lf 7969669061156398088212) (lf 8121147495) (lf 8121147495))) (node (node (lf 95118293082253) (lf 123151745466392) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482931) (lf 126457259802696) (lf 1482931) (lf 1482931)) (node (lf 52232775720983) (lf 1103490771497566246) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162407) (lf 118759604551706) (lf 3162407) (lf 3162407))) (node (node (lf 1252047977019793426) (lf 981870487788011548) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 12953559213) (lf 136353669906516) (lf 12953559213) (lf 12953559213)) (node (lf 122610177917086) (lf 1103512765085892696) (lf 122610177917086) (lf 122610177917086)) (node (lf 136348502523928) (lf 999900283755282474) (lf 136348502523928) (lf 136348502523928))) (node (node (lf 123708011454609) (lf 105565196386356) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377215173) (lf 1103464381204840456) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642313) (lf 7969885227341442498568) (lf 66528037642313) (lf 66528037642313)) (lf 981890281211904064))) (node (node (node (lf 1597587) (lf 1116978477548142616) (lf 1597587) (lf 1597587)) (node (lf 26391299260428) (lf 136351925076026) (lf 26391299260428) (lf 26391299260428)) (node (lf 130305886822541) (lf 137999715434522) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056411) (lf 828753600833699860) (lf 2056411) (lf 2056411))) (node (node (lf 1302667) (lf 1080989262411497496) (lf 1302667) (lf 1302667)) (node (lf 101716973625493) (lf 1008918473831350348) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106505241) (lf 1130514568553513002) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293511) (lf 8781532972581023940640) (lf 3293511) (lf 3293511))) (node (node (lf 50029725442067) (lf 7822230229749414133804) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362584096) (lf 1117019159478976598) (lf 4362584096) (lf 4362584096)) (node (lf 6778806307) (lf 6051207670890045292552) (lf 6778806307) (lf 6778806307)) (node (lf 1080949681804935196) (lf 7305766433879904206896) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 12013887651) (lf 8265096207105371308084) (lf 12013887651) (lf 12013887651)) (node (lf 1468229558448218178) (lf 1130507969201946632) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 62129856929895) (lf 6493920523659648335884) (lf 62129856929895) (lf 62129856929895)) (lf 109960223342664))) (node (node (node (lf 11074084997) (lf 98963160465432) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 9150666030031676768320) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7584096329) (lf 1130500274231050272) (lf 7584096329) (lf 7584096329)) (node (lf 3211529) (lf 7453367392674450538516) (lf 3211529) (lf 3211529))) (node (node (lf 1812127763) (lf 8412490002516081475612) (lf 1812127763) (lf 1812127763)) (node (lf 16577454231) (lf 1008922871206690900) (lf 16577454231) (lf 16577454231)) (node (lf 136904298930389) (lf 138000521297968) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162463) (lf 101166076461092) (lf 3162463) (lf 3162463))) (node (node (lf 88521223348365) (lf 112161729380396) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 131956025983066) (lf 4765294659) (lf 4765294659)) (node (lf 130307497435301) (lf 7305631303900850290696) (lf 130307497435301) (lf 130307497435301)) (node (lf 837768496066019380) (lf 972886383511928902) (lf 837768496066019380) (lf 837768496066019380))) (node (node (lf 12148056197) (lf 981883681927544884) (lf 12148056197) (lf 12148056197)) (node (lf 5973286983) (lf 1103472078054785036) (lf 5973286983) (lf 5973286983)) (node (lf 132507124990128) (lf 909804095509053452) (lf 132507124990128) (lf 132507124990128)) (lf 981901276328181844))) (node (node (node (lf 145140366778372) (lf 1117002666804314136) (lf 145140366778372) (lf 145140366778372)) (node (lf 4362477613) (lf 1117002666804428872) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 138001058660388) (lf 1744981) (lf 1744981)) (node (lf 3227927) (lf 101165136936982) (lf 3227927) (lf 3227927))) (node (node (lf 83418980840614172431630340) (lf 9150485866255372320796) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16711622837) (lf 8855446078252865290324) (lf 16711622837) (lf 16711622837)) (node (lf 137453853434066) (lf 1130525565012131902) (lf 137453853434066) (lf 137453853434066)) (node (lf 105562444922904) (lf 1071957877524906022) (lf 105562444922904) (lf 105562444922904))) (node (node (lf 1318945) (lf 8855446056262632734764) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 1117018059967381604) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 7305703361494888349704) (lf 131407143297191) (lf 131407143297191)) (node (lf 12080734260) (lf 8191327254005001420868) (lf 12080734260) (lf 12080734260))) (node (node (lf 12416589991) (lf 9150666023434607001652) (lf 12416589991) (lf 12416589991)) (node (lf 119310502125765) (lf 1103469879568367636) (lf 119310502125765) (lf 119310502125765)) (node (lf 2056439) (lf 792710507210866700) (lf 2056439) (lf 2056439)) (lf 1008926172627337306)))) (node (node (node (node (lf 1138821) (lf 1117024658312331376) (lf 1138821) (lf 1138821)) (node (lf 94569476931722) (lf 981886980462428218) (lf 94569476931722) (lf 94569476931722)) (node (lf 981897982156300426) (lf 1103478675795738646) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2040055) (lf 909808493555564564) (lf 2040055) (lf 2040055))) (node (node (lf 112710479093893) (lf 136347495612440) (lf 112710479093893) (lf 112710479093893)) (node (lf 1532083) (lf 9150666034429723279432) (lf 1532083) (lf 1532083)) (node (lf 52232641372183) (lf 1103500667102363686) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244337) (lf 999917870841004058) (lf 3244337) (lf 3244337))) (node (node (lf 18143619768341) (lf 123155772080156) (lf 18143619768341) (lf 18143619768341)) (node (lf 12684992669) (lf 1080983764853276758) (lf 12684992669) (lf 12684992669)) (node (lf 6510338081) (lf 134706147213416) (lf 6510338081) (lf 6510338081)) (node (lf 810733704162213916) (lf 7969876238833885413418) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 1008911880453079184) (lf 8043681235024925491252) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111747289221) (lf 1130491476527284232) (lf 117111747289221) (lf 117111747289221)) (node (lf 60480320979018) (lf 909801898499457032) (lf 60480320979018) (lf 60480320979018)) (lf 1080969473014235200))) (node (node (node (lf 872488965) (lf 94563771711512) (lf 872488965) (lf 872488965)) (node (lf 130304007577771) (lf 9150539929242110165056) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062962225558880396) (lf 16443179034) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007277) (lf 765693307493105684) (lf 2007277) (lf 2007277))) (node (node (lf 1695903) (lf 1080990361923141656) (lf 1695903) (lf 1695903)) (node (lf 9002857884217955877012) (lf 1026932872340865100) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332377) (lf 1130534359763107882) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244363) (lf 8781650066171335786528) (lf 3244363) (lf 3244363))) (node (node (lf 1270064574820999186) (lf 98967589650476) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 106115691421857) (lf 868438) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369789603) (lf 828744803935240200) (lf 15369789603) (lf 15369789603)) (node (lf 837764098019508268) (lf 972874283515314224) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 55528894275619) (lf 8855392017465150701620) (lf 55528894275619) (lf 55528894275619)) (node (lf 127007083520195) (lf 1130512367248523272) (lf 127007083520195) (lf 127007083520195)) (node (lf 16108085478) (lf 7305577262904345001996) (lf 16108085478) (lf 16108085478)) (lf 954875280517398604))) (node (node (node (lf 13221601413) (lf 1035930175722176536) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 8855355999663247949896) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 184725470445640) (lf 1103489671583268896) (lf 184725470445640) (lf 184725470445640)) (node (lf 3326217) (lf 6493974572352735019030) (lf 3326217) (lf 3326217))) (node (node (lf 12013707411) (lf 94568469331996) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974287270038) (lf 1080980466318360660) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 123159866671304) (lf 134703463465030) (lf 123159866671304) (lf 123159866671304)) (node (lf 3342687) (lf 1071946878650482724) (lf 3342687) (lf 3342687))) (node (node (lf 87971467526284) (lf 954857686116761644) (lf 87971467526284) (lf 87971467526284)) (node (lf 13624713411) (lf 125359358771296) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 6272640657369000624136) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 954862086109429812) (lf 999910180299456586) (lf 954862086109429812) (lf 954862086109429812))) (node (node (lf 125906229502117) (lf 9150593965840568942644) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964745) (lf 1130496974353940492) (lf 48933166964745) (lf 48933166964745)) (node (lf 974947) (lf 7453205258689818394636) (lf 974947) (lf 974947)) (lf 1080980468130512980))) (node (node (node (lf 13490004101) (lf 1035940071326973976) (lf 13490004101) (lf 13490004101)) (node (lf 12953460909) (lf 119860189937736) (lf 12953460909) (lf 12953460909)) (node (lf 46734747664404) (lf 134701181108260) (lf 46734747664404) (lf 46734747664404)) (node (lf 3162395) (lf 7969885235038023893014) (lf 3162395) (lf 3162395))) (node (node (lf 99516339626117) (lf 918820093004709916) (lf 99516339626117) (lf 99516339626117)) (node (lf 32438948806682) (lf 1026937270387376212) (lf 32438948806682) (lf 32438948806682)) (node (lf 1826911) (lf 1103490773510832196) (lf 1826911) (lf 1826911)) (node (lf 116557561364504) (lf 891803992664358950) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 53330676293657) (lf 1026915280154820652) (lf 53330676293657) (lf 53330676293657)) (node (lf 97926681079912863791333380) (lf 136354743648356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108012517094375590) (lf 909828288926007304) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 954865384912748602) (lf 972886378143219782) (lf 954865384912748602) (lf 954865384912748602))) (node (node (lf 11879620745) (lf 7527172404258653405242) (lf 11879620745) (lf 11879620745)) (node (lf 118760746303684) (lf 134702523645972) (lf 118760746303684) (lf 118760746303684)) (node (lf 2056419) (lf 999900281742016524) (lf 2056419) (lf 2056419)) (lf 1080983766665396314)))) (node (node (node (node (lf 1138823) (lf 774704900767711256) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 9150611983537613340730) (lf 1417261) (lf 1417261)) (node (lf 5167996997) (lf 1130507970141470742) (lf 5167996997) (lf 5167996997)) (node (lf 8121139304) (lf 6493974571253223391252) (lf 8121139304) (lf 8121139304))) (node (node (lf 7526974222789667537028) (lf 14630469656) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550824083) (lf 954875278302806092) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 1130534359494672422) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195205) (lf 828753601639006240) (lf 3195205) (lf 3195205))) (node (node (lf 48930482233367) (lf 1035913683316555804) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953575611) (lf 123152416637014) (lf 12953575611) (lf 12953575611)) (node (lf 15101313240) (lf 630578721601978376) (lf 15101313240) (lf 15101313240)) (node (lf 918820095219302428) (lf 7969903260431649685546) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 2885984291) (lf 109963242962996) (lf 2885984291) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 1130494775062216712) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175177957) (lf 999873891047030792) (lf 16175177957) (lf 16175177957)) (lf 109960223178824))) (node (node (node (lf 1409392645) (lf 1116987273641295896) (lf 1409392645) (lf 1409392645)) (node (lf 103915460059277) (lf 119859653066816) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714443) (lf 16845176858) (lf 16040714443) (lf 16040714443)) (node (lf 3162371) (lf 855785094202769428) (lf 3162371) (lf 3162371))) (node (node (lf 11879456909) (lf 136347495776280) (lf 11879456909) (lf 11879456909)) (node (lf 12819308695) (lf 8855473095452583051340) (lf 12819308695) (lf 12819308695)) (node (lf 66526963769417) (lf 1130507971886301232) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244369) (lf 828755800930730020) (lf 3244369) (lf 3244369))) (node (node (lf 18143888236565) (lf 8486367059599694495788) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115557171361) (lf 9150593986731289870426) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876069) (lf 8191029983444245594120) (lf 1876069) (lf 1876069)) (node (lf 94567328825388) (lf 891817192172601406) (lf 94567328825388) (lf 94567328825388))) (node (node (lf 11611185315) (lf 1008905279020646452) (lf 11611185315) (lf 11611185315)) (node (lf 1035937878814244998) (lf 1130522262853320712) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1974385) (lf 666609717644263436) (lf 1974385) (lf 1974385)) (lf 1026932874287022156))) (node (node (node (lf 7231862348606289805445) (lf 918844280247222296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 909361) (lf 8265096218100487585864) (lf 909361) (lf 909361)) (node (lf 6107603027) (lf 137999447556128) (lf 6107603027) (lf 6107603027)) (node (lf 3260685) (lf 7453232285785140805654) (lf 3260685) (lf 3260685))) (node (node (lf 945853788350218387) (lf 810733701947621404) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12953526453) (lf 8486484175180238897236) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867454554312) (lf 134704671424600) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3252619) (lf 7453277330577507614758) (lf 3252619) (lf 3252619))) (node (node (lf 846764701413179532) (lf 1035922479141011500) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 14161600707) (lf 15033253984) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 7969741112153366380552) (lf 61029942616103) (lf 61029942616103)) (node (lf 1008905281906409524) (lf 118759604682840) (lf 1008905281906409524) (lf 1008905281906409524))) (node (node (lf 161635054706722) (lf 8855464075059188760628) (lf 161635054706722) (lf 161635054706722)) (node (lf 4899512329) (lf 138001058463756) (lf 4899512329) (lf 4899512329)) (node (lf 811059) (lf 828753600296828940) (lf 811059) (lf 811059)) (lf 125353386082390))) (node (node (node (lf 1400971) (lf 116554004594712) (lf 1400971) (lf 1400971)) (node (lf 12953460881) (lf 8486529204579442917448) (lf 12953460881) (lf 12953460881)) (node (lf 117112149942421) (lf 1103478676869480486) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326235) (lf 765699900402040858) (lf 3326235) (lf 3326235))) (node (node (lf 810733704834072708) (lf 8486457122796149047324) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1126004373065261226) (lf 8855473099850629562452) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 192420978090070) (lf 1130514570432561222) (lf 192420978090070) (lf 192420978090070)) (node (lf 123154362794008) (lf 999890383721447462) (lf 123154362794008) (lf 123154362794008))) (node (node (lf 1297089473536073752) (lf 1116987273641803820) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 117111478853827) (lf 136354877866086) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500755045) (lf 1071957875511640072) (lf 66527500755045) (lf 66527500755045)) (node (lf 1026922978950807610) (lf 999917871512141912) (lf 1026922978950807610) (lf 1026922978950807610))) (node (node (lf 101166882275492) (lf 8486403096093294919738) (lf 101166882275492) (lf 101166882275492)) (node (lf 118760746303624) (lf 1103490770289606676) (lf 118760746303624) (lf 118760746303624)) (node (lf 1859763) (lf 7969903243938975268876) (lf 1859763) (lf 1859763)) (lf 123154631311456)))) (node (node (node (node (lf 1204363) (lf 1008892084880637976) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 1116994970223198266) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336164282380) (lf 134700241584150) (lf 42336164282380) (lf 42336164282380)) (node (lf 136905708437688) (lf 8191075026037589147668) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1187979) (lf 1117015860944044056) (lf 1187979) (lf 1187979)) (node (lf 3557179412) (lf 1035940071327055948) (lf 3557179412) (lf 3557179412)) (node (lf 53332287348809) (lf 1130507971483648042) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162439) (lf 972878685319921696) (lf 3162439) (lf 3162439))) (node (node (lf 48929945329673) (lf 1116978477548781596) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565935583390) (lf 125351439925334) (lf 105565935583390) (lf 105565935583390)) (node (lf 15101264032) (lf 7305577260705321746440) (lf 15101264032) (lf 15101264032)) (node (lf 1008892087766876188) (lf 1071950177185366058) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 11476967587) (lf 9150503893848021368884) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167501956) (lf 1130500272620437512) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15906676909) (lf 5903624713299868942348) (lf 15906676909) (lf 15906676909)) (lf 1008916276754251848))) (node (node (node (lf 4630683653) (lf 98961818288152) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577741) (lf 9150620994035402981440) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978770998051014) (lf 1130494776672829472) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3260675) (lf 972878684514615316) (lf 3260675) (lf 3260675))) (node (node (lf 792721505079361672) (lf 16643981336) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12819259559) (lf 13691076684) (lf 12819259559) (lf 12819259559)) (node (lf 103971162662587912732344344) (lf 1130514568956166192) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3178841) (lf 7969786163542802956324) (lf 3178841) (lf 3178841))) (node (node (lf 17594132414484) (lf 9150485875051465343020) (lf 17594132414484) (lf 17594132414484)) (node (lf 869299194305118368) (lf 8855473103149164445786) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 57181383442468) (lf 855758700152045576) (lf 57181383442468) (lf 57181383442468)) (node (lf 1035922481624170540) (lf 909834889216999492) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 125906229436579) (lf 1080962874132316212) (lf 125906229436579) (lf 125906229436579)) (node (lf 4899528773) (lf 1103512759717183496) (lf 4899528773) (lf 4899528773)) (node (lf 7584161841) (lf 7453160222693544607756) (lf 7584161841) (lf 7584161841)) (lf 1117004867103031372))) (node (node (node (lf 1630343) (lf 1008916274136809496) (lf 1630343) (lf 1630343)) (node (lf 516135) (lf 1008916274136924232) (lf 516135) (lf 516135)) (node (lf 14295916691) (lf 1103475378200330276) (lf 14295916691) (lf 14295916691)) (node (lf 3227925) (lf 8781415873493153955862) (lf 3227925) (lf 3227925))) (node (node (lf 46732801155093) (lf 9150449837458353291292) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711688377) (lf 119860995244116) (lf 16711688377) (lf 16711688377)) (node (lf 51683154083914) (lf 138004682702958) (lf 51683154083914) (lf 51683154083914)) (node (lf 94567060045848) (lf 909828290939273254) (lf 94567060045848) (lf 94567060045848))) (node (node (lf 12819095703) (lf 8855419034664868462636) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 8855473108646722584676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526599) (lf 7969759126551875895304) (lf 131407143526599) (lf 131407143526599)) (node (lf 98965375500340) (lf 130854232637544) (lf 98965375500340) (lf 98965375500340))) (node (node (lf 15503515811) (lf 9150620987438333214772) (lf 15503515811) (lf 15503515811)) (node (lf 7047159881) (lf 1130514566540247052) (lf 7047159881) (lf 7047159881)) (node (lf 2056437) (lf 7453250294686092181516) (lf 2056437) (lf 2056437)) (lf 131950724382806))) (node (node (node (lf 1206988891270258692) (lf 116555346771992) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1080969475564863632) (lf 125357748158536) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9002984002601856041108) (lf 1103486373450989606) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3277089) (lf 1071944679626637338) (lf 3277089) (lf 3277089))) (node (node (lf 7822230220957683957892) (lf 116558702215196) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685107381) (lf 1117009263874359380) (lf 12685107381) (lf 12685107381)) (node (lf 1008928926708908190) (lf 1103512763877933126) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 126453166161944) (lf 7969786166841337839658) (lf 126453166161944) (lf 126453166161944))) (node (node (lf 123708011454623) (lf 8412553066105004310580) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377182403) (lf 136355548954736) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755017) (lf 7453367386077380771848) (lf 66527500755017) (lf 66527500755017)) (lf 1116994971498381370)) (node (node (lf 101166882259080) (lf 8265096210403906191418) (lf 101166882259080) (lf 101166882259080)) (node (lf 1486237360156401730) (lf 1103512760522489876) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 2007269) (lf 6493929535256949604372) (lf 2007269) (lf 2007269)) (lf 125353654567012))))))
set_option maxRecDepth 524288 in
private def p33599 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a245e9802f00c51a2608a90990cd21b5434486630db21914057825900c60984001803318e642ce0eb85530b6931ce65790a118e5199e333862d02ce054c642c115190a426433186d90c8a19a436a8689022a02bc031825304b20984001803318c6075c85285530b6a32ba642c25304b230b48528c2a8ccf18b40b38153026a045408180af014e189c61480c72132198c33386d90dae1914339812f216632347e7840f0846322464283cb216b00d403250b38be6179c26d8c9102c60b52858c25b04a232da2b3c5670b6942be01a83dd00c941061318cae8cd7143c227464d8c9a19ac82050ad8d2219ca631c62918c640d464d50ab819a42a2850c19f214142a602d816102191a6636b8698a14f1a4c35450a580ea18a41168210a14701dc80f50a18c5201dc1148212a13f419c0b8507f8bde179c83f509d80fe019484dd0650ca942660638104a12f116427884e0a12b13c45a7509382e20414848c6910cf9423e35e908d8d26196282cc075016e08ec82c508b88ae422625a846ca10f0a0c14f508588263392841c62b20e142062de8a1ca00b0a0c1774b739f0e2cba522ca45185a2dcc12a8c3296e72914616900504a630a2522ca4516e530de1988c3096e730dc2ef85f30bde179c315862912f209c41378b7b063e057c8408b7305a130de2ef85f30bde179c315897904e22dec84082cd16e707840ee8c370a962dcc2ba8b68a103177c2f7862b03da0b8461b854b16fa16045b4507f8ad615bc83ec43b0b6141ee0f082cca0f316dc2d74a458bbe17bc3158a45184e41ec16c9078a0f718b42ef85f30bde18ac1549078948b30c431581ed05ba30b4522826b0b9a2dea83cc9e50362152c5b4507783c60b5283ac343202b02d480a5013814602e48094f979f2e2e2a839d01d200a41b2838c5cd0b6141be2b785b4a0db0944835c25318e94016132904d20d6077480285aea08732a46519043205141ae0ee9006a0ab02cc82a50698c4e329c7e78ca2a0cf19f4832c6d70c91413680482572099418e141829ca0c304d40974fbd808a3ef282fc5f30bce409c168505d991a157467b505b8db6194a82cc04d0129415e0c28342a0ab01d40218094a0a718a450d50518dae1a8a827c2b719b1413681d90092097098463c5049828e0622823c0b1003e0432822c6270a0d40ee804825d207640e480e9022a087031c615504180c6000408246918dae199a320c6410d2140fe12e8c9ca02b01d40a39014a07b1b64331503b80ea407c819d00904ba408a814c48f0211408e15a8c9c8ceb1b5433a501f8c52069410a5009a01218e664b8639205240cc664822d04b232ba343d0230d0d340e36c86868c7318e40538d028c7340a481c862d0c5618e4657824d04b2078464b4d03a05240e4314901f063d2f8e36d86708c732f8c8149039205e316410b86290c4e08a410a8c73005200e461c813900fe194431c866f20760c7c057816302be104c6868c231a06031c26d812ea07740a480f90398c5a18ac31490378496093c81ac077033e0852819c253192d40c636c869ea05f056c314902d866a0c7a814d02919bd404e3168629202540ae2f985e700b601741685029a03a32bc15a8259192d409e314815b06660c7a812c66320471b6432250218cf6197636d865ca03f0cc466f501d8c52406e03b82109f5f01e47d750198c821a2a80bc5250b1d40560258094a02702ec1a1831ea02307742b5500f8be2177c1c3847a9f9b07247e6500d8872141a805c4a512b9402615a8cdea00f18a42da80af063d4016315900384f21732800c5870c293ffe300838108f53ff60b585129ff70d842184ff98c0e15fc30a4ff7825204fa7f7c6031fdd3fd613283249fe711542364ff18c1e187e2fe82df0c3d3fbe14382aa9fdb058c18f46218c1e18827f5c5fd0c3d3fa60b785129fcf068c0154fe582de0c9a7f1c45909c118862fe82e90c4118762fe861c9fc3061428f4fdf8c520bd417b8295041d09f613e80b09fbb009401385349fb702240c181529fb306a41074fd78bde17847c84fd58b3a0e342144fd38022009c1cb41a18342067c7e34fd19f8e08c603b819f041d08360cf823104193e9621c8fa49f4716fc7d14f9986aa3e627e7c07908660d542094fcd8c060b8c18282a89f97033407b4ab79f962adc2ba858115712ade5608577156d3f2e5598ab10af62ab27e4cfc10792361a17cc62906020be27e3c62905f113fe05180a509fd3f1618386349f870294057818a9f830f7c1e38d8a9f7f017c1d94fbd80b202e40394fbb800a00041e38489074a041c7dcc6a51f6f1b543344fb585fe0a241544fb3815202b401541a38342068c2fd4fb180be10cc1d94faf886a104a7d6c0b902b206227d5c5c51f5310f40584fa781a211927d2c15d09fd3e8e00283c9074a3e6c22546238c1a188a7d0c0b900b20fb403946c78db21b1a0c8c0cd01f106360c880a30319189626586249f3f17f43124f9d88923e6e34f86d90d653e6603c843308153e5e5d984db1771140630181c90aa113f628080af09f93e560e981bf00553e4e18786349f230c2431a4f8f87fa137a7c6c1a504193e2e1fe85929f1317c42f185a10c693e1e3048b1989521862573cf8715ce126c58c4f87894212b45674f8588ba117c0154f838c323e062e9829c9eff13c47bec45909bd2aa622184471551) (ReplayFast.packedGroup 6 0x1a8c60d81270c52308c12b8261063e31e41988c7c983740246764c1784c231d2351c12b188e04ac338c313184519a601780828c9b0984646412b8c4e04ac32680791f9e10dc207841319f610541a2834f19e60f142d885b50b6e154c2258f9b0d451936095864d0ce232a42da85530256340412d8ce70cd2305467d856704b2324260ac34b0d470f2c1d346718b62049c315862900ee084410a801b016209d42e6464d825602a43268ce70ce232a43148127063e04ac1288cc30d130cc466c46698d4a1b54334825104b2330c648902f0586314c6398c168ce3049c314831f203e342c648464d825602a462c8c208257049c313862b0d1204ac03c867082571a242d8812b0c9a136c093862919ca0c7c351902f04fa146c628850f0ee91a8e31585cc84fb09f4198902a8d1304ac32684db087610dc67b86a3182919c62078413003a19c2326c25b09b6189c0b2864d00f210dc00e84128ce302c41a78689086104ae094812b183619c460e81270c523284673831f06423214629902719b140ce00e80b08ce318ac33880790c4e10dc2078413069e10c400e812701621a2605b90828ce319c426d8c1b025604a40938629182e339418f8321190a31448138cd48ce3136c313862905da1a2400d8017003a02b410a86709837306c650904f19cd342e68582591951342e31480770422094c1378cc299430bb4654807718b3407c12f8c909837016c344862b09b61a8c03c8627086e103c209834f0862016c09385b1016202dc2e646a399ca0adc66a468985da193626d81270c4e18ac3268165994e01dc80f81648c9b01e421b840f082600a41a784310c5209540588215016e326a0b2c25f1919049e093864d015e306c093864d015e1a8c32690a302ca02bc09390330d11315e8518c9c989b189c3148c3985da284a0b2c64d024e02bc0b2815f0d11306e0ad8688982f307426d8c1a8d47058c344c68904b60974671856719d91a268518c9f1946159c35146678d46315a0b2c64d02ca0ad409380af0ace33421d9d06909b632a2093c64d21460ecc0938c3904ba30aa093c62720be342c3148a1320be342c8208c4d024e31640b186890cce305a62cd05f20820ecc32690a302ca402412e8ca1018e3032093d05f20820ecc0938c5902c6328282fc15b18b1342e8208c4d07661934851906120be189c0b28d0b201141868208c4d07661934851812b1942417e0b18c569943193485180af014e189c0b2900904ba310c6068ca9091e136c61f8ca70cd2104c36a8345069e1a941d283c51941410662683b30c9a428c0af8c569a1709746068ca9091e2c4262ccc4d076619348518c57993e09746764c4d87661934623d0a30d4530fe08a8106982b189c3148a131416136c2478c1a8d47096c8204667822a199a1d9c64d21460ecc351825b19591a8e1d980af0b6a154c32690a3014e189c1e886a3182a30fc1d483a7091e0d141a58413183605646284c3f8d4a1b54334825b188630ac0ac8c0d018e40a260ac64d21460ecc60a815d1843096c6544c158d46193485183b304b6310a351c0a7015e193485185b50aa60ecc1e886a30b6216dc3138c15089e142412d84fd1951305605380af0c9a428c2da855307660f4435185b10b6e19aa351c6270d6e1b5c35183a7068a0d2c12d86718826329a1d9c64d076630cc15a8c30876702bc2da8553076633ac0ad815f02c60f2c62b8c21188e342a1d9cc3f015e16c42db85b50aa6029c31383d10766305462c8c4d02b2305c063848f07521a7c35086d90db61acc338844b089e1054284840f1996339419d84db20c2063262cc64d056a056c6254c158d12339c0ad8c5287670f4405785b10b6e16d42a98627182a13bc0b18c5907660e9c34f86d90d66198c22743b3800a00241d94c158c9a305467382b519b130561e880af0b6216dc2da855320be057c60a8c47818e311a82fc0af014e189c287844f0d6e1b5c35183a7068a0d2c8424c1582ce19340b282b51829325e83286b6988f045482f4c3f8c9a02bc61f8c2d192e32dc0ad815f02c640ec6238c11198616d42b38115018e154c6638cbd07a2417e2478ce1820e3ee41d44c978c9a428c61f825b193530fe057862b20e21934851903b187d321608a909298e7045484c4c5999ce058460b493185da24c261fd0b1184f095464f464d815e309c2d8864d02be029c3148c5904be094c12c8c9f187e32da62cc0af184e16c4326815f014e18a4640825b04aa31d463c8c3f84e20842613c64d02be308e611826104c63202611cc9704be33b25e9c32309b628da326c64d18122f4c1308c2297a7193405380af0c522f4c6068c09042216c4129827118212f4e326825918111a260ae81631899193608185f30bce0b54344864d020602bc82f825304b209846238c4318b2407413885b08d13193408185f30bce30fc82f82d48ccf031c333812c876730cc06381670206059408a80af0156029c31380650c8a1b6431b800b068a104c27e8ce50a3e0d241a58ce119c60f9c1d946678c4e19c436d867b02e6198e28484fc8c9b0454333864d1852426433186d90c8a1a2462e868b8066018a344c0a3014e018c016802f1796416404a8c79046641b2326c2530d1230b43268c2721420964615464d822a02bc0ca864d04c21b3461c868b21651a261298c85022a426433186d90c8a)) (q (ReplayFast.packedGroup 6 0x284e0ae851503150eee02f83ba9407057428349338a2a1ac60ae85048d5b3f0c28246898d261ac2338c2110ce205943148331063e058c81786892142429480e821703e6049c5c58b8f1f2e2e4c5c180c7007204e403f812f0ca219be36c866e8d1307cc0938b9704b22e6a338c165056e049c0f98b888ccf07ac16a46498186043c08243b3804e0e7213ec629042908460938ba282cb049c0b28211171607ac618421182ca049c3388165214618b431586890d5a0bb432481eb03ca091c66a86670b9a09f410883b319bd08463148cc7042233242dc8a1c8ccf0bb431386291966336426d89330432319a324c6ad05da1a240b290a3024e199c501864903c62e8a324c127173e18b4313862b0c522e4c12386489407049c13e8f968ccf049c5cf8bb30c562f042e486668d5b05948518127173607ac64e468982ca07a4344469f82b202c2347c02907391a2609381e7174519c65d381eb199505963388165142519c60b28a248ccf049c3148b9b05da16348404653887215ca324c2191265159e21d85ef0bce18ac2e685668c7311647c74165824e18e40b28ba68c730594093825f172d159e2b785ae82cb17cc2f381f3059904ae83f85ae824f059409382b5025630c2093c62902ca049c18f812b1852094c61b8c2c84fb10f48414211997e326c2c68cc882cb04ac619825b025605948518c2a841340c4322416584be30a4095c1650256413409586530d1104ae10481650256084484182b5183908460b28211210610ec1298c88842332f421d9082825708240b2812b0c4e18a410890a3210610ec3564211841209f4108820904aa09f60b28cb7197a10ec2b38a248413059409586270bde179c31583a104121724324903b0c7215cc13e867118f1192610486490ca7428c33346498412308a13ec5bd0ca508260b28209210508461298c808413059410890a3041240ec3334209886e10f410890a30796059409586270c5209f4161864904a21a3c586820914051a3e661848f182119261d08ca9194e30341a59043091e19b485383a484fb05948588211214609f2108c16504221922329c627168d192661186530c71084621e8165042232441298cc284230594108820120da096463c42118c52049c344831f064210dc05483cb02ca2f2c10a8211004a067c10b8c0904a6323462e803300ce191432486d90dae1a7c3478c1504da154c83c4c09815a05940938cbf18c60d2c01980670c8a1b6434f83a5091e04346084bcba0d6326a344c1650d12284e6408253196d1a260b28a2484fb05946138c9a82cb1a246048165024e18a418f82b506262f2c851812b0c4e40fc60d8a130b6209f413987ed040a1ce2610c37507e52f2e0b290a30d120ad45e58c1d207e402260ec43b19a1305e848817697971a245e5900904ba30260b282b518ad2f2e3448165056a10f466c868902ca0b0c21e902f214604ac3138bcb142608245a14a138c4e18a45094bd7891e041a5e5c51b0c4e310c606850f091e2c22356cce31872328a344c68902ca428c64e8ccb02563132344c1e702cb1ab40b28127208a2f5c817851b17961a225ebc1270c520c7c198902f18952f2e09586270a1e2ce2356c6ad02ca40243148127063e0cc41308c7c8d5b059421d8629024e0c7c1988cd102ca18a4093831f066231f40b28437015218a4093831f066209645e58cd506961ab460a4bcb8c52154c2ac85af04e6084465646ad8c52049c18f833102561a8436d86ad07fe106464e90a517ad27f6350864d8db61ab20b2c165024e189c3268506881f01e4207464d82ca10f4611416582ca19345e58c8119c6017c61181270b6227f412c8c9e979719345e58c2297b311145a34bcb8256049c3138629184216c402f89fd04be30e463a49fd8c5201dc108827584ea02c2326c1650c9a338c21d8c228c9b05943268c228d530cec0c4464d8876097c6444165874205946108c2282cb0e8409586270bde179c0b28c810c9a306c2b986718aba2d02326c12b086e33941a5864d182a1564675464d8d421b6c35683ff083209645ec90a5193d059661180ad0152049c314816504b6097c6488c75091e085460480250219059621b80a9079618a412d825f02ca31d41a590a504220e945e582170d5210648468668825704ac31381270c9a141a331c627082701e4209464d8ce204ac21c843d0c9a338c82681270c5219c40958439183a1936338812b087a306c12e812b087a19c43268663214640ec64f4663825610f432686711836194e12b904a8c9b19c432690a32046327a326c671025610f460d8435087217bc2f385730c9a27f43298663214a305a329c62b00f61064216865293fb417482946538c5227f2326c6710256049c31481290c9a194c33190a5193e0c7c1988c9c8cc719c4095843d183609845e5464d8ce204ac21e8c1b086a1932329c02f0832020432986db0d6a198a610c5ef0bce41ba351c3d7089119c612d86708cc7189c1e58663089119c6131812b0d4632bc03b901f0ce1289612a825f18f11a8e3138127087a141a1d9c62b0c5216f42e48a2482570ecc3518ce702560ecc8268689824e18a4344831e87670ecc095825b04ba306a60ecce3063e0cc46684a0ba066104a1d9c12b024e18a43518c1d21460ecc64f831f20760b0c190902f181a310c063848f190a04a45054c1d8256) (ReplayFast.packedGroup 6 0x5f40584fb5892a18627d8c1670a353e8607982ae9e37126c30c4f1983920aa2786c313064d3c0e30286189deb09bc19e4ef18a4a1652774c45709c53b4e03a80b501613ad631984289d370d341f38fbe9d33013c04b4e85881e104c1a784309d07416c3504e7586960f44104c3a70412019a72ec0371cba192481e86509cbb04f403f4d5d883600ec0414d5584120192652c043012d319e2fd81a3005614b40ea46d98076107404140cb98ce032c36c8ed31d0635746528e9b022a39747814ca5994a3c0a653c0bd191a4122652ce831aba3a1473a8e991bbe00bc19d80bd194e329412f8f0d02b63bd40c4826102923c6c31a85c304fe3c6410b807f0caa41946aa4e99867602f475a8ef09ceb3a0c6ae8e2d0222397672e82b71de1392e0ac8335031d38a630086349c37177431a4e0582be04326ecc03300cd35561f180668abf009c06780d10776157c2b185fa99cb14d42fd4cd18b8609fa646c339067640540a3804b047e08ec67286011f19322e6458111023e39d2645ce050232392a36cc2590db130b62cc827e8db3032c6688d550db23a6408a8ee8961b0d641ab85fa8db33b7c6688d5518ce032c7d08e290db2376419d80bd161a056c0c481351c3600bc10e807f0caa419461680668db3323464586d920293e860888ee99dbe395c12d82b71dd13e6e18682a89f2f1b6c1cb4f8d867218d2779c14b0c693ad60ad9048847b08f40a6905498473eac28b40cb98ce308c75a80cb1e063bcc7424ef5866204d409c8e9b017a33ca779c2b71cba07b475c80330dad032e61180cb1de3097c78646a9817a1aa2775c28705513b5e1f580729d6b308c6338d5d1d0707cc7814e6d805e0f5c20e8d0180ca426c0404cf78c9e1af422746a982b21aa2628c31f060633b2611c25901951b6611e823f0c691b4613790548d3f016c34f40cb98ce3a0c7698cd11aaa1b646ec86d11846314474c802f00c61914323864b0cde416c33f807f02e6080c09681310196143c26f4c5198ce3a0c6688d550db237643688c23005e02f419a815b00c6191c327905b0d7a01fc10b827f0b6e30b4628844e984704d409c8e99017a33da586c25b1dd11b6663380b700ea33446aa8e83191a3b4c6458c231d32340412d8ee9161a00cc01a80311d6a3bac71490590db2053431a4b0d80c61914325903d0cfe05cc736805b02be097477a8fa91619340605b8135026e38a40258095047a08fc6804e6d98e6395a680cc8d191618d2611cc231dbd33ee2cc8634984734046688d5519f6051c7148031184619140314e1b83da3ad2611ce83018a3b4c81e866f1a16308c7744d0b85da04b2680c13519f7319c05b8ed304b63ba467bc33519e7056c0c44ced851e3f1a675c30f0b360932668ccd11dbd339e0b18fa899cb03e408080cf0551338e288844899ab0d1c1d24cd183e6319a665c10d004e3efa664c1730102416c33d4cc7805e04e45c94cc3887a16ca65fc2c7058217ea65ec439077532de21c83b8996701ac64b8448995f057c36a4cad87c214440358ca9a0ce05ca651c34d194310e47df4c9f883a020264ec59d0859326e288817299230d347df4c89869a0e5a640c029073131e62fe863498eb143424381732122041a633cc671dae096477e4c6784a2094c7694c63804a075262ec46901c931661a683ba97170bac096424384862e2a62bc1a303a9314e832806698a314240c74c4d868e0e9a124c43b0161091612486330489312e1c08428988f0c240a84241809a02d4120814b0129310e01280d30556075261cc3830b3a3f5c2a44c37a07a4262619d06500d530c68328062985b0f8c7794c29869a0e6a613c13520a9308e15b8e570222426236dc35306a217ea36cc04d0486109c04c46d780c6409484c46d5819a0432369c36308d50b4e1de84d485970b2c2f682d28da33ba412d8ed28d9f0f847e046258bfa189231ec6d70c791b3636b86d08d831b5c36046858dae1a1232fc6d70cbd18de36c86368d571b6435546938d261b3a362c6930d891af634986bc8d3b1a4c34e46c38d9a1b4a34bc6d50d8519fe36a867e8c771b6c31d46438db61a5a005c643001518fe31f800a8c7b18f4005463b8c76002a31bc6370015307608d8031026e2e4a60dc0771fb1188e2fe8622841b01dc106440b80f2102a04ec0750139026603a80988a9717fc2a542ad8c060ab2157c603055d103603c840c882301e4208421580ee0852107c077041d304603b8f8c842701dc10942f58c520bd223ec60108f9139e31384e689d3189c27444eb8c4e13aa1dac05f076901ce02c8072812f01d404b409580ea025204dc0750135043602d810c8a9317fc2a445518bfe15422a6c5ff0a99153e2ff854e89071804241447f8c0211fa23dc60108f5120630084808557180c15542b18c060ac2154c60305510bee31482fa85ef18a417b42f38c520bca276c62709d90ede02f83b68773017c1dc427d80ee09f2606c60d0c3930263018fb497970d547d84bb980923e82093c12717712ede0938bb69767049c5d94baf824e2eba5d5c12717552e7e0938b9e9737049c5cd4b97824e2e5a5c1c12717052e9e0938ba6977b049c5de4bc18b3a18d25d1c12102e52e4e84f8062971f031409b812c9717090431a4b89971204e409b8db09713373c09d8e1a961b143c7784a258b4210a250ec5591cd9))) (q (q (ReplayFast.packedGroup 6 0x47728efc21f010547761e587ad00be4742724c59722c91f2630891988f5b08248e583bd003a00640068e4908f21eb41cd80fd054e152c2f787c89c93392402c83cb1a470f246914e4980be0164724805f00b22ebc8e583bd0f9108268ee83cb0411477602c805f23a635b2813c05f00b22ebc31a4f6f815a0074331902702c93d967b78f6307ca3d927b7c3db1edd47661e283d1079e3da28e5c05f00b21b3c8e583cb23b1472e02f80592395476e0d882a2a3b3017c8e251d79b0e36041e18d92a337007400686010bfe0e6a3e4c47923361eb623c91ce8f431e843d683650f9147560558506a3a70f8c7a451d187c63d928e7c01d001a0e6c2ce8396a39b32a434551cb9f92364a8e4cd871ec63dbe1ee8f6ea38f174c14f51c587c20f8c7b74e499a3e0f8c72451c38a56152a8cdc019001a03f407c85718c06466a2b6c5710bd215b28e0c0ab0142063a169d1c107c60f8416983bd05c2017c26a8f6ea3830b848e084b7093e1f828e0c05f05a601646c383bd237946fe2d08093086146f617084d485a70b8416951bb803a00342cc859707310b4e02c83c907960f1c1698d92a3730c0c18f51b786960ffa8dac1b10a85082602f80591ada0f246ba40038012000c1044d3980be016c02c8d39079234c26a5c05f00b2352c1e48d46a3670c0c0a851b18b2e15228d7c03500ca0dbc8d6c6430c8d46ae291853ca3533a0c04051a787960f246cb47d38b3e18d237bc6f7234e1f4c25c8796a34f128c253879e8def1bdc374849f0de14696321836ca34735c408b8d2ea343043c697519fa33e045408d8e00a33f38640888e509ee704547504f718156028477cc18f0612062a77bc5b31ddb3dc477b8eed0aaa3be27b8d19f1ee2155c7b9519f8ab215747bd42e185c204028cec2ff0c69466e18686348dfb1bf437483a30de1466602f805d232f14ac2b751958c961a941e583a5000a01928c9c30105e946461a383c10749463e2248c5398a61ada8c6c043016601ca357c41707fe0db434c86aea31702bc052818ea31302942da5187869e102a8c2c0c5027604ba8c1c3030c6904ce26d8132a303031c084517f86ba17ea8bec05307320e7423c83f6a2f708b48bcc1a5041d433e16e833e91eb0bf48674821a2f245ec41080df11e945ee06d80e110f545e642188d301ba26a2823c05b208d45de03e8144a2eb18a417e8634a2e7181c30a51718a4a14f28b7c53f22db173c30b516b82b6438a804c5af201145a6319916782a605440258098a2cb14ac2a450a58a96152402a90a4a2c7169c294858ea2c30de41c5802a876700441d9515f809e02728aecd511db60f1476e41cf80ea01dc2cf81cf0499456e03a807704de45660e08244a2af3c246f8821b1e45455606e91269bb7087c6ed515380f213a26dec419082e36f28a8c60d1fd5453e37a84f10df1453625a8700a2970da429e51498b2e18d28a3c1c90a95451670c8e0b027236a28a1c4ad0c31450603c845308ae13ac39c513f8b3244d289ec0d9225d44ee262847aa27307141225137860e01d403b8273223544c61848075226144d603c8075085944ce292853e9c2b0814704c0771c1244cc09c813b1c2944ce704807500ee369409b8dcaa26306140a9512f895a40fa896c3fd0b1d44ae2579114a25301e488e46e3a25244ac37180e10ddd44ae06e80db0ea144a636e870f01be1c62893c455093a11b275cc20507fa3ae2892c525040a448e1fe8594a243115c25780df08d9447e03a8152a23b116c27551178616445a88dc59b0495382603a80771b8639dc09e8e08a23300bc73a511783820932837c60320dd432618390c8a22b115c2364dd182763742889ce3f1d0e04ec6f650afa15e40940825111809e0262887c1a7035217ea886c04b221513de28584f6a21702dc1168098a21302f4883c15b016144162108634a20702f4880c15d016143fe21d83b8a1fb08a487dc19f04253c9e19d83331e4d43e60238072950716142c08a8294f715ec2bf857714f543de29285408f6f438c7e347a18f421e441b387b68f430da41b187a0a1eb106420b8daca1e709ac1924d559aaa0e92878c02f08320202877c4db07fd43b602880fca1d719d432b8080a1d3031c09650e7992e112a872cc310ca9426e84d807e98bb00fc62e50e380ee02c2870c0c3018e367231dc63b0c8d437e02a802aa1bb14c486dc6110bf5436605285b0a1af15541d350b9886642e286ac287061a0aaa869c23f21a302dc04c50cf862e0bda866c455092e11b2865c5230a7d43261378342a18f070415441018c1e3faa07dc101002203ea862c60f0c39430e1b0846aa18317d42a450bf88b63ffa85ec4f9081942ee22d847aa1730d541da50b785ce3e7a1cfc5970b990e561ca8015073d42ce2f78634a163013c21190a5869e0e5a850c45b08f9427e1448fc6a127116c240509181260552846c38d0901421613c85c6a1030e1c241507f817a145c0ae8faaa0f317d42a5854900aa0d441cb5071837600aa837c3050c6941ae14382aca0d30e342a7506189de139a82fc4950a2d41762c08616a0a7126c236504f830a0cfa825c4bb0c314126140829ea08b14bc01550438c661712820c279068540fe236903b8ba21862819c0f1090140ae297852d0055408e7fd846aa03f116c276501d860218d27ecc6090c313f5e28d8fc18306) (ReplayFast.packedGroup 6 0x3f628fecef116dd47ee597905316f947e67788b2294cb12ac24b8a64870b0e1421851f7892a47d6238846b01c2115448151f387060fca8f8c5d7053d47be49180e1160547b61c88430a3d706b415151e981c20a8a8f3c6070c31478e0e28550a3bf3bc457a51d9838a093a3c9c2090f2506960d28214a3a712ac256849714cd4746255849710b51876267861ca39f128443b49ad84e217324d4c9a91de226b28e5c46d238b176414f42ef8b2a175c29282ef12fd46f625584ad1329310e0668c4281cf00fc07351bb8aee1082357c3490d5d157e21d855e994b01d46524e4b817a392a8d3c03923bd3d968ec8f64950715dc541519b86064242893c5990b994276017909c8f5b02dc3d64707806e1c1a882c1590219432e2ba90ca839f0c2c0e750278b3616648009027014a026478980150821409e2cd859920023c4c20750019d963cac04c4fc9809a07527b8c40f081a116c1a784809edf07cc2e54f2b8026083a271c5d509c53c9e207840d06b6139a789c6331ddf139c2fc8fc69d970294107802908193aa629485949d1b10e474d4e7d81b20a8a739c4c50a2d37d60c2851a9ba30a3c1664dc981be449a6c7c60d0c3d3636264847b0bd61872073c46901cd362600181d69af317e41684d6b85120bfc17a4d619ea23d7c2c68f089ab70da487b47099f06237236fc6df1ba239f2377c7090dde126c3794d598c1618245bb4d538c220eda6a6c5830afa161c5b04d4b816e08ec13f4d4787962eba6a0ca870b4e2a3269ccd171f911b3e68b86cf1b25345e1e591c499a32be41b48ab8999315d42c18581150929de53e8a7b14ed329602c80b31f51231e0598ca49187230c4638369118930c622d84e6985b17ec36d87e18a6600aa3eec349082e0ffa3e4c04107aa14ec1b747b19c6234740f78e248f5b08b437ec04f01291a4624e84a309522ba2248cfc50311108630386168413082469c83cb0921082624883cb0412478a19bc45708d50bc6273841285a7114c2354209877a12443d6801d001a0bc4087820907321f2437e42098f5a0bc408782d309220f241e5820900ba016420a83371a2e35642118d8f04a635ac210803d03da3532210c491069601641e583c900ba35643d6810f018608246b581ed1a9a065431f8fb702090cde01b8cc885e312441e483cb077a082417883371a96466c0508059003a00347b78f7108420e6431a859f0132345a210cf6f2336016431a84271a2d0cde178849107920f2c1de919b0412016419b8f6f0842345c3f08427030a1f72210c209077a12441e483cb2336016400e800d0732345c7b780a1001a1f8404c81850b3e1f72178c4910796472c10482f10842352c28a869107920f2c02c8d8f234e106424787b08d2301ec1e483cb00ba016400d842d0b42083c6ac82591ac1108619b91c106760f241e5805d00b235641298d6a866f0f2c6a542f1877a0cdc178801d015a198c248919b0c6a0f2c7b88d4a866f02b400e842108190bc63d684910412472c01b83cb077a466c06180ad00b200746a58515234e123c206801d015a198c20a80ab0142441419b8189026a020432a869102110836178820c8dbf04f409b8dc88923124402f86df23a51c0e85083968dbf1eb424886df0e051f8605580a1001a062404a8097084e3f1236fc6df00be01741f18eef04a63caa3edc26b06551b7e3f087db0dbd1f8619d83bd00be1f845d7c3d723a11f86050801d001a46ec13f85a10b3e0e623d0c1ed0a951b7e3d0833b00be01645d780ab0142006c0c4863506060c3c10981ed07c6017c02d8e731d963c4c6fa8111043a1b7a3d0c33b00be01645d787a10fc21f6c3ee47e1814208fc61647dd8156028477981888fb70ef402f919b19fa1f5e1ee8cee8f430ef4050805f001a025c8698099061e409c30085ff23361e84677470389221c0c02f83e31d511c0e169849107c61c0c3d6803123c21f5a169c50905a51f5e02f805b1ce51c0e3d6849107c604dc02f8e8c8def30c433e449180be01643d68d6d09221c0c6a386f70a12016402f805b1a62043c6a04707827a0202381c7032382016402f83331af2017412f8d528e07016402f87071b0e0ef438187e123c633446b38d8b0b0a15fc2c387d70fb61f740f6852b2376152a668c05900be01741298d528e0f016402f805b1a62044c378449180b2017c24886cf1b0d124602c805f0f5a016c6988d6d175a2ebc1de801d001a12440878d470e0e18d466885a10b3e0e648f14cd180ba017c02c8d530142094c12f82611ace3c9c6688d8c8e0f017402f80591aa602ac050801b1ab51c0e02c805f00ba354c5d68baf077a02ac050801b098e478c8e790008923125402c805f0dee01746a9805b1a6235b405580a1003647a428a8d8909221c0c2638d5b23cd1c0e02e805f00b2354c6b68bad175e02ac050801b0e0e1c0c800c6351ab70cdc0c48303061e084c12c8d5a8e070ef402f8059237a35f480091bb0e0547a63d6805900be1bdc2848d411a8d479e02c805f175a2ebc1de91e3239e18d26a0c05900be016c6988d4102e619f434886489a83017c02c81371a81332609e8cc8a3cb17d424051dd871a430424051bd86c2478a37bc05900be0ef437b91bd1b0d1eb68ee87ad23c7017c02c91e31afa0f546c551e380b20efc1e48d828f430ef43d051e1822a32a403151dd87ae)) (q (ReplayFast.packedGroup 6 0x17fc1c184310a9215442fa85e9009a319a2e8c5d120be49744d68629252248ac48b83032411245e46b88c9123e06c448b8361224e10c4132807b044d48ae3148b6712220c0c63c475985c2244a2e8d05f24ba10144d68759252248ac28b8ad9092a174294bc279224d48ae92a9297060645fc27385f905ea083c009801b011245ac0a880d924554a5e48584ad0ba14a4682f83fb15b249de930891495b318a456c4759a0be18a43ac8ad911ad1d6682f925d080a26b41fd875895b30c0c93b4759a4c21d62469c27b0b951d66147925511a61d64181917f05ea0c7410787b7002602260448ad8a0bf26b4948905f252e4a7495092a3836247a2950c2e112ed4a7e5aa90cd16594a761708b66a52f03847c4903f092a126c28b8b16a0bf26b4948905f07f6498494b927105c228f294bc28f07f64a5c94dc0e105460a7c2eb859504020864192929986260bea94bc2e112e1417e94880e120be4a06151829f0bb2174c237853b0c2d417e94880e12502417c81f5291a522279294ac2e113c54a4e13d80b0a5230fec93089daa51f013404e528da02e089c2d28c0d84ca172a481c1b106d2240c48f89178a821754291846b122e125460649038a821754481846aa287246c487860722852406946928912021742946c8ed0362476c2e8928b88d243da944c3691de2107c10e8d5aa2ff0c0c777495986b645fa4a1c94312de0da4237845512b14a1e8e1856d03c2172a942c1ad23854a0e22984e6a5033e245a7527fa3b62ad293ed05f0c3149ee21b9042a4f33bc412e9016a4eb0fec930d261202d49ae9358f2b200249d293bc4e70bc618d293ac30315b149ce21b80b0a4e30bf4147831705e949be3088dd0a4db01f4112525d89ce0d6c92e526b804a083a495c92b13aa26741b4926980fa107a933c04d012d48ae915903ea4cb06b42a8526381c24712930c5a50b89174630c85d10c363e0c235853b1229497e3048a34a4bb103492dc4370b8949660d6829ca4af07fc463824e9c4325fc2064e139c26388409c8db8a4ab118c2734901893624028e2d1c508dd494e24a90c4a4a311541b4846aa49f18a414790dca49b0d54219840ca4970fbc02483f6a49310dc2da5247838a091a922ca371efe28d2115c30104563f1c2f29210a48709cc2e6524180e607e27fdc3071ff548fe03c8f8508f611f41a7923d81d600aa91dc47902a948e6300921085df01e4177802aa46f10dc2e5523596463dfc59e52338b02160c54542ef869e0bba918c38f206548b616e82caa427062428d47a984121ea2483c38105dd15ce119822d03e90bbe07b848084570bbc18780930456241c2b98154920f009410a44e396860fec90a8b5684570bbc11589072426138c049830f04020fec2ca85d702aa036414f522381b211b2909cb010c520c3c9099222a3bf477c45c522389c6488c5a1922d16d2160430d922f896a22e2916d1df1169271e00e89c6a44718a4187920998f22df2901c2650655477e06f908aa00b1824591490784560bbc4839208961f09c41274ad981fa0552510c1dd0ad92736013801501f9138e314830f2426138a4e3c0ad082526a60c7815289c708041fd89a907f60804271845701260c3c0aa80d908de27161b091be920f10dc209834f237d138e4e38ef113890bbe11589cd04020fec177890713023bc491184e302522862483c20107f626044834a0f88aa2c3a483cef116790bbe4e682ef120e24841008a2102524012483c22b139a0bbc507890715b23ba6070908689c7138c2ca42ef845627341778981835208524bfc35d23bd06a60d4920285df08041fd89a913023bc4177897f138a04a446949819302271c46b81291dd148ae256922789362c5a8b9c57b22e5273691389cca4530e0c8b252278c520c04909c5ff0c6947e62788512a3bf0d3c2a449cda42608ac10083fb139a47e48ef49cd93ca27345805225886e16c2481c49b1205488e7788914a443160430d521fa38e185a90ecf7f1665486e1c191e2a41b14ac906521982da051290bc5230aea14f290acf7f165d476613791d8a42717f4908c3010c5218d2897c921160244bc597520f83fa08a40fd520d8c1a15a248ec91d01c22bf2905c0e101be20a28e8c4af23a1482613885c89a7309c42e546cf9a721b3a8cdcb4916ee2a4c59a83a309e23db24e6cb4308ae2732861c16d0a25414e22a90c2846f10dc2e4422b846e08aa80ec45520a508de0498237061e055427384630ae7085400980fc846f024c1878405080e01e4105919b02a6139c06885f9232608dc00680fc846f00ac8848051049d08ae27385e30bd617d480e823704562c0420285b1034a101c10083fb23be08540cf854f07063efc2b98b050b2647de2d38afa96db12847ec4237a03a069427385f50bd6178c20283fb046e08ac2d891f716d9481e30585da96db08042b58ef116da2d8c2d385928457189c31a822b224d48160cf854ea40318548fdc609138508de11b84e6a3ef480c10a4ffb84de093a4e6c92101c247ea11bc9cd0bc6114c3138635046e3fec2f18635046e145c218836123ed3fee5978ffb16ae125c235512f81c24332861c0e120a53e26070912e939b178c22989cd1f1208dc28b8431092a430a4e6c9bd24022732901c19f0a95480624b86270c6a08dc811501d89ce178c313901ca3f347e48fe91ff8936) (q (ReplayFast.packedGroup 6 0x76c49b493ba4be3f3c49d4937926e4994514493b8a4a24ec0d88619254e12541f78a2a927b0c0c2928599138e180403c83fb202e3bc42d2820123763fd491892a506c2108c1c0923b0a7a43dc2c281ad03624914126893c9feb0c0c7fa52a78b0a14fa606c6091621238647083fb1de2080480b85a5181a0c4c82182f69e5703fc8fe8f2b163f16643008929163d48d63038fb49e5747f479580fe9feb17e47fa4f2b87f648d42cc838d1e563ed4944c6070c122ca27dad0c11f6948ee181923b247d49163148025052a30b27dacfb508f5408e8fe9023228710441a7835b254a03fa811c13523fa03fc300859920462c7e9088b1ea0474a248fe83fb202e169469c83fb228649141fd90170b4a16640b69022a54b11ec950c481092a4a7606c91c6a2870fec80b85a5147625ac0d8904322854a4682a8430a51347f4944840f086e34e4948529b82da0caa948d289082200a4207820f086e1d62944c0ff0c0216649089288a51b10c482a83f2a51304d458f83fb044a48d691a8b4e963f166428d8b1f24bb02bc92e51fd986203fa150c2a123fa1502941c45b08f642841a78053073149fe29781bb0a95471e8e38618a4ef181c55d41bd8a5e06f42a5527586c243da0edc1db0ad949be30881dd05a949962c288f89087210c7c389b8a4bb029490951fd86c203642405049892a11ea789c0d9209130b63088c2c92ff0144240422b8b2e25fa07fc0ff04562c0207fd25d1e2603fc2cc925b23fa104a930c5970b89497607f8f13240b10448fec35b06ba47c62fe8629051e183c2fd4eef9dde083a606cc0d06493c4e07f82251e253cae2cb8fcf0a564a1c2a4843706fa104a571cf2b15c53f5e2cb897f08213c4e1158b0701fe08ac7898fd70b3249d27ebcfcf081e10dc5108fd6a3bf3dfc5685183851e0bea813cf7f15a53f5e8dd8afa9e5712845654f1384562bd2676c5990b8908962cb822485a70da419b422b81fe08ac2cc84110b3600a4107863319d908ae1158f1305a617f449489209e2703fc1158b4313ca477c5be4eef8a5e48124a1c9e512f22df44a18b56845708ac16980ff044a17f41fd9277125318a48c1422b845624a407f851b24b62c7e4e3807908263a1400a80b51fae0252577c055073524a607f822512512abe1008fc693ab479c5a0497389560cda4b7c1dd24dd253e7bf89c292530b4c1fd894f124a47f41818928929f49e448a8b4f060612b430c85cf125216524a1c4ad125706c47c14929840233b248bcc511fbd244624d8b1c9207037c81f481b89e22c8a169c0ff044a0b4c11589e501c22da48ed8978845703fc115881a88df0da423742d385a603841fd85c50b4a24068f8858e91f306c489948ef816a025246bc0dd109923262ee85e10ad1206e92d840e85a70fec93082d28eb3410c67642d381fe276c112c97f24b6104a07fc0ff05a616642cb859b0c663c4c3ac881b152e23e44a7807d15de06c492e822490370b4c2cd85991e2603fc47f875901fe0b4c2cc859707f62bd440d81b1153a01f4946481b8b3625523acc9b301ff0b4c2cc85970b360fec78980ff0eb2244446b88c9120623ba3acc5990b2e166c3ac892b01c2476c07089428eb32abc4ea896f00fa03840a28b1f02ce433448b40ff87f625cc40d928905a6165c2cd85991e2603fc49489730eb20fec48040ff903624a44b982d30b36166478990270c6603fa361c6c30d4d03fe03e80e124aa3bbc10091791e56088c07f88ed84a6368a40dc97312520b4c2cd85991e2649942cb859911da06c415180df10354996494897305a616642cb80e124fd25ce4b982d30c660fec92e8ef092e725cc16942df851e23d418b860f05be45e4166525d84023bba4b9c5970b3625ca915c2790b9524a691582d30b360fec2cb927912513c4e9358f12a4570fec16985990b2e268494489daa0bf129430c49178a362d2a2e8c27b0b990b4e92e89ad05a6245c2e8916b11fd245e2e882d300f226b492e9255122e101c3c99045026a173482c905f0861243e195890f044d41162a8854b072241128a1c29d0bae0a042ca858f040216947fac2f30b960c4c7fa5023a4061722487c13d054517461fd82d30ba1187613c833c8ba32c049308af485a726b492e85d100f2495448b9023135a49742e8807924aa245c30e82d28e1316d42e242d3935a49742e8916b00f2495448b82d3121e23a449284ab2286470c0d68708a047408c28b516b86064954202917f09ce17d42fc8fd105ea153c2118391041e054c044801b22d5245e3148383122e48262a48551060617dc7e842d3a4ba0b4c28b85d1026a01e431489ad24aa245c811c4d30b9a139c2f585f50f423faa2eac61105a10b4e2e885ff22ea0b4c07085d51476433451a45d585a618a44d6925d00f249542e88135122e0fec2ea461d8c1e18722eac5d516ae25ac147929a8bab4744070928308d90b4e31489ad24ba0b4c03c92550ba204d448b840507f604d44f589d113ca265c63c84ab208617342d2858f0b6a17548e19059204547ce23684710bb20d8493282a085a70b4c07080790c5226b492e92550ba204d448b8f89207e41c624d84b114bd0b4e03c8629135a497492a85d1026a245c2ff862913a2265c256828f1ff2278429586110a9217ec1b082d2922f0e0c218854920aa17dc8f9805f122d417e1c89070922f) (ReplayFast.packedGroup 6 0x48145aa85f90bda17dc14a847b09aa28a40158f8913d215ec1af89e09f1327ac420920086bf0ebc2b4922506bd2d56044876101e627ac4208303240a03c40758f8908f6135491a852f0a5a14ac5aa8fb3077601641f952358bfe18a478185fa908345cc42084a9136d3e262fc85f506063e228b9c4bb094220fa3b0c48309aa120422f845d0bea0c0c7da9227011215343b08f951453016402f83f28ec327ac2f584950ec246640dd8a28937f26fc7c388488ec31d848b989e0a4530c0c5ec82f502b60542514c1cb1f091d860e587611451489e18185972285487604c8156a41b0bd417b80771fa9482641b84a312b5481604f80a7031e447a8f9c3031faa24f28a4d149095212f452f514990be12944434fd5852a0a5c0154fb580ea05525ecc15102aa02d40c74b7b87fa3dfa5b9c1cb0a992d961af802a9697174c30c4ac38bfe4522044c30301122afe22d9129186213ac21a8aa70a0927561c68503869e1032044cb4b0a0602241c6838713aa2a942208a6e93ab275455f8387071a0c0c3148ac3225e2d942788459093e3e3c5294abf870e2a3424f8b2e93ab0e1c1c683030c52275455f8ac3225e2d965b2838d15412b0e562844115252afe9388ac293ab0e1c1c683030c522df455f912f1511022628183030c5202244ea8aa5169244bc5ec49d58606275424a848301e22dcc24a847b0bea114c5bd87e30fca3e140d0854c96f713c42518f8f10e92dce59784a3117127564ea8b7b24e23ed4561c4f11efe144c1fe8a2d02de21d24eac3030c5244bc5628b7d07fa3dfc59a408981123f52281cb730a060d841c68387165627541c38b2b071a2b0c5b2c44508822a42561cac314a6161c30d4b2b894212dc53449d586064a745b291f3165627528f9c3fd083e01ec0aa4b658b2e47cc9428f828a07140c5b292051fb23ed6550844516652d962ce8089085e2d943048fb496cb1f8c04780750b3a2d92902c4a123eb12ec44851f3a4ee18625b9cb7311712a262228a88a2ff0c0c2ff862922913d3e7a78f43083637ba82fc61103ba14ac2b54c67892a120a5a5c3030c522d2c1c68387155629d42218b5b225e2d7458e860920bd2d2e5ab8b39060618a46338b5d225e2d6c5a58aab07fa458c5a8852b0a9a06b47e88281053944be2cb8c7898cf2d5c59c830318ce2d6c58b8aab07fa458c5a8852b254a17e47c4cfd10a99319e2cb8e49246a2d425b2c54916ab17d4297852d247a12025a9d2590a992d2e2ce920896570a3c2cb8fd123852bf62b7856b15cb10ec7df45038b2e43049524089860601e404484350a062a9e0b18fde81130a640444a658b3a48a2044ca6501120bbc5534a71860629c2553cc311f9e0fec5539225241a2b948b18b411efe2ca2572d21d168d2a9e18185ff0c520fec31a859d08220d6c1a7924f254a2dfc8b18b7694cb0bbc532808894e32c7c48b4a6598622d6c7e7830314ca0fec8b19225241a2d42532c5ff0c5218d42ce841106b60d3c9528b5c92cb0a3c48ec30305e9242e2ce838d22c91fd618981670651022691c87f501122c044858b2b05c229c2485c96512164a8c5a5490f84d6243a271c0d902ce0542044d23916ae022457e835b09ce2d92044d2390606138c92a840509ce17e417a893d0026006c044831d0f6d1fd691d87f506c248e417783fb14ca2a9c902891c954f25944859269154d299691d87f506c248e41c18ae5160229941b091f496573e244904ae595ca498c4854b178bfe16744944afd882249ac8bf4a9784d64a6a48ec91d15fa111454b47f58fea48ec91c912e94e3247c070929e923b24748668b2a8feb138c177923b247201e45728b53121603843fa924d154e110c53883ef092a11b422a8b168feb167492a91f316aa16743fa85ff0c520a3c30784310a92154402685f518cd47ce070922723e549161898324a47f14ac2a6523ba472138c8b5d17f24d616748b552399862138a5bdcabf088a2dea90ac21f054548162228abe9513110454451fd869e10425b2cb4307f6485253ccb650b02161c53c4b6596ca161454451bb89422cba8a1c549163f17dc297893c945306ec7c2494f8c12185a49dc04b0129245e1c688e18b3a1522177c07901fe18048fe89c711c224ec557840f082202bc0148027002a0d6c177820f14520c0c48b48e1929e47f447081db163e10441ad835d23e22df258fc8e123fa450a470c0ff23fa2382557c59b2421076e8fe80ff03b64814470c9c70c021664494925b082600a4013801506b60bba0edc0ff0c0218a403c91fd138e076c49d840f082202bc0148027002a0d6c51488e105dd24ee49d8b1e8eb32abc77845338c2214cc2fd41db83b60fec80b8ef10b4a08043ac5023836225f249bc04b044b02dc04a41db83b647f41fd822516762d347bf8b2083b747f4811840f086e48ac8fe9023082200a420780af01fe18043148079126e076c4a7d1fd129d408e8fe80ff1276076c58f894f87f6253a7fad17905e5253e4e5894f13a13cae2978548927b083c7e341dba3fa03fc49e81da945337d4177493d92761044014834f06b600544e3893d254248fa49ec93b082200a41ad8015004e271c177493b8c0216648ba4937a4ba238618186350b36083c48b41dba3fa450c79580ff23fa166481188e1247224f44e38fcf12760e3c1a78423070248ec20984372376))))) (q (q (q (ReplayFast.packedGroup 6 0x166463c479f8606139c275879f131d271e2928590936b0c0c4e3893c933b10dc4ac84128493017c124475583620a7216fc629127a3f1c01282de8e9f17340f783f288cb2c341dd42df8052119488742958026009481341a982a2054c0d0c04b01f9022614a82df16aa02240d4874f034116568a18a550946216214ac1a916aa165416f87550343068414a41a98352267416f49a9a37a297c24e885e933b0c0c1448fd118123f1c6b585ff0c522a9431a899d0f3e29c44e4818e933b13a479390011d9602bc4d445958b2a3bba14ac29513391b4e4c784ea852b02244da82950c520c0c63c879f0a0a02a405284351fbe45a427583330bd63faa2cac5950da625f478c86d306060a2486d8fd1055e03646b583130b2a0c9413590cd16613c660d482df0b2a0c0c1448fd11ad63f1c60485ff154a2924369c30305123f4436945958606184c14a82891fa21652552c319066645d48b480a51d962a7628284e8945b12e452d497385b230222cad13d055d0b7e18182df0c26165414490db12e60b7c309859505122d6c5168fcd147528b64b5826b248a35aa4b9cb1706060b7c30985950512436c4b98b47088a2a924b9c08905be184c2ca8973153a11145824973895a115c14483030ba711b41afc0d905cf0b6415542df85be0b845be42df85be2d245aa897313950b7e16f8b5d16aa25cc4e842df85ce0b7c2ca82891f990b7e16f82e7962e0d7c18182e70b2a2054524881312fa35ac2e9831321e62dfa173cb5501120c0c51682e7136528b65aa845712e626844c48f8e92e70c0c173c28905ce3c6243ac1c90a990d7e58b835e89571974350435f860602241af916b0b290d7e5aa84ab0352274425581a916aa02244d984ab0b3a44d41af81a906c22d544e5897316aa265a0d4c59d03520c0c84f46d385b63022255c6d3155602243698a9d0da62a947f886d314a612ac5168aa110ea13c47f451bd893212cc44346d3882a0c0c0448b550da645ae14491bca287127c25c88768da727444e589b308ae1b4c4cb502781fa44ba5aac2991ddd2c7e897804f02a92676181829501122c7c147899d23e12a9e8b0854886bf2a9c2ce835f16a93bbe170829489c711b4271851296a72c342b74b4b8b4e09ac2e049c7802600944e34ad5871615324d3c3610aa12676231893d0026271a0d0c59d0606450c1c8913503411ff606f829e852b022458b8595052a1ff44ce899f139e11144f3499d934e022418185950ffa26d427789b3133a26cc256851294e30c0c3cf91691393029428249a78112269c3fed2710ff926760b3913d02a11ff63fe899d162e02242ca829516fe1114562499d8ffa2d7214ac3030b2e0a544da899d0bf213ac11589a5886a10324ceceef1f8d1ff61818595163e2c5c044899d052a1ff44d283131392255451890f31609269618182f700ee3f7a3fec303052a1ff451d896b16b609ac19283131fbd0a5658f8597236229c41c583790bf20a5414b8fb3081a13aa4cec59506062c7c58b89a5133a27262568b4b207e03648978155009e2d4a4dad16b09d126764ce8aab14ea110c5ad499d86062c7c044899c934b02248f68a9d088229724cec597214a41e427545958b2a26744e48089134a47fc4da499d8112165456a89b1162e267c4e7845713c626747c74ad58b2a022456a89b3095a0a3c0448b170b2a474c4d94ad58112269e4d391ff136d174e2cb8a7122860a5414b91608b2b2c5c2ca8b490ba62b545ae849716692b5691c85d381122ba457f8a9b07fa477a2cac59515aa174c813503b83ca0fd22e9c4ad207612b423583610c32174c3038b410a562d4a813c08915bd2c2625a890295ab022456a91ff1611165658b9027244e165291cc28f23a5489e14784ad23a5470618191c08b2b0a3c5ab830315560ff47e382010b2a175c91352358b2e470a913c303127a004c14f922581b244ba90ec5970aa1409e90e91ed01122c041fe9026a43b022454e51f382de0caa8f6c08915d51b4e25586d28c7f19d431f51d38606115c23680d9238324f4009912ea37b2c7c7e8893d002600a41cb854ca25f05440aa80b50131436e2cb8a709ddf3bbc1079071802600a41cb4f898bfe14ac86d4d8d839615425aac5490a5e14b48f941a186062c7c2ce85490a960df40d091f295132a243d34abf895a41c2553c59d011e47b2544c4af096629ca4eac4bb1109271e07e9228932326444ca89cf095626c24c8c991237a12dc4c54991932212c44d347a7913e219c25588828f3f029c553479b880a10a200bc01724191e463c891d31656220c3488ad08f231e6c8388790835306a4107479b958e2ba42528a568f2f008449e479194e6126458d40ff81fe10a23b0c10d05950d7e4e3842881130d7c4ea8393070e0dfc1c6830301120a240798fb5055e06fc8f982090f221e9c3cf879b07fa3dfc3cb408986be0e341c386290606275456180890ec1275622d8c3109d610d44ea4a71927a06a47e34a298a52169c2c8499d89e227021afc303157e0d7a4c7c4350a090d7e181835f14e2263c14480f3055612047da82af05ca117422f81d31f2a02848e0921c931f0d7c6c6835f011218a4181912f14e21d864e889e9131e111c3b0498f951226724c4c9cb09e2270a3b0c989131a2dec4c7435f851e0d7c18b891c86bf02243b080f3244e27ac07880eb0606) (ReplayFast.packedGroup 6 0x60c0be893d00363eaa173c0ff092a022430f898705ce2a3425942e781fe125430f8089130e12cc173894114622b6e59984a5152128c6518858111f112ce04480ff092a187c4c384b315262cd425388be8c3f03fc429861e95b310e41fb461f81fe187c929897c8c3f03fc259861e90ff48bc43f485390a6126c25a889095af12a44404853910a12a4569461f960e0a3c1818acd10a609ac192831305e912ce92980fe8933187c24c84b3093a299a566cb03117612745984853946612744294403885a3a142018fae9283402c4a04a8d951a29c62528b2e9463265c25289c2941712c45054949803e1e7a417c949093612d44174949929212a4416487f959a12a443f4a0b897a21da4c3d0bf14e1187e5688883094e296a24cc8670932223a169c95312b6127441b40ff85a60a3c07f8987141503fe07f8ad71416187c56c92010aee16143008089167229ac518899702fa39cc283843d0872172c1fb81e90ada278256cc089098a265c2c2920095af282c30d8a0b0b021fea4eec5770b022772550c1670a3d29c61c08fff0906117428f8517028e3ebc2154a318a3e0222505ca3116fa03fc518861f141627ac8118a7124ea120a538c61f146227ac8118e7c94d70224181845b127a00a45354a31a18a282e07f860114162ce41478a31238129ae61890bd09d528c607f84750112131c30f8a3094170a3c5054a3193d6408c5184a0b8c52022407f8601060618d42d184c51415283e0ec82d0941702241818fd1127a3f1c7ed801322f209fc92049e5869a0eda4c7c437141525e60fe90f903ed252e2bc8b748c3f03fc173c28905cd0b7e22b8a0e85a702240c28303062e433a14ac2e3208103fe14782df01fe474c4bc40ff92960b7c30f898f052a27944b182d3128e263c14a896308ae0cdc1b080fe93cb0b7c4a5861f131e279422b82d3066e0d848a180ff1341279616f894b0c3e263c14a898f1256272a4c7c3030c062ce477786190c122a8230fd1d312aa0b7c49589b2852b187c14a497993ca24ac4bc494b92960b7a4b9c4e30551252e91087fb8c321fd63048b328fc30da43fa42df851e0b7a3cfc00f01fa3ed2306c97b0362279a16fc2df0c190a56181829512791836181893d23a60a5216fc2df24e2183230fc59901120c0c30f801b12791836314897d166a2c1c22a860d0b3215c44f581b10b3218a42b88b3913d62c1c81383031fa224f400988bf01fa037c5f4461f86062b647e38fdb09f213ec871460d92fa29245bf826b08da03643cf43198c9a1ad216fc3190c1e13642fe830305bd0c6631483030112263c4b981850632187c3068a7116861fec4a58b3f0fc229aa538c4cb0a3d252e4b187591f991fee3fd894a946f029428347fb95b61d646c78ad686330c0c17a83190ff525ce3148303131e2594189831d0ff628dc4b190f3168d1fee1818797011224f47ed801b0162101427c84e88feb0d9c52847e186ce15e48b8479f86060bd43fa81508eb315d42d38dd086bf12a458941db8a521642044c35f03b602242e9cb231f0e22aa1afd12103b70a3c1af8b5712e61fec3cf85d305320d7c18184fd0eb22c74304861720ba16145ad81db14e914c629887e0936b1664625497385c20d7c5ae47fb8ff625cc4da47fb8ff626d242ac5330055210625488a08ba70d7c5ab88550ba6436c4208525092a0c0c07982af090606b453850db90aa174c4b9c35f12222baa4a1c37b090121562e987fb86be3f6458e45d386be0b844e7835f05c20c0c4da80f3055e1fec81387970ba50d7e1af89432376436a1afc94321b612ec250885506be20bc24a81b1054643dc06c8972a2e71af434050db90aa250c4c3c92b1fb2257242ad2711286261c42a9172930f436c42a84d9130d45ae16e861ca1b70d7c3cf894316da2c420edc59903b6312a778c1b114612aae277851294630a8c14e80d90bae29c42404943a4e2250a150c1b10542176a4a1c2e1128525ce1b0848292870c0c8de82f48f3f116c3cf485586be0b9e18180f305cd174e0e381b909c63e14240847d06ee1352271c1b9038e00aa1d7c61103ba14c41d7856e86bf49c44da82e109c628c4256835f1286174c22b90db066e0b4c1b089a101fe48844f440ff8b3203fc21484ef07f6137a2e9c9632286272a1afca31095a0c0c30d857706be215422b85d290ab225c5a0816f0c2225ca1afca3710aa0d7c8954a3192aa474c4d981b113aa3e0a4b9c32706262aaa271c9b506063f4451884ad09c625e44b9892b13c9138e4da8a31095a0c0c7e382011de20fec27584e908a613bc2714a3186060bd41898a3112aa099c192512185c202245b749b585c22d7493882e122d6477c4da89eb1692448445f49b5936a17e43cf49b5a3be26d28f6c5990861477e14491d386063f444b951bd862622fc7f28a48a2d70b8458351438362476c9458f82a27b423c22450db895a3e0c19b853b0c353fd635586509ddf0da46ad8eef08e1374689985c10432271a555c2d915552ce62cc8928949f0da41b38a4e95570a3c7fa8dd08eb32ce455583fd0eb1409e18180251279282e03c8a0a8543114c1504fcd9b1e2d02793c05118c53c6624b925094bf13c452f4eef81b206b415742db8c1e0b6c7f54ecb895e037c8e54b5581be0a8a552c26b23e529c61b0854094bf128c28949879312261c7f4884c931f)) (q (ReplayFast.packedGroup 6 0x35c40888e62814302bc2d8405b8bfe165c02d830d03923f5a02dc597001a016c1878093038a2c3a02dc00d014202ac1c6805a815708243d540a18b2e171472492490851016e2cb800d00b644fc2e6827b09a6145c28f817d1f55016e00683910b2e49fc59c904301420e3461185510a9217d42fb85e9090203ac07f802b00b602ac18f899081ff01d403c842e81430034821839109ae03fc00c805900b6028405580fd031e1e4c3d48209157e1ba207fc00d1672410c1c8859724fe03fc2a885490bea17dc2f4852d04560ed401592550f3614140b08fed13210ed603c84ea8457165c00680ff1672410c1158428857b3d948eb422b8b2e0ed411540ff801a410c1c8859724fe0df425982bd0bea14ac07f925509d642c4202850502ba16d46a440ff876e135c3c880ff16ad0af659c82bd001a165c93f839120860df4259846309d6101492a8d2d0b2e152c2828fed021616d485244b19eee3db41e88d90857b165c2a581ad167212c4006837d1a5a2ce42cb927f042600341c8904306fa12cc26b85ff09fa0edc3d380d5019a034c859810b17b218b42fd82bd058e0b247438f571e0a3d547a38f391e9a3b8417684db0ab228323d3c00d06fa2ce42cb927f0426152c1c890430966007c1b085ff12d61e9c2f585f1132241dc0f681e11ddd41de62880af0b6a171a4c8d077059d1e9e06b80d901fe3fe2258c9910f4e418c25850a58b9607b485244b38056356403a809f014e12ca859d0b1216605528bfc1e505a142ce93d84128723165c1c88d8ca087165c8014b39801a17fc59c4017860601dc0538c51002d00362cb85ff001a0c3c817c1c51faf42cc2a54dd18a5634b630881dd15f934860598098984714b41bf854894570c240c29040815b046c0878d2c801b165c2e68597015a470c0f08e49001a0dfc295861115f902b68bf901b015a14bc0dd81d9052206aa056c27b0b2e45fc13c83b522220034056839306fe406c2ff8a2b01d611e423b8fb31a42308c0a4851909d637448ea802a9ba3374440a8df78f321c2a6e8cdf70efe1d946e88f11835a418a6fbd1e7100d37463a287bf0fe2202c1fe8df6984718d40a9902f02c928ae2cb917f04f20ed4056800d07260dfc1db8a2b184612546e890cf1fae406c07f8a9316ee2b145be8b49166a35b41fe83a31e2137467d99042984711f42f585f50bf2147c2a5817d03c207b418f82cc9457165c2ff86350c4e3f5c6e843b58aa215240f081ed234102b68bf901b04f609e4006837f072602b41da9043240a308c075847900e61b3c3d5896b145600aa056c39306fe02a4056896b145602b41bf8393015213545ba50438b6a410a852c2cb03c2152c7cbc5f70bd20b3a611c393225d28ae29781bb03b206aa3ccc4a9097a1e622b2c877097a2952006c5970b9a165c00685490bd217dc2a8917f04f207840f68c4a899b2f8c323400d8b2e00342e641578aca17ea00ec309030a055a006c00d099a45fc5158495214a18b4611400d801a00741cb4c2384f609e42cb85ff0a3e05f418f91d10a9617dc2f48f97001e308a8e8c17d1fa607840f687609457133413c8c8904ca467c0b3832b1455467e269851ea14b3f4c2cb85ff0c6a17bc6ac90a51ba103fe07f8618899b165c2e68c8922fe09ec888901b099932262cb91c30a5607748de81cb191113368cf81e103da13343c88f0523830964770519f84f2165c2ff854b0bde17dc2f48f9700a617148cf85b4a37b18442b7500b9faa402c01551bb8be60b328d0c5f70bd2312a8cfd18b029d356602980fc81ff356407f4fcd83a63f328cdc30d02a5452614390dca287081411050739d8e37c410e8f089e2f467c6a291a11a393bfe81080e49df741cc5cf4ecd871a10c275fc37f08ba120275bc0771f8d37de6fb8ecd043a3c5a6edcefb1bb63ada75dd1890b9512de03c84b69c0f058c17a4de5861a03a40aa422b8456378691b84129ba7374c77f8de5043a3afa6e9cdd30432087c6f04dd39ba6086c75d4d49a086054a690c22b0819327e8c485c693ff3b0c6f6821f1e4127d601d8c9e8dd3348437444b7869e00aa258c4b713ea12c44ff44b7895a12da690cd491c3a348408a8e06a243030c0834e5384e6093a6a4cd491a6a046c7294d49821e04446a449e393c624b2331c66302c938161688e05059928de0518a369f9b0c347e64d6d9ada25f286dc4070851433e23190bd89ce409e4d284ea96af13f45ab500b81d648a27e6cf95051a3f32803c61112d617ea7fcc471160d3f3607482aa965700c403249f19656452225bc4b713e13bbe1688e8581aa17ea73ec0a3063d278e4c1820513c535b65be8205144d32b61e483e31ad92a36074802a851b0a2c146802a92d70a4465649319d0e2a3478289311e71258e4b5896309e22572656c29300552ba680381648c3f187c5ec4a89824232b2516c4f115a51e9e54487a7145a2ba2625c2cd18960b426e8c165205e0542625c15f063d2dd67c2802b01d611f25abd19b16b92cfe2fc82cc945729245208ff914552a3679c8f2106463a7a2cad1d10b2928c644b84f111212506029839701fa0a1c36d493d82c20b2a307c60f0f2d033e06780d10bf51e5e14982cc8c3f05740a844b3831e053a173c08702a503fe3038b28803703fc24a801b1fc2022200dc0ff092a0224181828f0f2e0b9c2cc851f0a2e) (q (ReplayFast.packedGroup 6 0x18bc2e6483fa55a33f240ec3cb19f9075e4ee89d30af6275a0cac19503ad1bc62eb829c884310843788469103a037c41f85ff111214f68b6853c907f17f4447481d8bfa180c4e086030acb12d441f4421884217f4300856509762b422b2c60110ed10863008ac7084217f4300856515a110863008877103a1bc42f086010226047408f84211596336c60f8c551776060c0ac81eb237a0ec482344218c0217f456886f1084120763008603103a4a9c25a88f301b6268a956ccf500aa4a82955d0310d2946a6863841923514a9e2fe8603254d4aa620c918ea54f27042fe860115a2038448252a5809230a2950c5ff0c0230a294fc5ff0bfa18044ea48a78af6229a945c84b036222a283fc4ad096a226a57bc8fd01be236a576c0d90c6218043018fb50dc527565798b030aea2be248cc5ff0c0224642bd858115d924662ff860115e215dc57b47c3923215d449146f18bfa180430186f113824a2c56846f18f8612d42ff86f11112160444646f18f8612d425684950bfa180444386ef0de241fa3e1c4950bfe180456487c50f861604567907f13aa2b1a83fc62f20fd4a766ff85c4a0ff173483f851ea517037c447527b896a2222518c0df117520763008603107e20740708876878300fc1e048a19462228293bc61105a949d6171861ca4d30ba477a44e58c023e4a1adc35b09ca104a8d1c6011ddf0b34168815f1dde04328c2c1b122dd3ec610582f89903004c6404f378096027273cc1c51c3b167c2a54e11871a11ea6ffc43d220537362ff8ef3084e167c8884dc58c66054a6ddc6011a7b189c31a4d2180863482616c05308f51ea62cf87a891cf34f44738c2c9af716742a84d6f81a2139a6a7c2d91dd534fe31881509a7b04f46164b3f9e6e156476c4b27964e22c424e8af893e717ac59f49ef840a27bc1fe89f29a770b74692c1dd03ed346e1b2853c9a3336cc70881391c3930b66e681371b89239e09d8e788ea31d4439a81b10f95238e8d18121022a398a00ec167003a11e428f4829804a03da37bc0c7020d080e06780f682f3031c09741758612054a03fd10f0425007600e88291a3600dc2338509064230b40bc8fb1040642a493880250dee05d433d8be320b642d4040807f09b2105410b8eff11c610646b748e3856e0aec20c8d7b04b6097c1098d4e8def34f415b82bb1a7e097c69d42038642142401b81750cf62f8c82d8081082a10646998435230e13648c28d2482f31424190801d006e346c08d86f702f100760b388291a360c84284851f098a131c00e88e3005e05d433d905b010200bc190850902ea19ec82d807f042e105401781670a36147c74683210a1205d433d8be311ce37fc8548d1924e20094060812d042604bc1018dbb1a3f136477f48e786422e4a471c8291a36059c28f84c5098e007428d8e8d1a3d00760b3851f092a01ec00e88e31fb2239a77fc435230d05de37b81769cc30e6401380f69c1b0b947cf4e03805e0192691c4c70c41347e6918d1e9bff04541e58e029a37059c28f8479027a04e416e8e0a9a3338341e58d18815b37fc0568d1a9c5b02a489485069053059c3009269014602ec414810d05ba0a4c0128343068218b41828307058e0b0c77781f70a8a48ea414c2dd105130b60618c2c9b771064716482982ce49a428f80b308f2142441483211b7649ac8708c16985b043c09e80371dfe05da414c04924d202ec0b3851b0a3e11cc23c83430c5a18cc04f80590c0249d41a7882912d6035c61685cd198520a693480b30176059c28f847308f2012493a801d013e01641a7896b01ae12dc0ec8e61105238c412b8e449cc339841298e54a4eb059c28d84eb146d20a6087813d1051305e60b8104a4d7043c6d4526982ce012403983ed0a3d499634e8658a4c702e40ac818e9f9701147e5525f808a03f292dc43306aa0eea671c3c719c549661ae84eb09ce1534929c34f1349493e8c681f4a48b18cc2e6524189f2145a347c0550d1e075291dc05503a948e617f82aea45307242959227855218cc2a5521581e643521aec5f509ce13ac1ae89a4929b10d42054831929a20c4256882ca293254c4b484af106d253625d84b512990b4e41782d28d93180c8a444f389e604bc5f186c8a40302e40c551f39f0a11ea8f8c31b0681475618291d4a3bf0c140e491d4a3b30b74183833ca3af0b5c7f751d585ae3baa8e9c055096d3f7e18182f50bca0bdc03b89290b423f7a8e8cf8d031140b60ad902ca34300c40628137099b04bc2668064a333105c3e45147890e4482863c34b074942d6062812e8a1b14345d150b3865e18d21e0c347078242c6234836c9bff046c08a8dfe85370a6c2ed4325862a0c927b9c1ad03f539967328f731ae542960d890caa12f0e0424050778252425a834c17120ce01927ebc38723613db62bd86169ecb17dc2f482d09d0f12547ec463b8c76019a6c8c097049d35562cb8d49870e4592652c30723b10a561828294987f167c8f14bd98b3a41a25b9c163194906f62cf81bc96af03348824b3987ae42d2587c115232a0f2c7db8c3f000e00046aa4abfa42a0caa506c0531fa603e23d4c1c523851e9e02280728f370c2c86347938a9249fc8b04791861618d2374c053072d135e14180db053d12ce22b846d81ba11b2217c52b228d08ae14982910c22466429583af22c22dcc4b540ab9c7e) (ReplayFast.packedGroup 6 0x10aa194cb09256d0a0696286eb0f4a1e7429588e106c20e34331879484cf4adc3b185810b0e15ec3ad874b14ca1d72065c00d08de1e7c0b392b700f201d400f800f0652032c3b187530e9a16042c3857b0eb61d2c3ae852b0ebe39e41fe872d04ce061407b870f0eae01f43718db084cf1d2413587ce81970ca40068167256e029c04f82810312032c06c8fb5061e099c2c085870b761f6c37387890f02037c3ab87848b770364370873d0e66037c3ab873484cf1e3c3a182670655032e0068281014e027c0c480cb053e0a0c96487d081974adc00682810f3e059c06585bb0bae1e0c3de857b0f7214ac73c87db128d175e95b83fd0f1a20242bd8805065614ac1358e790e8116ee95b87870fde15ec3f5852b1cf21f6c39c40cb8bae0a0495b800d00f201dc2dd8809019615ec0ee88048b774adc00685bb238e1c2e25487de8b774adc00680a7013e06240b3807900ee15ec2dd832b0f1614ac73c827f0e6238cc77e8149040a4b043b445bb8b7624022ebc00d05021e7c0b386e70e0a1bd4376870107fa0a7c19585d70b76163a140c329030a0a04385800f003e11bc07b800d256e1b8c3ab87af0b0e1bac06d87148f5f1c1406d87268eaf1314840470b801e007c2378329030a03dc3cf807900ee0b747058e2b1c7a1c2c19a833905ee38dc17687730eda0ff43bd470b80ea36a403c8e3d00ee38ac718913904361d0439c83fd128d0a06007801f08de0ca40c280f7001a01e403a82810e0a1ef439380db05ba38f420c8da885030ca40c2879f02ce4adc2c086fb0e421fa406d829f1fee0a0475b87768653003496980a7013e063c19480750df3167c6524329801a4adc053809f0316063c23783290e161be47c387d48e171c2c184800f097648948e343298eae1d8c222874c801b11bc3cf8167014e027c89f800d0f5e06243e382651006203419483030f9e0cac3f987828f9f0cac3a4432988de1ebc3e3913f014e027c0c4800d10062034132879f02ce003c03b912f01b20ca417b87cf0fe61fe439647f380f201dc19587870f121cc43b4878d03623ae2194c0a7013e1ebc0c4846f0f8e003c0068803101a44fc89780d904ca4b04189816706520c9c3a443298fe60ca4398480d80ea01dc6754803801e008496347c7814e027c3d78189001a11bc00780210f8e0754187911a8f8f029c04f87af03120034237807500ee09143e380d902924b043fc872d210e1cba3fcc7670fe70a7c14182a303621dda3e7c74d210e1db23e3d13f00ee01d412280a7013e1ebc0c4800f248a44ba3e0c4c508f91ebe13c800d001e0084237913703aa29ea006d0430b2e029c04f8189227e11bc3cf8167256e184c054800d0b9a1c241328e4906c20e1c19586e70f0e1e14331c4b5066d11be05480a7013e008c301909f0f82062418687cf08de165c18f86630c6911be3cf80a7013e1f040c4830d1f6a03cc3e7913f01b21fcc95b880308de1f1c3d787cd135a449439a446f8f3e1f04053809f03120c347da80d90f9e44fc95b87f90dea1bb422b846e8ff312d481f47cf8f3e1f04053809f03120c347da80d901e64adc3fc88030b021c143f7908b0f9d200e37d87e921161f2a3fcc79f014e027c3e08189061a3ed407980d9256e1fe4373878721161e123fcc7c1014e027c0c4830d1f6a036407981cf02ce4adc3fc87cf0fb61cd23fcc7f90fb620423fcc6e1228242223f9d09f256e1dbc372908b0ee51f4695b87770b021df23e0d1d523be06b418291d7014e027c716818b01e626443f9859910061f444068d5b0f811fce18291d7014e027c716818b01e6477c06c879f256e1fcc2c087050fde1fe489587ce932347548ad89908fe71bec3f487f322561f2a716c30523ae475416b801f001e061407c92d523be38b296ac0a7003e0cd40f087609c5b027c716897903ba200c95b85850aee1e92716c0a71c5a39ca969d2b710221604401473da56e1d0c2c0873c932301e48378165066a3bec0f2904d0b9a04aa3cfc0a7013e007c00791290f3e062407c899125a30c148eb4a7b8152172c69d85b49323029c04f879f03120b7404f879f00f213a400f91290dc6284c00780f9256e1c2c71f87c5895212d43e2479fa2524adc05480a700f201d4011801f001e454c275810d0bd617d42fc8a9d030a145400b831f25a21e7c319842d05aa0b3c4c881dd03d6152c1dd8709073a1b3c1fa8a7b0f494b460538a9d030a008c0078017063e01e427585f90bd6007c08682d9059d4b3e8948075003e003c966c0f9233603f2965c07523354b2618192c0a58f09c40ea52c580f201d41c1842a953b02a405380791539388e10e821b1c453ade17e8eb69f2716847c949ad84e226b488d45918a52169c1028590a23701d403b911aa5870c0c88f4baf87a22eba89ac59d22691fb63b982050fd94b061478eb6a57f0c3c88f52bd80ee0a3c17c52bb83d615ba89cc07500ee44e295cc27104894ade1708814a56b04e40b952b380ee4aca77ac3071de94ace17e82f6a13f01dc17f909ea5631d0c40482050ef94abe176877ea55b166421650458b3a41124d6c6331359489e2f485ed244d4a9e13891e58b3617328b6c59b18f128c61c691e517b1277623084ea903b20745dd49d7845a41524e9c5fd0c02180c4f38a311605270605c90f8907f0f2c1eb883e91e717f430084d290ef)))) (q (q (ReplayFast.packedGroup 6 0x1bce64b80648ddb1bb42ab855919fd1bb664a8555190d1b8e847844a8dbf013c95046dd903a0f241f18bac8baf001c1d245bb904623dc06f88d488af482c46b88dc885f115c26f4329a0de0c2407d42678176012403941cf87960efc6c1414384f207fa00ec0f30039032e0ee81fc803b0c347da400da56e01d400680cb0dba1bec00e826702861d4c3b1875f259e15ec0a7875d0e1e14ac7048e79040a1cb20a1c01d0df61b7400692b700ea007c0078143259e1b7c3f785870af61e743f591c3247e37141c380f882871bec0e7826705d6007436e800d256e01d40a792d10de615ec0a181c9085e18cc2ce82af0bf20ed438e87390f0e1ecc03e86f484cf00740068267213e1dcc96792cb25a21c44389876884cf007436e80cb001a02a403a87530e8e1d7c89492cf23661b8c38785bb1c1216342d88e12803b032c006801f001e136400e83290e8e099c96180f68653007437d86dd001a4adc03a801f001e427c3be877b0b0e15ec3b58779039229948e1923f0eda37141c383fd0e2203e42eb401d89b200743768267801a01d40a786dd0196099c19446ed801a007417586fb0dba4adc0e786f30af6050c21786330dd707246a7414380ea053c39188051c2a1cfa00ec6dd0196003403a801d02861d8c8cd87268287007437d80cb001a4adc03a801f001e161c2bd814325991b7e0e486fa828701d40a1870f0eba1d2c6e28d48828703cc38a8723039204fe1c3923e803b036417586fb0dba4adc00f800f026a04a407b80f9039e11bc36f857b1fee050c00e86ed00fa1b8200ec46f09b204fc0b5801d23be1baa00ec1cf0e7e1cec398852b003a21d236fc74325621b7c3de446f8b3a11ba37dc6dd25a504fe0b4813e8de701d40a787272562382236ec6dd001a01d48cd800d00ea1b740a792cf1b8a032c00f800f0ea64afc88f80fd0e5a0c0c3a3875f040a1bcc3ad846f0e9a0ff47c58ea90b4a417c3ae46f38ebe4adc03c8585224a1d2c4da874c8dbb1b7406587668dbb003436e92cf0de61c2c37d87130e1a1c0416c8fee8e030c2c37082050e011c36006807502d21c3416c88e68e1b0034967870c8e27003484f92cf22521dbc37280dd02d21c3616c8e188df71bec36e470b801a1b749678e090df744a438c92b723fe1c6a379d2d10e26382484f87690e3e1bec102878c8dd71e343c387830dfe1da236ec00d227e1b7437586f30e3e427c37d82950f1a1e1c3c18789224a1da237dc2950e611bce006913f0dba1bac84f80790e3e1c3437989470e821ce4370870b0e5d1bce37987170df51bce03b87b30eda1bb4379812902d239da38bc07500fa1bd438b87010ef605a40948dc08deb01d403b86f50fda05a46e5471780fa01e403a912507fa1b940b48dce8e1b1c7438887210e2e1c94892870c8e3f01d403b859b222d1bee03c87e90eee1bec3ff870b825205a41fe8e7a8dff081436f46eba27e032c006801f001e1baa36ed13f0196003400f800f0dba1bae07b83288dbb165c89f800d039e1b74395909f001a01e437589470e821b8439783fd025230d473d816920de1cc2375d09f001a01e403a86eb0de601f437f86e50ef60ff46e78bdf02d241bc3b446ff801a01d40948205148a3704380816920de1e32379c76d040a1eea375d09f00ee1b7c3b686ed025230ac73b816920de1e0a36fc07900ea01dc03e8ddf1b860ff4094877a8dbb427c03a80770dea1c743d9873900fa1fb46e58bcf02d241bc3c343298ea61c3c3a6875f07fa175a140c6df1a31032e1408299001a4adc03c801f001e0ca489480cb026a03dc2eb86f30dba166423789b50df6161437546f38196036c95b82810652003c00f8299026a03dc00685d7238e44a400692b7227e1b7425d86ef0fce1fdc1fe87b48ddf125428f46dd8dea1bb41fe87008baf01e403a8b890b7639ec09e8dc68197003495b80750196175c0a7911f01b20c0c36e90870dc91b7695b800d0196175c88f830300ea053c06c84950976147c84387748baf1b74254871a81970a0400692b700ea175c065814f1f06479c0d692350e45175e140800d00ea175c065814e8cc7131428f40cb81b2032a2ebd2b700ea01dc390892b1f061c340d692b886530a64007801f01fa198c0068075029e1b8c95b83290bae0a7c14192810ede0a8c95e87508cc70ca495b800d05020a64007801f01fa01d40a786e30dde198c36e84b50e311bbe8a687cc8cc716ec70480a900ea163470982a3035a48d42da4329a56e003419445bb80f201d45c48e0e8503003495b85bb05020ca614c800f003e03f403a814f0dc6471a140d2b70502161c2bd85bb0cc60ca48948299003e003c07b86ef238e1c2c06d87010dd61bfc53287570de61bb48a786388e171c54392872314ca1d5c38b871f07fa3dfc38d46ef8e3a1bd4373c0db238d198e2dd92b70502160400686fb238e01d406c80db029e1c822ddd2b70c2616ec3e286ee8baf1bec25a87ca8b774adc14085870b020a6400f800f065203dc2dd86fb09521f622ddc49521021e64375446f871a03fa194d2b7050215ec00680751b8a053c88f80d906060a7c14182a30ef24a143e84281a56e1c14385800d019601d406c814f0f5d032e8e392b6801b003406592b70e0a3e1c3ef40cb88de003406582670f3e4adc03c80750b02161c2bd82810df61e8c19487cb0702) (ReplayFast.packedGroup 6 0x2ddc5bf85a716f9231646284a51415231646284a9096a2952462c8590936216a43cd29d0b9916562ca89a914ae21e42538ac691830b6407d4885817a063a43ace971caa04546a8485580760db493280809063293c52c8365153120ae13b8342902f01440fd481181e211e45b2480982c62022406c43d0b6920260a981752371201608a8b928b87170c31a4803823646823ffc5f705260a448b091b08ff31e3429a8fdd002603da3fbc0bd23a11fce1c18d7a8fdf10646bf47ed9b7a39a23f5c07b0436376a3f4cb0d1f7d1f9e009802501f11f66012802920e241141cd47d5854e43b22ddc5bb0faa037407088448fab21f406d89aa8fa302d404d463f832e18fc685450d8a7601a48d6837087b70f6c28690670dad1f3e08e8c9b204231723e6c153009605423e5c051009a0552364c2870d9221523e3c0b50f8b012c04b47bd961a0eda0cac1951a9a1ef42c2857f16bd1ef66a68b6b0a6e35344a547bb807604e4875812e8e5b166c39647b9a05615320e6c0ef03991ed622e8d2c8f271e4c93f902b22c23632185c59b24850abe185828d055d1ebe2a685510bee18cc157438f871e12023d2c52b15a91e8e18291d500a2475a3cfc169064d1e7618781508f33152c3198eea8f2b3cf478482ed1d151e468ea8c091cf91e3e18581c11a9d0b5e182828723aa0b5c83d833c8e630d3c20941cd839a1cc23c6c027002a03da3c5c78b01ba037c46c478b91f6036c4d7478192f625a422289448d231a443c084b509762b1a02ec07900ba49ca3c4d07f15c51e1e03c843522010ae615c8de71baa08646f147859246036c4f347838c660cf23c0c69116361a442578ad08efb16e42de8f328ef713c4599477985fa0cfa3bac48109a11dce3b9889f1106125c44740ab81561dd4700811f1a5d1dd608c81131a391dce3b9891110f11dce25691ce8ed317ac2fc82ce8ebf0c24827427384e60cf238fc8e30e3d1d6e07084708ea7189c3a3c6030f211d0e1c084828e7f0c347d047398cbe039239ac1630a091a2e2fb85e905991a2607d8f168cef01641f68b748caf108c8fe43ff808a3b5a002c41909b604bc33b86750d12195c1ff800501010ae615c8f01043a3b0215cc21f04363af2159c5a10861065653b8a8319922a3a084c04f096d006639a87431b5236dc00c8d9b0e7e34443a38d9f022a04243a98da10d161914681825f1b5602945e28bc305720acc0ca875f0aa61ce23a9c25303da369a3a3c109017a1cd66d382551b56094c39a8da28e630a2491c4687877a2f2a27bc03507ae019a084c68711da017434382650e7e344427b8db7001a0f8c05887311b5e095c6dc843d086e36d46d88747091e04248638001214e193c3a94713806a0f5c38946878d0e369a3a9c3cb00cd1a1e3438db68d4f33dc03346878e861a1c00684f70aae15646dc82491b5d1a1e353873f1a22017c6d783d100ba368c3438da103da36a2343c19500661a1a353c7430ea6003439f8d1109ee02c421d84371b5e36c460a86a7203239d40198da103c2368c39f875f1a211cfe39f82530eb51d9e1df8c4c8e63369c21d82571b71006600c87308eb71d6c6d1474d8c9601aa3a1c7691b451d0610a9193041d006600c87691b4e09543b9410982123ee4863456185260b0c09941578ac2055a099d19322f20bea00cc019003e009427b8da304c2094c12c8db91b4e3694099820f04ea16c2099cda304b23694012821504c236e421b8db1087636bc1a5843d1b6a03041758d9d026619cc82887430e811cc627b810c8daf048403244f78dae344427b83bd0e621dec6d746d789ee1cc46d780af07c20f5c3b3469387d62f2a27bc7791b3e1d3468887751b56057c0b18d9b21c236d436b877d1b66121c083866d0d2613da3bec74d1a221cc46d783eb0ef702bc051877a8daf1b5c6d1926b03e6094c6d3477b9f7e1dde00a80728eeb1b5c12f8da28ed71af42244229833e08a4107474d8dae368c12f8dab0eea1ddc3b547318dae368c3988d9b02be1d3239ec3bf19a91cc636b8da30e7a123c3988db48e7b1b5c6d182531b4e1de46cf8b0f0e791de636b8da302b61d3239ec73d1a211dde812806a8eeb056c0af8d9f022a366a3b6d10f04291cc60b1874c8daf1b5c6cf815b1b5636a40f382551b4d1b5e3b686d7022a1d1a36bc7311b421d6c68880331b520aec6cd86d71b391dae0ad815f1b3e1dac6cd47738e6a36aa3b7c48f07511db63ad8d108ed731cc6ce476983ce36a23b3cdb31d3636b23b1c43b07751d7e1e885591b111d7605e869e8eb707ac6d447578b7e1c023a9c2611b711b0e30984d48b131b0c2c44751869246623a6c25f1b551d2e0698e848d0f1a1c03347498db6437a3a3cda90576366a3a1c3c91b6d1d061d385591b6d1cfe6d3873d83e636a239dc5bf089d1ce62328dae86b710d41ad4735856a36a2399c41524991cc60f18da88e5f460485690e88e5b16648b4472b877e0f2c6c0472785523fbc02880f88e4b22ac48a8af509662cf2391c4b509762b82390c8e722891c7e74f8d450232394238ec83122911c6e22b88848e331c6438d88c501be230238dc0db01ba249a38cc82d102e03844154717883a105c6d847159ba624c2389cc530e011c461a390d68e1f33445b0470d8a220f1c227470b9a1e33f42ae8c928e03105c22546fb9006093237ac3e1089e)) (q (ReplayFast.packedGroup 6 0xc5c3bc4a198952126c43d49db93b62bd445587fd14313ea625488aa95c3189c30084c5217e4284570835d019d3e8627c8df49f2b0c6c0864f8b87da12027c2c0eb00b125be18b82dd12dd205e40b80f696a730240e3878f05fe180c1478629001a18440ee82d1171225cc2988b5298970774308828718953db614392d11ec203341684f6189c64752589cb131f0e22627a2c18710553cfe6f38dce9e670a24171879a9e630c1493a4f01861e024c0a94efd9a3211f277dc26f249e3fea775c03323c104ce147816102660b5276bc6011f213b4e55f81449bd70d8490b4c6786c203646334de99ade2b824cec6010bf6267423984288db33d246f88f5b1cce1b647a249fd89b627f268acd150832105c6f44d159e7e10746f547ef8fde105c20e8d149d8309447684ebd932a20ec254898c90c329f443084a914c1292e2548a4a9d7307ec75b81f684cf07ec13381f69d6f02ec03947b58bea1ed2545d13315153aa60798d2e9d0f09dc0584e85830e147a3b9c0b70135016602c87729b3f01646cf4daf80b236ba231c05908c52b8e02c8ae29a33016468c482780b2209a0e8c05903a12a9e02c8aa694af016452b487980b221e24dec05913793a0e02c92929023016440847b980b21ee23ffc0590ffd0abe02c82ae8f0f01643c347d980b21f62298c0590a611b2602c86c882130164084474980b21d2273dc05923a539de02c91069cd301648034e5380b240aa728c05923e537fe02c8dfe8f2701643c94bc380b22f0a71ec059201512de02c84b69c6701647e64b7580b22dd2146c059051925ae02c896a89c701642714e2d80b23f52711c0592089386602c91029c2b016487147b780b21eda709c059221109d602c82749c1f01647694e0b80b23f02673c05919cd382602c8faa9c0301647ca40b180b202c2015c0590055379e02c8f849bc747fc4c64ddfa3fe216a3a3c5a10e8d374e1fe8dd322e137560708ff28fd3180c14387e89ba716e480b4d4d88b2481a3f0ca5b0fc229f24b9c05912e534466a68d10865318cc1944dcf86f611ea689c7c7028e03dc07d80d11ffd1b6624786d8951b01640778a8c8e971d2c08647ef8fde344a02cc2e100b1372e1a3836c90270b740fe47e38b3238a23d5c30920ad1cfe079873f0bf211f2272cfb72329082626c812e80bf167c272405990261f8c743820900be01641fb87aa9b8f0d848d54dc381e6120a6e0c30f012616841274dbf81e60c346c5c4810bf20aaa6a3c8d51ec1073e6a381cf1b1536f62ce91dc91c30e0c4704db98b7216fc7984a79918e2896512905493a329e45b3923316f126264c489d09b6f0d341f480a51f7d36d6053909f063d0bce18082f29b671064224908f010536c626284828ee73e1424046918d221dca6d7c6270bf6118e231846100551fb66de87ed083a36fa6d6c0bd066a09fa6d5c51f02ba145a6d4c6071ed9369e5738da596b22cc424b8b028eb72c0c3ad89e69b4713549414ad789362b5a6d0c46301ad1d5e1ea87568db31cf474186d88e6f01d412287369b3f01dc7d44d9d890e1bda6cdc4f114d1163e20b858e9b1b01241ce48258f16209407088489b13388c00c4d7f96ee2dfc2ba8b6e9af325d44bd857512e10dd61ba90da80c700c408d80629a9b27c453984a310cd27f68db89fd218d35162e6842d016e1bf20e8c59f03a206f48b04d2f85b2435268dc2e3145534662fc845d08be138c39f4d1193e2223c53384b916351bf621686fd0851342e05280af0311340e21b918699ef10dc2064ceb861e249266ac45f01ed31d622f8c7499a338442fa8bd8999307640fd4683895e12ca0d9c6370d0606ca47fc271073d1c6e03a824483a307442a4445788ae1c6c47f80db1365329600f80f6992b0c3c318862d0c6602e424841d1a05607442a84af7832a3d5a413c1b7038600aa31fc3470c7d03764138af701ba036c4d848279106209c070884a99131e1445d47fd85061ff2553c5f705262a9a643c63306ba153a63ac09101ed31ce12f8c5384b63b423b6c1c5243917ce2f685e50be617e43b643db806a0f6a0e7c3c9039d277620389dc989b0c1c934401b8a6e006a4c3c4c5130d310e1f18dd8986b168490d47538b421d4a615d0391df5246648c929e982b00bc0334bdf8226451a5e7c48523212f1609b90b4802f008c00b48c58b3623123e3c1470f8d25067e9894097870c0c9064b898022310a00bc00f002d23161838e528933231424c4533852214ca5b2cbcb08592d7e05a8e9895c701447f34ae181ee03ec02990ba95ab105c28787dd06321a8a563c303061e084a54cc04f069e108c1cc4a83865a18d253dc11718e91c461e1871094ef17ac6bc4a598b2e16b41d892868e5729641e3872a94b347241e983e11af9295e07880eb0a6129562ce83830851293e26490c4948b166c2724a0b935a02224dec59d071a308c8d885f50a5e1204918923c935b168449449a9861209dc0c0834293230fe462c83f68d5b0574356494b861e45b22b4c52b126215a2423c8472529138621289a4825304a42704847908e26f2498c43d0b6124ae5e58a24924f14ac5ec491183ba48b23e9c5ff0fa511b622a846c9203166c7e248f78af2148c68d48ed99123922473c0dd2039238e06e9176908f3e1c42348d98b3e0c1c137924684e70c1c13948d79e1637cc10d8f2491ab) (q (ReplayFast.packedGroup 6 0x114e0ef82a10b2e00343c9801124fe184c2bf87ff0bfe459430892350a5629640ee83611b5e06b42e981c9230e17dc7c484530d2211ac33846c38ec61712338cf83136517de338839e8bb3182456945d387d207948cb457f8b2e0e0c53284290afe496c1f7457f8706165c53287f30722478c2e9857f001a26f426845d38b2e10c22bfc09520b23aea140d25b0855077e0ef82810afe21a45438a750c0e412a2a5d27f001a0b6414381c90a02152c156852d146a1ba22bfc57f16a2110455d456188e617ea1c9c0cd01ee01441c944b1934a0bba1c9c00d0aa2152c1c98e528503077c30982a100b6165c36189f10c7249fc1c89043031a174c01383b7096223042b085cd04f609c404a82810d9e23a22b0c07303e63aea258c1df0542165c93f83910ba6184c02d86c30c72410c0c689f1096203342b081c90bb2213c87c81ef1d751586150859724fe0e442e980cd0c72154413388330ac20b0c2ec81a5109e46340f482450e2912c6150859724fe0e442e982930c26016c0ef86c30c72410c0c684b1039203ec2ec8f1703ca29dc06b45d98bb215fc411887d108a414c44545d9903220ec42d905310b1174e00685d88963184c150805b03be165c3619043031a0e444f885510a9627942fa8f970ba61e3c60487911fda01cc04a84e70e3e22847478df909623aac09c88188ba70a842cb854b0bee17d42e9861300b61b0c31c80fb01ad213e6b88e3f02363a7a419c5d3019a41aa31cc38d218238422ecc02b1ca60df48d845d3801a15441be8e2283bf184c1508597001a184472492350a56015426a89f10ba6308c57e81df03ca2edc5a945d3854223b41508e490a560df4696432b9fba033a150c32b05422d8c59188ab0952479a150c87b156a174c195857710c63aa4944900b254e39cc26284ef11ce18e430c84a91376255c54f8b250362418c503828f14d62c2c7c785d9054118e643788451066222c45681b120c6213c1478a6b0c72224a431c5850aee2ad443d88e50656174c9448ac914c62c644314ac9801a198c2628dab1a163a0c2da85ca956b0cac55a92890c32286650c927b15912c4e8af8d2107f12ab65568acb095221f255ac57706564a2455a8acb163221f255ad2890aee1864556c4b50936222a53fcced0b3249246a242a18a4a0a82526d25b2519226e44d8f87162921ee5268b1314fe181c526904b115512b644c84ad10f529fe526832b16c529361958577203a22ca4fbd2890c31276e25d84a11115264e1bb8b7491cb174c47282fd062e45aa472c5d3065600344ed8fab06360b7413c830b1456449c55a9041030e1f4405885cb101a10dc28b84e9092a239496889931da611e480589f70afe345452649f79a2a2ab24c9c32b16d1239628b849516d23b4c53f85770b0a23944fb901909ae264a5b4c7250aee3f6255ac2792489276e2e9832b0c26405c13c89db25a20a542e685990b6a10f421b8fc309d203cc348902116462da459e8b4f16f62ad2810c57716522bec9288aba93b7174c1858279202e0cac94489db0b9a16642da843d086e407c81088ab20962d3a810c577203240767ec84a909762c527eccfd9165140664278833112621bc89288ac93b7184c2e9832b202e0b74185827909a217349228599208216d48c4843b1f86276c92583ef07ee02641d9925f02a9276e80589da9f57174c16e82791f55405e91585d2a01715dc2c28863200f3e1c5314a7f94fe15fc5b14ffb986210d488e4ff396ae0b2a101c7f904051f363e6809902e93f9e205802904253f560bd833e9f57491419e4ed3801a198c7698e729f2b28ec1684f6d9ab2497c1fc49c981462722769c187066a339c2e54ebd83be2d4a625c611059e042c8234c2d8c02189c22d85fa96a718046f38e6882af055c2e54b1d8416091a570c6330b8d295e18e80b082af420c43b815694770a1c15b810d019a0aaa51ac0f51f5526e61a68ae4931b30b423e48e7801a166441ec51710f2147a3fbcae309010cae2e986131372239c1958a35131a20f42528ebc86570a6447385d313720cac309883d092a28ec24c86010f6a11f423d878d00a634b41cc85ef0b321fda51dc49503ba003424c87b508fa11ec52b8fd4934712f4534483d91ce3f6458e45658aca20f425489a28acb126c2b248e796a6174c4dc832b146a18440ee8a3b18962b8442689c31366239c46e4c4b8ba607744dc832b146a2d4c0068a3b1c16198c4e191ff13652db606d81691da51fde893851f1b561fda5a9c5d303ba28ec4dc832b146a18440068b53092a2db4570885296db382c28f4b538ba6077451d89b9065628d43088b6d16a62b86739866315c2280a5b6c5d303ba28ec4dc832b001a382c3318b539fb222445848ad2947716b41d8856c93730774308800d05ba09e41858d3b0196011c4dc8f9513820a540ea49b9808e0b740ee8611075e3db47ca81d4931b26342c289b8946b0b645a98c4a86570cac51a8b6d14752c76591858514d10cae1958841908247d458e484189422102195cfd911220cac58e4f95804a0a441668f9505a10cae0b7832a9d0b3a140584fd59a5a0d348de45d38ba63f542c08b329fab174c2c08fd9095222f27e9c43d01613f3692d83f29f8317e44b58fb9871240ca195c32b04aa0c9a7dacf87159d0fd658683f49f5703b40154af5830e0b7413b83408ef3) (ReplayFast.packedGroup 6 0x22fc5ae816b12491dee2208ac085531dec5a341d385520aac0288190837f0e1c0e9923f054e06fa452d0cb114922e646a8a5c8ee322e449084b31685126e1c3849a8dcb1dc425486e495af39cc1f78dab2019257641c84a912b92b4e7d48b22911312f4252888894630e045184acf8806145a565c45b159327841a784ea957727744b54531a1ba14c47344997a142265c84941bf837e016237dc59b00ee01d437d824a956b0ff493c45618ac211f2558d06121852a7e0148271104e166c1808b1c950f0a2c1554a6b8c122262531c86b094a215a440cfaf05dd209607880eb1ca51e2e412878b110129762d78f5894b307243f947418e820bea518d13b1d6a0d6c739452f871a35ea18ecbd908de14bc518428b8bf20a2a099c31d02651cde03b87368fb300843ec483f877a20fa194c62d065119c623b86709287009c867427d88ba250a126c62d0c5609f4126481188ea2042286c0330a191b2630186c88e4f0a1c3934677809219da3f5c2650fd51f6600987d8907f0f8c41f481b955a2c9a40cc0b51b991c7e719881a8c7303cc00e82e3103218e20fac2e31e6609bc0fa81a50e3d281e283851693d3166c71445f3979610a20fac79b038207d48c685f322b1278688e8ffb081926f6029839c8e3f070438f9158937712642698f56907b166489f883c935f17e422f845d09c60ab240ccd19128620624d5c8e52275055e7e1818b0172055c0fe49a7898a198c25d85171a16280a4cbc38109a920ce143861105b2077416682d102be0c1451d438f88fa1262146c01d10650a2e1458a35071e0a324c5c2870c220b640ee82cd05a2057c51d830505fe0c7a4abc4950a3e1a42481c69109a23d5a476d2bb07e523a624a88d291cf0b8c18285f908be11744b948e587120ddc51a8de70f81234e0ef861a9133077c30b488d838a09bc0ff469d830a05d231cc30d05c606143d5881904de09dc00a809902a508ee11d90d08977131485d90bf248244741bb840c83a7074c3d244a195ae2b3c25a888c86e3167431c400b80161a741b8435f894212ec1af44a19112128444c4893870e487243ec381086121ee1c4886f80a2120a431c0f700560ddc02c485b89d613a42fc8e0690b3004c0db8d90909315dc4444845a312234a41dc599070229344da44ad8f1215dc39184ac906703cc77e48199036071c0dc88189047184c348481b861a3e6c15880ef051920661868a8d051a0aaa3fdc051005511fe1c6847e8fef18cc8e147f58b4238a23f4ca370a351e665d783c907aa35f238fd18d03fd161e40d8b3c8aff03ec00c457b86c62ac22b0c5ff0a8a15822b4c68b0e95152e06780f885bf32f428b42b58a56465c1a68afc854307fc15a81f884f709ec1cf41df8542077c16f857f0a960e1c2b486cf25121c7c2bd89bb16322112235c387098a11aa2a5c57f05be077c150854b13d2161c4cb454b85b2072483585690a9611e46684569839215a22bfc2df03be0a843cc83870d9e15fc235c00d0a9a11ac23d47998f321c7c2c3857b05be0a843f4837f1ba2401a3f4c7990e3e161c2bd900705420b7c0ef81dd20be1ed40958f891e2612023ccc71f0af6077c15087990d9e22ca3ccc71f0b0e21a238fc1df0e3e1fd430c84a9166511fe2ce8dbd1af603ac23f471f83be22f224dc4c522761534235c45d08ab117c38a42df88aa1c7c0ef82a105be15ec2c3846b09360b6414392291f0e2b2a24dc9ab0d9e262a235c455054212d43fb82df0af61c7c4f082df0e3e161c15081df0d9e378a16fc1df160a077c22a82a1096a126c16c828723be0724604906b1f361bac3cc86330bea14041b0805301f203347cb8fed09ce0b7c235449b83be1c7c4f4445583be1fa422a88810af621f222ac7e905421c7c24d857b108a2ab444582d9039241ac22a92228fd31c7c0ef82a10c22077482f86cf232e04ac21d87e90ff626bc2c3898a8ff70a840ef86cf1032077c150905f0c2207748cb843b02561fa4424871f90461fec2bd8833155a1c7a419c8230ff6161c0ef82a10d9e2c2452e482390461fec2bd887d0b0e077c15086cf10b1208e3fd881925123c6c2bd888a9033077c15088190d9f077436748198b0e377a3fdc7fb03be3ed424d47fb9612126e0ef888103be1fec24d888c8ff7077c3fd47ff88c613b23fbc2d9039241ac37580d90c66269c23847af85ba1e4613787aa8e3f240c57d454b8a9618cc6a74715839606ec01546cf8a5618448cb856b076216c2338c0d11ab1114e91f851f08a6146a2a6c54d0bea11ea2b4c00d0a9a1ebc297c52d0a5e28d2140c28107e5114e746856887271c2421e925c83bf0a842cb81df072617342e2800d0ffe114c9448709087a49f2229c27b0b2e1e4c308923514b207740f6845301610e4e1c986130542016c0ef85970b9a1714821827b0ce202bc21e92128ce3165c3848597184637422e9c4fb0a3511fe61185ff001a15242fa85ef0bd21fda229c10b05a10e4e150861307264a2424c861887271844724852b03ba23b41be8afc83bf0a842cb800d03be49fc3c9801108a60e1c6f3839301d612021c9c45303be0a842cb800d0f26004493f8de7070e174c280839308fe12546aa89f68ba7114c0ef82a1001a1ffc6aa83870afe174a229c4530bef184c34889f68ba748741fc81f10b2e152490e83f90bd245fa2bfc49513ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x161e1718afb07eb3fc445c437d813a0b8c7f880f312050ac67f98340851716bc82681ef177902768ea809d05c63fc434884d115f607243648b42813b0b8c57d91d5054a00743018587013a0e047ff828b0bd617c42fa845d01523bbc1dd903a813b00742c3862101da0b8c57d91d5038e07240e081b9013a0ac42f5837d08f60d841bb802b100e2104407921710010df62c391d5039218841718afb0d9203b42c391d50382071c04e82b10bce17ac1718afb03920c14301837d06360b1c31c86d286fb18841be42b185c62bec8ea82a5003a0ac418d810d05a207840f28c2b07ea02a44c843f5837200743018f610e920fd22c3c0ed05c62bec8ea81c9003a125423c84c908ea1c4c2c386050fc61b2438b47e3a25227747b0471789fa18541a885af0e2d161e1718afb23aa0a940e08305003a0ac418d810d0c720b440f287e3001a3d842c3835518411f8e27e82e30f460d447ad47a3a5121852389c01d099211d423c849501da0b8c57d91d5038e07240e083050c06027438985e706fa0c6c16386390d921b4e36983430b4642ca369c32103de0cd4369437d8c0a1cfc16581e1068216bc2bd86ad0d920df239fcb57067d0df630a837c8e2f23547bd4713a3aa07040e3809d05c62bec15281c9003a0c8430182b10636043431c82d103c2079461587130d921b4a389cfc308ca0fca369c4fd097222846fd8d971d5a331c74842b185622d5c16746c983be35fa31cc6d309cd161e438842a8b070d447aa454b8a9625f22bdc6ad1861152e492892122ee2b12263c8d511ad12e66ba8ea3022a399a223c447097215d42c344b9968213c4594444796a215d45a7437d91aa3dec1a8cb5d169213c459a42e5880e13aa166c57b15e10af64b8858312f50896214842b0b42089483a42b1859a07841a041f584c2096478f40ef81de0f7c0fa429592262cec2598af2851b339c2e4415787ae0f2c79441438e2e43d472340ef83ea0f4c1f08d8280bb009c1cd401d80ba0b8c00e830516c60ac202ec2e3003a055c18280ef1f7a20ac039401d9fe2050c7068157052a0a34171801d06fa44d438f401d860a055c14a828d05c600747f0849f176e475402a805d0736008c01383510d922bda00ec01d01e612e2146c29502ae477c1468394852b0c1437581571fc2055c6e1849900ba07d44198195166507d65a383d5164d06065478a51088a29ca02ec05d02ae0a540a1818105ca07d214ace0d00ba055c182805b052a03cc39f844708f90a560ab805b00ba12641ca8bb70b3241ba02ec05d02ae050c1728dbf0303346c267414382ae134c31c84d480bb0b8c02e827915f643fc2e5405d82ae0b8c7f08e0d1b7e12641858089028640d42db82bd052a09e457d81fd02f606042e5805d0b6a10f44f784e914ea3d9c3898f7482af0b8c0ab44478be2117402a87e307310b5e4328857088a217a0abc54b060a055c543827701720d0a155c447113a110c43641f5860a3fac7cf85ed08f20aaa0abc15723a906765848d5082af06742a5815703ea0c1430192d10f460a1c076887105ae11dc23c84c713a20e64798827906a630ac2fd82c503f927be6af82511ad12746561837f177a003470044c78b3236ec56742d7833a055c18281f525a221c48f6829504f23d1457d817f03fa172c87f805d039e3454529419d833a152c96880ed05ae151c1bf8e0120de00345de42d78a960674968847701da07d40ab805505ae42dc0dc8e7b09d62bec0ca8bbd20de168c1bd851f0a2e3ecc50142d788f24b420cec54b02ae131c23d85eb08ba17d42f890bb060a362c15280ed01ea180c77782d7033a0c6c7d98a06898f152c18281571b1607d443881c9098e0c142848603163a2f2c21585a322ea41bc6dd90fb177a2eac5c18b9b1766274401d83d513de36ca58ec509039e2da458e81950b5e1e647b58dfd1b32107401d918e96d307848bc81dd032a16bc3cc8f1f04a23cd2438d05920e9055e8ea854b10e23fc426a82951e6209e47e1815b0316027c47385cb08fa16d4152815690e3152c5d78b691fe2127c0e4819510e2364c59989e51a2d2ebe06581e11639127e24f8d1096d33fc426a4b339a2216bc3cc8f7890e342ec438849f166521c66888a7509fa3dda223c441088e21c224fc9f1093d2d8e0f789c106852d6e77081191ca915562aa85570ab23d2a2aacedd0aaa3b9a5a9cdef1d8a08747834b0987963b722a5c3051612152c5a9829505c63ef41584b538a962c240a1c2e302852d1e7b483e31b01152e58483050a9607c44e090408a970b8c5a38e0d09322edc58483050c063cc413c81c9038e07f4968872701960b147ee854a968f3fc426948b584663f1a456ceb31bae087476847718ee22c02452c8b5114a22b2584cb090c26126426981df16870b8c7ab4b339ed22c9e1eb8d92964b009c00a80f8963b0c141438611059a0c6c14386111f2929d65378d9b14e92c2e018802f00312a466b283bf1acd1e666a08a90839f1e640e742258b4608942154a87a1f201cc07a82b092e732b458544b986f62a1a24fc9730972127c4474973913e129c58d428b860a239c23d847d06f603b41458972963316747144b159b723de42de8f2e961735d41e58f4885530aa45ad4b0996121254706849896130b8c7f884d311722bee18282870c220b5c18d81dd1f2929762d084909243) (ReplayFast.packedGroup 6 0x1dfc3a287bf0dfe1fc2280c6eb0c66180c4a0850090cb1274579486192a62a6c03e88fc908b150487b852316e120d6439888f112a227c5bd88b6900f05bc482890d14be24223f3c95b12c225a43efd20923f112be57984af16991d663e3851e85af291c51e8759147d0aae1c4909280471e3c01140ad815a385c6a181111c9d089615582d68047262c011822503be184c16c81c9063a29644dd422580461bac31985010046072416c906b00a60a1c7cd8f370dd618cc60481df0c2600743ef8b25141a1f9c07c821301a203344229227059e39f418f80af0b6a1c2413f81ff057221941f6871d162a08923efc02303920b648358c0901b20a1c7cd801d06fe11e41c389e103be21843a4c8350a2d1cde1bf8a348047262c16c8023050e0bfc7e88c088dc33a0c89346db81ea3cfc51a44a1935e11f2011c4a10046166400e85c514fe1c242b8843715d111de05b8c9e804727dc16c887f092a007490a8477134e37dc40381df004606e40e38de70db5008e4fb82d910fe125400e921508ee269c40381df004617ac36dc47b06c246ac8b88a71150111de4fb81df06be1f7c291874910fe27dc24a87df06be077c01185eb1b8e11ea011cd4f0c5a21fc16c906b01da27dc143901b1c0a12540ec82d9242a077c143860320d63cdc36d80231bee14d42fd847707f207a415c86e109521cda43fc1df113606b4944861510fe44cc50c43938c660e4a459c1e12489226e6a78633050e0b647cd81df094200741c99289104618521c9c3930b89150e6da84630a8522260ef890290c327c4459483387da11f2418c4b911411c162a1876105961b960b08c308a873fb427344a19316234c0ef82d9003a128403b909f0dca36d43ca44a18e0a071c0dc81ad11a6128424a81df1bce11f482483611176150c403c61311122182382c8d3003a0b642508495050e41ac60480f501da226c4738831014e02a43828db5021a141c3b4851708f60d7c6f5880690630b644698495094241ac07a80ed1136007441988bb13e220c40ff827f146e145a44dc45b217613ac1a784b713c207641c08eb88fbf276c44d47058fbe12a438246db81da03d4301802b0db620ca250c98b0941239e0ec81f705a2406c18f868b035523960ef8607a512185a250c8d30c262864250881b0c0e4172407d291101d0dee316863306f614d401585fb08ee03fa459c6150c0e246c50d8b41116629040b48ff6906b28dc41a437b86f6256475a416f82de05a448648e3887a145a465d0b9196e407a3f7c59910f91d665218759127111b659a88bf160e127423688be8fdb01f4111414382861fbc08887ec91770ddc51a48a589422b32389c8bf124a25f452481690e2503be26980ee913b43fc2e2487180921744039486580e20fb441a4845a04e35ba41acdab0312147a419c0f51ca120c623c8fbd0a3d203e40781fe9057285c1028970901f24dc2184801961a3ecc23247e3a2a6118c27347719f3e1a42166c83105991d260d6853e8e4f00cc73a4725814a16ca38bc54316dd1b4e58291f71601131e0ca8d4686c7131c1b18af28d0743dc57f8abd24a22cb21b3cb5d166a2b1478c8b0686c70d8c1b38ab2898f0d941b38a9a83032aa40c044b384fa13ac2048f7088db2cd4583846d1249111e2ba88ba860b379c4d542e3a5064472168c0a304fd0a9689990cb16e10a5645b889510a222a44399125106d0a2e2ba8974844b20d4465895112ce1a0c4af41d396f244cc5b541c191aa3d72079d0951679027622382a8803b0c1400e82e3013a3d140798a2b252e09e4820861d23ca0e7c31281670b9616948ea81ad03821c9c00f8ce70a2e12547f780d109ce074c11288b710e6220c6ad88a8844b089414a85250516356c25988f085172b748968a9a844b25dc48f8aff11c62af20e9c1df0ee244cc39241c1813a03cc00e82790b9639cc4c5880c81e74b4418282e3013a3d1400e860323aa06e40e082a501e603a43af87ab030a44c4546831b03c207bc08680b105a20eb42f383f318423e448888dc481e73fc48ea82a5039207040dc81ad060a0b8c04e8f4510e2083c079872703a6007c38b831b0162089428f8517066a24c421c8a2105160df2112c30505c603cc393801f013a3d148ea82a503a61c5c18d80b1044a3fc40dc81c1041e21c406c849515f627dc4be84c708560d847fc44c791aa16bc21a851b066a235a112c30505c603cc393801f003a02748ea82a503a61c5c18d8f45016207241d982250e910a2e26389f6844b47540e481c10b460b8c18282a501e6074c38b8afb0b5e0894826906e844b47540d681c901e60b8c182809d054a074c38b801d15f649c424a87270766007c18d8f45016207044388ff104ca07bc19a83f308661b4c45289f712fa450c42840f3813a47540dc81c703920704182801d05c603cc4198079001a0a2c83785a307020892145c28b02c91d261f784390a2d12ce2598aa28e2f0cf40f082ca8e272b1458388e312491b4e25c8d15156d131e40d84a1219628621bec4c712f903ce00e88e511ce44ea04ed2d123aa07040dc8305003a0b8c7f8809d04f2410430e83170636084c1be818b01e613443488f57001a077c05885cb086e10f427483511e3a0944796458796fa2b145838d5b16dd0df603880cb1089027604e80f31fe21344348837d03be161a2c1c4fd0b05)) (q (ReplayFast.packedGroup 6 0x270c23884a91bd9173e0ef82d70c35161e2b2861a855b077c8ea82ad04de34ec94488530c290ab62c382ac8b8309e469d45a79dea3d1442c831c855b26cc4d082ad1099161e8c2921f12aa03844674571904248843c54565905e28648c285648a9b11f44c68e6108f5152e0108a9e8a87057c51d453988ba373a286cc2d133914061498c4a89c703ac40844c7803a315a25ec04b1a2512ee1488aa6894b0f7428644a186ee19da1bdcde921410abe22d8ac906f503a601380e9055d026e8af87d11e6e026c84987e888e3237403e89a0856b42ec56b41ab91ca1ea40d5413f827e0ad20d5c8e50c2248d429581ab08e248fc0ee905f0ade43641f4827f03f111c615a88e488a742a428c4379851e0bd21b3c1f9057607fa17fc8ff06210b5e16b84a9094a21a216bc9a311210ae617783108357007417f82d7035614ac91f87a5238638743158379070e14ac18485ff129239a43388b1e83570bfc0d582b886bb116c31c42e58bea209424042b985ae0bfc15c859f187e23641ae82e506cd0ae616b81df20860ae413282770726114c30d42b988e20c5c80d82dd05ae077c30981ff0f56348415c871d0c3511c616b82dd0ebe17da229c78915ce114c2e042d785fe0b5c0d5c8d3092a06aa16bc8d305ae208a229c6d30b4e48ba16bc2ff11a612540d582ff11a612542389043062e077c16b852b0c22114c70e8b13066a406c15c882e85af234c82182d688e3234c24a82ff035612ec137801d0976077c3b984a120360b7407d907308e112ee8ec801d01f6234c24a82ff03be0b7458981f722f20ae438c8e3504a238ba250c8f5041e45e401282dd245a1de40ac876088e31c6472142ff88e2099446981df04f20ad417f8adb0b82110c3cc447183be11b616e8d250c0d118e07881548727061418487cc856b18440ee82b5247d0e2e0ac82ca86f70b648494367837a08521aec31713010c7618b8214861b13f47aa8f471ae20f2c53a430582f647c217fca63097a292a172c38b06f22f0a171c26f20990b6e05d824e85b31e344f042d785b212d416b42d9955a36a445e42d7955a36a458242ada29612d42e78614850f27ec1fe8a108477455c36c41d395662cec1fe8b668347068c67241578f9644ba0a2c04d0475042e0dc8e72803b262c00e40f5819a381200ec2db0039008e0ab8a90803b0514085801d061a008c3758d4f035a03d40e941c988c60b9207ac5991a5e03a41868d4f050e0b642b880f50bce381200ec01d02161e3c53f40f583c2449a00ec01d004611b200ec01d035a042c0e4802303a503b66868e28803b042c156828705b21e3c00e80ed13ba44a44738a3481db353c156802311aa16bc00e810b01da28c40c684fd06a2248475740ed9a9e18cc08581c901ea03b401188d50b5e0a1c16c878f0c06065475c8e9303b230441bd880f1e3e0b1423c84c7255e1b6a0e4c1c906390ab616c802320d606b40e481d396de1b240e942a5a0b2173214ac87103f1071e009809482170b8408541b995b22642085c10b00460c343758ea91a9e06b42c3416f843624fa085c10b028b0bfc16c8c0905121e6c7e8410b85c2008c30181450c4e0a1c08582950f1e0074389410b828a042c2f590bd164a042c0a280230f1e03640b784bb0a95042e0b78145003a0b6414380230c063fbc83581ad037207240e3810b054a0e4c1568a9d06ba36ba156c2d91fde41ac00e8023035a07240a2816f02160a9445983930bd60ab416584e702c218e2156c2d920d605140e381b9003a150a085c02320d6007422d9129094212043e083ed06ee0634271810b039f3c5c45f410b821618e20b7c2e10046073c24c84d302de0e541b182ad01b22c941db8f6308e22b4457c83a314b50ab60e782d90f1e008c0b78363072a134c24c906b035a43ec34187291e1d05be0e781450c4e0b6414381c90dd60ab43198a0d02dd073e0a2801d05b21e3c01188cb060a3cdc076911d06ce0b8c6d1847913c200a4204821305ae06b4280853903ca07842da85cb039e0654545453988b61c12280cab3122625c45908b610e5229f403e83a31bb90b5e011801d1a9e0e4c16b4367828a072437589e106fe321a182c14508b62b2424042d7958a2a4c2218b7e83570e1c2a6414585c20074011878f028a1c4a0b7c54f0bd214020a2c0230f1e1bfc0b780d901ea05140dc81ab060a152a0d5c023028a07240d5414582de008c3c780d9003a353c0a283930a9506ae5b78ac5152623dc5bb414585b205bc07a80230f1e1bfc06c8287003a06ac0a282d711ce0c1216bcb6f01b23cdc0a288d50b5e065475c87491d9e37f48bc84791e3e3dac10e853912ee251489689608357353c31980f501da008c3c786ff050e394c2a7873703b2406c0d5416f85c20b643c7906b039206b47f7801d004605bc16b839306ce1d121b1c3630fc10b5e16c906b00461e3c37f81c9038e06e40d6805906c221145b7416f85b241ac0e481ad004605bc152c70f16dd05be00e802305b21e3c83581c905ae23542d786ff038e06e40d68059054a0c141a884fd031a20d40b78eae854b0d840ca871683a70a940e947bf96422bcc8668b4c8e8b2acc48989710e5249b2387c8450e1e432c5bc8ac11ab62c0a394c82b16cd0a564f089592239051614a82d702de201c3f3814500fa2b0455c89fb0b222af237fc80b0e52) (q (ReplayFast.packedGroup 6 0x1dec41284c71b11070e7918ec71be2087c36c4143846e0c3418d818701620b747f88185066a0cbc0ec81430386238c2e541c395ee12640ff846d03861fd42a64143861a0c5c16182c5057e07641978335046e061c0c2831b1fe20b74269851511e61ef419c8cfb12021f44157901b03fe25cc2e585cf03aa263c11d805103be29440a18866867306540ff8f5b12e6399c7a481ad091e29848b78a66861b08dc19c851f046e0b740bf830d0c220774488879702190c3611b817f06722bd47f882dd061a3ef40398011021a0b2c3b481e908fa02c43c1849911c6421457b446d95ee12640ff81d5247621ba19cc2371fe20ce42b4861108da146a2b4c2dd068209e43bc8ef5032a0b7479e88bd04be3b9219ccff109a6180411b8af505ba05fc19c830d0c2207742b4891086733ef40398bb9002221fa186c23702fe0b7477a8ff1061a09e419c81951e7a237493888bc91bb0b2c0fd88d19712043245ecc110d1b096c784430d85ba3fc419e924506190dee6ed897c861b065479e82551e4508de7f882dd09aa127c186830906f60c5c11b8af70c220774373868d05ba3b8445e826f11a122f618483428d1b0b74770833511cd08de18d830905ba09e482089a901623c842db8cd70642094478288bd042e29142cd8f9304da0e5477982370d1a3d046f68f4d20b6357245ec31720350dee16e88bb0c3a2bda186cff1093e135416e830d117a0c6c18b837b0c2207743738ee111ba09bc473c2531e41237616e88d184260964782437b89aa127c9008af704f20dea45ec2dd093e135445d8af704f2232a186cff1093e135416e88bd15ee09e4186837b9016400a186c4d5093e3f0c35683b9061a0dec07d84571c7d232e79082551e7122f616e861103ba25bc37388bd1e0a483c10948bd85ba07748e048bb85ba077445bcee104be3ce229ccd731e863a847328538916713f478b88a11ae63a847448c1d1c8117ce24a8fe10d210d7e1af85f28a930e1c1728548900b321400088049163080451441d396ce074c8b145a78b3e0c1c13785a711b118562cf81c50bfe236477d90a31f8917ce8028614804717cc01148ab99ce24f4704489b851a146a43fd1050ed21202438d25b203d216653288588f4b0c243af82e10f490e4e24d822b0ee626a461c8392845717fc11547739fe2037407d885912fa2494562807d003241543b9928f03fd21a66e48b0290b329542ce838314991e963d288d520122c621d1c2e1106a16741c692710f6a3cac1db88d50b5e084c5498b3516ee35b41d18f14892713c4249422b8c2208ac0ee852b20be04ac77746cf8d9e49c4422484d8c2208ac6a481dd0a5618ac8d1484591aa076e5be8d6d03b62dda421c04d11dd20d60ee852b20be41f48de4539806a2e4a22ac53919a21154708482f83aa48ec4bf446383aa3f2423145798daa054219fc579067d12de25b842c81eb184407a473f8e7e0b2a415c5f905220a4c4c6847d0db603da2bcc38b0ec1131e170801d01ba14dc263857901b624922bcc8b110ce15e447c88b6904b007417089ea85170a2c4bd48238e963f7408647b58f1a09f2263c27903ba032c263901312f1131e13c86010c220c2c2e080cb0f6a011c263470584f21c1430e83411f8616d4570474584f20c2c2e585a51ada1d12408cf8b08f9203e2898b5c82d725a441b816b1199201e1a88806901718cc1a1480796ba249445f8b3509463ff239bc361003a14dc36487368fe33ee430084c703ed1fa6300826f04ee0cd48b48a828ec3183c3b047e78bea18e23f0c1870fd11e661c0845b0f320764165831b0c711f363d587cb1f423a1a3e5c30906363f52155c0f105551e964d483928f3717d42fc8eee8dcb1b941ae4799a126116c91880eb039200aa3c7c66310f239ca3c4c1dd0c22004403783891c0a07ec2fc897e8e3b0a4c066871c8ef724fc2bc89748e93279c2ba89de830306045ac877b151d152e2a5802a8e6f1cdc8d589748e8b271c5be4737a36a46ac4ef471d83ba175238dd0a1212613541c4837707da3324015471980a2075207ac0f50ba91c5e3758307048e093c046918d1bce12842408147063a0d02389c07700ea092a0dbc1d9036e07da133c26703f63ae402284808e1f05fc8f8470583ba18441a089110f2e44122a6cde70a991bfe05785b48dd701dc38d4057811a070c037838901e2015a373c0250522076470246db93263942369cfff19aa1d0a159c3811ffe1d0c63a82b28d07325c03546779f9a10a21c2c08f070915962b28f568c37356421845e78bce386a303c0cd035117de1c08e73098a44ec6d8851f06b6405421542b5898a0ad22ecc05118c603da2e7cc81247511c600e847080d3191c0344471835611c400e85cf0bb2077c2fb853d8c3614f4633921e8bef077c4a7899a8bb300742e781df0a7a17642fb921f01c2185c3048a948bef26648ff899a8bb32344475921f08d2186a2e7c01d03be17642e781df243e14f406c83612126185c3048b2f156a2c422ecc1df0a7a0da42ec86168b9f47ec30b42ad91a60ab4420424584de0c1c92b81ff03ee1e0c4638245062e0692254c2790b96203473942ad855a47540d58471908624544558ad30dcd11b616e81dd12221e5c85442ad83be0ab4137846c855b0ab40ef91d50b9e11c48c288cf10722574373447185ba131404d892f109a) (ReplayFast.packedGroup 6 0x1b44012835d0426201c0ef8e8b1be23a8c8398139119d050e5ab86d51f961b9406690a902ea02bc69085b31ffe12540a18351013a1e8a0a1cee304c23d72067c2dd00da01447f8807101e2050c93882b1063602c40fb80cf030e4a5c52285cb1a4243ec21e835d034a077c7ad915712c506963a28b6e830f0b7403680511fe201c407880cf01d6050c0fb82b106361b547b280b100de061c0db88270db60eb418e85af09c610240d181df03ea3b920c3c0cf02860b7403680511fe2180402b80f105620c6c3f8860506ba22640e040cf82860b7403680511fe2180407882b106361b547b2806f01ee033c1ae86051132201a0a1c2dd00da014403880f10c0201bc0ec81e51bce050c18d8317057e0b1416180b10bf61fe418480eb094200ac4008959034a061c7f882dd252e41042e587c706ba10f40e181df06a23d3c56241879fe20b742d781870477239446a41879e4a0944785414383ca07640378ff105ba1e0c1a08b5702860c2418284a10db61c5c0a3861d07d649c41ae8c1109fa068c0ef823a82870b741a08b5700de07646f38ff10f1a1ab47e184e7028609cc2d981c103be3d6c7af8f230b7a0aa20a1d27105ba3fc4608870524e20eec16e85b3028503c6300806f0156076402b88108157379c419805880a301b47f883bd05ba014430881dd01961b9c137827903f61c640ea8789030d01460368ff1077a0b74190805104f202ac078869109a235c40c380fb026a083418d83350daa3a7c4028e62841b0ca439f41878d2213446b883211c7e00c445b83351d3e213c83481350ae20372078c2dd0156014413c826f00da180402b80f1041a0c6c36a82811dae061c11bc7990b45061e09a83351fe20b7419084fd0fd2061c1c08236850317640fd420d85ba0b2c36a80cd0f960b7440b40f184de0b7419080f106360cb419a81fb11a20d7445940f184f209bc7f882dd05961b940788159055d03c60868481004a48ec0fd40ab80a209e41378ff105ba078405580d901e21a442688f571d86077c3df816b851606c43a440f1a4e202ac02881e103b209bc0368c1102d60b743e580f10db611e4075802b1d0e0eb41f9416b84ee09bc7f882dd127605ac18d828082d709dc137893b1fe209e410688e505ba1b24751907302d50a067438ffb05260ab41c08280852713f41a88b5312f908363c6827905ba3f0c3568b570af616cc1dd81438382077c209820c815701440f0826f1fe20b740a1869109a2335c7ab8ec31c7e077c06e8177109e02ac19a817b0592043479c80d504b649c403f8f0482ef4a2c41b4143a4e201440f0827904de3fc416e832102860cb419a82c302a23c5c4599093132e11c439b88a8828701441378c1104f23fc416e8143061205440bd835d0346077c0bb414380a2078413c806d1fe20b740a182af0dca1c6c22d829301ad0abe16e84fd0382077c7518d751eb6390c08d88a083830b740d1414384f23fc416e8fc30eba15ec3b481a3212e0ab2028c2dd00a207f202bc5eb0f3501460a183171fe20b740ec80510d2213447908251042a3c12028c143058a0afc0ec806d0c0201440e080f101d61b6c4008056846f077c418853883830b7402881430c020b140ec878d03fe1c641958826830f13f41a88e65117d015e23c83f280a3050c02882c3058a0afc7f882dd1e2e0c844598c2d0a4207fc0d688bf03be14fc1af40518c02050c16282bf03b20c6c0368ff105ba015c1ae818703fe0c2c0288de70bf61fe436d849513ee068e2d784fd06a207020c3c71903fd015e0a1832f0c020b1415f81d900da0b740c381a300ae379c02c85fb06ee14d20d1c1d905ba118c0ff41878c023f0c23281ff13220fcc23983770345050e16e81fd05ba3fc40a18186841b3d247ad8e670f2a35842478a088287050c18382dd0f0638a20a1c2dd02861da40ec882f03fd050e16e8ff10286061e34884d11195050e16e834102b2043406a863909fa00445ab81d91fe211f424a81ff03aa0c1c139814302aa08cc0bb809d1e0e096c79d41778d1a3cf20a1c1671f8616cc0a181df013a203a0a1cf2304ae3d7a036c2dd061a0c6c0a181dd030e01b413b8073002200540868f651a5901b60c3830d05ba050c11b817703ba0c6c7f8820d0baa29dc8cf82dd0f5625e4149806d0fc225ac07b84b2841b0b7486486110dce043400881d51a75061e18682dd0286184411b817703ba0c6c0c38e87041a3d9428d843d0ca5083616e814302ee43240ee830d0636061c196810d00222e2475c418785ba032a0bbc14303ba0c3411b82dd030e0cd44bc4143861a0c5c18d82371fe20b740a190c9067246340bb827904ee07bc0ca80731d4637c40098011008a084c0868e4320e63974733417782ee0b741a19245032a3b940fb820d055d0ce60bb831705ba07f413c81951dca07ec87e82af84b23c220bbc2dd21920c5c608817703d2202c15785d111350abe0ca8f0904a23c8a0bbc2dd05861424157832104f207840ca8ea31aea12e4763803302ed0abe18b82dd2192304416181d910160abc64f889a855f06540ff84b91f92455c41c4143861a08dc16e8187066a25e41868335046e061c0c28ff105ba050c8c689c11f7a01cc0248015076e0abc241849915ee27fc7a0911323da231446142af862e0b0c19a818505ba14540e181df032a2314608837b0e52)))) (q (q (ReplayFast.packedGroup 6 0x1e4461a85a6819f0b740b5409b8136410c16e8ff11206077c2688691045622e204dc2dd070e213461f810a80ff01b4821807f00da20d4472407f80da410c16e806d0bfe01fc02b80cf1fe205bc04d883504ce43e40f7872511aa050a0b7c4d309323f8407d80dd1c7d033e7f884d5093e410c7f882dd106a22e204dc2dd00da01fc7f880cf0c2a07f40fd827904ee072c41a87a5012a0e8c492809b0f1a0edc16c85af11aa10446bb8ee71ebe37cc7a58f530ab2446204dc5ff00ae12042a38f8d0e4101fe03682dd03b2077403f81e903ca05bc03787f311ca05dc04d87ab0b4e1dca04dc1dd1fe20b7434884d101360c2c45c409ba086026a0bbc7f311ca3fc416e849b1126379c92c81a282df07748c686f922f20b7437c92711fe2239482185af11aa35b4785407f80da01fc16e888d03ba042e82188e501373fc4367407f80fe01b47f882dd0136134c24c80fb1fc2016c44482dd03ba0fd204dc1dd11ca07740368ff105ba033c30a809b00b61e9204dc2dd00da18549388c111fe201fc0ee809b04f2078449b85af11aa3c2c7648df3043a25f204dc06d0136165c9228e2881370b74067861524e230447f881dd0746026c2d7837c819f3fc426a84552086060203fc1dd00da0b7403f888d019e042c0ee88e482170b74085816ba0860e4a085cff105ba1a4426890431171033e036807f03ba23941c39093093607747f882dd019e09e40d140cf83b20b740ff81cb00b101fe0368ff105ba01fc26984991c7e033c16e81c0819f3fc424c84d303ba0b7406e805b117101fe0ee88e505ba01b403f861503ba033c51587a4819f0b74036807f0c2a49c460881dd1d7e0edc0ec8ff10216033c15f82c503fe072c6f3856100b1042e13c81e11b7a026c2d788d51aee3d7c7648f4b1be63c2c1e8821d127d033e16e806d0c2a49c460881dd1d7e0edc7f88341019e07fc421839f12e632242d7893f1a82235a067c2dd0c2a49c460881dd1d7e0edc7f88d1d1c7638ac71881ff1c86210c1e8816f003101fe7f882dd09aa127c85081a480db0b747f88051019e042c938806d01f60834515879113521a740d08df520361c74673807f11aa077c1308ee480ff3b9c12c8f0a80db042c067805102ee070c19a832d02a205dc036805105ba033c085816b0636070c19a826f24e23fc40db826500e202c403080dd17de1ec47218057039e184403f8d6d1c55073e71381cf1c7e147440d8ce7087215520e7c3ed07d638e471d853b0ab22d820e1c2dd1fe21eac0db82dd01ba389c1298e3082ef0b7408580cf02ee01420b5c2dd0216033c0288ff103860c6c0e78335065a3a1c0b585f31bea15e421e84391e2e28844fb88be82d70144067810b0386073c19a826f05ba49c47f8816b036f077c0db416b81ba2fbc713805703ea1a240b541f597de0b1c03f82591c55073e085881283870b740bbc75f08ae389c12f8e368217033c028850900da0b740ec81dd021603ec4e68329026a1e443e687ab030a1d7c3e587191f4e07a42bc82bf058a1a740d08fdd0bf631945d08c491dd6304a085c1d905ba14241de8321021607a43d58177062e115c7188e430b7e1cec35d864104da094410b82131c5505de16e810b03d21eac0f28ff11dea1e0c19e817720aa173417e80dd003230447188e430fd616fc4bd416b81ba2144843884a8217042c16e82c303ba07642848ff1064205ac0ef81c3066a390c7338f171d46030c60b41c38f5606de22b8e4282d70b0c0b58335039d05ae3d5816b254e172c2da81ff247610ec1f9416b81ba38c472185bf117e279c4348b3082170b7477a810b02d6077c2b2417783be0b7477a858682d70b7477a875f03ba3fc406e8e3f103605ac13c81e1159a390c712857502ee061e4328b2082d70b7471f8ff10e1e1e0c7188e850b9a238c56685bd1c89042e24a88d305ba1d7c0ee8ff101ba042c13c86c91c85042e16e8e3704aa38c2067c2dd00a201b47f88601098a3f8441580cf0216015c07a898d095203dc06682cb0636198c742833511c6050c46a81df04ae3c8a0a1cf2504a63b9a085c2dd00da01442628fe1019e3fc40ee84a9021601bc0f481e50da61c3c9388759048a0ab47428c1111c60df2085c05100da0774262810a819f1f046d885eb08be0e24373886280a33fc416e8051019e1a44268814324be03ec06880cd030e0b2c18d816a834b07042c1418785ba07a4182816b9eae077c31c858282870b740368ff1019e13443488e3f00a201bc0c3814304de09e40f78ec31eae077c0b58b6e830f0b747f8869109a2069466b8611075e22ec373896b06361f9c6d7414385ba01b47f880cf09a21a4402880710286061c18d80b1036e4a5c18585cb03ee1a3c21d83ee836f3fc434882dd09a206dc0e0c1df1ead06de16e869109a222e20d2c4fd1eaa22844c480df15be28b4575418799ae015c1a082cb0d16056431c874b1e06160a0a1c2dd00da3fc406784d10d22335c028806f03b23d5c0ef8143057e0b1416185831b4236bc400802b06a60fba0a1c69105ba0d040b3880f09de1f8c1a840cf80da014403782dd019e0ebc0ee896b01ea03c2067c60100da01440378ff105ba03c4067826f04f207a4938805702860b2c18d8a83030e08dc743860115060cd4196827909fa1fa47ff815307d616bc212843e830f0cd418d81ef01ee) (ReplayFast.packedGroup 6 0x3b540fb82511da208cc60d4157800200440398ee5003a048c76d8e2703de3acc29d8157118e12043f9882082af0044039879d03de34843f9851b169d04c6189825504b63b54768822d13ae2f0c10940f38002048c76d8e811c4e04dc0b38c7b18fa42a47718131077a3b94287800d0166375c021810d02be015c76c82551daa07bc75987b909ce14ec28d80f2826342a47718e270002048c76d803f1d0204dc8c680731bae00541568edf215231ec63e810d015e015c178412387da012475c81ef12f1048606690a918fa31ec05a8d5100020114039801d019a497c0908edd02ce3b8c09183ed1dca3b8428e850f090a293c0ef8b1a8247033405a8d51003a497c06c8103195e27cc23d8495024504861f583e900ae11ea05ac16700c2046c43a8e27019a0b1c7718131016a043407a80af1d02316492d8edb1dbe136c56a40b5826201840b381211dc20b1c08d8e2710ea033476e8e8102ae02d40b8846708f23b6c8ae8347003a03dc0258dd7027209de20e885482e3007407d40b5803a057c48e8135015e3a0477180cd00c2059c1548edb22ba00d44f984e7016a27340d08dd71b8a10c4156840b1dbd02d676e8347006a04d40af8ed9015e3a04771816708ce02d46eb8153055a21541878c731dbe10547f340b588ce057c76c8edd00c231cc05a803502be02bc0b8864700cd05c60148ed902ce190c6e584150816443476f8ed506822f4a0abc06102ce0b22098c06102ce21d4160828f05223b6410a8c72817f098c77340bb803a03f205ac573042502ce20e913d13e902964018e80813f095476a40858c96018e33f81568003021405d8ed50166375c00084191dbe095c1628ee6800302140598dd700c602e474b830d139228dc28484d908921ad45f1905b016a0004183812f1d0102160598dd700c6029404f8d51017e3a5c70c8ed5010a105403180b31bae106476f841d24a63b6a05fcdd71aa2059c13b80bf058e19cc33e82650262055e95a8e808263142427f84d91d0204e40b88325026102d618380808167018c18680b3016a3544163806b00c602dc76a830d014a193c35e8157089e142412a87351db1055e05b8156858f3a5c17e8d50810b0c347728c150b7e439a031c0631dc6143c74b80b9017a07f2031cee300c63b741638dd7010a3a5c05c82d906363b7a16cc0b91aa200bc186918f014a105420e85031db5055e18e8ed4810b055c16c8d5101763b541288ed106521ad4326905b010a3b7c1a5841921de3a02042c2c5234e3acc1188217060e0212162c415083a0b1216cc157061a09dc35b8449082a106420e8edf058b3b6c1a78cf684ef01840b3830d01460b620abc30d1dce095c76a80bd01763a5c6a881571dbe0d2c20c84490d6e1ad4162864d04ed055e77382571daa02ec6a880bd1d2e0c3405181570cd61adc16cd06505b1055e12b8ed5017a3a5c05d8d51061a02942d481571db60b1435b86cb089213d420a84d9230d0b1618680a320a241943b78e03058a395218ec5bf1dc90b1e05b80b303f9018e77180631dbe0d541638dd7016602dc6a88ed504ae0ca477386b719ee4194211832a858f0c3418e86550cb2419435e83291daa02f405d8e971aa2380c163811b1c4d0c7677180631dbe0d5404f831d1aa202ec05c8ed51d2e095c1288ee71da233dc20a8fcf234e1c1c7598e271ade067c3fd431d861a0ce476a80bd1d2e0c74713811b027a32a47014339861a0ca435b832fa0ca305218ec0631dbe0c3416386450c9e1b1c35e8449082a3e6426c84f4858f018418680a3065e380a031c30d01460c7435b86b520ca193482d80631daa02dc05e80bb1bae3a5c6a884190e0e0b1c701432f8daa21d2031c30d04aa3b640318dd7065e3b6c60a8db71aa10cbe3ee832d89b63a02031c30d016602d46a88e9700d6018c43a8caf1c4d0cae27b8eda863b0c3422484191bae02dc18e8ed486530c3418ec73b1dc90c6e6a8802f061a4aa2182c21b060a3aca186c0a5077a0c3477083d3078e3b6c6488edc861b02941868ee507aa3a6c76d430d9dba0f24772430782723a02182c2311da10bf643a811b2156389a16cce03059321d4162c11b05890b1e43a82c58daa389a161cbfd17f618d215fcd8f061631342d782e28563299402d424d9d06491206bcd0b0d3e035a0e2c01d0f5223fc0e28c3505860b84126852f01f635ec269849905620afc72642b186c2077c5bb8ceb056215f43ad42c38bfe167c81742bf8f1603746d485ba85630c04675899514b63ba44fc424d803a07141588025012617fc187824d17810ac6049859f237e0e34187861b02a903a60e682890606379445a80e8855f0b7486442ad8692106c8778ff501010aa623c8d5885271d244ec428b802620a2056c0ad1a4e0864695428196e6202213bc5ab080109ce2dc844a84cf19ec5f180c7025e098626c84fc848b00ac4b58a0e84873d4420c8df0846f0074036422b8c2e1824534420d9f02185a0fac3cb161601920e7c57506dd070e044901a81e703cc59141c18d860fca0dbc19f003a07520d2c38300b506062f78e7882ef2f2c4f2842882df06c487b416b898a1d0a0abc41d1f3a1d9a0a1c4170d45042e1df844a819f40f4818848f0bae2f5a04dc24302ad0176008805c80ff0ee41db80a50eed01b616e806d00fe026c821822b02162394067410b85ba)) (q (ReplayFast.packedGroup 6 0x3f7c213803d20363b6c31f8ed081373a5c0a5814703ee389c74080c5026a31ec63e809b082a048205fc0411d2e00148c683bd0086051c7138e81018a052c09a80091dba000463d8c7d017e048c76d8ee50c6a0d1c0ef81570016048411f85c304fd02fe0208e9702b20434013800500ea010474b918d028e31f4078800918f60fbc01cc14b0c6a20642138d8c801300140208e9718f631f4004918d07d6007477084bd1c4e044c72a81590072052c05f9263021a015c0138517087218d450184e109d502fe00280411d2e31f4004918d07d6007425e8e271dc2044c72a803907d2120c0c287708073007403a806d1f59002600280411d2e002471387c7202a16840a3800118f631f4248815b1db2027c1168c72801335440048edb07ae010474b81111caa44140138e811dca00e465e925b0ec63b8c76f8ee709b6105c3ee831904e500e60208e971aa2044472a815900123b6c8828039000a01d400083b10a02384c0fe40399d0231ec63e805707ae2f2c6658edf08723b8c27684db14dd002600280411d2e000463d8c7d069a0024713811f1dc20f9c74680571796354c7718e8109da3b7c26d8ee503be0f8c7f58a6c80131f1c0a39015084e124405781591d362d6a002c0091db6001408080af007235445ad8e9b1bae010474b81011d0205747718edd007206740028e55091e04e476f80091db635445ad81111c4e11e4029815b1db203cc0578c7b18fa02fc0d9814902f6096c2e182d1241e3b420d9c0f9164a0344178403980823a5c080815d1dc63a0405780051caa03cc0048edb1bae00045dc804903de01cc770801d1d660ef41f48113090e3b747138671007203ec1c08c31230e3b7c09cc41913f900e601c80af026a139c8d487311dbd040600280f300123b6c00080411d2e0b2c19a8189026a395481682eb02023b845ad81131aa2389c7de83e91d023b74244872e820300040208e97066a0624816830318f6007463e81231aa218d40888e2705523144012822f041d00160048edb01e606d46a881b3000a06740208e971bae0564086801f00023b940ef81391dbe067c2aa856d02022a120dac0411d2e0564086801f004a31ec63e805716ae00045dc81ef1dc20074862806d031211f40aa8c95158e22b416941b3877a00140208e971bae03cc0ac810d003e000477281df02723b7c0cf85550ada2ddc3128e4b0ec104e620c8138800b010474b8b571c4e375c740813b02b2043406080091db600141f383e903663b82002cca317963b8c0028ede8367047c6a8419f886e1a7a0ccc0cd055103ce76a80091db6010474b800118f631f400e80f303fa2ee40248ee112f207dc0cc8e550226389c338819f01ee03ec0128387105e09447688255046a3b640ad8490833f010474b80091db62ee477081131c4e0fa476e84891dca16fc006801d1bae04d41288ed1033e12844e681b31b1a10547d181968367151473c823083372b9c7cf8da48333002476d81fd000225e476a8ee50b7e010474b8bb91dc206641c3819b1f3e0e7c6d3419b870e18941cf88a48333010474b815900123b6c0fe80011daa3b942df81f7009203cc0cc818b03121424190873b0d761904128826d1da2085c0db41999bae010474b80091db607f400089791dca00345ab8e27006e056476a85bf01e604d40cb8415021a009425083b2832f1b8c0404139805e019c323905b0102463c09a8509031503ce00083bd12f1002600480b587aa3b92004cdd7001202d41328d51083a010474b84f70c8e193c82d86bd0cd2112c10b85b71b5a3b6412d8f73044102d60048d511daa375c197841d0caa19a48d38217060900266eb8009008e01147598e271dca14ec20e803b01e61a1434c87c9016a0dca079c65513ea04ec7404083a20a3952004c00100e6375c20e803b1dca020c0f78eb30a76002477385b904e61adc82886990d9a1c441b9858b1dba12d41f58ee08013010474b8ee5001a000403980831bae07bc7598e810a760074030841d007631ec63e8dff1dc603cc34286990f920dcc004834708ce06d476e80df07d6389c2af8f6c81e7107432a86b713ea112409d850b024902d600480df0369020e772801d1bae3b540fb8e810b7e1074225841d00761adc35a869920b627d404181350276085c10d8e271da203ec0db84670a6e0dca020c001016a35440798e55022e043c7708e2707fe048c76e8edb068e0efc7728e81018e065c6eb8139083a02cc4fa82770f7601042878659085e3b5435e8756832f03cc72a810f1c4e02d46a880450002045c77081231db60ffc76e8347077e3a04063800b008204841488c26808303cc72a810f1c4e02d46a88001022e3b840918edb07fe3b741a38e81018e3b940f78eb300821f2434a90310c6e1cf43b381990336182c24685da80173b9400084150132085c14881ef2216002c7598ed106d20dac0cb81b285233b540fb82331d81002e0f7910b1d663b44020853b032e002a090cee51daa07dc2df844b04a21ad47688be3033e08cc5c5821281e702d46a880010242389c08e8ee102463b6c079801f002201cc1de83eb1dca3b741a38131000205840ef815719ce367c0afcc531db1055e76e8ee70aaa435c2dc858882630004079801100e60ef406a8027004a048c76d8e811c4e04dc0b38c7b18fa3b8c28780b31bae04c476c8cbf02ae) (q (ReplayFast.packedGroup 6 0xec1128ee0832300ec770850b03323b6c029803d0006064472a8487110d06e60018307103d066601d8ee101360ef401e800303323b8c28581b91d2e08bc72a80bb1aa22ce41ed864f026a1af40db86a2845f142c0018e81018e367453d866d026a1af40db844883730664771803b1dc206e472a8225890e142c0e8c003110d06e601e800102b202ec0dc419980763b8401e800103323a5c0ae81d1044348040c786210be5074600081991d2e05740dccd510372062a0ccc3610076026c01e81571caa0fe405dc0cd008a02ea0abc03b1dc200f4001801d01f604d464d82671d01052e000825704aa3b9c6738ed881f335440018c328077026c1de803d0006000401d8e9703323b6c07c8d5107fe3b74772801d068e003407d925f026a033472a814b1dc61344309815719ce183a0e7c00302e602cc3408dd70d7a002c224414b8a1e033c33c817281f3052c07c41b78002105420e87c51bad052e00181991db62ce432786bd0c9619fc322866f207a018474b809b077a00f40008c7d026a39b46eb814d1d0205cc2878ee32156134472a814b0dee05e40db87011efd066674b80f9039e395400e8198839f026c1f38edd07da35441de8003161e123c771874d09fa136409a867502f23a0207cc03d02e100ee04d83bd007a000c000803b1db6014c1f683e71aa23b740e78a1301f2064477180c11caa123c2728bd6839f3b940068d511dba000c09a81471bae3a040178e030c8a191c337905b010243c420a8edf069e45f438f82a90332030472a80cf025e347c771403b81360ef401e800103a235441ff8edd1dca00741a380fb026a051c6eb803b083a27d40cb817b0caa1d9c34c81ce83a3000c0008b390c8a40f40dc818b02b2395484c8e808373000c09a81471cda375a0dbc0031aa200d4834832104d23b546a581fa82971cb463c409b813600f42ca8ee08137133c01ec00301363b8401e81b510be052c76e81b7069a026c770803d0a16328477141b7836e354404d8ee1007a052c76e8edb217604e4090c0031672193c35e8143024106de01e80010f4d06d61ef8ee48297026c77083c7007a06cc53440bf944a10aa01ecee501363b8400180bf02960e1c0da83e9036e00f41d881b90a22142c74b86b11dc506e60ef889e807b3b947708003132206e401e80af1dc61b542438e54836f188c02081b910e106d6772809b1dc2000c76e81b31f3e077c44741b3890a1224771817fa15639520a5cee100063b6c85d83ef1f323b7c20b886d027314442858e971f4a3b8a05fc09b217e010204dc4670006000463d8c7d08f211d476d809b099202fc20a81391aa20ffc76e8ee5029605ec3b38555029247b40bf81f7047a170a0bfc00108ce11d423c8edb013602fc20a81391aa20ffc7728edd02f61d9c00184c9029605242cc874e82f70d1c35090510c861adc3e48eb303de3b542df810a8293052445388a88297167423f8c3f252105262bb84468273047c0018c7b18fa00d459c86470c9e190c35e8dcb06da0dcc76e834506923b7c772807924b609cc29d8ee71d66157c2b18ae2813704e420a809a827311e476d811f08ce000c00087a71aa200d459c86470c86372c1b68edd069204865e58ede823f00041df83d71dba0ffc6a840bf817e000c44840bf813602fc00184c910e604060ef8ee4817f11e476d80bf1dba13240018001083a105c6eb80750f8e012c3e280991d2e04d40758e81020235441488ee503a207bc759853b03be22a2080c00316721914325866f0cfe05cc2878ee32156395424684df02f102fe26484791db63b9405f841701e7493476f40bf8006077c439409b88f23b6c23380030002026c76e83ff1796354476f83d7006a2ce420b8349017d026e23c8edb077e026a05fd1a50c8d026e001800118fa215c26a8225083a375c02587c512960262020c00309fa2284771403d91160026424888e800b03ec07b80d108f5000e000800300823a5c0048005031100260208e9702b60e2a002c009000600140208e97000231ec63e817f007a354404d901511de389c0088111021a395204dcc7d18f600040208e97000a000c004817f092208e411f809a807b231c52e90548013000c00280411d2e00040c5818d02b63b6400486d1013d00260208e970002000c0c581591caa056c76c818d000a31f46a881111c4e323404f4003800a010474b800118f631f40a3814b1c4e00f46a88111023e395477081590006063c00480bf00ae0cfc3ba40f1886e3b7a05fc14b00ea150c036400998f631f400490b31f1a027c76c4009809e0004004409b9d823b52001c00500823a5c0a5800118f631f431a80031db6013c004c42721a6026476a82391d81000e00280411d2e3a040a38e27007a354428481111caa05640188009033a031476e834700ce463c31d864f082e000c35e8e0f1dbe113c21b85a91dcd00f600280411d2e051c7138e81018a052c09a80091dba000463d8c7d231a010c1de803d017e39540898ee102463b6c772809b0a1214547718635091e1cf4279905109b61adc76f873b084a434c76a409b80123b74000800500823a5c0a38e27007a02fc72a81131dc2048c76d8e81018a052c30f8ee3091e1cf43528fb7205100f6002918d077a010c0208e97028e389c74080c5026a002476e8c7b18fa026c7c6833503de09bc8698ed91d66) (ReplayFast.packedGroup 6 0x24713803700063b7c20c80810caa197c07281b5000e000c0048e27006e3b8476f841901e6354402484670102196435e807b0892125c8d48edd069a0fa41cd8c9d072d03ce1f08d00810b00247138037000602146a880f31dbe439487840f3810a354424a80070012389c01b807b000606cc76e819d03ea340432286470c9e105481e866f0cba1af407281971d2e05c40798ee317ae395488280d509ce47f2079c009000601ec0d98edd03ea193c35e834f031603ca0b8c1b31dba125422281710a25065e0048e27000e0d8419b8bc51d0102160db80079db602d476d89f50caa197c0018e6d1aa200247138037010a3b84003846702ae038c0cb8edd07d601fc267419793ea195434c90510ca210740e783470ece0dbc31b81af2195055e0048e2701e30314740400793ea195432f803704ee001c072408593ea195432f846918ba001c13b40638012389c01b800301e23b840318edb07a611a44fa82770caa001c39c406381e23b842db80091c4e00dc0318edf083206d40cb406380c60d340788ee10b6e0024713803700061a1c0428ee30a16065c37a84151aa23e6402483e90e050216031868701e23b840ab8e970a2202146a881b987d22f2a0abc0010f0d018e0788ee10b6e002471380371dba0f1c0cb841508323b7c03c834f00c63a5c4d28edd1dc20f1c2db800318fa3b8c28586f5089e354435980cf1caa145c0ab40638006144438680630d7103c607885b70012389c01b807b03723b741f58bcb1dbe106404086510cb21aac35e844d03a22ee47468e970a1e3b8a0e8c50907d62f2c76f80031db610ac3ee84d909fa3b8c278886a837316dc0048e27006e06e476d81cf883a0efc0cb41b981e206de000812281e316dc0048e27006e000c6a88e6d1db603c47018d010c8a193c20a84190d7a3b7c0d98edd02e23b8c77f818b9d0213640c54171889e000c33580cf1d2e05c472a41b387ce2f2a078c0f11aa1062e0048e2702760314322866f025d05c620c8edf00f210540048e271d0204ec0018c7d0a1211040ab8d51213a085c0ac80090002043477c818b002244ba0abc23724c504865e784ab18b901fe000807f0242050e0248156824301fc1a685090012389c0018d51006204847df80af1dca0f8c3798142824335440048e270062142400183bd07ce019477286450c96193c81e867f0d7a04840a1c00d0002113c2dc82491dcd048677085090012389c08f8ee30a3a2f7c0ac8e54823f0024713800302ba3a5c059ce81026e05ca03fc0b31db6142408f8d5107d6134c8a8807e823f000c59c80d10c9e3b7c35e87330d4504068c68dd681a32ce464b8142816700ec76d409b87f2048201dcee10012389c23480031f3e04044414009807602cc00480d108f605c2029c3d91dc900ee0048edb0136047c022801d01ed0026029817108ce3b740598ee1078e00ec2848003036629a425f8625070e1afc772903100120ea2079c1911299014e029800103a206dc6eb81b9082a106407941b9800602cc77083e11c06193c35e803b0a1211220dbc0b31dc2000c0dc8d5107c21a0c0db41b980a600040ab41b7813600043e280b31dc200ec28483e1032105fe00183bd07d208bc6a840b3836e06e40bf80b31db6014c23c834d18521ba42ce8b648167000401d809b0166047e08f8d50837300ec000809b0f8a24ec0db81b9098a11e449541b98002026c3e2893b18fa1d1c07d41b7800200ec04d80b31aa214240bf819d023e3b6c23c81b7082a112407c86b6836f047c76d809b0076142400180011d321ba46eb834f1c063b7c32784190ed505fe01d84c502e3026c0b8411f813600ec2848003036e2ce464b86a281671e9c2628170813700ec2848003000204d40598dd70096051c74b8e8102fe3b6c0b9867d20ca2ce46a881b91dc20ffc08f809b1dba39541a380c7039d06e601d80b31bae051c377417f8166375c0a38e97026a00ec284800302e619f483281b902fe35440ce806a82ff06e476e80b31bae051c74b803b0a12000c09a800102463b8428e83c7020e05fa0dcc0b31bae012c00081b903a3055c6a841b98166375c0a38e9700761424001813502e619f483280f100d5064620a844881e30f8c77240b3807614240598edb01e235440c88e97010a147c28d8e8d0339064607880b31db604d401d8e81044a354428481911dc906660018c36832300bc00183e31a02380c20a84190c8a193c76f866f0d7a05e426c8d031dce16e422740f181663b6c09a803b000600040918ee103223a5c7de8e81077a0fa47728edd001a2d5c72a8489018e3eec67091a90aaa03c47054191807602cc76d800102462a82083c1730912041c33c415787d201ca059c1350076142400081570f4e0ef40594157826a000c7368d5081371e9c26280ba807b1bdc740403b80763b840cc809b02ae144474b81911dc6057401e800104420fda0ccc15700763b842888e9703220664771415782ae2d5c72a81911dc6055c01d8ee103a2122476e819988721ac20abc1911dc600f474b81990176055c72a4107a06240f41d28007020d066674b809b077a35440cc82310372375a118c00300021f14117c415196506660cc8e96810b000c0428e02833304d46a8803b15123b820c8c03b1dc200f40c881350332395405d8d51045e2a2474b422f833208965ab8e548333))))) (q (q (q (ReplayFast.packedGroup 6 0x25c6a8803100ca191481e807f1dc600ec0428dd7009e00dc76e80030012389c04b8d5100620194322864f0d7a058403a800b1dbe0d2c81883a70002052c0588ed5087a3b9c12e85a91da2026c22540978002048c01dc00b1dbe00dc76e834b1db600ec04b86b5014a0e9c38085b70aa616a46618ee680773b6c01d800b1dbe002471380030a12105c06884491aa21ad482d8707020102960058edf0d42414435b80970a12105c224409780163b7c041c64d04c21f7201dc03b077a002c76f80371dba0d2c0048e27000600041f68d511dca00c4032800d0c8a40c481e83a70aaa339c76c825b1da2367c0b0807f9d0239540628104807700dc76d83bd1dba3b941f9803b1d01018e00680010b723f4c773403b801a002c76f84170012389c01f834b000600040628137000e375c031875704e600ec76a8ee71d66339c3a88ed90d2a096c31b8ed1032608b41074063826e031420b803f06961adc35a90510cbe1a6431e8be3218e1d9c071836f050a149c6a6812e8077002c76f875703de3b5201bc00b1dbe002471380031d1a3b6c01f8349082e00dc1de83eb1aa23b9459c91af0c8a193c29d866f0d7a3acc3ab8e811daa08a40628b8f0c76081c768403780123a3421c8fbf06ae00dc240807e806f32dc8a884d480170024713800b1d2e00dc0318dd6806f00dc041809700f2000405881631db231cc12a8ed5045a071c10740378012002c0418097006e00ec03c8001237e054418180b102c63b6480d8c728107002c74b80091c4e000c041409780163a5c0048e270006025a01bc00b1d2e00247138003006e025e21a80839dc6029428780b2806f002c74b80370012389c04180971dba3e645e584d907d63a044018d50812f002c00480971aa2231c067c79d1a41025e01d8edb012e13bc0058e970012389c1fd800316721914818866f0e7a3a0406281371efa04ba04bc00b1d2e000c0008ee30a1e02940b98135012e005420640a580763b6c01b80030cfa419459c8d51014a1a4c76e40a58cf2020c001803b1db619f48328b391aa23b8c0058e97006e0024067809f82623952041c03b1db60ef41df8bcb1db9002e01d8edb00f2000c000800b1aa2010c0418edd08663b9434f90af1ca9020e001803b1db6002c6a88b390c9e1af43229031014a375c3b380831caa44140ac801100763b6c03c8001016210dc773825d0b52095c768810b1daa026e20a910a8107010c001803b1db6002c6a88b390c8a40f40008bd70315010e0048e270182030c041400b814a375c01d8edb006e01e4000804300e60ef41f58edd1dca0d1c005817b02ae0e9c2aa84371cee026c76c903d013e01e40018001033e37fc72a8bd71dc5026e1a380091c4e00fc34a86b306de15d4085400b806e00040528dd7008601cc1f58edd00763b6c1a383bd0012389c74080c5001501361e18ee480770024713803b0136375a01dc34f0012389c00180010846013c04b813500763544018804d077a0194323865d01ce0e7423380f101c9039e0008423222206f408480e7084610d492a91fc81cf108c281404d809e0004211809722220d3c63e839700be2a6201dc001024600de00480a51bae00dc021804d00763b6c21183e9032d00ee0048361090600ea026c0a51bae00dc021804d1dc63b840048e2700023b7424280e7012e10542118edb0e7a4aac1e040e7809a3b8c7708edd090a00247138e81018a02946eb8003026a048476d84230a1613cc26c8ee51a0615542b6888a806f013477183fb006d013609d80a51bae108c212804d0012389c7598ee11db611a42418ee50aa23e7c29d81df15e5013609d80a51bae013404980091c4e1094740800118f631f482c80e7026e3a5c0ae849081cf3b540528dd702763b942df804d012600247138ee108463b6c234848323ca23ea026c0091c4e02946eb813b08463b6c24184151d020314000804d012a04d407987871d2d01360048e271dc211a401f83d30006010c0268d511d662ce432386430cba0dcc07381b1105904ee09d8015134904ee9298edb086a00247138e81018a02946eb8ee10006000404b813518ba196c3378209081d03ce0048e271dc23a0406287ce814b0024713809b9d0204ec00340858012389c031c13d000d00de7708edf0012389c6a8803100060f8428580650dea191432590310d2e018c01b8edb179e026c76e4063a062142c76f8003086610dc76e8ee7090a16e41d4855b0c2e130201bcee10a1635441f080030012389c01880650c9e1af422484150c8a40f45ef8e5500f200048c384d9016200247138159014a3a5a003c0091c4e03c400380091c4e00dc00180851dc203cc1a7817100c635446808e03082a191c32e80e508ce066c0fd805507ee0e5a0cdc0091c4e00dc00180851dc203cc0b880631aa21ccc6804063800e03cc0dc8062832f0d3c3818f9880c7001c0428ee101e605c40048e27006e000c76e8197082a018c07286610d8a494c77184850a1612fa031c197082a3b7400380851dc203cc1a78063090a2694771406380c602140798007069e065c20a819b1dca06bc2dc8cf71dcd06be0428ee101e605c4001844f0d6e1b040ef84c08337119c7708509088a066a0cbcedd010a3b8407981710012389c01b80010102196435e844919c6142c74b818b8f0e3b8a0b8c3c70d0e3b72079c0851dc2) (ReplayFast.packedGroup 6 0x78478482590001015e3ca8f51050e287a026c2e10099014e15c86fc809f14b42a7404d803a49842cb839f208602f491a86ff0086062402d878f11ca22fc58389eb1b922cd2021c0a90b6900fe52b9182807b00fc01e86270b32010c202804d0c6a013c17780790bda0bec0b1824c809f166401e862700860bbc0268635080a01e4099824c809b18c42f28fc68087180c8ce403d8b3200fc2028077008600f427d86e0807b00f401f85990086083c2028709034e00f48bc850502c6058493b40438c4e139c17785e3233900fe2cc842d007a166401f89290dfa166401f86270c6a02dc922403f8bc613aa01ec599060200f401f885b04e2010c12782470116367c2e44043807e166418086270c6a2b0c3a9803d008608cc216404384e2179418086fb0b32092c179808b051901065248b5d02da249201fc03d060216643138405008218d418085e504e2381c7e38e15011600fa020c03d080a01e418082971c0e09d4893403d807a49548a984ed08c24ab4048854a807f0c042cc824b049e47b41058e7a807b0074177403b922e0e3423782e4807303742bf4037a31a054a008c39f03de165c8d8874f06b20702005c30f21210026014801503a9001e0eb8292800713443488d04800300dc74b803b082a000476d80070072002c76f84191bae2d7c63e834d009e000c0088d51077a0024713803100ca191c32e81351d020314072846710320e7201dc0030022354401c83bd0012389c01880650c9e1af4772803b1dc200dc74b84490896142c771815d00c5000601c83bd0012389c0088d510062000c03480091c4e00ec7708469000600446a8800b1dbe0d2401c8031077a3b942528eb30002190c32e836d082a106c6eb9267026a03c462e403b80720ef40088d51000e00dc74b800b1dbe000c00083e71dca3b6c59c8417001a0d248d7864f0a761af4759875704e63b547738229087639dc0af403980163b7c01c8edb0022354400183d71672034432286470a121aac04187dd1b363b8a01cc007069a3efc21c8ee3002235440058edf000631ec63e80571d0213b426d8ee507c62172008c0070002050c0088ee1000e002c76f80091c4e000c76d803f06920f4c20b846906da1abc34d84d90d2e3b940ef84c30a1204e2008c007006e3a5c005800307d62ee48c68edb1a2a10ac05a8856800f001c01b8e97007600240008c7d220a007c06a80d3046e035a003c0371d2e00ec0ac800b1dbe00247138003026a001c6a880310022441402180d51d0200e428a8ee3033a136c26640119dc2002463d8c7d0022015c7cf838e807318e4020401187ee001e09a80371d2e00ec0ac800b0012000463d8c7d021a015c86a8e81003e0044013807300da498c31287c109d600f41f780070072375a01ec0371d2e002c76f80030a2a3b8c77284db03be225201dcedd006e3a5c0008c7d1caa00ec24784891dc63b840ae85151426063c09a803d00ea08da01ec0071bad00ee01d800b1dbe3b7401e86650c9a46dc026832d1dc5013676e800b1dbe0d2c72a80530756154c4068edd00163b7c1a58e5500a601341d5403d9caa000c01e40538012389c00186a51f6e448201dce55082a002c76f80371d2e000420c84171bae3b6c5af9111026a3a040048e27018600dc74b800b1dbe00ec3328be3025e136c771815d1c1e10f4773825704ba3b541168ed0807700247138edd006e3a5c001912109123b845dc8d51033a00c403281990c8900de0018001006e02142878dd7012e3b6c04d84151d3204d40b9867d00a602146eb80971db6000404d8415009e026401d834d07321ea44f2409b810a375c04b8edb007600dc2878003013e014c4dc8ee704ae097476a8ed101361eb42db8135089a45cc0b94053807602146eb8edd00a646340ce405380163b7c1a5906520a200247138003074a014c5958d50813f00dc28780091c4e000c33e80b2813702146eb80971db6013c0008c7b18fa098c12e8ed91da2442c1168427150609fa04bc0851bae00dc287800b1dbe000c20b80d11aa202d41b084490d7219fc0b9813514f100ee01b850f00163b7c0048e2700060ef404d8edd00763b6c01f8349082e03442248d510d6e0fac34c90b11dc100ee04d8edd077a02146eb80370a1e0024713800107ce0fa47708d51007605fc04b409b877a02146eb80370a1e002c76f800300020d2c0528edb013e3b8424283a50d4a414433f86b70136326a052c00b1dbe0d2c01b850f0006105c06884491aa21adc02990510749027e1de80851bae00dc287800300020fb407c867d0d6e026c0b94097826a3a62029c03709de0024242848f013e3b82026c5551dc900ee01886d720ce2e8a01bc0371dc201341de8ee3007600dc7708053009b0294773804d1db200dc7708ee30012389c00080971aa200c436b864b18e619fc6cf8511023d025e0048e271dc602947738001009a3b646398d9f1d0204dc06281611caa00dc77080030a221f3c0838edb012e3b72052c04d04c63b6204dc13503223a6204bc3e91945013601b8ee100023b8c0428dd700ea339c773804d012e3b740058edf06963b942dc90d720a21adc3864097800201d40b1807f887202c2026cee1077a0f4c01dc3c71db6328c76e403780763b8c01b8edd00fe013476d407f9dc6000401d80371dba048c1e58d508077000c0048e271dc6)) (q (ReplayFast.packedGroup 6 0x3e60568b7681ef02b41708a2e809f0dfc02740f5828a02dc888855081e71674766403b86e2242c1c680110eda00ec41d84d481e303d45a480f314de03c45278ade81eb077c606861681e70b845a488d3112e129c58840f181e200744e540f1912e372458840e981d2087410f8c9881d3317c10d8c6081cf06a407d40e58faa0a9c793409f818a369c256809f0aea2dda06ac1df01b9032e2dc85bf1e49002e06c800a815f088c20c8592808f0b743d5404397da16f45ff400f80da003c65240218042010c821830b0b82011c30880ae8087008413c80ca804309e42e685cb0c56010c036401f8042007c06a40e3805638b47d840d7a31a0b6c03940d58056481407b40d3948e2d6490c8922819f2fbc5f88634816705747e940ad91a6125442980d3016606b406781df015a0b5c23d8483201e21ec2fa85f908ba083430b860925121f944e181bf1d7a03d2069cad3019f033c00e884710a6077c29e40cf819e2102068c01d014d033e42981df22e20d8415a82d6815f075416e86e6815b2b4c1c382d6815739ac6c281151d4d027669c883a80eb077c06c80c5003a001c06f809d01b6038c055807516d605443ce83030c1a418c511407580ea2ddc2ba8b21018a02b45a684a3015d02b65bb857500ea065406887c108b6074a055c19501b2031400e800701be01d406d81df01c62ddc04e800d015a040c08980cf0aea02ac51e80d30f8236c426285eb0bf211741c480d516e9034e5bb857516422d34057c0d3132e02ba069c0d31699033e06280d9003a001c06d80df013a077c0568113020601d40718b31019e2d6406b909323f22d1206bcb5916ee2cc43058b6b0a460074003836101ad02ae16e80aa81af144c2a0848b0535033e03a8195001a1f046d884c5030a17ac2fc845d07122dd406a8a46815b065403a80e31232003405680cf169a1f046d884c502fa06142f585f10bea17e422e838916ea1d2c51e80d583b23c3416a40cf9642031425180cf2126034e8fc8b3a819f06545b58381015f111455b40ad832a01d40718b77123203142ba8b310c1602bc16e80d316b2462c25180ad019e2d141c085031556407a069cb79032a01d45bb8919018a003406887c11b6213140be8ab70bd617c42fa845d08b60e248fe8b750e962d140ec83fd191634cc72b83e91439033e5ac8b31212602b45a240af832a038c062800d16ee2cc430580af0f8236c40be85eb0be2117422f838910460912057cb3116b202b45a29093132e2b2a056c4a309e23dfc7f184dd092502ae00e818500a2189c0d1409d818a007400380df00ea246406d80d9023a043c08d81df01c62ddc0ca816701aa0314057809d090634d473181eb01a502760ca8b77001a02b403783ed07d602ac84981d909fa027473885591cb502b63ce819516ee02b484984fd013a34da056cf1705ba00341f3837707020e2469885590f0234a40ec81e303ce38f410980ac815f06545bb8167003a033c0a8814f0f3a18b406b80af08e60e0488880a3016e0434012882f06cd02be24090930bd617d42fc845f0e9642a404e80af1ae616cc23282bb1dd9035e006806f07da0fac0559093004a0764854810d013a02bc77b40cf82ce1d0c06b80cf029d038e3e1891281af2ddc6b882bb1aae11f42ab855908ba36543b18d8681ab00343e08db10712131422f8de703be07645bb845301a734d472c83e90ab239ba068c19502d601d2062c149115e228c2c08b7681871bc42a040b581be4712002c005090502ce66881aa809b013425840a9803e03a2053c9bf13cd029601481c8813f1c8c257409b85c22a4c0ef822a81330b7477a405b8b2e152402d4097936e29ac17089ce812b06c448740918122077c4a78a0481230b8450a408b977633f41e28cf48107077c003807501062dda042c837125a037c4a9408381be052203ac1df13a901a60ef8b7680cb2afc90c406381b6243202bc8e9099222fa02ac41508e1014e2cb8548809b00f4440403f89961882008c03f00220e7c28f8063246a14ac72483e7009a17ac0f0856e809b00fc026839f0a3613e42e983b51d050046821804d0b2e004402a80570bfe34f43138053051e3e24031c04d007e165c28d84f90e11015e02b82e100b5015e02b804d0022250c2cb879280af013401f8075259e053a02ac45b20f10136026803f0a35014e00e82fe809b165c2e2839f04f610f42da923503c207b402680a71155013602680a90a0d013651b8e0880230b84026805b034a0ac400887f2809b013491a859700a611dc0e283910129014e026803f0a36165c91a842d086a1c22026c03f0a3644fc2cb85ff009a18b4029842d23da0d3c1ad84350a8a0154734870880a7165c152404d807e146c2cb85ff1a7a0a94201403f8b2e018c2e680bd009a1454170801d03da09e447f81ef04222b0c120803f00a606948f6403f8b2e171401f84371c4100fe02681cb0b2e49fc03280630a2a1ffc2cb85cd009a07b40f78211158608a447f8279003a019405e8057062200fc2cb85cd04f2342a02bc065009a018c2cb85cd03da07bc10881e104f208a42e2849505c217fc494817d1c16314402d843b0b5a1a2c25d8eef0c0a186402b8b7718e62cfa032c59700c6173428a804d227e454c0f6800d00f201d47ad8f511d16090c26d87b280c701342cb851710f2173403b800d03da) (q (ReplayFast.packedGroup 6 0x32e405b8dd9182a019c6308bd100622fb465880e5139a03ec04989bc816f000c27b8cb90bfe180431783bd07960e5465d80838dbe2d92003c003016e07742f28631017a03040638217000e304415082f4800f085c03b80cf000e17fc2fe86010c06031403a8be9202a012c07e8c3b019a0454602400783be180c2ff85fd000e18040d88b6b0b7e0aec04180e70189033e0018cc518de086465540c781820b7406080bd000602dc0ee85ff0c6217f4300862f0c060a8415d80cf000e24640ef80c70106031412780e70b7e03545238be918d20c8c46081471875039e001860117da303c4608147022a311206acc430c9e1af41f18ecb0e75033e0018cc504aa33a2063c5ff0bfa077c6bc40c1817a000c0ff40bd83ba078c66d85fd03be04da05bc0b703c62e8205bc003173a0a8412a8ba48117077c5b54077800603a45e88bc704322f32035c00303f101a6376870a80ab15645bb401597ee15645f54003800617f430080b7002a026c03b805500d610ec64880d517510056035800300aa2b9400a8eb680ab022c03b80b7000617fc2f085dd0bfa15bc0ca827100d22eb40f780c700a9022e05b808a80ef02dc03b406b816e01ac045c1e903ce2e82035c0bd000617fc2fe862f018207cc035889d032a336a035c0bd0116000c04d85ff0bfa01ac0ca86ed04e22ddc2c2896c80d701ac060c0c1016e077c5dd40c1817a02dc00185fd0c5e2ddc0608177023d02f62f085dd0ad602f446440c1816e000c2ff85fd0c02030205ec62f000602dc2ff85fd0c0207a40f08bbf17762e440ef80bd16ca03061ca8363175102f60ef80b700062f2c5d885ff0bfa1b7c8bd8ba9173214ec2c68b66816f02dc001862f179602f40678b64817b17fc3008003072a030205bc003013617f430080bd19fa0f3c05b40bd8c02000c04d85fd07ca0f442698cf88117000c04d85ff0bc217743008603042e02f400481ef15de078457e83b7011503561ec84d317690306001809b0bfa180424c84d319e20f74682408b811603043eb8bac81830f0c1e88ba8817b02f406082170006026c06386dd0006026c2fe86010dbe03ba063c0030c5e34840638bcb019f1b7c21440c783e6333c0f9800301360f2466d40c18006026c2ff86010c5e03045ed839516ca10b45ee834f07960e6c0248b808183000c04d83d517c102f603d8003013617fc300862f00d202f402a8b65072a03041ea83e3175103062ff8601000618bc03d8069017a01545b28395013607cc1ea8ccc80ab026c2ff86010c5e0f541f18cef00aa2eb205ec06900f6000c04d85ff0bfa18043178cfd16ca0e5467a83d3016f134c68240698006026c1d0806900c20f4440e406980d201de5dd806b83e6336a034c00300bb0f2404d4055872a01743ec8049096d000e02a8003001a336a02ac00300ee00340f38c9304b232aa012d0630121000e2fe86010c0602f406781e703e6000c02a802501f603545f58be7170a045409c82b704be2fca012c0cf03e6079c0128b95017a2e3400180550bc217742f286310bfa18043018d3f02a6273403580b7170e045c5da84d10a3601a42b58ce705a901a62fe8cbd00d22eb2012c135017a033c0f681e7077a18c43008603018230ec61e8d3f00d6300c61281a902a6009406340698ab201a2063c0c71bb21914337812d05d609640738c40818302f43188151017a033c001811503da079c1de806b180a3764322866f180e04d431886010c0606a40a98c01004a030409682eb04b2302c073c22d042501ae31886010c06181a02ac6310c0218bc3018c55177604ec08d8c1f01ce0b0a001c1f303da17f430183bd0bfe18c4300862f117e04640908c551776000c03585090c9e1af4081813501f60154161851f1042125491084508207000c28491cc819f02f42fe8cdb0246040c5d08c490c62180431786030262046c06780e7819a039a091c5fd19b617842ee81e90002048c66785590ade01a2091c5fd0c020fac4ab8cd6823317f4081c1df117d02f62f085dd017a040c66d8123016204642a983b1199e15bc46481e103d210dc6328ba10e4e334a08cc0bd020617f40918cdb03be02c445f83bd16ee04cc00081e103d231945d0811904f2063c2848142823317fc31885df0bfa1804317860300ea24640678ca716ae03ec5ea8c2f182604d460a81190c8a19bc88a8178826715642ab8ccf08763372091c5dd0bca056c0ac82ce8207079c19d8123017a17742f288850206056c16a412383ce04f42f085dd024615bc1d88e0a824717f40568b7703ce04f40be8509117e07cc0f683bd026605140a18b950ab2155c0918bbf1d0616ca0a2cc5b0ab2155c635814518e1050e621864f0d7a050a0a2c43b0b69050e2fe8b770bfe180c22785b70aea001c48c8dc9164104ce1de8121177604cc01985b70d4d04f619d80bd0bba17943548cf305a9000e2fe8601000504c60988c12827704540f98bba827317f43008603183e03545f241378b5e235466e41338bfa16bc46a8d0e82632e8408a8c48825f18341514123975a10ec5df412198de07b466d411f972a2eb42ae8bbe82272f641c681cb03763e1438a410f85060a7c83180d9035a16445bb91c3247e167458f410d8f5223644588b768217024448680631fee2cda031c063012d042650b81b11305041e92683ee8207462c34f410185c2) (ReplayFast.packedGroup 6 0xf6000801f242217dc527803d01e200743148381003e03fc03680890f6a10c403d8045009a26d2022c041117e011402487db0f0a034a024c9690fbe256a022ca3314be28e201eca4f003a18a41c0801f01fe01b485f803d098a02240208043806a24b404b80a7130a2a5c46d4035949e42fc26283812126036424a845b008600d45238abf01a5010e4b489391562233201aca4f1de21f6c51e91eb0fe500ce06c9087144602444f68aa5126900be00089d912e22dac5a68a3d152e244c8438a0b142d007e52780ad0b3a2dbc0568a4f003e03642d0802f204600744f5402f803a0a8c4f5402d825e029a00fc5a1149e02b42ce85990c660e0424085eb0bea17e45b7801f0b4a404446a401f96fa271c1008fc71ad9006605085af008a1b5400e81eb075e007c095896b0fea49dc2d8831f086e022405f40158f1a3afa009c57d013500361b08365056a026a003c4430135000e2fb84c5056500060098015001a125431885fd0c02180c00080fb12920fbc00183b112ae382c3484003802a003424a80130c0200041f78603139a17f416f86908003001c0098001000617f4300862f0b920034452804315da125434885171b5601c400a807f07dd0056003801300020fa446480030c5e171c00685fd0c02229440d806903d6032c66d4013802a000400385e10bba004c00c81eb0ad5005604d800d002a333c1e68cda802b026c0068083199a0f6466d401380022324001862f0b8e17fc2fe81951a1e095c662400d801a004c00a88f28033020c04d8001000618bc2e485ff0bfa18040ca90b91a1e331467a84290b7a0b3200ac0010006001c1f58cbb04ae33fa009c0010006341c12b8cc0801b00341d080011192001c0f5806902010036000800319ba095c6584001800e00040f88013000e0034001862f0b9a00542ff85fd000217841f685dd07d623b403a8cc503d600ba006c015002602b400380030bfe18c42fe86010c5e180c00c802d001a0fa46378cf508d226c457981b10d22254c03885171b560302006c015005a108400c8013015a001c00185ff0c6217f4300862f0c0622fc06e8691023a12744d88af300e231bc0068c55036205f40608084805b341400cc0150032000400185ff0bc217742fe862f0b9a00b42b78074805b07ac0034019802a004c056800707d2006401980030c5e17342fe860108d200b458185bf18c100ce001862f0b9a02b465c85bf13a500b62ff85fd0c0211a429d8af28033000c31785cd0bfe17f4660803318d9005600980ad0002001c00185ff0bfa18bc00c81eb002a33046368d05005a0fa42e6803399e216fc29d8b6a805b323c68285e10bba17f467c856f00a90056000800703d6000c00a802f1989005630085fd09a2000400c8007002600543018601017603ec019802d0a350056003800103d6004c05685e10bba18c42fe862f05862fe41f583ed11da00545bb4019892a004c00380030c6217f4300862f0c0600d4127801901f6054c038869105a605f403b8d9f0a2d006631780030c6200d412785fd0c02006416940358bfa02b445f85ff0c0200d4024806100ce2fa429d818680cf001c24a80130bfa180430180fb097a02ec01685190d2101860038495002618c4300862f0c060b0c25e80bb18aa045c60f4035892a004c31885fd0c0218bc3018035058612f44ab4049800e125400986010c062fd425e80bb189e045c60c4035800e00040f58495002602b400185ff0bc217742fe86010c5e180c1f485cd0ade027c5bb851f097a005200cc00317d22fb410f80188027004c04d80ad0002001c00185ff0c6217f4300862f0c0607c48c68037049e037405e803917d22fb410f81eb006a0b0c14a82bc802702b40008007000618c42fe86010c5e180c05c81f11f7a01cc8c680130092093c01a8085041e01da01ac62f000618c412785ff0bfa0b0c5f48bed17ea006429d821f12e100ce0038bb9000e059c03080030bfe17842ee85fd0c5e0fac2e688ed00ea0494062402d8002001c2ee85e50502199a006cd091a0a33f42428420800317f4300800109a2335c2fe86010d21000600385ff0c02000404d8cdb07aa0f2466692a5199d000666d8003196200b400385ff0bfa16fc00683ed199a094c00081e518ca14ec045400d801a001c28f8517017202ca003c007005b000c43b4007810200b42df8007005f094c649402d8006001c0fe8081000e01ac063802f04a600b2018c0ad148d00b661e802d00ce191481e825518fe17f430180a7056e301c08a8649020a032414f402d8bfe1804301802d006200d40198beb1906316c07e80fb01ca3c041d9402f8006001c0fc80cd000e17fc30080cf192600bc10b80e503be274c5f5402f800e033c64980c700d6180430181df13a62fac07d8135028e2f24017909b1829033e1298080819b000c00381fc818f02040038253172903066cf824680d7001c00181f9077a17fc300806b01822ea4577834d175a0f245dd40c180d60f545dd406b907e001c03540838c0217fc1ca862f010502f6300860301f502060018b9d000e31dc04085fd016f02b445f4081816e191c82d8003196202045f68111181e0adc12f8cb48103000c2ff86010c06273407d8135017a2f4401789f5010232e420a89bc817b180430180fb000606840a380cd188a045460740b7800617fc300860309ee)))) (q (q (ReplayFast.packedGroup 6 0x1640298d5924be493402183f309a500fe00487af002e0c0c0228153008e060c01f404786060bd42fc8e0b020603c2022c0090f5e005c0468087008a040c08080b0808b016407880ff01c500fe0818a5680670c0c1448d6b039a02a407180ff021203c408381631c160b9c3db4009806600240158092806f0c0c17b816318a100ae04e84450115003e1818044800300dc00e8061006e000400e802b022a0b74010803f047616bc7228cdf001d00fe938801d022a0a8c8438081106a0352000c001008d00ae01b8099062e00740308115210e0242000c01d006e018401b802b04de09e40008115210e00fc498905e807f02b48ed896f010100ae28d801d006e0b7419a80010056077430891bb046d00e6030806303620462015c115018a4acc8438074800309bc00e8037016e00fc07d805d022e00ac01c800124e201ba01cc03701d500ae07c802b00261fcc1c1843118724162000c117006e02dc01f80fb00ba00e400087fd24e2020a01cc26f01ea00dc00e869d019a00e2000c26f01f6045c01f80f5006e09e400e805d04ca045403385af0476026c00080af0546087401c4117806e007405b803f01f6017407c8279022a1674033823b0a5249c4030908700ee020c2c780b480df02ac03787fd0101017607c8279003a04542358013014e421c02e402b84f2007405381150056421c03f40fb806e09e42d7823b05ba3d7a04dc5ef0f42337a02ed27100fd00fe01b826f04f2007407c8061015a018c852809c806f00fc174805d030a0c248988037042208da02ec03f1a46363c174801d022a03ec721809b1c72279402e8e3a822b045c08a801d08ad045606c81148233019c03191430121045e06c8d23016e045400e80da822b061462340db80c2036c038411181ae0242087c0d900aa11f2086c08b09e2023a04dc3d5013503c627380f0821713a4078410989d603c2083c40901e1041620380f0820713e4078410189f603c207fc46101e103f631380f0819f3fc4067403b85c200ea010c01d0041016e170805a8047008c04d40ef921603e2076cb6d016d03ae00e806081d30d9404d40e7817e06c44a340e58882026a02bc4951fd2015a06ec4591f1e024a06bc4d7016d01960b68064815b02b45b74019815a0062016c0ad00590356056810881a702b408740cf815a0432066c0ad10c100e60568038808302b402040cb815a076a064c0ad23dd031e0568d6c818b02b43b240c1815a205205fc0ad133d02f6056890c817702b449140b9815a2612059c0ad136102ae0568952814b02b44bd40a1815a25a204fc0ad149102760568b7e812702b45624091815a289a047c0ad1669022e0568b5c810b02b45834083815a27ea040c0ad126901fe0568a2280ef02b45004075815a1dfa039c0ad11bd01c6056892480df02b4496406d815a236a035c0ad120901a605688fc80cf02b45be401b815a006c58b8b6e80c702b44be4061815a27aa02cd25501e1015622d80f0809b01341934053986203c2026c31306f10126024862b061209bc12390a3049e02346e087af009a035c15f82af03ee1f1c31385f10666059432b8775020d0136024862b061209bc12390a3173e094c5cb40498c560c2402481ef03ca1c4c0f88343067a26a417185671ced01261088049174e09bc12a8b9e80930ccc0ba833103c608cc8368b9e808b18a43e940438e560fc404d403d85c202b4519400b8016421a000c0011f2100d600089ac80670004557402f800224a2015c00122e9007e0008634803327ac1418a268013000450540059ac63a7408a8e5e800702b41c0801f01fe293c00e80090006006427e8351000a0b7466c806c800b00740048003149e00641a884fd117e0e04020818d000a120c70f84950a26018a002c01d0012000c527801900820e0400f8431007a22fc0258005092a0d4400e85130215006600e800900061ed452788bf007a0e0400f80ff0c4e424c372806d051601040c680190bd2184447089eb005620ec01a402b8702424c22d802b217e12540178d6f06ba13bc37f8215013a23546dd8e7f1d4a3a7467582ed1ffa0242017c38101fe0074483882700de012c3f785af11aa3a5475880ab0a762dba015cfed1861006600e800900060e0400f80ff212600f400c8c3f10fa000400e862700da1b940258c311576080c7f6926e8033007400480030702007c07f862700da293c020909300321fbc49d89c918610066527801d00850026000801f149e0e0407f8987005a00641c2803d0012189c849845b0dca0dd40758fc1005630c41ae853103b23fb437f86771ede0b2a004ca4f0702007c07f8987005a00648df8053003a26d401e84fd06a23f3c1f9802f20363c1c7ad8f430e5214ec76281ef00123782017c1f31ede48dc2d28413075e076a016c01d05ba01b431384fd06a2336200cc001149e261c45f803d0702007c07f801d0032189c849845b05563e4c06c80eb014a1e4c015835d005e14cc050803311aa070c4f187491e3d00664c38a4f007a0e0400f80ff09fa0d440228049011e01347e080190906120402c85eb0be217d40ec850d0ad6211200cc987149e13f41a8801d003e0114024804d011e0e0407f80d901d605343c9802b1c52179c5b786e7024e00b40f980190efa3432026c01f149e0ebc13e85af11aa05340764049803e21f2022c09310f9) (ReplayFast.packedGroup 5 0x3f94034404380864a9c031806701d6002c056809301d205ba01ec03d00d1010e00580510125002e032801d00c20004005804d008501a6000809e80cb007405b800b015a018403180db23b5002e075800d053202b4048801900161d540314051800e0272024c10f210d010e0888070807b0074019c071006302dc0b487db16da029a016c25b24d9009603180ad036203aa000c001018200b2010c05500b9002600e8061001201c4010808500620384866808a80430024042803100d603840444009806600240488f110066009413786eb0f5e0084024829900a100860128021019e019a019c025000200cc01085b7002e20d401085b7007308ec0654033801a01b405b8b5520c601da010c02105ba0092018c00100490086012802101390096012803301a200c401c802500660324843804d00fd00c60128039006602ec06880a501da00c2019c085006600e4042803d01d601c47748090807b00e4038803d012600740268043015a018404a80628087007401c8085009a216404780610932375201ec0850072010a019c03900e600cc01e404380e2010c0488ee901d5010e04f804d00c609ac3f68201051e4a6487940398086027c042806500c643cc189803912ca024201cc09f00ca018c033826b05d6450c0d6801d00c200e403c80ac80cb0134048801d01060182021c09d004b021400e802500c100ce8aa80b6804b010c00e8025017203dc03a803c804b021400e806100ca00944e2809306d223fc0564025803a01940348081012e0094019408186060232012c08100220092040c0ad016e037c8ed40338066418c040409786c206b490e806d815a06c4031406980c6142400b836100d206b40d8921d015901a600c829c80cb4a9c034806d06c2018c00e809700c20194038406d80d200440568369254e007405b845700da004405691cb0546125441e80e680db02fc036912702d2480a04bc01d012e02f405092a323d202b40d6921c80d34a9c00e80ab00d203b4059408d8c522b0c006406581c20192044c6912395021e1fd810881071ff405b4079840a28a406987f701f101d66e480b680df13bc029405d82122694078404d8012027c0388301016e05a4026405981761e7c0184047a1ee019a022c26b00c5010e05a80b6801b00240068088807f01e40844035814605f48b4400d803a018405680330362006c04980671ab6021400680c280670024031401f80aa014c084847b0206140a00dc0090035005e0048088801f0c0c8008fdb1c29002631483030012168400f4009801e0024056828f05f2019c10085252246024a004c0090f5e005c1818035006601140aa803f0216)) (q (ReplayFast.packedGroup 4 0x1c02a908d051602dc00a800d002616741c6846f000600048c68937009638b43a080230626011402c400d81fa002c004800106222c62003c00d011e002c004801909de04340498011013a39cc003401981ba019a006c013001a018a009c00b00760022006c00d0026006c01880ba8027002c0048013003206b449380f91696019a009c0090006002c00980ee803309ac0058009044e01ec079400d80160024048800d00220304047810d00b611640948070801b0244005800900c2418c0d6813f0071002e0058093003200ac00c808b001a01c40008009011e010c034802500c60134048907700aa00b423d806f00ad00b60048001004a018c0268091001a01c400c808b011e002c049907700aa01a494d82650b360d84016807b248a40da016c087083d009610b8025001a000400c804100e2002c0498069005a0c9a00cc00d00e2002c049804300d2002433182b502ce00640488327007a018c012807d24da0bb40a0403da54e00340388001007a018c026801d0122035c030403d801a00f200cc001009a00940568361008d0036024800d0012010c00580510116007400c8061012202b4049829f20c6036401287c11b620c3c2f8836113d2019c6e9809c80930034004804300a2022c00e8061098a0124048405180d200340488315016e) (q (ReplayFast.packedGroup 3 0x16004800b0006060402f4003803a000404f800b00060044002803300c5000e0038003001a003c04980e50115003e004800b1fae14b4010400d800a018c0458071152e0272002c0070006003c00680090016015401f805b00a6042402e810724a600a4013804f08f6084c8548633126602dc0a991671a42436409f823b018e0012007c00900aa0004017801700a600d400f81030a2a04246e2800f006d0036004800b001a3afc06c81ad05460182006c009000e015402e80038012001c005838d08de0034172811300160024237838d05ca01548468e110b3a000c0148105121605dc271400d80160024079800b0012) (ReplayFast.packedGroup 0 0x170801d016e000c0308001009a024400280db210d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33599 : (runProg 6 (evenMask 217) (s33599,get4 s33599 0) p33599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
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
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h23 h28 h30 h40 h46 h54 h58 h61 h63 h64 h76 h77 h84 h91 h104 h107 h110 h116 h117 h127 h128
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s33599 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4688,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,Z5549,Z1023,Z1023⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z6170 u77 77),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7043 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z269 u5 5) u8 8),(R Z4865 u76 76),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1235,(R Z5698 u117 117),Z1235,Z1235⟩,⟨(R Z2187 u110 110),Z6416,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3475,(R (R Z7322 u28 28) u77 77),Z3475,Z3475⟩⟩,⟨⟨(R Z492 u76 76),(R Z5023 u107 107),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u126 Z1535 126),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6664,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨(R (R Z4036 u76 76) u117 117),(R Z7641 u116 116),(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨Z798,(R Z5336 u117 117),Z798,Z798⟩,⟨Z1749,Z5954,Z1749,Z1749⟩,⟨Z2677,Z6859,Z2677,Z2677⟩,Z4424⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4745 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z5583 u63 63) u117 117) u127 127),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1956,(R Z6228 u116 116),Z1956,Z1956⟩,⟨(R Z3120 u128 128),Z7081,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z5724 u63 63) u107 107) u127 127),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2248,Z6464,Z2248,Z2248⟩,⟨Z3644,(R Z7450 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z564,(R (R (R Z5053 u63 63) u117 117) u127 127),Z564,Z564⟩,⟨Z1606,(R Z5805 u107 107),Z1606,Z1606⟩,⟨Z2507,Z6744,Z2507,Z2507⟩,⟨Z4100,(R Z7693 u28 28),Z4100,Z4100⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5372 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R Z5990 u28 28),Z1765,Z1765⟩,⟨(R u126 Z2818 126),Z6887,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4490⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4792 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1119,(R (R Z5646 u63 63) u127 127),Z1119,Z1119⟩,⟨(R u40 Z2041 40),Z6302,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3326,(R Z7134 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z387,Z4921,Z387,Z387⟩,⟨(R u91 Z1379 91),Z5750,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2267,Z6518,Z2267,Z2267⟩,⟨Z3727,(R Z7520 u116 116),Z3727,Z3727⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5257 u63 63) u127 127),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1657 u128 128),(R (R Z5831 u63 63) u127 127),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6772 u77 77),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R Z4240 u117 117),(R Z7744 u28 28),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨(R u84 Z901 84),(R Z5388 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1820,Z6028,Z1820,Z1820⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z6917 u77 77),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R (R Z4552 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z4843 u76 76),Z141,Z141⟩,⟨(R u23 (R u7 Z1148 7) 23),(R Z5674 u107 107),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R u121 Z2126 121),Z6358,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3420,(R Z7238 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z459,(R (R Z4990 u63 63) u127 127),Z459,Z459⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5768,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6572,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨(R Z3984 u76 76),(R Z7593 u28 28),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨(R u71 Z749 71),Z5290,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,Z5855,Z1712,Z1712⟩,⟨Z2652,(R Z6827 u116 116),Z2652,Z2652⟩,⟨Z4302,(R Z7796 u116 116),Z4302,Z4302⟩⟩,⟨⟨(R u84 Z997 84),(R (R Z5411 u63 63) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u40 Z1836 40),(R Z6094 u116 116),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u121 Z2951 121),Z6978,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4712 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u23 Z1038 23),(R (R Z5555 u107 107) u117 117),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨Z1908,Z6184,Z1908,Z1908⟩,⟨(R u57 Z3021 57),(R Z7056 u77 77),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z288,(R (R Z4870 u76 76) u107 107),Z288,Z288⟩,⟨(R u121 Z1268 121),(R Z5702 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,Z6424,Z2198,Z2198⟩,⟨Z3503,(R (R Z7359 u28 28) u77 77),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u27 27),Z5034,(R (R (R Z519 u3 3) u15 15) u27 27),(R (R (R Z519 u3 3) u15 15) u27 27)⟩,⟨(R u126 Z1542 126),(R Z5789 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2454,(R Z6702 u116 116),Z2454,Z2454⟩,⟨(R Z4044 u76 76),(R (R Z7650 u28 28) u116 116),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩,⟨⟨(R Z805 u76 76),Z5352,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1753,Z5964,Z1753,Z1753⟩,⟨(R Z2691 u20 20),Z6866,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z4448⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1103,Z5593,Z1103,Z1103⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6244 u77 77),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7101,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4892 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1336,Z5736,Z1336,Z1336⟩,⟨Z2252,Z6484,Z2252,Z2252⟩,⟨Z3651,(R Z7472 u116 116),Z3651,Z3651⟩⟩,⟨⟨Z609,Z5202,Z609,Z609⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z5810 u63 63) u107 107) u127 127),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2518 57),Z6751,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4116,Z7705,Z4116,Z4116⟩⟩,⟨⟨(R u65 Z856 65),Z5376,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1790 u3 3) u39 39),Z5998,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R u23 Z2832 23),(R Z6891 u28 28),(R u23 Z2832 23),(R u23 Z2832 23)⟩,Z4506⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4796 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1125,(R (R Z5652 u63 63) u127 127),Z1125,Z1125⟩,⟨(R u40 (R (R Z2052 u8 8) u39 39) 40),(R Z6310 u28 28),(R u40 (R (R Z2052 u8 8) u39 39) 40),(R u40 (R (R Z2052 u8 8) u39 39) 40)⟩,⟨Z3353,(R Z7156 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z401 1),(R Z4933 u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u91 Z1387 91),(R Z5755 u107 107),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2282,Z6532,Z2282,Z2282⟩,⟨Z3752,(R Z7530 u28 28),Z3752,Z3752⟩⟩,⟨⟨Z690,(R Z5268 u107 107),Z690,Z690⟩,⟨(R u1 Z1666 1),(R (R Z5837 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2607 u116 116),Z6789,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z4264,(R (R Z7752 u28 28) u116 116),Z4264,Z4264⟩⟩,⟨⟨(R u84 Z905 84),Z5395,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u40 Z1824 40),Z6050,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6928 u77 77),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,Z4566⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R (R (R Z4848 u63 63) u76 76) u127 127),(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨(R u23 Z1191 23),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u23 Z1191 23),(R u23 Z1191 23)⟩,⟨Z2151,Z6366,Z2151,Z2151⟩,⟨Z3427,Z7266,Z3427,Z3427⟩⟩,⟨⟨Z472,(R (R Z5001 u63 63) u127 127),Z472,Z472⟩,⟨(R u84 Z1438 84),Z5772,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2345 u77 77) u110 110),(R Z6594 u116 116),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨(R Z4002 u76 76),Z7599,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩,⟨⟨Z770,Z5296,Z770,Z770⟩,⟨Z1729,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1729,Z1729⟩,⟨(R Z2660 u116 116),Z6835,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4372,(R Z7813 u116 116),Z4372,Z4372⟩⟩,⟨⟨(R u84 Z1002 84),(R (R Z5416 u63 63) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1848,Z6114,Z1848,Z1848⟩,⟨(R u121 Z2955 121),(R Z6993 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4728 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1073 u87 87) u117 117),Z5564,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R Z1922 u117 117),Z6192,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7064 u77 77),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z292,(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),Z292,Z292⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5706 u63 63) u127 127),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2208,Z6440,Z2208,Z2208⟩,⟨Z3550,(R (R Z7395 u77 77) u116 116),Z3550,Z3550⟩⟩,⟨⟨Z548,(R Z5043 u117 117),Z548,Z548⟩,⟨Z1547,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1547,Z1547⟩,⟨(R u40 Z2472 40),Z6713,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z4068,Z7667,Z4068,Z4068⟩⟩,⟨⟨(R Z810 u76 76),Z5356,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1757,Z5974,Z1757,Z1757⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6878,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4470⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4777 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1107,(R (R Z5616 u63 63) u127 127),Z1107,Z1107⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z6256 u28 28) u77 77),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u126 Z3206 126),(R Z7118 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4896 u76 76),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1340,Z5740,Z1340,Z1340⟩,⟨Z2256,(R Z6494 u28 28),Z2256,Z2256⟩,⟨Z3670,(R Z7488 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R (R Z623 u5 5) u15 15),Z5222,(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨Z1637,(R Z5814 u107 107),Z1637,Z1637⟩,⟨(R u121 Z2547 121),Z6757,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4204,Z7729,Z4204,Z4204⟩⟩,⟨⟨Z882,Z5380,Z882,Z882⟩,⟨Z1797,Z6006,Z1797,Z1797⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6895,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,(R Z4518 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4824 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 (R u7 Z1132 7) 23),Z5661,(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R u40 (R Z2056 u8 8) 40),Z6328,(R u40 (R Z2056 u8 8) 40),(R u40 (R Z2056 u8 8) 40)⟩,⟨Z3372,(R Z7192 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z422 65),Z4941,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1391 91),(R Z5759 u107 107),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6544 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3795,(R Z7568 u28 28),Z3795,Z3795⟩⟩,⟨⟨(R (R Z701 u77 77) u110 110),Z5274,(R (R Z701 u77 77) u110 110),(R (R Z701 u77 77) u110 110)⟩,⟨(R u65 Z1694 65),(R (R Z5846 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2612 u116 116),(R Z6808 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z4276,(R (R Z7757 u28 28) u116 116),Z4276,Z4276⟩⟩,⟨⟨Z909,(R (R Z5402 u63 63) u127 127),Z909,Z909⟩,⟨Z1828,Z6058,Z1828,Z1828⟩,⟨(R u57 Z2940 57),Z6942,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4588 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4856 u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1221 84),(R Z5689 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6398,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3443,Z7275,Z3443,Z3443⟩⟩,⟨⟨Z484,Z5010,Z484,Z484⟩,⟨Z1475,Z5776,Z1475,Z1475⟩,⟨Z2402,Z6614,Z2402,Z2402⟩,⟨(R (R Z4014 u76 76) u107 107),Z7620,(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨(R (R Z779 u8 8) u15 15),Z5301,(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨Z1736,(R Z5864 u117 117),Z1736,Z1736⟩,⟨(R Z2664 u116 116),(R Z6844 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R Z4388 u107 107),(R Z7830 u116 116),(R Z4388 u107 107),(R Z4388 u107 107)⟩⟩,⟨⟨(R u84 Z1010 84),Z5522,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1866 u104 104),(R Z6132 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2959 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4739 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1077,(R (R Z5576 u63 63) u127 127),Z1077,Z1077⟩,⟨(R u40 Z1928 40),Z6202,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7072 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z296,(R Z4883 u76 76),Z296,Z296⟩,⟨Z1288,Z5714,Z1288,Z1288⟩,⟨Z2244,Z6450,Z2244,Z2244⟩,⟨Z3635,Z7417,Z3635,Z3635⟩⟩,⟨⟨Z555,Z5049,Z555,Z555⟩,⟨Z1582,(R Z5799 u107 107),Z1582,Z1582⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6732 u77 77),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z4084,(R Z7676 u116 116),Z4084,Z4084⟩⟩,⟨⟨(R u1 Z819 1),Z5363,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1761,Z5982,Z1761,Z1761⟩,⟨(R u126 Z2812 126),(R Z6883 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4480 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1112,Z5636,Z1112,Z1112⟩,⟨(R u71 Z2021 71),(R Z6292 u77 77),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3318,(R Z7129 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u91 Z1374 91),Z5745,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2260,Z6502,Z2260,Z2260⟩,⟨Z3692,Z7506,Z3692,Z3692⟩⟩,⟨⟨Z654,Z5245,Z654,Z654⟩,⟨Z1646,(R (R Z5822 u63 63) u127 127),Z1646,Z1646⟩,⟨Z2570,(R Z6762 u116 116),Z2570,Z2570⟩,⟨Z4224,(R Z7737 u28 28),Z4224,Z4224⟩⟩,⟨⟨(R u84 Z892 84),(R Z5384 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1816 u107 107),Z6020,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u40 Z2884 40),Z6900,(R u40 Z2884 40),(R u40 Z2884 40)⟩,Z4536⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4839 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u23 (R u7 Z1141 7) 23),Z5669,(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R u57 Z2095 57),Z6348,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3380,Z7223,Z3380,Z3380⟩⟩,⟨⟨Z440,Z4949,Z440,Z440⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z5764 u117 117),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨Z2295,(R Z6560 u28 28),Z2295,Z2295⟩,⟨Z3866,(R Z7588 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5281 u107 107) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1701 65),Z5850,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2623,(R Z6816 u116 116),Z2623,Z2623⟩,⟨Z4290,(R Z7765 u28 28),Z4290,Z4290⟩⟩,⟨⟨(R u91 (R u84 Z945 84) 91),Z5406,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1832,Z6068,Z1832,Z1832⟩,⟨(R u57 Z2947 57),Z6965,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4861 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1226 84),(R Z5694 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2177,Z6408,Z2177,Z2177⟩,⟨Z3469,(R (R Z7297 u28 28) u77 77),Z3469,Z3469⟩⟩,⟨⟨(R Z488 u76 76),(R Z5017 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1498 u77 77),Z5781,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2429,Z6638,Z2429,Z2429⟩,⟨(R Z4024 u76 76),Z7631,(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩,⟨⟨(R Z784 u8 8),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z784 u8 8),(R Z784 u8 8)⟩,⟨Z1741,(R Z5869 u117 117),Z1741,Z1741⟩,⟨Z2669,Z6849,Z2669,Z2669⟩,⟨Z4404,(R Z7851 u116 116),Z4404,Z4404⟩⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5530,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6154,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u121 Z2963 121),Z7031,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4664⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4692 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u23 Z1025 23),(R Z5551 u107 107),(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨Z1898,Z6174,Z1898,Z1898⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7046,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z270 u5 5) u8 8),(R Z4866 u76 76),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u57 Z1242 57),Z5699,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2188 u110 110),Z6418,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3488,(R Z7326 u77 77),Z3488,Z3488⟩⟩,⟨⟨Z493,(R (R Z5025 u107 107) u117 117),Z493,Z493⟩,⟨(R u126 Z1536 126),Z5786,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2451 u127 127),Z6672,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨(R Z4038 u76 76),(R Z7646 u28 28),(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩,⟨⟨Z799,Z5338,Z799,Z799⟩,⟨Z1750,Z5956,Z1750,Z1750⟩,⟨Z2678,(R Z6861 u116 116),Z2678,Z2678⟩,Z4428⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4746 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5584,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1957,Z6232,Z1957,Z1957⟩,⟨(R Z3121 u116 116),Z7084,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4889 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5730,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2249,Z6468,Z2249,Z2249⟩,⟨Z3645,(R (R Z7451 u28 28) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z5054,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,⟨Z1614,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1614,Z1614⟩,⟨(R u57 Z2509 57),(R Z6746 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4104,(R (R Z7695 u28 28) u116 116),Z4104,Z4104⟩⟩,⟨⟨(R u65 Z847 65),(R Z5373 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,(R Z5992 u28 28),Z1773,Z1773⟩,⟨(R Z2821 u117 117),Z6888,(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4492⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4793 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1121,(R Z5648 u117 117),Z1121,Z1121⟩,⟨(R u40 Z2042 40),Z6304,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z3327,(R (R Z7135 u28 28) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z389 1),Z4926,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1384 91),(R (R Z5751 u63 63) u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2268,Z6524,Z2268,Z2268⟩,⟨Z3729,(R Z7527 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5264 u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1658 u128 128),(R (R (R Z5834 u63 63) u117 117) u127 127),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6782,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z4244,(R Z7745 u28 28),Z4244,Z4244⟩⟩,⟨⟨(R u84 Z902 84),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1821,Z6030,Z1821,Z1821⟩,⟨Z2908,(R Z6920 u77 77),Z2908,Z2908⟩,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R Z4844 u76 76),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R u23 (R u7 Z1149 7) 23),(R Z5675 u107 107),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R u121 Z2128 121),Z6360,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3422,(R Z7253 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z461,(R Z4993 u107 107),Z461,Z461⟩,⟨(R u84 Z1431 84),Z5769,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6576,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨(R Z3988 u76 76),(R Z7594 u28 28),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5291 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1723,(R (R Z5856 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2656,Z6828,Z2656,Z2656⟩,⟨Z4304,Z7799,Z4304,Z4304⟩⟩,⟨⟨(R u84 Z998 84),(R Z5413 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u40 Z1837 40),Z6100,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u121 Z2952 121),(R Z6980 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R Z4618 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4716 u117 117),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1054,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1054,Z1054⟩,⟨Z1919,Z6186,Z1919,Z1919⟩,⟨(R u57 Z3032 57),(R (R Z7058 u28 28) u77 77),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z289,(R (R Z4871 u76 76) u107 107),Z289,Z289⟩,⟨(R u121 Z1270 121),(R Z5703 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2202,Z6426,Z2202,Z2202⟩,⟨Z3505,(R (R (R Z7360 u28 28) u77 77) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u91 Z531 91),(R Z5038 u117 117),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u126 Z1544 126),(R Z5791 u107 107),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u40 Z2459 40),(R Z6704 u116 116),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨(R (R (R Z4048 u63 63) u76 76) u127 127),(R Z7651 u28 28),(R (R (R Z4048 u63 63) u76 76) u127 127),(R (R (R Z4048 u63 63) u76 76) u127 127)⟩⟩,⟨⟨(R Z806 u76 76),Z5353,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1754,(R Z5968 u77 77),Z1754,Z1754⟩,⟨(R Z2692 u20 20),(R Z6867 u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z4452⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4768 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1104,(R (R Z5597 u63 63) u127 127),Z1104,Z1104⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6248 u77 77),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u126 Z3197 126),(R Z7108 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1337,(R (R Z5737 u63 63) u127 127),Z1337,Z1337⟩,⟨Z2253,(R Z6486 u116 116),Z2253,Z2253⟩,⟨Z3661,Z7483,Z3661,Z3661⟩⟩,⟨⟨Z618,(R Z5204 u117 117),Z618,Z618⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5811 u107 107) u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2535 121),Z6752,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R (R Z4120 u63 63) u127 127),(R Z7716 u116 116),(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨Z859,Z5377,Z859,Z859⟩,⟨(R (R Z1791 u3 3) u39 39),Z6000,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u23 Z2838 23),Z6892,(R u23 Z2838 23),(R u23 Z2838 23)⟩,(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4797 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1126,(R Z5654 u107 107),Z1126,Z1126⟩,⟨(R u40 (R (R Z2053 u8 8) u39 39) 40),(R Z6312 u28 28),(R u40 (R (R Z2053 u8 8) u39 39) 40),(R u40 (R (R Z2053 u8 8) u39 39) 40)⟩,⟨Z3355,Z7159,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z405 1),Z4934,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u91 Z1388 91),(R Z5756 u107 107),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2285,(R Z6536 u28 28),Z2285,Z2285⟩,⟨Z3753,(R Z7550 u116 116),Z3753,Z3753⟩⟩,⟨⟨Z692,Z5269,Z692,Z692⟩,⟨(R u1 Z1672 1),(R Z5839 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2608 u116 116),(R Z6791 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z4268,(R Z7753 u28 28),Z4268,Z4268⟩⟩,⟨⟨(R u84 Z906 84),(R (R Z5396 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u40 Z1825 40),Z6052,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6934,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,Z4568⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R (R Z4850 u76 76) u107 107),(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨Z1197,Z5684,Z1197,Z1197⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6374,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3428,Z7271,Z3428,Z3428⟩⟩,⟨⟨Z473,Z5002,Z473,Z473⟩,⟨Z1447,(R (R Z5773 u63 63) u127 127),Z1447,Z1447⟩,⟨(R (R Z2346 u77 77) u110 110),(R Z6596 u116 116),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨(R Z4004 u76 76),Z7606,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩,⟨⟨Z771,(R (R Z5297 u63 63) u127 127),Z771,Z771⟩,⟨Z1730,Z5860,Z1730,Z1730⟩,⟨(R Z2661 u116 116),(R Z6837 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4376,(R Z7817 u116 116),Z4376,Z4376⟩⟩,⟨⟨(R u84 Z1004 84),(R (R Z5417 u63 63) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1853,Z6118,Z1853,Z1853⟩,⟨(R u121 Z2956 121),(R Z6995 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4730 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1074 u117 117),(R (R Z5565 u63 63) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1923 u117 117),(R Z6194 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3071,(R Z7067 u77 77),Z3071,Z3071⟩⟩,⟨⟨Z293,(R Z4878 u76 76),Z293,Z293⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5707 u63 63) u127 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2212 u171 171),(R Z6442 u116 116),(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3613,(R (R Z7397 u77 77) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z550,Z5045,Z550,Z550⟩,⟨Z1553,(R Z5796 u107 107),Z1553,Z1553⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6723,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z4072,(R Z7671 u116 116),Z4072,Z4072⟩⟩,⟨⟨Z811,Z5358,Z811,Z811⟩,⟨Z1758,Z5976,Z1758,Z1758⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6879 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4474⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4779 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,(R Z5623 u107 107),Z1108,Z1108⟩,⟨(R u71 Z2016 71),(R Z6260 u77 77),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3208 126),Z7122,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1368 91),Z5741,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2257,(R Z6496 u28 28),Z2257,Z2257⟩,⟨Z3689,(R Z7491 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z5227,(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1638,(R (R (R Z5815 u63 63) u107 107) u127 127),Z1638,Z1638⟩,⟨(R u121 Z2548 121),Z6758,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4208,(R Z7730 u116 116),Z4208,Z4208⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5381 u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1813 u107 107),Z6008,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6897,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,Z4524⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4836 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 (R u7 Z1135 7) 23),(R (R Z5662 u63 63) u127 127),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨Z2083,Z6340,Z2083,Z2083⟩,⟨Z3373,Z7198,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z427 65),Z4946,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1392 91),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6546 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3799,Z7572,Z3799,Z3799⟩⟩,⟨⟨(R (R Z702 u77 77) u110 110),Z5275,(R (R Z702 u77 77) u110 110),(R (R Z702 u77 77) u110 110)⟩,⟨(R u65 Z1695 65),(R Z5847 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z6811,Z2613,Z2613⟩,⟨Z4284,(R Z7758 u28 28),Z4284,Z4284⟩⟩,⟨⟨Z910,Z5403,Z910,Z910⟩,⟨(R u40 Z1829 40),Z6060,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u57 Z2941 57),Z6955,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4857 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1223,Z5691,Z1223,Z1223⟩,⟨Z2164,Z6400,Z2164,Z2164⟩,⟨Z3445,(R Z7276 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z485,(R Z5012 u107 107),Z485,Z485⟩,⟨Z1495,Z5777,Z1495,Z1495⟩,⟨(R (R Z2423 u15 15) u39 39),Z6620,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨(R (R Z4016 u76 76) u107 107),(R Z7621 u116 116),(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨(R (R Z780 u8 8) u15 15),(R (R Z5302 u63 63) u127 127),(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨Z1738,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1738,Z1738⟩,⟨Z2665,(R Z6845 u28 28),Z2665,Z2665⟩,⟨Z4392,Z7831,Z4392,Z4392⟩⟩,⟨⟨(R u84 Z1013 84),Z5524,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6134,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2960 121),(R Z7000 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4740 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1079,(R (R Z5580 u63 63) u127 127),Z1079,Z1079⟩,⟨Z1931,Z6212,Z1931,Z1931⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7076,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z297,(R Z4884 u76 76),Z297,Z297⟩,⟨Z1296,Z5715,Z1296,Z1296⟩,⟨Z2245,Z6452,Z2245,Z2245⟩,⟨Z3637,Z7428,Z3637,Z3637⟩⟩,⟨⟨Z557,(R (R Z5050 u63 63) u127 127),Z557,Z557⟩,⟨(R u91 Z1585 91),(R Z5800 u107 107),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6737,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨(R Z4088 u107 107),Z7677,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩,⟨⟨(R u1 Z821 1),(R Z5364 u107 107),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1762,Z5984,Z1762,Z1762⟩,⟨(R u126 Z2813 126),Z6884,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4482⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4787 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,(R (R Z5637 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u71 Z2022 71),Z6294,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3319,(R Z7130 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z366 71),(R Z4901 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1375 91),(R (R Z5746 u63 63) u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2261,Z6506,Z2261,Z2261⟩,⟨Z3694,Z7508,Z3694,Z3694⟩⟩,⟨⟨Z657,(R (R Z5246 u63 63) u127 127),Z657,Z657⟩,⟨Z1649,Z5826,Z1649,Z1649⟩,⟨Z2576,(R Z6766 u77 77),Z2576,Z2576⟩,⟨Z4228,(R Z7738 u28 28),Z4228,Z4228⟩⟩,⟨⟨(R u84 Z894 84),(R Z5385 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1817 u107 107),(R Z6022 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2885,(R Z6907 u28 28),Z2885,Z2885⟩,(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4840 u76 76) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u23 (R u7 Z1143 7) 23),Z5670,(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R u121 Z2115 121),Z6350,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3412,Z7224,Z3412,Z3412⟩⟩,⟨⟨Z452,Z4950,Z452,Z452⟩,⟨(R u91 Z1424 91),Z5765,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2310,(R (R Z6562 u28 28) u116 116),Z2310,Z2310⟩,⟨Z3868,(R Z7589 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u71 Z739 71),(R Z5283 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1703 65),(R (R Z5851 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2630,Z6822,Z2630,Z2630⟩,⟨Z4292,(R (R Z7766 u28 28) u116 116),Z4292,Z4292⟩⟩,⟨⟨(R u84 Z947 84),(R (R Z5407 u63 63) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1833,Z6070,Z1833,Z1833⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6972 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨Z247,(R Z4862 u76 76),Z247,Z247⟩,⟨(R u84 Z1227 84),Z5695,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2183 u110 110),(R Z6410 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3470,(R Z7301 u77 77),Z3470,Z3470⟩⟩,⟨⟨(R Z489 u76 76),Z5018,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1499 u77 77),(R (R Z5782 u63 63) u127 127),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2431,Z6644,Z2431,Z2431⟩,⟨(R Z4028 u76 76),(R Z7633 u28 28),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩,⟨⟨Z787,Z5310,Z787,Z787⟩,⟨Z1743,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1743,Z1743⟩,⟨Z2671,Z6850,Z2671,Z2671⟩,⟨(R Z4408 u117 117),(R Z7852 u116 116),(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5540,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1871,(R Z6162 u116 116),Z1871,Z1871⟩,⟨(R u121 Z2964 121),(R Z7034 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4696 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1032,(R Z5552 u107 107),Z1032,Z1032⟩,⟨Z1899,Z6178,Z1899,Z1899⟩,⟨Z3018,Z7047,Z3018,Z3018⟩⟩,⟨⟨(R (R Z271 u5 5) u8 8),(R (R (R Z4867 u63 63) u76 76) u127 127),(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨(R u57 Z1244 57),Z5700,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2194,Z6420,Z2194,Z2194⟩,⟨Z3491,(R Z7337 u77 77),Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z514 u3 3) u15 15) u27 27),(R Z5027 u107 107),(R (R (R Z514 u3 3) u15 15) u27 27),(R (R (R Z514 u3 3) u15 15) u27 27)⟩,⟨(R u126 Z1539 126),(R (R Z5787 u63 63) u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6694 u116 116),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨(R Z4040 u76 76),(R Z7648 u28 28),(R Z4040 u76 76),(R Z4040 u76 76)⟩⟩,⟨⟨Z800,Z5350,Z800,Z800⟩,⟨Z1751,Z5958,Z1751,Z1751⟩,⟨Z2680,Z6862,Z2680,Z2680⟩,Z4432⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4748 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5585 u63 63) u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1960,(R Z6234 u77 77),Z1960,Z1960⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7085 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4890 u76 76) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1322,(R (R Z5731 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2250,Z6470,Z2250,Z2250⟩,⟨Z3647,Z7460,Z3647,Z3647⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R (R Z5056 u63 63) u127 127),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5807 u107 107) u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2512 57),(R Z6748 u77 77),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z4108 u117 117),(R Z7696 u28 28),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨(R u65 Z849 65),Z5374,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1787 u3 3) u39 39),Z5994,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2825,Z6889,Z2825,Z2825⟩,Z4496⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4794 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1123,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1123,Z1123⟩,⟨(R u40 Z2044 40),Z6306,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z3351,(R Z7136 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z392 1),Z4927,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1385 91),(R (R Z5752 u63 63) u127 127),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2279,(R Z6526 u116 116),Z2279,Z2279⟩,⟨Z3732,(R Z7528 u28 28),Z3732,Z3732⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5266,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1659,Z5835,Z1659,Z1659⟩,⟨Z2596,(R Z6783 u28 28),Z2596,Z2596⟩,⟨Z4248,(R (R Z7746 u28 28) u116 116),Z4248,Z4248⟩⟩,⟨⟨(R u84 Z903 84),Z5391,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1822,Z6032,Z1822,Z1822⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R Z6922 u28 28) u77 77),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,(R Z4556 u107 107)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R Z4846 u76 76),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨Z1182,(R (R Z5676 u107 107) u117 117),Z1182,Z1182⟩,⟨(R Z2131 u107 107),(R Z6362 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3424,(R Z7254 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z462,Z4997,Z462,Z462⟩,⟨Z1433,(R Z5770 u117 117),Z1433,Z1433⟩,⟨Z2332,Z6580,Z2332,Z2332⟩,⟨(R Z3996 u76 76),(R (R Z7595 u28 28) u116 116),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩,⟨⟨(R Z754 u77 77),(R Z5294 u117 117),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1724,(R Z5857 u117 117),Z1724,Z1724⟩,⟨Z2657,Z6831,Z2657,Z2657⟩,⟨Z4308,(R Z7801 u116 116),Z4308,Z4308⟩⟩,⟨⟨(R u84 Z999 84),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1838,Z6102,Z1838,Z1838⟩,⟨(R u121 Z2953 121),Z6988,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4620 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1070 u87 87),Z5561,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z1920 u117 117),Z6188,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z3046 121),(R Z7061 u77 77),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z290,(R (R Z4873 u76 76) u107 107),Z290,Z290⟩,⟨(R u121 Z1271 121),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2204,Z6428,Z2204,Z2204⟩,⟨Z3546,(R (R Z7381 u77 77) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5040,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1545 126),(R (R Z5792 u107 107) u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2461,Z6708,Z2461,Z2461⟩,⟨Z4056,Z7654,Z4056,Z4056⟩⟩,⟨⟨(R Z807 u76 76),(R Z5354 u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1755,Z5970,Z1755,Z1755⟩,⟨Z2735,Z6868,Z2735,Z2735⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨Z35,(R Z4774 u76 76),Z35,Z35⟩,⟨Z1105,(R (R Z5607 u63 63) u127 127),Z1105,Z1105⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6252 u77 77),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u126 Z3199 126),Z7112,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4894 u76 76) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1338,Z5738,Z1338,Z1338⟩,⟨Z2254,(R Z6488 u116 116),Z2254,Z2254⟩,⟨Z3663,(R Z7486 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z5206,(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1634,(R (R Z5812 u107 107) u117 117),Z1634,Z1634⟩,⟨(R u121 Z2541 121),Z6753,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4192,Z7727,Z4192,Z4192⟩⟩,⟨⟨Z864,(R Z5378 u117 117),Z864,Z864⟩,⟨Z1792,Z6002,Z1792,Z1792⟩,⟨Z2857,Z6893,Z2857,Z2857⟩,Z4514⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4798 u63 63) u76 76) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1127,Z5657,Z1127,Z1127⟩,⟨(R u40 (R (R Z2054 u8 8) u39 39) 40),Z6316,(R u40 (R (R Z2054 u8 8) u39 39) 40),(R u40 (R (R Z2054 u8 8) u39 39) 40)⟩,⟨Z3357,(R Z7168 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z415 65),Z4935,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1389 91),(R (R Z5757 u107 107) u117 117),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2289 u107 107),(R Z6538 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3756,Z7553,Z3756,Z3756⟩⟩,⟨⟨Z695,Z5270,Z695,Z695⟩,⟨(R u65 Z1689 65),Z5841,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2610 u116 116),(R Z6804 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z4272,(R Z7755 u28 28),Z4272,Z4272⟩⟩,⟨⟨Z907,(R Z5399 u117 117),Z907,Z907⟩,⟨Z1826,Z6054,Z1826,Z1826⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6936 u28 28),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4852 u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1208 u8 8) u20 20),Z5685,(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6386,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3430,Z7272,Z3430,Z3430⟩⟩,⟨⟨Z476,Z5006,Z476,Z476⟩,⟨Z1461,Z5774,Z1461,Z1461⟩,⟨(R Z2347 u77 77),Z6600,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R Z4008 u76 76),Z7615,(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩,⟨⟨Z774,Z5298,Z774,Z774⟩,⟨Z1734,(R (R Z5861 u63 63) u127 127),Z1734,Z1734⟩,⟨(R Z2662 u116 116),(R Z6841 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4380,Z7827,Z4380,Z4380⟩⟩,⟨⟨(R u84 Z1007 84),Z5519,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1859,Z6126,Z1859,Z1859⟩,⟨(R u121 Z2957 121),(R Z6997 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4636 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4732 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1075 u87 87) u117 117),Z5570,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z1924,(R Z6196 u28 28),Z1924,Z1924⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7070,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z294,(R Z4881 u76 76),Z294,Z294⟩,⟨(R u121 Z1279 121),(R Z5708 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z6446,Z2242,Z2242⟩,⟨Z3632,Z7410,Z3632,Z3632⟩⟩,⟨⟨Z551,(R (R Z5046 u63 63) u127 127),Z551,Z551⟩,⟨(R u23 Z1555 23),(R Z5797 u107 107),(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨Z2487,Z6725,Z2487,Z2487⟩,⟨Z4076,Z7672,Z4076,Z4076⟩⟩,⟨⟨(R u1 Z814 1),Z5361,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1759,Z5978,Z1759,Z1759⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6880,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4476⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4781 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1109,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1109,Z1109⟩,⟨(R u71 Z2018 71),(R Z6272 u77 77),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),(R Z7126 u116 116),(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4898 u76 76) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1372 91),(R (R Z5742 u63 63) u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2258,Z6498,Z2258,Z2258⟩,⟨Z3690,Z7495,Z3690,Z3690⟩⟩,⟨⟨Z652,Z5233,Z652,Z652⟩,⟨Z1640,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1640,Z1640⟩,⟨(R Z2556 u117 117),Z6760,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z4216,(R Z7732 u116 116),Z4216,Z4216⟩⟩,⟨⟨(R Z888 u20 20),(R Z5382 u107 107),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1814,Z6014,Z1814,Z1814⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6898,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,Z4528⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 (R u7 Z1137 7) 23),(R Z5663 u107 107),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R u57 Z2086 57),(R Z6342 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3375,(R Z7217 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z428 65),Z4947,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1393 91),Z5761,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6548 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3823,(R Z7578 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R (R Z703 u77 77) u110 110),(R (R Z5276 u63 63) u127 127),(R (R Z703 u77 77) u110 110),(R (R Z703 u77 77) u110 110)⟩,⟨(R u65 Z1698 65),(R Z5848 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,Z6812,Z2619,Z2619⟩,⟨Z4286,(R Z7763 u28 28),Z4286,Z4286⟩⟩,⟨⟨Z915,(R Z5404 u117 117),Z915,Z915⟩,⟨(R u40 Z1830 40),(R Z6062 u28 28),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u57 Z2945 57),(R Z6957 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4596 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1224,(R (R Z5692 u63 63) u127 127),Z1224,Z1224⟩,⟨Z2166,Z6404,Z2166,Z2166⟩,⟨Z3446,Z7279,Z3446,Z3446⟩⟩,⟨⟨Z486,Z5015,Z486,Z486⟩,⟨(R Z1496 u77 77),(R (R Z5778 u63 63) u127 127),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R (R (R Z2425 u15 15) u39 39) u63 63),(R Z6622 u116 116),(R (R (R Z2425 u15 15) u39 39) u63 63),(R (R (R Z2425 u15 15) u39 39) u63 63)⟩,⟨(R Z4020 u76 76),Z7622,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),Z5305,(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨Z1739,Z5866,Z1739,Z1739⟩,⟨Z2667,(R (R Z6846 u28 28) u116 116),Z2667,Z2667⟩,⟨Z4396,Z7837,Z4396,Z4396⟩⟩,⟨⟨(R u84 Z1017 84),Z5525,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1868 u116 116),Z6138,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2961 121),(R Z7020 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4658 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4742 u76 76) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,(R Z5581 u117 117),Z1082,Z1082⟩,⟨(R u40 Z1937 40),Z6224,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7078,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z298,(R Z4886 u76 76),Z298,Z298⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5716 u63 63) u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2246,(R Z6456 u28 28),Z2246,Z2246⟩,⟨Z3641,Z7433,Z3641,Z3641⟩⟩,⟨⟨Z559,(R Z5051 u117 117),Z559,Z559⟩,⟨(R u91 Z1591 91),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6738 u28 28),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z4092,Z7682,Z4092,Z4092⟩⟩,⟨⟨(R u65 Z840 65),(R Z5369 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,Z5986,Z1763,Z1763⟩,⟨(R u126 Z2815 126),(R Z6885 u77 77),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4484⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4789 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1116,Z5641,Z1116,Z1116⟩,⟨(R u71 Z2023 71),Z6298,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3321,(R Z7131 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4902 u63 63) u76 76) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1377 91),(R Z5748 u117 117),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2262,Z6508,Z2262,Z2262⟩,⟨Z3696,(R Z7510 u116 116),Z3696,Z3696⟩⟩,⟨⟨Z663,Z5253,Z663,Z663⟩,⟨(R Z1654 u128 128),(R (R Z5827 u63 63) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z6769 u28 28) u77 77),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4232,(R (R Z7739 u28 28) u116 116),Z4232,Z4232⟩⟩,⟨⟨Z897,(R (R Z5386 u107 107) u117 117),Z897,Z897⟩,⟨Z1818,(R Z6024 u116 116),Z1818,Z1818⟩,⟨(R u40 Z2888 40),Z6909,(R u40 Z2888 40),(R u40 Z2888 40)⟩,Z4544⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4841 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u23 (R u7 Z1145 7) 23),(R (R Z5671 u63 63) u127 127),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R u121 Z2117 121),Z6352,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3413,Z7232,Z3413,Z3413⟩⟩,⟨⟨Z453,(R (R Z4951 u63 63) u127 127),Z453,Z453⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5766,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨Z2313,(R Z6566 u28 28),Z2313,Z2313⟩,⟨(R Z3976 u76 76),(R Z7590 u28 28),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1704 65),(R (R Z5852 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,Z6823,Z2632,Z2632⟩,⟨Z4296,(R Z7767 u28 28),Z4296,Z4296⟩⟩,⟨⟨(R u91 (R u84 Z952 84) 91),Z5409,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1834,Z6074,Z1834,Z1834⟩,⟨(R u121 Z2949 121),Z6975,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4610 u107 107)⟩⟩,⟨⟨⟨Z267,(R Z4863 u76 76),Z267,Z267⟩,⟨Z1228,Z5696,Z1228,Z1228⟩,⟨(R Z2185 u110 110),(R Z6412 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3471,(R Z7303 u77 77),Z3471,Z3471⟩⟩,⟨⟨(R Z490 u76 76),Z5019,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u126 Z1530 126),(R Z5783 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6646 u116 116),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨(R Z4030 u76 76),Z7637,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨Z788,(R (R Z5312 u63 63) u127 127),Z788,Z788⟩,⟨Z1744,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1744,Z1744⟩,⟨Z2672,Z6856,Z2672,Z2672⟩,Z4412⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R (R Z5541 u63 63) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1879,(R Z6164 u116 116),Z1879,Z1879⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7036 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4672 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4708 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u23 Z1034 23),(R Z5554 u107 107),(R u23 Z1034 23),(R u23 Z1034 23)⟩,⟨Z1902,Z6182,Z1902,Z1902⟩,⟨(R u57 Z3020 57),Z7049,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z287,(R (R Z4869 u76 76) u107 107),Z287,Z287⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5701 u63 63) u127 127),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2196,Z6422,Z2196,Z2196⟩,⟨Z3498,(R (R Z7358 u28 28) u77 77),Z3498,Z3498⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z5032 u117 117),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R u126 Z1541 126),(R (R Z5788 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6698,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨(R Z4042 u76 76),(R Z7649 u28 28),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩,⟨⟨Z804,(R (R Z5351 u63 63) u127 127),Z804,Z804⟩,⟨Z1752,Z5962,Z1752,Z1752⟩,⟨Z2683,Z6865,Z2683,Z2683⟩,Z4440⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4749 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5586 u63 63) u127 127),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1969,(R Z6240 u77 77),Z1969,Z1969⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7097 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4891 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1328,(R Z5734 u117 117),Z1328,Z1328⟩,⟨Z2251,Z6472,Z2251,Z2251⟩,⟨Z3649,Z7467,Z3649,Z3649⟩⟩,⟨⟨Z606,Z5198,Z606,Z606⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5809 u107 107),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2516 57),Z6750,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z4112,Z7698,Z4112,Z4112⟩⟩,⟨⟨(R u65 Z854 65),Z5375,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1788 u3 3) u39 39),Z5996,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2826,Z6890,Z2826,Z2826⟩,(R Z4498 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4795 u76 76) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1124,Z5650,Z1124,Z1124⟩,⟨(R u40 Z2047 40),Z6308,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z3352,Z7146,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z398 1),Z4931,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1386 91),(R Z5754 u107 107),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2280,(R Z6528 u116 116),Z2280,Z2280⟩,⟨Z3750,(R (R Z7529 u28 28) u116 116),Z3750,Z3750⟩⟩,⟨⟨Z689,(R (R Z5267 u63 63) u127 127),Z689,Z689⟩,⟨(R u1 Z1663 1),(R (R Z5836 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2605,Z6786,Z2605,Z2605⟩,⟨Z4260,(R Z7750 u28 28),Z4260,Z4260⟩⟩,⟨⟨(R u84 Z904 84),(R Z5393 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u40 Z1823 40),Z6046,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6926 u77 77),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,Z4560⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z4847 u76 76),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u23 Z1184 23),(R Z5678 u107 107),(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨Z2136,(R Z6364 u28 28),Z2136,Z2136⟩,⟨Z3425,(R (R Z7255 u28 28) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z464,Z5000,Z464,Z464⟩,⟨(R u84 Z1435 84),Z5771,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2344 u77 77) u110 110),Z6592,(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨(R Z4000 u76 76),(R Z7596 u28 28),(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩,⟨⟨Z758,Z5295,Z758,Z758⟩,⟨Z1726,(R Z5858 u117 117),Z1726,Z1726⟩,⟨Z2658,Z6832,Z2658,Z2658⟩,⟨(R (R Z4312 u63 63) u127 127),Z7812,(R (R Z4312 u63 63) u127 127),(R (R Z4312 u63 63) u127 127)⟩⟩,⟨⟨(R u84 Z1001 84),Z5415,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1846,Z6110,Z1846,Z1846⟩,⟨(R u121 Z2954 121),(R Z6990 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4724,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5562 u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z1921 u117 117),Z6190,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7062 u77 77),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z291,(R (R Z4874 u76 76) u107 107),Z291,Z291⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5705,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2207,Z6434,Z2207,Z2207⟩,⟨Z3547,(R Z7392 u77 77),Z3547,Z3547⟩⟩,⟨⟨Z547,(R (R Z5041 u63 63) u127 127),Z547,Z547⟩,⟨(R u126 Z1546 126),(R Z5793 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u40 Z2463 40),(R Z6710 u116 116),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z4060,Z7663,Z4060,Z4060⟩⟩,⟨⟨(R Z809 u76 76),Z5355,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1756,Z5972,Z1756,Z1756⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6872 u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4460⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4775 u76 76) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1106,Z5615,Z1106,Z1106⟩,⟨(R Z1975 u110 110),(R (R Z6254 u28 28) u77 77),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3204 126),(R Z7116 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4895 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1339,(R Z5739 u117 117),Z1339,Z1339⟩,⟨Z2255,Z6492,Z2255,Z2255⟩,⟨Z3665,Z7487,Z3665,Z3665⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R Z5207 u63 63) u127 127),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1635,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1635,Z1635⟩,⟨(R u121 Z2542 121),(R Z6754 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4200,(R Z7728 u116 116),Z4200,Z4200⟩⟩,⟨⟨Z873,Z5379,Z873,Z873⟩,⟨Z1794,Z6004,Z1794,Z1794⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6894,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z4516⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4821 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1128,Z5660,Z1128,Z1128⟩,⟨(R u40 (R (R Z2055 u8 8) u39 39) 40),Z6318,(R u40 (R (R Z2055 u8 8) u39 39) 40),(R u40 (R (R Z2055 u8 8) u39 39) 40)⟩,⟨Z3359,Z7191,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4936 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1390 91),(R Z5758 u107 107),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6542 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3757,(R Z7566 u116 116),Z3757,Z3757⟩⟩,⟨⟨(R (R Z700 u77 77) u110 110),(R Z5273 u117 117),(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨(R u65 Z1692 65),(R (R Z5842 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,Z6806,Z2611,Z2611⟩,⟨Z4274,(R Z7756 u28 28),Z4274,Z4274⟩⟩,⟨⟨Z908,Z5401,Z908,Z908⟩,⟨Z1827,Z6056,Z1827,Z1827⟩,⟨(R u57 Z2939 57),Z6940,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4580⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4854 u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1219 84),(R (R Z5686 u63 63) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6394 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3441,Z7274,Z3441,Z3441⟩⟩,⟨⟨Z483,(R Z5008 u117 117),Z483,Z483⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5775 u117 117),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2401,Z6602,Z2401,Z2401⟩,⟨(R Z4012 u76 76),(R Z7616 u116 116),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨Z777,(R Z5299 u117 117),Z777,Z777⟩,⟨Z1735,(R (R Z5862 u63 63) u127 127),Z1735,Z1735⟩,⟨(R Z2663 u116 116),(R Z6842 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4384,(R Z7828 u116 116),Z4384,Z4384⟩⟩,⟨⟨(R u84 Z1008 84),Z5521,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6130 u28 28),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u121 Z2958 121),(R Z6998 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4640⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4734 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1076,Z5575,Z1076,Z1076⟩,⟨(R u40 Z1925 40),Z6200,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7071,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z295,(R (R (R Z4882 u63 63) u76 76) u127 127),Z295,Z295⟩,⟨(R u121 Z1280 121),(R Z5713 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,Z6448,Z2243,Z2243⟩,⟨Z3633,(R Z7413 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z553,(R Z5047 u117 117),Z553,Z553⟩,⟨(R u91 Z1580 91),(R (R Z5798 u107 107) u117 117),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6729 u116 116),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z4080,Z7674,Z4080,Z4080⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5362 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1760,Z5980,Z1760,Z1760⟩,⟨(R u126 Z2809 126),(R Z6881 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4782 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1110,(R (R Z5631 u63 63) u127 127),Z1110,Z1110⟩,⟨(R u71 Z2019 71),(R (R Z6288 u77 77) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3317,(R Z7128 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4899 u76 76) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1373 91),Z5744,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2259,Z6500,Z2259,Z2259⟩,⟨Z3691,(R Z7502 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z653,Z5242,Z653,Z653⟩,⟨Z1644,Z5821,Z1644,Z1644⟩,⟨Z2560,Z6761,Z2560,Z2560⟩,⟨(R Z4220 u107 107),(R Z7734 u28 28),(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩,⟨⟨(R u84 Z891 84),(R Z5383 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1815 u107 107),Z6016,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2878,(R Z6899 u116 116),Z2878,Z2878⟩,Z4530⟩⟩,⟨⟨⟨Z87,(R Z4838 u76 76),Z87,Z87⟩,⟨(R u23 (R u7 Z1139 7) 23),Z5665,(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R u57 Z2089 57),(R Z6344 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3376,Z7221,Z3376,Z3376⟩⟩,⟨⟨(R Z436 u77 77),(R Z4948 u117 117),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u91 Z1421 91),Z5763,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2294 u76 76),(R Z6554 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3854,Z7582,Z3854,Z3854⟩⟩,⟨⟨(R Z704 u110 110),(R Z5280 u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1700 65),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,Z6814,Z2620,Z2620⟩,⟨Z4288,(R (R Z7764 u28 28) u116 116),Z4288,Z4288⟩⟩,⟨⟨(R (R (R Z941 u3 3) u20 20) u27 27),Z5405,(R (R (R Z941 u3 3) u20 20) u27 27),(R (R (R Z941 u3 3) u20 20) u27 27)⟩,⟨(R u40 Z1831 40),(R Z6064 u28 28),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u57 Z2946 57),(R Z6961 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4859 u76 76) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1225 84),Z5693,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2171,Z6406,Z2171,Z2171⟩,⟨Z3449,(R Z7295 u77 77),Z3449,Z3449⟩⟩,⟨⟨(R Z487 u76 76),Z5016,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1497 u77 77),Z5780,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R (R (R Z2426 u15 15) u39 39) u63 63),Z6632,(R (R (R Z2426 u15 15) u39 39) u63 63),(R (R (R Z2426 u15 15) u39 39) u63 63)⟩,⟨(R Z4022 u76 76),(R Z7630 u116 116),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩,⟨⟨(R (R Z783 u8 8) u15 15),(R Z5308 u117 117),(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨Z1740,(R (R Z5868 u63 63) u127 127),Z1740,Z1740⟩,⟨Z2668,(R Z6847 u28 28),Z2668,Z2668⟩,⟨Z4400,(R Z7849 u116 116),Z4400,Z4400⟩⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5527,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6142,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u121 Z2962 121),Z7023,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4660 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4744 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,(R Z5582 u117 117),Z1088,Z1088⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6226 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7079,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4887 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5720 u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2247,Z6460,Z2247,Z2247⟩,⟨Z3642,(R Z7449 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z561,(R Z5052 u117 117),Z561,Z561⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z5803 u107 107) u117 117),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6741,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z4096,(R Z7687 u116 116),Z4096,Z4096⟩⟩,⟨⟨(R u65 Z843 65),Z5371,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1764,Z5988,Z1764,Z1764⟩,⟨(R u126 Z2816 126),Z6886,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4486⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4790 u76 76) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1118,Z5645,Z1118,Z1118⟩,⟨(R Z2024 u104 104),Z6300,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3323,(R Z7133 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z386 u104 104),(R (R (R Z4903 u63 63) u76 76) u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u91 Z1378 91),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2264,Z6512,Z2264,Z2264⟩,⟨Z3725,Z7518,Z3725,Z3725⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5256,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1655 u128 128),Z5829,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6770 u77 77),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4236,(R Z7742 u28 28),Z4236,Z4236⟩⟩,⟨⟨Z899,(R Z5387 u107 107),Z899,Z899⟩,⟨(R u40 Z1819 40),Z6026,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u40 Z2897 40),Z6911,(R u40 Z2897 40),(R u40 Z2897 40)⟩,Z4548⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4842 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u23 (R u7 Z1146 7) 23),(R Z5673 u107 107),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R u121 Z2119 121),Z6354,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3415,Z7237,Z3415,Z3415⟩⟩,⟨⟨Z456,Z4989,Z456,Z456⟩,⟨(R u91 Z1427 91),(R (R Z5767 u63 63) u127 127),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6568 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨(R Z3982 u76 76),(R Z7591 u28 28),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩,⟨⟨(R u71 Z748 71),Z5289,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,Z5854,Z1706,Z1706⟩,⟨Z2651,Z6825,Z2651,Z2651⟩,⟨(R Z4300 u117 117),(R (R Z7768 u28 28) u116 116),(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩,⟨⟨(R u91 Z958 91),Z5410,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u40 Z1835 40),Z6080,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u121 Z2950 121),Z6976,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4612 u107 107)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z4864 u76 76) u117 117),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R Z1232 u87 87),(R (R Z5697 u63 63) u127 127),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2186,Z6414,Z2186,Z2186⟩,⟨Z3472,(R Z7306 u77 77),Z3472,Z3472⟩⟩,⟨⟨Z491,(R (R Z5020 u63 63) u127 127),Z491,Z491⟩,⟨(R u126 Z1533 126),(R Z5784 u117 117),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2449 u107 107),Z6650,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨(R Z4032 u76 76),Z7639,(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩,⟨⟨Z794,Z5334,Z794,Z794⟩,⟨Z1746,(R (R Z5872 u63 63) u127 127),Z1746,Z1746⟩,⟨Z2674,Z6857,Z2674,Z2674⟩,Z4416⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z5544,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1893 u5 5) u39 39),Z6166,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7042,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4680 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33599 ok33599)
