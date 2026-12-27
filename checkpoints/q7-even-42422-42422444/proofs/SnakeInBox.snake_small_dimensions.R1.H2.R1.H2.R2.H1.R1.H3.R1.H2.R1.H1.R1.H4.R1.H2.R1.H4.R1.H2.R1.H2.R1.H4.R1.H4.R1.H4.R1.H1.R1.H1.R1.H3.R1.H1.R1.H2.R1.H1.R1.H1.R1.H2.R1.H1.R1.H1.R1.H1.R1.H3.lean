import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s35903 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105560230330379) (lf 972878686393663536) (lf 57349)) (node (lf 10537304204) (lf 8486367063997741006900) (lf 10537304204) (lf 10537304204)) (node (lf 102266796621982) (lf 9150621011627589025888) (lf 102266796621982) (lf 102266796621982)) (node (lf 135805189808295) (lf 7969741112153366380552) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9740205138888510980100) (lf 810731503327019032) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 56628540137507) (lf 9150539923744552026166) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535120453641) (lf 1130485979774369812) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007269) (lf 828755799320117260) (lf 2007269) (lf 2007269))) (node (node (lf 5435957257) (lf 6641602571436743295004) (lf 5435957257) (lf 5435957257)) (node (lf 130304007577741) (lf 1116998268758130752) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750363153) (lf 1103500666968145956) (lf 53331750363153) (lf 53331750363153)) (node (lf 3326221) (lf 891795194289324054) (lf 3326221) (lf 3326221))) (node (node (lf 711652314142883974) (lf 8043591158634331406380) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101716973625493) (lf 119860995244116) (lf 101716973625493) (lf 101716973625493)) (node (lf 1126020317460381850) (lf 1130534361910591562) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244369) (lf 108863999754272) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335429) (lf 15301959780) (lf 972885284000301124) (lf 1335429)) (node (lf 35736342732825) (lf 116560312827956) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624713411) (lf 1103463281693196296) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 1071957875511640072) (lf 1957999) (lf 1957999))) (node (node (lf 80999653353768227677749252) (lf 7822284261949826400280) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1368229) (lf 8486529194683838267446) (lf 1368229) (lf 1368229)) (node (lf 120410416439491) (lf 1130500273559961622) (lf 120410416439491) (lf 120410416439491)) (node (lf 991320) (lf 7969885229540465754124) (lf 991320) (lf 991320))) (node (node (lf 10134659219) (lf 8264961085922410414108) (lf 10134659219) (lf 10134659219)) (node (lf 1450159) (lf 15301640264) (lf 1450159) (lf 1450159)) (node (lf 48933972254741) (lf 137999850012710) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293463) (lf 101165136740374) (lf 3293463) (lf 3293463))) (node (node (lf 101715094462613) (lf 1008900880974020652) (lf 101715094462613) (lf 101715094462613)) (node (lf 100617327796375) (lf 9150593983432754987092) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332689952801) (lf 5534689829625983565832) (lf 53332689952801) (lf 53332689952801)) (node (lf 112159246352395) (lf 828755800930730020) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 2483101701) (lf 1117015861950873696) (lf 1071978769453793374) (lf 2483101701)) (node (lf 12013838499) (lf 8486484157588052852788) (lf 12013838499) (lf 12013838499)) (node (lf 55531042021381) (lf 1103489669972656136) (lf 55531042021381) (lf 55531042021381)) (node (lf 16040706222) (lf 666609712812425228) (lf 16040706222) (lf 16040706222))) (node (node (lf 139275) (lf 8265060162915189489688) (lf 139275) (lf 139275)) (node (lf 828759099600830600) (lf 136351925076026) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 112713566560397) (lf 1130511268944838682) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007277) (lf 891794094777696276) (lf 2007277) (lf 2007277))) (node (node (lf 83418980732527781374738436) (lf 918820093004709916) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124826914795126800) (lf 126451354222664) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287332377) (lf 1103489672657010736) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211559) (lf 101165404782618) (lf 3211559) (lf 3211559))) (node (node (lf 50029859659795) (lf 123156845821996) (lf 50029859659795) (lf 50029859659795)) (node (lf 136902151184565) (lf 125359358771296) (lf 136902151184565) (lf 136902151184565)) (node (lf 15504023779) (lf 675614716265152520) (lf 15504023779) (lf 15504023779)) (node (lf 1035911486239457304) (lf 972867685371740196) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 13221798021) (lf 8412417942723020161048) (lf 999917870841004112) (lf 13221798021)) (node (lf 15369281699) (lf 12214403126) (lf 15369281699) (lf 15369281699)) (node (lf 1630279) (lf 1130488178260787212) (lf 1630279) (lf 1630279)) (node (lf 2056437) (lf 675616915288408076) (lf 2056437) (lf 2056437))) (node (node (lf 1433739) (lf 10201415704) (lf 1433739) (lf 1433739)) (node (lf 837764100167843978) (lf 9150539929242110165056) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6375989319) (lf 16844980256) (lf 6375989319) (lf 6375989319)) (node (lf 3252619) (lf 1071957876316946452) (lf 3252619) (lf 3252619))) (node (node (lf 117110136283269) (lf 981870488190664732) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550840499) (lf 13691125836) (lf 12550840499) (lf 12550840499)) (node (lf 136354476007576) (lf 138003206307928) (lf 136354476007576) (lf 136354476007576)) (node (lf 3178821) (lf 891797393983979546) (lf 3178821) (lf 3178821))) (node (node (lf 8043618171440365453450) (lf 1035922479409578028) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12550824091) (lf 1008926170815397978) (lf 12550824091) (lf 12550824091)) (node (lf 1892455) (lf 909801896485847048) (lf 1892455) (lf 1892455)) (node (lf 11543830572) (lf 8191246172719034187814) (lf 11543830572) (lf 11543830572))))) (node (node (node (node (lf 548869) (lf 123154362794056) (lf 882802289357127728) (lf 548869)) (node (lf 6375612447) (lf 12080185396) (lf 6375612447) (lf 6375612447)) (node (lf 4362469408) (lf 1035953265735155812) (lf 4362469408) (lf 4362469408)) (node (lf 2040039) (lf 765686708812726280) (lf 2040039) (lf 2040039))) (node (node (lf 10268844169) (lf 8043600154838469885976) (lf 10268844169) (lf 10268844169)) (node (lf 10847144912192639614982) (lf 126456051843126) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166948361) (lf 1130494775867523092) (lf 48933166948361) (lf 48933166948361)) (node (lf 991351) (lf 828759097855049740) (lf 991351) (lf 991351))) (node (node (lf 9731940489) (lf 774704904928591900) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693907596) (lf 1035940071326974024) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553901350691461298487312) (lf 1130534359360454692) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3260687) (lf 7305649325995941199894) (lf 3260687) (lf 3260687))) (node (node (lf 1253401) (lf 8043600165833586163756) (lf 1253401) (lf 1253401)) (node (lf 1098977826827436180) (lf 14227947604) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12913153249393756454942) (lf 1130534363252768862) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244383) (lf 122058139484192) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1335431) (lf 917515) (lf 108863999836230) (lf 1335431)) (node (lf 53330676293657) (lf 954862084163272756) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161600707) (lf 1130488177992351752) (lf 14161600707) (lf 14161600707)) (node (lf 7584211047) (lf 7969876220142187741192) (lf 7584211047) (lf 7584211047))) (node (node (lf 95118293082253) (lf 864774698452910104) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515687) (lf 1116992771199942710) (lf 1515687) (lf 1515687)) (node (lf 981896882577490058) (lf 1130512368188047382) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16712130745) (lf 675621310113693716) (lf 16712130745) (lf 16712130745))) (node (node (lf 10403111059) (lf 837755300114546716) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 16643981384) (lf 16040452267) (lf 16040452267)) (node (lf 48384216432660) (lf 1130534359494672422) (lf 48384216432660) (lf 48384216432660)) (node (lf 3244315) (lf 7305793441184017317910) (lf 3244315) (lf 3244315))) (node (node (lf 119309428007063) (lf 1116987273641525292) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076626847213796245654) (lf 1035944469642133588) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332622835744) (lf 7231790284410349322248) (lf 53332622835744) (lf 53332622835744)) (node (lf 9060614155) (lf 882806693040783396) (lf 9060614155) (lf 9060614155)))) (node (node (node (lf 4630618117) (lf 7517061127) (lf 909834882237677636) (lf 4630618117)) (node (lf 15235080355) (lf 1008905279691817012) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311491) (lf 1103492968507588616) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584202832) (lf 6493920523659648335884) (lf 7584202832) (lf 7584202832))) (node (node (lf 253959) (lf 918817894384107544) (lf 253959) (lf 253959)) (node (lf 58827831877675) (lf 1035930175990972474) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713499443340) (lf 1130522264061280282) (lf 112713499443340) (lf 112713499443340)) (node (lf 966766) (lf 738671708118220820) (lf 966766) (lf 966766))) (node (node (lf 99516339626131) (lf 8486457122796149047324) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460909) (lf 116561923440716) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769417) (lf 134701986218032) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326247) (lf 828753601236353050) (lf 3326247) (lf 3326247))) (node (node (lf 85232590831888008332066826) (lf 11543642156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526425) (lf 136354475212896) (lf 12953526425) (lf 12953526425)) (node (lf 15504007331) (lf 693629111553441800) (lf 15504007331) (lf 15504007331)) (node (lf 774704907143184412) (lf 882806693175001126) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 188423) (lf 6641602569237720039448) (lf 188423) (lf 188423)) (node (lf 11611185285) (lf 1116992771199664182) (lf 11611185285) (lf 11611185285)) (node (lf 98531217785703672605851654) (lf 1103473177566429196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056439) (lf 7453178237092054122508) (lf 2056439) (lf 2056439))) (node (node (lf 1695879) (lf 981868289167409176) (lf 1695879) (lf 1695879)) (node (lf 26941055131661) (lf 126456722931776) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 1130494776941264932) (lf 14966972619) (lf 14966972619)) (node (lf 3350935) (lf 7969885233938512265236) (lf 3350935) (lf 3350935))) (node (node (lf 7822230218758660702340) (lf 1008892085954936860) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282388643) (lf 981896876469731404) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 138004682702958) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162439) (lf 101166075904032) (lf 3162439) (lf 3162439))) (node (node (lf 18143888236557) (lf 1116987273641803820) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953542839) (lf 1026940569324912730) (lf 12953542839) (lf 12953542839)) (node (lf 16040911075) (lf 6272631650169745866760) (lf 16040911075) (lf 16040911075)) (node (lf 864790088797028363) (lf 7969786166841337839658) (lf 864790088797028363) (lf 864790088797028363))))) (node (node (node (node (lf 548875) (lf 112157300195339) (lf 8191246178216592326704) (lf 548875)) (node (lf 10671579287) (lf 1116991671688036404) (lf 10671579287) (lf 10671579287)) (node (lf 140750441873584) (lf 1117018059967381604) (lf 140750441873584) (lf 140750441873584)) (node (lf 60480320979018) (lf 792708306576998408) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 352267) (lf 9150404799263056248856) (lf 352267) (lf 352267)) (node (lf 15503515811) (lf 8412697182392592056374) (lf 15503515811) (lf 15503515811)) (node (lf 50032947060803) (lf 1103490770289606676) (lf 50032947060803) (lf 50032947060803)) (node (lf 16712130791) (lf 891813890684928012) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 98966515908636) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 981901273039798344) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 134702523793446) (lf 14698586323) (lf 14698586323)) (node (lf 3195157) (lf 747680006884605974) (lf 3195157) (lf 3195157))) (node (node (lf 18143619768329) (lf 9150404810258172526636) (lf 18143619768329) (lf 18143619768329)) (node (lf 64874877435942) (lf 8412697198885266473044) (lf 64874877435942) (lf 64874877435942)) (node (lf 1008928926708908190) (lf 630578716770140168) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244399) (lf 108857020432416) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1597579) (lf 1008926169741606919) (lf 111063023091786) (lf 1597579)) (node (lf 87046201075363972919820304) (lf 123157382692916) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8338874188302428700867) (lf 1130493675550572552) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7449960527) (lf 8191246156226359771144) (lf 7449960527) (lf 7449960527))) (node (node (lf 112710479093893) (lf 954846689523990552) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450149) (lf 8486421110491804434490) (lf 1450149) (lf 1450149)) (node (lf 44535388921869) (lf 1130525562327777302) (lf 44535388921869) (lf 44535388921869)) (node (lf 141303956054201) (lf 675621313334919188) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161240211) (lf 8486367050803601473564) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 1117012562409111624) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 1130512369530224682) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211553) (lf 7969885235038023893014) (lf 3211553) (lf 3211553))) (node (node (lf 828746454143238280) (lf 116559775957036) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136901614297269) (lf 1117009263874359380) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101313240) (lf 8191020976244990836744) (lf 15101313240) (lf 15101313240)) (node (lf 810731504870522904) (lf 999900283352629284) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 10000343173) (lf 136348502524016) (lf 8781623064364780814404) (lf 10000343173)) (node (lf 1351717) (lf 1026919678603984948) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 1103500665089097736) (lf 125907840311429) (lf 125907840311429)) (node (lf 974947) (lf 7453151215494289850380) (lf 974947) (lf 974947))) (node (node (lf 647199) (lf 8412670144302153367576) (lf 647199) (lf 647199)) (node (lf 90068884532267570048622602) (lf 1116994970223247418) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 137999849668640) (lf 1695823) (lf 1695823)) (node (lf 17249018049) (lf 828759098391920660) (lf 17249018049) (lf 17249018049))) (node (node (lf 99516339658901) (lf 119857237147676) (lf 99516339658901) (lf 99516339658901)) (node (lf 864788446912544912) (lf 8486457149184428113996) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12691900407449987383320) (lf 1130534360165761072) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3260715) (lf 882806692369694746) (lf 3260715) (lf 3260715))) (node (node (lf 120407194837147) (lf 981879283881033772) (lf 120407194837147) (lf 120407194837147)) (node (lf 9150449853405433594008) (lf 136354743648356) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 6778798116) (lf 7305604282303086018568) (lf 6778798116) (lf 6778798116)) (node (lf 918820090991050763) (lf 972878685722574886) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 1237127) (lf 8264916047727113371672) (lf 1237127) (lf 1237127)) (node (lf 15369281669) (lf 918834387058524214) (lf 15369281669) (lf 15369281669)) (node (lf 1035941177349128326) (lf 1130500272888872972) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056419) (lf 101164465258508) (lf 2056419) (lf 2056419))) (node (node (lf 7600842271574581133446) (lf 1008889886931681304) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26391299309580) (lf 981890278997311552) (lf 26391299309580) (lf 26391299309580)) (node (lf 16040845519) (lf 134702523777060) (lf 16040845519) (lf 16040845519)) (node (lf 3260681) (lf 999880487445594132) (lf 3260681) (lf 3260681))) (node (node (lf 30238650343447) (lf 9150611967044938924060) (lf 30238650343447) (lf 30238650343447)) (node (lf 6863008549520194945170) (lf 8486529206778466173004) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 50033282596890) (lf 1130514570432561222) (lf 50033282596890) (lf 50033282596890)) (node (lf 3293511) (lf 891803990382395424) (lf 3293511) (lf 3293511))) (node (node (lf 17594132414476) (lf 8043600170231632674868) (lf 17594132414476) (lf 17594132414476)) (node (lf 12953510047) (lf 119854284488794) (lf 12953510047) (lf 12953510047)) (node (lf 16040911015) (lf 7969732104954111623176) (lf 16040911015) (lf 16040911015)) (node (lf 954862082686615563) (lf 972878685991010346) (lf 954862082686615563) (lf 954862082686615563))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14630469643) (lf 8781650074967428808752) (lf 77978150488493595035746308)) (node (lf 14966579351) (lf 8412634130898297126964) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 1117019159479058534) (lf 5033746499) (lf 5033746499)) (node (lf 15906676941) (lf 909828288926007304) (lf 15906676941) (lf 15906676941))) (node (node (lf 1400971) (lf 8264979098121896673304) (lf 1400971) (lf 1400971)) (node (lf 8486322024707295297670) (lf 9150566945342316298294) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385855918090) (lf 1103472078725873686) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2039929) (lf 999900281742016524) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 9150395794262824747036) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 116555749425224) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 1103490771497566246) (lf 14698569875) (lf 14698569875)) (node (lf 3162391) (lf 792716003158392854) (lf 3162391) (lf 3162391))) (node (node (lf 48930482233365) (lf 864785693569187884) (lf 48930482233365) (lf 48930482233365)) (node (lf 12416639127) (lf 9150566961834990714964) (lf 12416639127) (lf 12416639127)) (node (lf 122610177917086) (lf 7231754255613330292744) (lf 122610177917086) (lf 122610177917086)) (node (lf 3219847) (lf 118753162035232) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 123152416636939) (lf 122058139484240) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 12080513076) (lf 2617548835) (lf 2617548835)) (node (lf 46734412161093) (lf 1103478674856214536) (lf 46734412161093) (lf 46734412161093)) (node (lf 110620845065368920025317422) (lf 1071931485487497224) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7526974222789667537028) (lf 83570400493592) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416589961) (lf 9150539925943575281722) (lf 12416589961) (lf 12416589961)) (node (lf 43985633099788) (lf 1130494776270176282) (lf 43985633099788) (lf 43985633099788)) (node (lf 2056379) (lf 693635711844433940) (lf 2056379) (lf 2056379))) (node (node (lf 46731190542357) (lf 981870486714122268) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695672337) (lf 1035953265466703944) (lf 62125695672337) (lf 62125695672337)) (node (lf 1098997070629994644) (lf 1130525563669954602) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3178789) (lf 999881586957221910) (lf 3178789) (lf 3178789))) (node (node (lf 972878684850651272) (lf 954857686116761644) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 16711622839) (lf 126458467762266) (lf 16711622839) (lf 16711622839)) (node (lf 6913040483) (lf 6493929528659879837704) (lf 6913040483) (lf 6913040483)) (node (lf 954846689523597323) (lf 7969876235535350530084) (lf 954846689523597323) (lf 954846689523597323)))) (node (node (node (lf 11074117765) (lf 702645109585575960) (lf 999907975236288582) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 1116991671688314932) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026932878448541828) (lf 1130534357481406472) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811059) (lf 8781316788803793485836) (lf 811059) (lf 811059))) (node (node (lf 1302673) (lf 119856968712216) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 9150503900445091135552) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449747535) (lf 16845832224) (lf 7449747535) (lf 7449747535)) (node (lf 3187075) (lf 891813891221798932) (lf 3187075) (lf 3187075))) (node (node (lf 117110136316053) (lf 10469851164) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557187603) (lf 119860458373196) (lf 3557187603) (lf 3557187603)) (node (lf 136904298930329) (lf 138002266783818) (lf 136904298930329) (lf 136904298930329)) (node (lf 3244337) (lf 999900282681540634) (lf 3244337) (lf 3244337))) (node (node (lf 120409073868947) (lf 1008900881645305900) (lf 120409073868947) (lf 120409073868947)) (node (lf 3959832602) (lf 917610) (lf 3959832602) (lf 3959832602)) (node (lf 15906676933) (lf 792708304429383688) (lf 15906676933) (lf 15906676933)) (node (lf 1026906486276390940) (lf 882796791798988838) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 40133852209157) (lf 6715425574329711493144) (lf 40133852209157) (lf 40133852209157)) (node (lf 125906229436549) (lf 8265096208204882935862) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 1130514566540247052) (lf 44535120453701) (lf 44535120453701)) (node (lf 1859763) (lf 828752500785184780) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 1026904285441196056) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292621) (lf 1026926275271098432) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395977) (lf 1130512369127571492) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195149) (lf 7305604289999667413014) (lf 3195149) (lf 3195149))) (node (node (lf 10256632915856606773254) (lf 1116978477548781596) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 29140413874196) (lf 9150621000632472748108) (lf 29140413874196) (lf 29140413874196)) (node (lf 120410684874907) (lf 1130525565549002822) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244363) (lf 891809487940616224) (lf 3244363) (lf 3244363))) (node (node (lf 86321998758028) (lf 8043618184630142189620) (lf 86321998758028) (lf 86321998758028)) (node (lf 105565600006318) (lf 1026943867859796064) (lf 105565600006318) (lf 105565600006318)) (node (lf 131407143526567) (lf 7231871349203642138632) (lf 131407143526567) (lf 131407143526567)) (node (lf 12482723851) (lf 891806190077001770) (lf 12482723851) (lf 12482723851)))))) (node (node (node (node (node (lf 90117) (lf 105560632983563) (lf 999900284157935664) (lf 90117)) (node (lf 1302559) (lf 864790092018352180) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 123152819372128) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 828755799051681800) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9740205143287027277830) (lf 9150395792063801491480) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 56628540203047) (lf 119858981978166) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964745) (lf 1130488178797658132) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007253) (lf 7453250294686092181516) (lf 2007253) (lf 2007253))) (node (node (lf 3288604689) (lf 7822194192156302082076) (lf 3288604689) (lf 3288604689)) (node (lf 130303739076749) (lf 954875276826345544) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192721) (lf 1103503965503078436) (lf 62128917192721) (lf 62128917192721)) (node (lf 3162383) (lf 82468741054486) (lf 3162383) (lf 3162383))) (node (node (lf 819738705199775878) (lf 810742498443296812) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1098979476296319140) (lf 123159530176596) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224371956382669815962) (lf 134704670638160) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260753) (lf 111063023042592) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1597573) (lf 15435874315) (lf 999906881764573252) (lf 1597573)) (node (lf 53328528777241) (lf 8265096207105371308084) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161584323) (lf 1130484879457419272) (lf 14161584323) (lf 14161584323)) (node (lf 62129856929895) (lf 7305793433487435923464) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81000833945388945089052676) (lf 105563317338136) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879637129) (lf 1026920778115612726) (lf 11879637129) (lf 11879637129)) (node (lf 8043708269824413548682) (lf 134702523662358) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17249018103) (lf 8191246158425383026700) (lf 17249018103) (lf 17249018103))) (node (node (lf 10403094675) (lf 819740901202378780) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 15435874376) (lf 16040468655) (lf 16040468655)) (node (lf 48384216547396) (lf 1130522264866586662) (lf 48384216547396) (lf 48384216547396)) (node (lf 3326231) (lf 972878684648833046) (lf 3326231) (lf 3326231))) (node (node (lf 119307280507029) (lf 1035922479140896812) (lf 119307280507029) (lf 119307280507029)) (node (lf 12282290327) (lf 8486529211176512684116) (lf 12282290327) (lf 12282290327)) (node (lf 53332287299617) (lf 5682263782215928414216) (lf 53332287299617) (lf 53332287299617)) (node (lf 1105931) (lf 7969759141945038684196) (lf 1105931) (lf 1105931)))) (node (node (node (lf 4630585349) (lf 125351439925259) (lf 891820483728162884) (lf 4630585349)) (node (lf 15235063971) (lf 981883681927544884) (lf 15235063971) (lf 15235063971)) (node (lf 97926090784102505085681668) (lf 1130511267736879112) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407076245678) (lf 6051198665889813790732) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 253969) (lf 8412634115505134338072) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 8486484160886587736122) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 1130512368456482842) (lf 130305886871693) (lf 130305886871693)) (node (lf 140754267570412) (lf 81369229426708) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 86321931657363) (lf 116558702215196) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124835161333678096) (lf 7517061192) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526426865737) (lf 1103490772168654896) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227943) (lf 891797393312579610) (lf 3227943) (lf 3227943))) (node (node (lf 50031738740763) (lf 125355869110316) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416622745) (lf 126458870415456) (lf 12416622745) (lf 12416622745)) (node (lf 15369789635) (lf 7969669054559328321544) (lf 15369789635) (lf 15369789635)) (node (lf 83571944325144) (lf 999889283538616356) (lf 83571944325144) (lf 83571944325144)))) (node (node (node (lf 7231862348606289805445) (lf 8486204919017992585240) (lf 1071975465952673872) (lf 7231862348606289805445)) (node (lf 125905692565667) (lf 981884780365283382) (lf 125905692565667) (lf 125905692565667)) (node (lf 56629748359235) (lf 137998104789004) (lf 56629748359235) (lf 56629748359235)) (node (lf 2007267) (lf 6272586616372495335436) (lf 2007267) (lf 2007267))) (node (node (lf 1695883) (lf 10201464856) (lf 1695883) (lf 1695883)) (node (lf 837765199679471754) (lf 119859653066816) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449731143) (lf 138003608223776) (lf 7449731143) (lf 7449731143)) (node (lf 3285391) (lf 7305793440084505690132) (lf 3285391) (lf 3285391))) (node (node (lf 6641530511650192507012) (lf 8412724189696705167388) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170915) (lf 136353133035596) (lf 12148170915) (lf 12148170915)) (node (lf 1117015867454554264) (lf 134705074077790) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3195205) (lf 8191246166121964421146) (lf 3195205) (lf 3195205))) (node (node (lf 8043618172539877081226) (lf 1035922479812231212) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12550758555) (lf 9150593986731289870426) (lf 12550758555) (lf 12550758555)) (node (lf 56631493189671) (lf 74772159660040) (lf 56631493189671) (lf 56631493189671)) (node (lf 94565113888779) (lf 972868784883367974) (lf 94565113888779) (lf 94565113888779))))) (node (node (node (node (lf 286727) (lf 123151745351691) (lf 7969876242132420296752) (lf 286727)) (node (lf 2080595991) (lf 981883680853655604) (lf 2080595991) (lf 2080595991)) (node (lf 12953526449) (lf 1035953266137808996) (lf 12953526449) (lf 12953526449)) (node (lf 2040037) (lf 828759097586614280) (lf 2040037) (lf 2040037))) (node (node (lf 684626317392527492) (lf 8486322012608304431128) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10847144912193109417990) (lf 12214681654) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933703852041) (lf 1103478675661520916) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121147447) (lf 7305703363693911605260) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 9150359765465805717532) (lf 11879456909) (lf 11879456909)) (node (lf 1062944631225090188) (lf 112157702848584) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553901350691461298454544) (lf 1130496976098770982) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3293455) (lf 738672807629848598) (lf 3293455) (lf 3293455))) (node (node (lf 18143619768341) (lf 8264961094718503436332) (lf 18143619768341) (lf 18143619768341)) (node (lf 1098979476296204436) (lf 14227996756) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123710025195727) (lf 5460866824533992112136) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277151) (lf 130854232637472) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597575) (lf 16643981319) (lf 972886383511928902) (lf 1597575)) (node (lf 87045020344130017658339344) (lf 954862084565925940) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15235342531) (lf 134699301470216) (lf 15235342531) (lf 15235342531)) (node (lf 62129856897103) (lf 8191237149027105013768) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 112710479126669) (lf 864774698855563288) (lf 112710479126669) (lf 112710479126669)) (node (lf 1368201) (lf 1116992771199991862) (lf 1368201) (lf 1368201)) (node (lf 981897982089117834) (lf 1130514567211335702) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905775325369) (lf 828744804740546580) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013723795) (lf 9150422815860589019164) (lf 12013723795) (lf 12013723795)) (node (lf 1433767) (lf 1008926169741606984) (lf 1433767) (lf 1433767)) (node (lf 119311307530437) (lf 1130500274902138922) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277083) (lf 882787995705966614) (lf 3277083) (lf 3277083))) (node (node (lf 119307280490633) (lf 112161729380396) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288719541) (lf 1035944470044786772) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332220182560) (lf 7305577260705321746440) (lf 53332220182560) (lf 53332220182560)) (node (lf 136348502523915) (lf 891813892295540772) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 2483200005) (lf 7517061131) (lf 7969903274725300846660) (lf 2483200005)) (node (lf 12013887651) (lf 1008905280094470196) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 1130514566271811592) (lf 125908377182403) (lf 125908377182403)) (node (lf 7584202800) (lf 828743704692031500) (lf 7584202800) (lf 7584202800))) (node (node (lf 385031) (lf 9150503878454858579992) (lf 385031) (lf 385031)) (node (lf 58827831894059) (lf 1035930176393625658) (lf 58827831894059) (lf 58827831894059)) (node (lf 129756131049612) (lf 1130525562596212762) (lf 129756131049612) (lf 129756131049612)) (node (lf 966750) (lf 828753600833699860) (lf 966750) (lf 966750))) (node (node (lf 117108525670547) (lf 954848890023739420) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686289) (lf 8043735291414593568844) (lf 11879686289) (lf 11879686289)) (node (lf 53332287234073) (lf 138000521101360) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162411) (lf 7305658335394219212826) (lf 3162411) (lf 3162411))) (node (node (lf 85232590957989897410068490) (lf 136350985551916) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711688377) (lf 126459138850916) (lf 16711688377) (lf 16711688377)) (node (lf 1035953273856082082) (lf 6125012661583527231496) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 810733703893778460) (lf 891813892429758502) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 319495) (lf 6862963498122637312024) (lf 319495) (lf 319495)) (node (lf 15369347237) (lf 112162400469046) (lf 15369347237) (lf 15369347237)) (node (lf 12027736546106405347334) (lf 1130494775330652172) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2023651) (lf 693631313797922828) (lf 2023651) (lf 2023651))) (node (node (lf 1433759) (lf 9150566928849641881624) (lf 1433759) (lf 1433759)) (node (lf 24741897609229) (lf 12885770304) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 1130496975964553252) (lf 16040714443) (lf 16040714443)) (node (lf 3178761) (lf 8191246162823429537812) (lf 3178761) (lf 3178761))) (node (node (lf 7822230220957683957892) (lf 9150593952646429409308) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388627) (lf 9150566957436944203852) (lf 12282388627) (lf 12282388627)) (node (lf 51683154083914) (lf 1103490773510832196) (lf 51683154083914) (lf 51683154083914)) (node (lf 3211591) (lf 891802890870751264) (lf 3211591) (lf 3211591))) (node (node (lf 15944730714125) (lf 1116987273641852972) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953542831) (lf 9150612001129799385178) (lf 12953542831) (lf 12953542831)) (node (lf 15504007367) (lf 828752500516749320) (lf 15504007367) (lf 15504007367)) (node (lf 98960878764043) (lf 882806693443436586) (lf 98960878764043) (lf 98960878764043))))) (node (node (node (node (lf 286739) (lf 112157702848523) (lf 972874282441506864) (lf 286739)) (node (lf 1302683) (lf 7822338320538517733428) (lf 1302683) (lf 1302683)) (node (lf 1597507) (lf 1117018059967430756) (lf 1597507) (lf 1597507)) (node (lf 60480320978986) (lf 7969786148149640167432) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 614411) (lf 7527109335172172431384) (lf 614411) (lf 614411)) (node (lf 12282355879) (lf 8486484158687564480566) (lf 12282355879) (lf 12282355879)) (node (lf 58829979623499) (lf 1130534358286712852) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712130743) (lf 909828289194442764) (lf 16712130743) (lf 16712130743))) (node (node (lf 1543675923) (lf 8412526031313100505116) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 1008922871206674504) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 138001058676774) (lf 14295916739) (lf 14295916739)) (node (lf 3227925) (lf 765694405394120726) (lf 3227925) (lf 3227925))) (node (node (lf 48930482233367) (lf 837764096207568940) (lf 48930482233367) (lf 48930482233367)) (node (lf 64874877435926) (lf 8486484175180238897236) (lf 64874877435926) (lf 64874877435926)) (node (lf 123160269373598) (lf 6124949611188743929864) (lf 123160269373598) (lf 123160269373598)) (node (lf 3285391) (lf 972886377069330464) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 119853881704455) (lf 972888582535184458) (lf 1335443)) (node (lf 87046201075363972919787536) (lf 125356405981236) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1613893) (lf 1103473177297993736) (lf 1613893) (lf 1613893)) (node (lf 7449960495) (lf 909801896888844296) (lf 7449960495) (lf 7449960495))) (node (node (lf 112711552835717) (lf 10201137176) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416491657) (lf 918836585679126586) (lf 12416491657) (lf 12416491657)) (node (lf 42336231399437) (lf 1130534358420930582) (lf 42336231399437) (lf 42336231399437)) (node (lf 16711884985) (lf 7969669061156398088212) (lf 16711884985) (lf 16711884985))) (node (node (lf 1220629) (lf 864776897476165660) (lf 1220629) (lf 1220629)) (node (lf 35737416622125) (lf 123152416637000) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098997070630109380) (lf 1130514568553513002) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3244321) (lf 8191246163922941165590) (lf 3244321) (lf 3244321))) (node (node (lf 972861642219094152) (lf 8043735273822407524396) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953526455) (lf 1117009263874408532) (lf 12953526455) (lf 12953526455)) (node (lf 140752589668568) (lf 675614713043927048) (lf 140752589668568) (lf 140752589668568)) (node (lf 83571943997464) (lf 1071957877390688292) (lf 83571943997464) (lf 83571943997464)))) (node (node (node (lf 11074084997) (lf 136347495825419) (lf 7969903275824812474438) (lf 11074084997)) (node (lf 55528894275619) (lf 1035926877456089140) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377182341) (lf 1130522262853320712) (lf 125908377182341) (lf 125908377182341)) (node (lf 974931) (lf 666609716033650700) (lf 974931) (lf 974931))) (node (node (lf 81605370723245044590002182) (lf 8486457120597125791768) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884532267569981440010) (lf 954868679756546112) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 138000118136864) (lf 5436465227) (lf 5436465227)) (node (lf 17248821441) (lf 7231916391796985692180) (lf 17248821441) (lf 17248821441))) (node (node (lf 117108525703317) (lf 123155772080156) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466419) (lf 954875278302806092) (lf 1466419) (lf 1466419)) (node (lf 136904298930389) (lf 134703329247300) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309867) (lf 891813891624452122) (lf 3309867) (lf 3309867))) (node (node (lf 102814874558611) (lf 981879284283686956) (lf 102814874558611) (lf 102814874558611)) (node (lf 1531963) (lf 15435907174) (lf 1531963) (lf 1531963)) (node (lf 55531914428452) (lf 693629114774667272) (lf 55531914428452) (lf 55531914428452)) (node (lf 954848891969896476) (lf 999900283486847014) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 1368199) (lf 774702705905336344) (lf 1368199) (lf 1368199)) (node (lf 99517413499013) (lf 9150503894947532996662) (lf 99517413499013) (lf 99517413499013)) (node (lf 126457193447558) (lf 134702523580428) (lf 126457193447558) (lf 126457193447558)) (node (lf 2056403) (lf 891789696731185164) (lf 2056403) (lf 2056403))) (node (node (lf 1187857) (lf 9150593950447406153752) (lf 1187857) (lf 1187857)) (node (lf 24741830492172) (lf 981890279399964736) (lf 24741830492172) (lf 24741830492172)) (node (lf 1071978770998051014) (lf 138001058660388) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3293449) (lf 1071938082557263892) (lf 3293449) (lf 3293449))) (node (node (lf 84022336846697872777953286) (lf 1035913683316555804) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482805) (lf 1026932872743518284) (lf 1482805) (lf 1482805)) (node (lf 122610245066955) (lf 134703462613062) (lf 122610245066955) (lf 122610245066955)) (node (lf 3342663) (lf 91264834125856) (lf 3342663) (lf 3342663))) (node (node (lf 15944663597068) (lf 8264961099116549947444) (lf 15944663597068) (lf 15944663597068)) (node (lf 12550856879) (lf 1117012562409242714) (lf 12550856879) (lf 12550856879)) (node (lf 16577781959) (lf 6272640657369000624136) (lf 16577781959) (lf 16577781959)) (node (lf 1026919677798285323) (lf 999900283755282474) (lf 1026919677798285323) (lf 1026919677798285323))))) (node (node (node (node (lf 1106053) (lf 15033491552) (lf 891820490707484740) (lf 1106053)) (node (lf 1826975) (lf 8486421107193269551156) (lf 1826975) (lf 1826975)) (node (lf 5570650179) (lf 136347495825514) (lf 5570650179) (lf 5570650179)) (node (lf 15906676909) (lf 101164197216264) (lf 15906676909) (lf 15906676909))) (node (node (lf 1663115) (lf 8486340027006813945880) (lf 1663115) (lf 1663115)) (node (lf 11879637157) (lf 1008906379203444790) (lf 11879637157) (lf 11879637157)) (node (lf 99740291233317385788735498) (lf 1130493676490096662) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121139288) (lf 1071957875780075532) (lf 8121139288) (lf 8121139288))) (node (node (lf 1812127763) (lf 819740898920677404) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 1117009263874179144) (lf 7449468967) (lf 7449468967)) (node (lf 981901281160872082) (lf 1130512369261789222) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3211543) (lf 7969786155846221561878) (lf 3211543) (lf 3211543))) (node (node (lf 48929945329673) (lf 954857684640268332) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107859607) (lf 8486511196778003169364) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 7305541231908302716936) (lf 1843297) (lf 1843297)) (node (lf 83571943604235) (lf 122052099571744) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 1089541) (lf 123152819290119) (lf 130854232637520) (lf 1089541)) (node (lf 2885984291) (lf 136351522422836) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 1130500272620437512) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040902862) (lf 8191327221019652587528) (lf 16040902862) (lf 16040902862))) (node (node (lf 7527046280383705464964) (lf 1116976278525247512) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1515697) (lf 119859250413626) (lf 1515697) (lf 1515697)) (node (lf 42336164282380) (lf 1130496975293464602) (lf 42336164282380) (lf 42336164282380)) (node (lf 2105595) (lf 7969687075554907602964) (lf 2105595) (lf 2105595))) (node (node (lf 46732801155093) (lf 1008892084880998428) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446929) (lf 125351439925320) (lf 62126769446929) (lf 62126769446929)) (node (lf 1777753) (lf 1130534359763107882) (lf 1777753) (lf 1777753)) (node (lf 3195173) (lf 1071939182068891670) (lf 3195173) (lf 3195173))) (node (node (lf 1269787) (lf 954857686519414828) (lf 1269787) (lf 1269787)) (node (lf 136901614297241) (lf 14630600794) (lf 136901614297241) (lf 136901614297241)) (node (lf 7181475939) (lf 828744803935240200) (lf 7181475939) (lf 7181475939)) (node (lf 10201653272) (lf 891802891542118436) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 13221601413) (lf 7822122132363240767512) (lf 8191327255104513048646) (lf 13221601413)) (node (lf 10773348927598900822020) (lf 1116991671688364084) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1026937276495052932) (lf 1103463281961631756) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 679987) (lf 6272568601973985820684) (lf 679987) (lf 679987))) (node (node (lf 1433745) (lf 123155503644696) (lf 1433745) (lf 1433745)) (node (lf 6862972516324592599178) (lf 116561118134336) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 138001997414432) (lf 5302214727) (lf 5302214727)) (node (lf 3195139) (lf 101165002522644) (lf 3195139) (lf 3195139))) (node (node (lf 99516339626117) (lf 10469900316) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959873587) (lf 123158993305676) (lf 3959873587) (lf 3959873587)) (node (lf 136354476007636) (lf 16443179088) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260721) (lf 1071957876719599642) (lf 3260721) (lf 3260721))) (node (node (lf 6862900449933387776138) (lf 9150593961442522431532) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 3959767066) (lf 16643981418) (lf 3959767066) (lf 3959767066)) (node (lf 15906676901) (lf 101164196823048) (lf 15906676901) (lf 15906676901)) (node (lf 85769020735499) (lf 7969876236634862157862) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 40133852274697) (lf 98966247473176) (lf 40133852274697) (lf 40133852274697)) (node (lf 8412526040113556504708) (lf 8486457137089800208438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 134699570298892) (lf 48933166964805) (lf 48933166964805)) (node (lf 1728691) (lf 7969732107153134878732) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 9150611964845915668504) (lf 5435957261) (lf 5435957261)) (node (lf 95119232770189) (lf 9150611986836148224064) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418185) (lf 1130514568150859812) (lf 62127843418185) (lf 62127843418185)) (node (lf 3244301) (lf 747680004065984534) (lf 3244301) (lf 3244301))) (node (node (lf 100615582834835) (lf 1116978477548830748) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557064724) (lf 112157703094348) (lf 3557064724) (lf 3557064724)) (node (lf 1126021967331868874) (lf 1130534361642156102) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3342667) (lf 96762392346656) (lf 3342667) (lf 3342667))) (node (node (lf 10537353364) (lf 9150422829054728552500) (lf 10537353364) (lf 10537353364)) (node (lf 105565600006302) (lf 9150612004428334268512) (lf 105565600006302) (lf 105565600006302)) (node (lf 127008828350631) (lf 7305658325498614562824) (lf 127008828350631) (lf 127008828350631)) (node (lf 102262098051083) (lf 882806693846089776) (lf 102262098051083) (lf 102262098051083)))))) (node (node (node (node (node (lf 155653) (lf 1105992) (lf 1071957878195994672) (lf 155653)) (node (lf 2214846491) (lf 918833285130944564) (lf 2214846491) (lf 2214846491)) (node (lf 532528) (lf 1117015860944126048) (lf 532528) (lf 532528)) (node (lf 16711999717) (lf 7231889363602151653384) (lf 16711999717) (lf 16711999717))) (node (node (lf 9731907717) (lf 7822239225953552613400) (lf 9731907717) (lf 9731907717)) (node (lf 10846928735012479320070) (lf 123157516910646) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852101) (lf 137998641659924) (lf 48933703852101) (lf 48933703852101)) (node (lf 2007221) (lf 7969759128750899150860) (lf 2007221) (lf 2007221))) (node (node (lf 5436088337) (lf 94568469331996) (lf 5436088337) (lf 5436088337)) (node (lf 792728653582860428) (lf 13690830920) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553310987325458780586000) (lf 1130525563267301412) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3211535) (lf 972859988789952534) (lf 3211535) (lf 3211535))) (node (node (lf 819742003801809030) (lf 9150395803058917769260) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1098979476296319124) (lf 125358553464916) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1826911) (lf 138003608223824) (lf 1826911) (lf 1826911)) (node (lf 3342673) (lf 12348686368) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1138823) (lf 15436177510) (lf 1071964475802632260) (lf 1138823)) (node (lf 35736342732817) (lf 8412670159695316156468) (lf 35736342732817) (lf 35736342732817)) (node (lf 15235326147) (lf 1103464381204840456) (lf 15235326147) (lf 15235326147)) (node (lf 7584211051) (lf 7453367386077380771848) (lf 7584211051) (lf 7584211051))) (node (node (lf 81000834017446539126980612) (lf 8043645190834743672856) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450151) (lf 9150611981338590085174) (lf 1450151) (lf 1450151)) (node (lf 927853687049044106) (lf 138001058545686) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 141303956299993) (lf 972854491232206860) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12013707411) (lf 819740901605031964) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 868424) (lf 11745452199) (lf 11745452199)) (node (lf 48384216547348) (lf 1130525563401519142) (lf 48384216547348) (lf 48384216547348)) (node (lf 3162395) (lf 999900282413105174) (lf 3162395) (lf 3162395))) (node (node (lf 101715094462601) (lf 94565114118188) (lf 101715094462601) (lf 101715094462601)) (node (lf 16577388695) (lf 1026937270387376212) (lf 16577388695) (lf 16577388695)) (node (lf 53332622901328) (lf 666607513789169672) (lf 53332622901328) (lf 53332622901328)) (node (lf 123154362793995) (lf 828759099465662500) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 1409392645) (lf 125351842578443) (lf 7969885260326791331908) (lf 1409392645)) (node (lf 11476983971) (lf 981883682330198068) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 1103490769484300296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407076245678) (lf 6124985642184786214924) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 253963) (lf 8486421091800106762264) (lf 253963) (lf 253963)) (node (lf 32438747504683) (lf 981886980462428218) (lf 32438747504683) (lf 32438747504683)) (node (lf 130305886822541) (lf 1130514567479771162) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986864223) (lf 972858889278324756) (lf 7986864223) (lf 7986864223))) (node (node (lf 99516071190675) (lf 8043735265026314502172) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702701) (lf 136347495776328) (lf 11879702701) (lf 11879702701)) (node (lf 48933972287513) (lf 1130512369932877872) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260711) (lf 84667764310042) (lf 3260711) (lf 3260711))) (node (node (lf 50031738707987) (lf 126455380754476) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622837) (lf 15033253984) (lf 16711622837) (lf 16711622837)) (node (lf 15369789603) (lf 8191029983444245594120) (lf 15369789603) (lf 15369789603)) (node (lf 1116976279532273688) (lf 828755801064947750) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 1105927) (lf 702645112269930520) (lf 1071978764487606352) (lf 1105927)) (node (lf 125906229436579) (lf 100062672257078) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630151028807) (lf 1103472078054785036) (lf 56630151028807) (lf 56630151028807)) (node (lf 2007251) (lf 828747003226963980) (lf 2007251) (lf 2007251))) (node (node (lf 1302663) (lf 136349643374616) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 123158187999296) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 138004682096672) (lf 7449862223) (lf 7449862223)) (node (lf 3293443) (lf 882786896194338836) (lf 3293443) (lf 3293443))) (node (node (lf 7822122132367603810436) (lf 8486511165991677591580) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170899) (lf 8412697194487219961932) (lf 12148170899) (lf 12148170899)) (node (lf 1794139) (lf 138003608961118) (lf 1794139) (lf 1794139)) (node (lf 3227973) (lf 909811792493494298) (lf 3227973) (lf 3227973))) (node (node (lf 1286173) (lf 9150620983040286703660) (lf 1286173) (lf 1286173)) (node (lf 102816351084699) (lf 8486529214475047567450) (lf 102816351084699) (lf 102816351084699)) (node (lf 61029808136231) (lf 972852292208558088) (lf 61029808136231) (lf 61029808136231)) (node (lf 94565516541963) (lf 828759099868315690) (lf 94565516541963) (lf 94565516541963))))) (node (node (node (node (lf 155659) (lf 13691314252) (lf 891809488611885104) (lf 155659)) (node (lf 6375596059) (lf 98963160629300) (lf 6375596059) (lf 6375596059)) (node (lf 17248559289) (lf 9150621013826612281444) (lf 17248559289) (lf 17248559289)) (node (lf 16644882660) (lf 7231916385199915925512) (lf 16644882660) (lf 16644882660))) (node (node (lf 106507) (lf 819738702179123224) (lf 106507) (lf 106507)) (node (lf 88859811120685952352403462) (lf 12214730806) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 396360752573218824) (lf 138001058529300) (lf 396360752573218824) (lf 396360752573218824)) (node (lf 974951) (lf 7969786150348663422988) (lf 974951) (lf 974951))) (node (node (lf 11879456905) (lf 6715425576528734748700) (lf 11879456905) (lf 11879456905)) (node (lf 1062946280693858444) (lf 1117004865827602504) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728595) (lf 1103478676869480486) (lf 1728595) (lf 1728595)) (node (lf 3326223) (lf 828753600967917590) (lf 3326223) (lf 3326223))) (node (node (lf 13745439023113) (lf 819749697295401004) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499191) (lf 136353669906516) (lf 1499191) (lf 1499191)) (node (lf 123710025195679) (lf 5534653800828964536328) (lf 123710025195679) (lf 123710025195679)) (node (lf 3318163) (lf 891820483057057824) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 16644104312) (lf 999907981276201030) (lf 1204363)) (node (lf 87046200935750735069642768) (lf 9150539922645040398388) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161633475) (lf 137997836353544) (lf 14161633475) (lf 14161633475)) (node (lf 7584210991) (lf 891787498379329544) (lf 7584210991) (lf 7584210991))) (node (node (lf 112711552868493) (lf 9150449835259330035736) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416589989) (lf 12482838586) (lf 12416589989) (lf 12416589989)) (node (lf 1679437) (lf 134700241387542) (lf 1679437) (lf 1679437)) (node (lf 17249018073) (lf 7231799298206673846292) (lf 17249018073) (lf 17249018073))) (node (node (lf 14161207443) (lf 105563585773596) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 119853881704520) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530389) (lf 138001058709546) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326235) (lf 7453376400973216923670) (lf 3326235) (lf 3326235))) (node (node (lf 119309428007061) (lf 8265060173910305767468) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416639157) (lf 9150621005030519259220) (lf 12416639157) (lf 12416639157)) (node (lf 141302345490649) (lf 666607517010395144) (lf 141302345490649) (lf 141302345490649)) (node (lf 702645113813434392) (lf 101166076264484) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 4630683653) (lf 136348502524010) (lf 972885277557784644) (lf 4630683653)) (node (lf 15235113123) (lf 9150593965840568942644) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 134699301863432) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129789599792) (lf 7231790286609372577804) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 647175) (lf 116558433779736) (lf 647175) (lf 647175)) (node (lf 90067113590792198824411146) (lf 102262098444346) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062962225558880396) (lf 1130534358689366042) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 901214) (lf 7231871355800711905300) (lf 901214) (lf 901214))) (node (node (lf 117110136283283) (lf 954848890426392604) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751766673) (lf 8265096220299510841420) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769369) (lf 1130525564072607792) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195179) (lf 765696604417376282) (lf 3195179) (lf 3195179))) (node (node (lf 87421711769747) (lf 8265123224305089069100) (lf 87421711769747) (lf 87421711769747)) (node (lf 136902151184537) (lf 15301689444) (lf 136902151184537) (lf 136902151184537)) (node (lf 1876069) (lf 828747002958528520) (lf 1876069) (lf 1876069)) (node (lf 810733698323546123) (lf 909828290939273254) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 581639) (lf 7822194189957278826520) (lf 581639) (lf 581639)) (node (lf 12148056197) (lf 8043699250522946633782) (lf 12148056197) (lf 12148056197)) (node (lf 12027736546106338197510) (lf 1130496974353940492) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2023635) (lf 7969687071156861091852) (lf 2023635) (lf 2023635))) (node (node (lf 1695903) (lf 8412724187497681911832) (lf 1695903) (lf 1695903)) (node (lf 26941055082509) (lf 12885819456) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 1103478676735262756) (lf 14966972615) (lf 14966972615)) (node (lf 3211529) (lf 909808493958610964) (lf 3211529) (lf 3211529))) (node (node (lf 7822230220957885309060) (lf 1026906484061798428) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550824099) (lf 1008918473831350348) (lf 12550824099) (lf 12550824099)) (node (lf 51683154083866) (lf 134703328395332) (lf 51683154083866) (lf 51683154083866)) (node (lf 3227975) (lf 90165322481696) (lf 3227975) (lf 3227975))) (node (node (lf 18143888187405) (lf 7822239241346715402292) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953542815) (lf 1035947768177016922) (lf 12953542815) (lf 12953542815)) (node (lf 16577847527) (lf 7231862342004387381256) (lf 16577847527) (lf 16577847527)) (node (lf 918833285130780683) (lf 891813892698193962) (lf 918833285130780683) (lf 918833285130780683))))) (node (node (node (node (lf 548883) (lf 1117004866834595916) (lf 1071953475720052784) (lf 548883)) (node (lf 14966579355) (lf 112162266251316) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 126451354255462) (lf 4765294659) (lf 4765294659)) (node (lf 60480320782378) (lf 882806691161735176) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1155211) (lf 102264782405656) (lf 1155211) (lf 1155211)) (node (lf 15503646887) (lf 981884781439172662) (lf 15503646887) (lf 15503646887)) (node (lf 99739700883462732043010058) (lf 1130488178931875862) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781943) (lf 101164465651724) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 8486313007608072929308) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 1035944469373550664) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 1103489671985922086) (lf 14295916691) (lf 14295916691)) (node (lf 3277077) (lf 828759098526138390) (lf 3277077) (lf 3277077))) (node (node (lf 48929945346057) (lf 9150422824656682041388) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416639155) (lf 981901274113589332) (lf 12416639155) (lf 12416639155)) (node (lf 1008928926708908190) (lf 6493884492663606050824) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3252619) (lf 999907975236206624) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 119854284357643) (lf 999910180299456586) (lf 1597587)) (node (lf 87046201075363972785569808) (lf 126455917625396) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 55530505150531) (lf 1130494775062216712) (lf 55530505150531) (lf 55530505150531)) (node (lf 7449927759) (lf 972852292208951304) (lf 7449927759) (lf 7449927759))) (node (node (lf 112711552966797) (lf 1008889885857742872) (lf 112711552966797) (lf 112711552966797)) (node (lf 1515685) (lf 9150503897146556252218) (lf 1515685) (lf 1515685)) (node (lf 44535388872717) (lf 137999044313114) (lf 44535388872717) (lf 44535388872717)) (node (lf 9445854497302812229816) (lf 828747003763834900) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 29139004465171) (lf 954848888547246108) (lf 29139004465171) (lf 29139004465171)) (node (lf 62126769446959) (lf 123152819290184) (lf 62126769446959) (lf 62126769446959)) (node (lf 1098997070630109332) (lf 138000118448170) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3277089) (lf 909809593470238742) (lf 3277089) (lf 3277089))) (node (node (lf 972878684850667668) (lf 8265096202707324796972) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 136902151184567) (lf 123159932829786) (lf 136902151184567) (lf 136902151184567)) (node (lf 17181712606) (lf 6051207670890045292552) (lf 17181712606) (lf 17181712606)) (node (lf 918817895927611416) (lf 7305793448880598712356) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 13221568645) (lf 6346382606463792283672) (lf 8191264204709729747014) (lf 13221568645)) (node (lf 55528894341157) (lf 1035926877858742324) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276964839618) (lf 1130525561388253192) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 974899) (lf 7969660049559096819724) (lf 974899) (lf 974899))) (node (node (lf 1187979) (lf 954846691403137048) (lf 1187979) (lf 1187979)) (node (lf 102816082665643) (lf 1116998268757803072) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465223) (lf 138000520839200) (lf 5436465223) (lf 5436465223)) (node (lf 141303889002688) (lf 792714903646765076) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 99516071190661) (lf 125354795368476) (lf 99516071190661) (lf 99516071190661)) (node (lf 3691421747) (lf 954875278705459276) (lf 3691421747) (lf 3691421747)) (node (lf 123709622493337) (lf 134703463465030) (lf 123709622493337) (lf 123709622493337)) (node (lf 3178801) (lf 101165405175834) (lf 3178801) (lf 3178801))) (node (node (lf 120407060603027) (lf 9150566939844758159404) (lf 120407060603027) (lf 120407060603027)) (node (lf 32439015923739) (lf 15435956326) (lf 32439015923739) (lf 32439015923739)) (node (lf 6778552356) (lf 738665108095631368) (lf 6778552356) (lf 6778552356)) (node (lf 954848888546885643) (lf 1071957877524906022) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 1630343) (lf 774702706307989528) (lf 1630343) (lf 1630343)) (node (lf 125906229502117) (lf 116560447045686) (lf 125906229502117) (lf 125906229502117)) (node (lf 126457663250566) (lf 138001058463756) (lf 126457663250566) (lf 126457663250566)) (node (lf 2056371) (lf 76971182915596) (lf 2056371) (lf 2056371))) (node (node (lf 1140957193) (lf 8486529178191163850776) (lf 1140957193) (lf 1140957193)) (node (lf 26391299260428) (lf 9150566950839874437184) (lf 26391299260428) (lf 26391299260428)) (node (lf 53331750412361) (lf 1103489671851704356) (lf 53331750412361) (lf 53331750412361)) (node (lf 3326217) (lf 6125012669280108625942) (lf 3326217) (lf 3326217))) (node (node (lf 10256524826167014998022) (lf 1035913683719208988) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3557179428) (lf 9150611993433217990732) (lf 3557179428) (lf 3557179428)) (node (lf 122610245066907) (lf 138001997496390) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162443) (lf 891806189405683744) (lf 3162443) (lf 3162443))) (node (node (lf 17594132365324) (lf 819754095341912116) (lf 17594132365324) (lf 17594132365324)) (node (lf 12550856863) (lf 1117012562409291866) (lf 12550856863) (lf 12550856863)) (node (lf 16577781927) (lf 6494001586253917896712) (lf 16577781927) (lf 16577781927)) (node (lf 98963160465419) (lf 1071957877793341482) (lf 98963160465419) (lf 98963160465419))))) (node (node (node (node (lf 1138821) (lf 15033171979) (lf 909834889216999492) (lf 1138821)) (node (lf 35736342749213) (lf 918833287546896436) (lf 35736342749213) (lf 35736342749213)) (node (lf 6644392003) (lf 1103458883646619656) (lf 6644392003) (lf 6644392003)) (node (lf 15906480301) (lf 972878683709308936) (lf 15906480301) (lf 15906480301))) (node (node (lf 1155085) (lf 837753100688637976) (lf 1155085) (lf 1155085)) (node (lf 12416508069) (lf 1008906379606097974) (lf 12416508069) (lf 12416508069)) (node (lf 120410416455883) (lf 1130494776001740822) (lf 120410416455883) (lf 120410416455883)) (node (lf 991350) (lf 7969876222341210996748) (lf 991350) (lf 991350))) (node (node (lf 3422740499) (lf 7822239228152575868956) (lf 3422740499) (lf 3422740499)) (node (lf 11879702699) (lf 14630469704) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 1130514568285077542) (lf 1744981) (lf 1744981)) (node (lf 3227927) (lf 882806692101259286) (lf 3227927) (lf 3227927))) (node (node (lf 48930482233353) (lf 11543314476) (lf 48930482233353) (lf 48930482233353)) (node (lf 12282388647) (lf 1008922871877861460) (lf 12282388647) (lf 12282388647)) (node (lf 53332690018385) (lf 630578719991365640) (lf 53332690018385) (lf 53332690018385)) (node (lf 105562176487435) (lf 999917870841004064) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 872488965) (lf 123154362925152) (lf 999917876880851032) (lf 872488965)) (node (lf 2886000675) (lf 8265123228703135580212) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 134702523547656) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040902830) (lf 5534689831825006821388) (lf 16040902830) (lf 16040902830))) (node (node (lf 7527046286980976582794) (lf 7822338305145354944536) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1450121) (lf 123157785346106) (lf 1450121) (lf 1450121)) (node (lf 43985633050636) (lf 1130500273828397082) (lf 43985633050636) (lf 43985633050636)) (node (lf 2056429) (lf 101165002129428) (lf 2056429) (lf 2056429))) (node (node (lf 46732801187861) (lf 85769423749148) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215908654132681342992) (lf 1117018059967332424) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287332425) (lf 134702523875376) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309861) (lf 8191327228716233981974) (lf 3309861) (lf 3309861))) (node (node (lf 50029725442067) (lf 9150539918246993887276) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953526453) (lf 14630649946) (lf 12953526453) (lf 12953526453)) (node (lf 6778806339) (lf 7231799291609604079624) (lf 6778806339) (lf 6778806339)) (node (lf 981868287690473483) (lf 7969885242734605287460) (lf 981868287690473483) (lf 981868287690473483)))) (node (node (node (lf 11074183301) (lf 85772107743256) (lf 999910174259544138) (lf 11074183301)) (node (lf 11611185315) (lf 9150422830154240180278) (lf 11611185315) (lf 11611185315)) (node (lf 8412670172895966150788) (lf 1130484879725854732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 64877763379250) (lf 828744804203675660) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1695889) (lf 125354526933016) (lf 1695889) (lf 1695889)) (node (lf 783720904639398026) (lf 8043735284817523802176) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 138002265882656) (lf 6375989323) (lf 6375989323)) (node (lf 3219847) (lf 972878684514615316) (lf 3219847) (lf 3219847))) (node (node (lf 117108525670533) (lf 136349911810076) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959840787) (lf 125358016593996) (lf 3959840787) (lf 3959840787)) (node (lf 123159866671256) (lf 16845832272) (lf 123159866671256) (lf 123159866671256)) (node (lf 3309873) (lf 7305793443383040573466) (lf 3309873) (lf 3309873))) (node (node (lf 8043492070650799079562) (lf 1026915280557473836) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 32438948806682) (lf 16643981424) (lf 32438948806682) (lf 32438948806682)) (node (lf 15369543845) (lf 882780298318970888) (lf 15369543845) (lf 15369543845)) (node (lf 85769423388683) (lf 891803991053746214) (lf 85769423388683) (lf 85769423388683)))) (node (node (node (lf 9739988966106397196292) (lf 8412526029114077249560) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368103) (lf 954863183674900534) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 137998105182220) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224480056518695862450) (lf 828753600296828940) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214731785) (lf 1116976278525526040) (lf 2214731785) (lf 2214731785)) (node (lf 130303739125901) (lf 1035933474525855808) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192781) (lf 134701180911652) (lf 62128917192781) (lf 62128917192781)) (node (lf 3260685) (lf 101165136347158) (lf 3260685) (lf 3260685))) (node (node (lf 100615985504407) (lf 810742495758942252) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973740181) (lf 1117004865827848268) (lf 101716973740181) (lf 101716973740181)) (node (lf 1126021967331868826) (lf 138002265931850) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3178833) (lf 972874282441244704) (lf 3178833) (lf 3178833))) (node (node (lf 10537353356) (lf 864790089333997620) (lf 10537353356) (lf 10537353356)) (node (lf 105565599940766) (lf 1035951066711900256) (lf 105565599940766) (lf 105565599940766)) (node (lf 135805726941351) (lf 7453232278088559411208) (lf 135805726941351) (lf 135805726941351)) (node (lf 105562176553024) (lf 891813893100847152) (lf 105562176553024) (lf 105562176553024)))))) (node (node (node (node (node (lf 286725) (lf 589835) (lf 7305793455477668479024) (lf 286725)) (node (lf 2214846487) (lf 954862082686779444) (lf 2214846487) (lf 2214846487)) (node (lf 532512) (lf 1117015860944175200) (lf 532512) (lf 532512)) (node (lf 1892581) (lf 7305676339897124077576) (lf 1892581) (lf 1892581))) (node (node (lf 10268778629) (lf 100065759117336) (lf 10268778629) (lf 10268778629)) (node (lf 10847144907794593103878) (lf 125356540198966) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120437257) (lf 1103472078591655956) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023543) (lf 8191120057635816423436) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 8486276978811053899804) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693907620) (lf 1008918473160097864) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553901283135817486237712) (lf 1103512761596231716) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3244303) (lf 828752501456273430) (lf 3244303) (lf 3244303))) (node (node (lf 819742003734659206) (lf 100067101294636) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9002839869819446395028) (lf 126458065109076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510338139) (lf 138004682096720) (lf 6510338139) (lf 6510338139)) (node (lf 3342681) (lf 118759604551712) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1204359) (lf 1106032) (lf 909835988728627270) (lf 1204359)) (node (lf 53330676293661) (lf 8486457135990288580660) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624729795) (lf 1130485978969063432) (lf 13624729795) (lf 13624729795)) (node (lf 62129856929839) (lf 882780299124572168) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 81000834017453136398098442) (lf 8412580072309605793816) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12416508041) (lf 9150620988537844842550) (lf 12416508041) (lf 12416508041)) (node (lf 981897982156300426) (lf 1130511268676403222) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16712130777) (lf 8191327223218675843084) (lf 16712130777) (lf 16712130777))) (node (node (lf 14161191059) (lf 9150404801462079504412) (lf 14161191059) (lf 14161191059)) (node (lf 1433771) (lf 917576) (lf 1433771) (lf 1433771)) (node (lf 46734747664404) (lf 1103512761730449446) (lf 46734747664404) (lf 46734747664404)) (node (lf 3195163) (lf 1071957876451164182) (lf 3195163) (lf 3195163))) (node (node (lf 119307280507017) (lf 94565516771372) (lf 119307280507017) (lf 119307280507017)) (node (lf 135801968320663) (lf 1026937270790029396) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332622901280) (lf 828743704423596040) (lf 53332622901280) (lf 53332622901280)) (node (lf 126452897726475) (lf 7969786163542802956324) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 2483134469) (lf 126450951569419) (lf 8191246189211708604484) (lf 2483134469)) (node (lf 12013854883) (lf 9150566944242804670516) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 1130512367248523272) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856716849) (lf 6272559594774731063308) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 385035) (lf 918817893981454360) (lf 385035) (lf 385035)) (node (lf 58827026571307) (lf 981886980865081402) (lf 58827026571307) (lf 58827026571307)) (node (lf 129756131049668) (lf 137999044706330) (lf 129756131049668) (lf 129756131049668)) (node (lf 7919747166) (lf 828752501322055700) (lf 7919747166) (lf 7919747166))) (node (node (lf 117108257235091) (lf 8412670146501176623132) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460911) (lf 136347495825480) (lf 12953460911) (lf 12953460911)) (node (lf 66526426865689) (lf 1130514568956166192) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309863) (lf 972862187813208090) (lf 3309863) (lf 3309863))) (node (node (lf 85231410240267290920763402) (lf 11543593004) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136901614280857) (lf 15033303136) (lf 136901614280857) (lf 136901614280857)) (node (lf 15504007363) (lf 8781325793804024987656) (lf 15504007363) (lf 15504007363)) (node (lf 774704900767711243) (lf 828759099599880230) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 73735) (lf 9150287705672744402968) (lf 8781650096957661364312) (lf 73735)) (node (lf 12148121765) (lf 100063074910262) (lf 12148121765) (lf 12148121765)) (node (lf 12027628456416746422278) (lf 1130493675819008012) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2007219) (lf 7305604284502109274124) (lf 2007219) (lf 2007219))) (node (node (lf 1433735) (lf 8412697165899917639704) (lf 1433735) (lf 1433735)) (node (lf 26941055131685) (lf 125357211287616) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 1103473179177041956) (lf 13893198023) (lf 13893198023)) (node (lf 3318163) (lf 891794095449096212) (lf 3318163) (lf 3318163))) (node (node (lf 7822230220957885309074) (lf 1008892085552283676) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12550856883) (lf 981896876067078220) (lf 12550856883) (lf 12550856883)) (node (lf 52232909905995) (lf 134706147819630) (lf 52232909905995) (lf 52232909905995)) (node (lf 3342661) (lf 8191327230915257237530) (lf 3342661) (lf 3342661))) (node (node (lf 18143888236565) (lf 94565517049900) (lf 18143888236565) (lf 18143888236565)) (node (lf 1126002723126591642) (lf 1026940568922259546) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 65427854647335) (lf 999873890375434248) (lf 65427854647335) (lf 65427854647335)) (node (lf 1116987274648551468) (lf 7305703380186586021930) (lf 1116987274648551468) (lf 1116987274648551468))))) (node (node (node (node (lf 286731) (lf 13690830859) (lf 7969885249331675054128) (lf 286731)) (node (lf 6375596055) (lf 98963563282484) (lf 6375596055) (lf 6375596055)) (node (lf 17248559281) (lf 125351842627684) (lf 17248559281) (lf 17248559281)) (node (lf 61030076604459) (lf 7305703361494888349704) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 221195) (lf 819738702581776408) (lf 221195) (lf 221195)) (node (lf 12282290339) (lf 136351656640566) (lf 12282290339) (lf 12282290339)) (node (lf 1663051) (lf 1103489670777962516) (lf 1663051) (lf 1663051)) (node (lf 974903) (lf 882806691430170636) (lf 974903) (lf 974903))) (node (node (lf 96766755176584) (lf 7822230220953321111580) (lf 96766755176584) (lf 96766755176584)) (node (lf 1433647) (lf 14227767368) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 1130500274633703462) (lf 6107603027) (lf 6107603027)) (node (lf 3178773) (lf 7305658333195195957270) (lf 3178773) (lf 3178773))) (node (node (lf 48929945346069) (lf 819749697698054188) (lf 48929945346069) (lf 48929945346069)) (node (lf 65424633159703) (lf 8265123246295321624660) (lf 65424633159703) (lf 65424633159703)) (node (lf 123160269373646) (lf 5682227753418909384712) (lf 123160269373646) (lf 123160269373646)) (node (lf 3342687) (lf 107757508788256) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1335435) (lf 16643981323) (lf 1071965575314260038) (lf 1335435)) (node (lf 87046201075363972919820312) (lf 119858847760436) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 15235375299) (lf 1103472077786349576) (lf 15235375299) (lf 15235375299)) (node (lf 7449960551) (lf 7969885227341442498568) (lf 7449960551) (lf 7449960551))) (node (node (lf 95118293049477) (lf 918817891968155672) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879620745) (lf 102262098165818) (lf 11879620745) (lf 11879620745)) (node (lf 44535388921925) (lf 137998776270870) (lf 44535388921925) (lf 44535388921925)) (node (lf 17249018041) (lf 7305586274501646270484) (lf 17249018041) (lf 17249018041))) (node (node (lf 12013756563) (lf 8412580074508629049372) (lf 12013756563) (lf 12013756563)) (node (lf 1958063) (lf 119854284357704) (lf 1958063) (lf 1958063)) (node (lf 117112149942421) (lf 1130511270018580522) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178785) (lf 891795194960723990) (lf 3178785) (lf 3178785))) (node (node (lf 119309428007049) (lf 9150503889449974857772) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107974297) (lf 116555749605460) (lf 101717107974297) (lf 101717107974297)) (node (lf 140752589668568) (lf 7969660047360073564168) (lf 140752589668568) (lf 140752589668568)) (node (lf 702645106632753163) (lf 972878685588357156) (lf 702645106632753163) (lf 702645106632753163)))) (node (node (node (lf 9463472261) (lf 136347495776267) (lf 999906875724660804) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 8486529193584326639668) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289221) (lf 137997836746760) (lf 117111747289221) (lf 117111747289221)) (node (lf 7583957040) (lf 7305577262904345001996) (lf 7583957040) (lf 7583957040))) (node (node (lf 385055) (lf 8043735262827291246616) (lf 385055) (lf 385055)) (node (lf 90068884478223274941366282) (lf 1116994970223198266) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129756131000460) (lf 137999715434528) (lf 129756131000460) (lf 129756131000460)) (node (lf 17249018081) (lf 747678907372978196) (lf 17249018081) (lf 17249018081))) (node (node (lf 86321931657349) (lf 9150539909450900865052) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953460881) (lf 8412670172889455689804) (lf 12953460881) (lf 12953460881)) (node (lf 66526426767385) (lf 1103512762401538096) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244331) (lf 7305703371390492999706) (lf 3244331) (lf 3244331))) (node (node (lf 102815008792731) (lf 8486484153190006341676) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622809) (lf 15301738596) (lf 16711622809) (lf 16711622809)) (node (lf 6778798148) (lf 7231817306008113594376) (lf 6778798148) (lf 6778798148)) (node (lf 810733704162213916) (lf 101166210482214) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 1122439) (lf 94568200896536) (lf 1122439) (lf 1122439)) (node (lf 15369412773) (lf 918834386655871030) (lf 15369412773) (lf 15369412773)) (node (lf 113263053914246) (lf 1103478675124649996) (lf 113263053914246) (lf 113263053914246)) (node (lf 2023603) (lf 765688905285763084) (lf 2023603) (lf 2023603))) (node (node (lf 1695919) (lf 1008889886529028120) (lf 1695919) (lf 1695919)) (node (lf 26391299309604) (lf 136352327729216) (lf 26391299309604) (lf 26391299309604)) (node (lf 16040714439) (lf 1130500274499485732) (lf 16040714439) (lf 16040714439)) (node (lf 3227913) (lf 972858889278717972) (lf 3227913) (lf 3227913))) (node (node (lf 30238247673875) (lf 1026906484464451612) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550824083) (lf 9150593979034708475980) (lf 12550824083) (lf 12550824083)) (node (lf 51683154018330) (lf 1103500669115629636) (lf 51683154018330) (lf 51683154018330)) (node (lf 3260743) (lf 101166210138144) (lf 3260743) (lf 3260743))) (node (node (lf 17594132414484) (lf 100067638165556) (lf 17594132414484) (lf 17594132414484)) (node (lf 12953510063) (lf 1035947768579670106) (lf 12953510063) (lf 12953510063)) (node (lf 16040911047) (lf 738665111048454152) (lf 16040911047) (lf 16040911047)) (node (lf 954862086109429812) (lf 101166478917674) (lf 954862086109429812) (lf 954862086109429812))))) (node (node (node (node (lf 548899) (lf 14630838362) (lf 8781623053369664536624) (lf 548899)) (node (lf 1302679) (lf 8265060178308352278580) (lf 1302679) (lf 1302679)) (node (lf 5033730115) (lf 1117019159479009382) (lf 5033730115) (lf 5033730115)) (node (lf 58830449360938) (lf 891813890416492552) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1269899) (lf 8043618169236979400728) (lf 1269899) (lf 1269899)) (node (lf 127005875298467) (lf 981884781841825846) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 137998775877654) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136356019617974) (lf 972878683977744396) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 3422724115) (lf 810733702350274588) (lf 3422724115) (lf 3422724115)) (node (lf 3154468903) (lf 116555346772040) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 1130511269750145062) (lf 14698569923) (lf 14698569923)) (node (lf 3293461) (lf 7305703369191469744150) (lf 3293461) (lf 3293461))) (node (node (lf 18143619751945) (lf 8043645201829859950636) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416639143) (lf 981901274516242516) (lf 12416639143) (lf 12416639143)) (node (lf 123160269275294) (lf 828739306377019400) (lf 123160269275294) (lf 123160269275294)) (node (lf 3187075) (lf 111056043720736) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597603) (lf 119856096477274) (lf 118759604551760) (lf 1597603)) (node (lf 1335331) (lf 12080463924) (lf 1335331) (lf 1335331)) (node (lf 55531042021443) (lf 1130496974085505032) (lf 55531042021443) (lf 55531042021443)) (node (lf 7449927727) (lf 999873890375827464) (lf 7449927727) (lf 7449927727))) (node (node (lf 6346382602072256233604) (lf 1026904284635660312) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351817) (lf 116560715481146) (lf 1351817) (lf 1351817)) (node (lf 43985633099844) (lf 1130493676758532122) (lf 43985633099844) (lf 43985633099844)) (node (lf 2056411) (lf 7305604288900155785236) (lf 2056411) (lf 2056411))) (node (node (lf 29139004497941) (lf 10469572636) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446957) (lf 1117015860944044104) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098995421161226388) (lf 1130522265135022122) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326241) (lf 972859988790345750) (lf 3326241) (lf 3326241))) (node (node (lf 972878684850667656) (lf 8486457131592242069548) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12416639129) (lf 125358956118106) (lf 12416639129) (lf 12416639129)) (node (lf 17181712600) (lf 6124994647185017716744) (lf 17181712600) (lf 17181712600)) (node (lf 954846692946640920) (lf 882795692287361060) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 10000375941) (lf 6715317487938654404632) (lf 972886377069412422) (lf 10000375941)) (node (lf 10773132750418740527108) (lf 98963563561012) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 954875284410613892) (lf 1103512759717183496) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 811091) (lf 8191020978444014092300) (lf 811091) (lf 811091))) (node (node (lf 1187975) (lf 9150539907251877609496) (lf 1187975) (lf 1187975)) (node (lf 102815948431523) (lf 918839884214009920) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 16443179040) (lf 6376005711) (lf 6376005711)) (node (lf 3162371) (lf 882806691967041556) (lf 3162371) (lf 3162371))) (node (node (lf 117108257235077) (lf 126454307012636) (lf 117108257235077) (lf 117108257235077)) (node (lf 3959857203) (lf 9150539935839179931724) (lf 3959857203) (lf 3959857203)) (node (lf 136903762026649) (lf 138001998348358) (lf 136903762026649) (lf 136903762026649)) (node (lf 3211569) (lf 972878684917268506) (lf 3211569) (lf 3211569))) (node (node (lf 120409073885339) (lf 8486511174787770613804) (lf 120409073885339) (lf 120409073885339)) (node (lf 3959832618) (lf 136354877866086) (lf 3959832618) (lf 3959832618)) (node (lf 15369789637) (lf 747672307484590088) (lf 15369789637) (lf 15369789637)) (node (lf 981870490002604060) (lf 7305793449980110340134) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 1122313) (lf 9150359763266782461976) (lf 1122313) (lf 1122313)) (node (lf 125905692565637) (lf 8043735279319965663286) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177349128326) (lf 1130512367516958732) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859795) (lf 972854491231813644) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 1026904285038542872) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292645) (lf 8412724209487914467392) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434569) (lf 1103490771363348516) (lf 62127843434569) (lf 62127843434569)) (node (lf 3178765) (lf 828747003898052630) (lf 3178765) (lf 3178765))) (node (node (lf 10256632915856673923078) (lf 85769424027676) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 3557179412) (lf 1035940071595622476) (lf 3557179412) (lf 3557179412)) (node (lf 122610245001371) (lf 1103500669249847366) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195211) (lf 101166881308704) (lf 3195211) (lf 3195211))) (node (node (lf 86322065875085) (lf 9150404814656219037748) (lf 86322065875085) (lf 86322065875085)) (node (lf 864793395251757214) (lf 1026943867457142880) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 15503777959) (lf 828753600028393480) (lf 15503777959) (lf 15503777959)) (node (lf 98963563118603) (lf 7453376411968333201450) (lf 98963563118603) (lf 98963563118603))))) (node (node (node (node (lf 1204357) (lf 15301640203) (lf 107764488208452) (lf 1204357)) (node (lf 53330676293663) (lf 9150503893848021368884) (lf 53330676293663) (lf 53330676293663)) (node (lf 13356277955) (lf 1130480481410842632) (lf 13356277955) (lf 13356277955)) (node (lf 130307430383788) (lf 999900281473581064) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 42334217805837) (lf 837753101091291160) (lf 42334217805837) (lf 42334217805837)) (node (lf 11208532105) (lf 9150593966940080570422) (lf 11208532105) (lf 11208532105)) (node (lf 120410282221763) (lf 1130496975025029142) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121139288) (lf 891789697402585100) (lf 8121139288) (lf 8121139288))) (node (node (lf 5570224147) (lf 100066027552796) (lf 5570224147) (lf 5570224147)) (node (lf 11879702695) (lf 15033172040) (lf 11879702695) (lf 11879702695)) (node (lf 46734814781461) (lf 134701315129382) (lf 46734814781461) (lf 46734814781461)) (node (lf 3277079) (lf 891813891356016662) (lf 3277079) (lf 3277079))) (node (node (lf 84122774184073) (lf 981879282807144492) (lf 84122774184073) (lf 84122774184073)) (node (lf 12282388631) (lf 1008922872280514644) (lf 12282388631) (lf 12282388631)) (node (lf 53332690018337) (lf 7969624018563054534664) (lf 53332690018337) (lf 53332690018337)) (node (lf 9060286475) (lf 828753601907441700) (lf 9060286475) (lf 9060286475)))) (node (node (node (lf 1409359877) (lf 123152819290123) (lf 1071975470918910040) (lf 1409359877)) (node (lf 11476967587) (lf 8412697181293080428596) (lf 11476967587) (lf 11476967587)) (node (lf 55531042086981) (lf 138001058430984) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407076245678) (lf 5682263784414951669772) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7527046286980775231620) (lf 112160387203096) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1515657) (lf 12483117114) (lf 1515657) (lf 1515657)) (node (lf 130305886871749) (lf 138001058578458) (lf 130305886871749) (lf 130305886871749)) (node (lf 2105581) (lf 882786895388737556) (lf 2105581) (lf 2105581))) (node (node (lf 83417800140907063963435012) (lf 1116978477548503068) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124835161333678124) (lf 126450951569480) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 66526963769429) (lf 138001058758704) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162407) (lf 747682203089240090) (lf 3162407) (lf 3162407))) (node (node (lf 50031738724379) (lf 119858310889516) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288703129) (lf 136354072559706) (lf 106115288703129) (lf 106115288703129)) (node (lf 7181492323) (lf 7305586267904576503816) (lf 7181492323) (lf 7181492323)) (node (lf 1008889888475185176) (lf 8191246171619522560036) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 13221666949) (lf 8043483061248158040088) (lf 1071967769371213898) (lf 13221666949)) (node (lf 12148056227) (lf 954863182198407222) (lf 12148056227) (lf 12148056227)) (node (lf 1026937276964839556) (lf 1130485979237498892) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2023669) (lf 7305586270103599759372) (lf 2023669) (lf 2023669))) (node (node (lf 1302667) (lf 126454038577176) (lf 1302667) (lf 1302667)) (node (lf 837765199746654346) (lf 954868681233039424) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449731147) (lf 16442327072) (lf 7449731147) (lf 7449731147)) (node (lf 3227907) (lf 999900282278887444) (lf 3227907) (lf 3227907))) (node (node (lf 117110136348821) (lf 8265123215508996046876) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282405043) (lf 13691076684) (lf 12282405043) (lf 12282405043)) (node (lf 136354006204568) (lf 134704671424600) (lf 136354006204568) (lf 136354006204568)) (node (lf 3350935) (lf 7453376403172240179226) (lf 3350935) (lf 3350935))) (node (node (lf 8043618172539944263818) (lf 9150611975841031946284) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12550824107) (lf 1008926170412744794) (lf 12550824107) (lf 12550824107)) (node (lf 9003074083391570215076) (lf 891787497707929608) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 864785690750451723) (lf 7969885243834116915238) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 79791760533807327459983364) (lf 8486313005409049673752) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239724199971) (lf 954863184077553718) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933703852103) (lf 1130534357749841932) (lf 48933703852103) (lf 48933703852103)) (node (lf 2040053) (lf 7305658327697637818380) (lf 2040053) (lf 2040053))) (node (node (lf 3288473609) (lf 1116976278525575192) (lf 3288473609) (lf 3288473609)) (node (lf 97318390243469) (lf 1116998268758081600) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192777) (lf 137999715794980) (lf 62128917192777) (lf 62128917192777)) (node (lf 3293453) (lf 882787994900365334) (lf 3293453) (lf 3293453))) (node (node (lf 6715326495144419672198) (lf 7822230229749414133804) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 99517816152213) (lf 1117004865827897420) (lf 99517816152213) (lf 99517816152213)) (node (lf 1126021967331803290) (lf 1130525565817438282) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3211601) (lf 107764488110112) (lf 3211601) (lf 3211601))) (node (node (lf 86321998758028) (lf 8412580087702768582708) (lf 86321998758028) (lf 86321998758028)) (node (lf 105565331505310) (lf 1035951067114553440) (lf 105565331505310) (lf 105565331505310)) (node (lf 131407143297191) (lf 747672310303211528) (lf 131407143297191) (lf 131407143297191)) (node (lf 1026926274868150283) (lf 101166881570864) (lf 1026926274868150283) (lf 1026926274868150283)))))))
set_option maxRecDepth 524288 in
private def p35903 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xecc2085103a206037c8a1510398fe00941a68ce501ee023435e91031a760c2c8a1821b042e084c6c48cb3199a451c0c89144a28f01a487c9111225a034c18b829b1a51450e012834d06421ae48a15145855e31628a1d10107f945063cc8726a20731fc012834d19ca03dc8888321011a0b9435c86b705ee0b8c6848033006e011c6498ccd03d2028437b86d90e4a440c1fe80ed0436085c2558d891966360408d85690391440e0129101069b1af435c8309061a02641938d86815b009435e86b901aa036406d83fd069a02b4184830d1b0f08fc17140ad804a1ae406c80db07fa0d346a8840321ea037406a82e50d761adc0568109094e361c672841118b23604888839700ce024c6948313220544fe2748598a27b1e5c3b4513b89aa01b4106913981a61c1c370876d08cd44de3cc8704804b00946b451318e5e08b2896c11b00d244c2878c6bb0d7243c287ec6b907fa03c420184d10456034c882872ea1ef1ae435b81df812e077a371c401064210421fdc6750cd201c403983a921ed00964f28d3b0d720fec012802700de035c07280e721ce31641fe8ccd0816339487e86e31aa10fee4f28d3b0d7233941fd8d5108160fe41c68399072e32cc6948069047a0c5c15682b9050a342462c873f008203f40c8875b8db21bac03e43fb93ca34ec1fd82e71a120ba463f8059012a0c443ad86b90d6e339488882b318b21b8c0f280b701b243d40ef838d07320e5c6668cb31a52046c11e912c8dc7019c081911106220244371821b042e084c6c48cb3199a43e40c89135823644ce06991318e0e1b8438e81748dc70c4404886b908020ff41cc8397080632cc69481910dc5324e10990e68eb70fec4f28d3b01221ae406d80e101d60c3c19583211a52354417382e91a1231fc02c80b703ca44c41fc840319ca1d6c1598c588eb71b8c0c481970322324c659812102fd1b8e081911100d608ac39787330e6a1b6437086e30e061bbc3ad80d301060d0c27b8d86a263279469d83fb064235441738d09065634a411e830f071a0e6465982b318b23394897c06b050a1cfc36c86eb01fe44448968191000a01f2896c06b032205cc142871f0f261d12895c17300fa44a638c91278f2e1baa892c73122371e6438843fb87f61adc4df5115854a10421fdc9e507f634ea880c40b1ad1279635c87c9813244521fdc3fb0806279488d911301221f2406d80e101de0c3c19583211a52354403591008f93024403886b908020e341cc83a31a5201ac11e8317050a1d0c37087072246444c1a78ce50f9203c4268912501a51f266728095012e31fc0fe8ccd03d21f22892c1051b0d448e35d8410a22f440c6c343fb87f6279688d86b90d6e27946c4911707fa44860778598a22f32cc034911b2226100c88b80db01c203bc1878321064e354469d80912201445e88d86b92249425604d909493cb32cc034911b22261ae435b89e5012615a4666809703c6445c0888d3b2242100c891912588020ecc6b45123812e444c06d80ef061e0c846a89101a2023392890c0690d720fe41fe838d061e0cac0bc8d290e4208f4142911f8dce1d1a4f2c9e51386271c88ec5bb0c21446e35d821b1b12161c2da89c0a2331d1c06986e70e150fee35c83fb07f1442e35c86b72215445e35c9115864e0b7a889cce52223080c35c86b7040a081c6668cb3012e442a064c0cf0192443e11e8284a21b0fec659510b8252078a884c33d220f034c3aa91058f2e1c0a881c6b7020e0cf43aa86d90e06034c26984d51af5440635c86b702060cf43aa875b0db21b8c381873501a643e46c485950b3608c40f290fd03be333287fc2b1082143f60f281e703d2324c63f90fb80ae02da87cc6b709c213746bdcd7b215e360287bc6b901ca039c20050f58d72036406d840093cb182c4f250f38a6205a24f2d0e10c0e2792878c0db021a43be20883fca1db14ec34d49e593ca43ae34686c8a1d309bc85650e78d721adc872c09703c5438e2768598a1c31a2436450df872e35a21fdc3991ad10fe61fd80eb07f1437635c832f0c8a436e07683fc8493152434d4247848e092433e50d9869e104286bc6890d954356342835f0709434e10d83fd21a303bc2cb50cf8d2619fc36883b50d6943361218038878f05441e350cb8452101a1e3c67f06c20f1c1c250c982a607ea863c227080d431634786caa1871a0c1b081590709430633e90bf806600d42e550bd815607f285dc6710cc61b0a85cc32505b942de30c844d098d0e463478390a16b007c01a8456a1670f9c858c099047e0c9c16e437f86fe04940b15087884e421a857c09b09ce109c25550ad8d0a0ef41c150ab8242058a854c73f214f1e5c3aa43e78d720f9a852c0d901ba1642851c4ed04321642237c07508dd42863c9871ea13f11c484ec5eb0be619f284dc3610705426607180e90071090e12082430cf9425e03a84e708dd425627484aaa12713c40785091824e146a847c4d30a1142360908164a1171e5c3be50898646190a843c09b09ce128a842cc4b0ad23152841c6d30d85164e03a841f08e1163e2c980ed0b1d420613c8265007141fe249856aa0fb0ca416f507b848a0b6a83cc61d0d8541de093813103f541d6344869ca0e704c40ee5071978e14fc5c5469f8d161a7a837c5130a2a00e2836c3370c9d41ae1228325053141a627d84ff16dd) (ReplayFast.packedGroup 6 0x137c2718d70a3131b840e19182a2bb1dcc374c0d30dd21c32373c73f0e8e1b6437386eb0ee245728c3c00b2302453433486710c06085c891802522fe0fea8c2c6e123071c1c0695181812a085c35c832705be100417d8399058145fe8a783150d721adc8ad8cbb1a6234d461b84e30c8e2fbc56581c322fb034c38187070db21b84375876d22bb4574040517b8f2a1db28bcc3271a59450e10b91230d720ff42008403071a0d0c3aa86d90e061cfc069828b228545d63a3878d0ee1454635c8c1515960b241a0514d80d601b468d513f81220c5435c86b7227e13643238c1517de2b2c16483410eaa1b64381873f01a6442c8a1c1c3197144fe35b8d211aea442c27187470dce1dc42348419227e35f2889c23705c5442e11e828687f70fec8858c3b19ab03f466a510b857e34fa881c2c91595351635d86b90cea19a41d489e388220fe21fdc025229a002c687831b07f6080c10b8213197a023c88143fb93c602540058d0f004a45d48a18d2b07f6039c0778d45221645426a2c23d229a0c6c03586b7224632f488982870bc217946a290af22f6351c069860f0e0a1b743bb91111a9a15a424d841308e1444e8918cbd229a0c6c03587430dc21c1c069820d222235321fdc00b1a1e00944f191431a5608f404a9175229a0c6c03586b90d6e19d4338866907fa10041d9838d07f6444c1d4828501e2448c3a18cbd0dc21c1c069820d1a9a13b427486031a8a351c2f2860f1592070c5f651438d761ae41939142a2eb1ae40478091197a34ac873832700660b8a8a8d14d0636440e69f82b5057e440a885c0952215278e012914d0016343c18d806b0d720d3463889e5011a34ac4f1915122f245d4069840101c2442e66a8205040e32f48858ca0a2f71adc8918cbd041a16646a65179847a023418d806b0d6e1c1438386dd0dc21d343a182870bca35148578d470c1e0b3c1758cef056a34fa8a8d15118e145de02a808a93c7002c687834d13ca34ac11e8c71004a453418d806b071a0a143a186e10e0e278c8bac08d040645d24f1cd0f069a2794695823d063601ac1c682850e861b843838c71011a45344f1917581a6454607b8cd4a29b1adc26f84e31a8e42bc6a249e393c6448c65e820519a9448e04b910aa2231adc2cc49e39942081c66a400b8d720cac005820307fa10041d99122819b278c31789e6801700948a6911106561aec35c800b08220fe41fe838d0746086c1098d3f01223294155915080170c64048834d13ca0cac35c829d072e0a9c1fc84010806086c10b80cd2206002c6318c5f18ce455460f510399aa33bc61d91551941002e04882e901f2002a066c6b7019a137c27284e3220645ce8578d78a29b44441a689e5229945c6088811b192632ea8b7c07d000a05ca8b6c60f1ab145ae050833d22d31be43abc7990ead459e3ca871ca2cb1c748b1c7950e0d454661f8069062a03fc66c8cbf22a2064408d8709214205ca888c2a122211d76373875ca2c3457c665820f1929457e105820d19614576004846880170c5435b833d22121d54005806900da1b6464f8ca90e9642bc167860f1955456e04780911975453e08380ff189d444619586bb0d72453c88851599976082c64f51578f2e1c628a7c32b012a437c01282030436085c109914d01220c648a78cef193632dc6678d050206139489a819119e60a9c618514f804a0cac04a90df229a0c6404882170436080c8a78cd519423534272915522ae30ea89ac0692269455e1538d3ea2ab01a402080fd0322454e03e910581a64414375514f804a0cac04a90df229a085c10d820305ce0aa48a78103020e33828a7c3190122453c3aa86d90e0645466528d6500d21394069514f86320d043238d5ca29b0aa469651498f261caa889c6bb0d7203648775103863202446a38cfb19ba35fc173810309ca442286fc6b92225009635e86b9004a440c04a90df015a0cac8808307222709141715101815a35a46a8c6b908160e5c1fc40ada22602b2694c38d08064522056d0df1a1234a411c806b2206025405680250d7245346a8832105f234ec0488317229e440420083fd071a102c14287430f2a0fec38380f109a2034a880c02522060be469d8317012201ac35c821b1b1243e406987070dc21d0c887838d2201453e012914d1aa2339435c80fd18b2453c10b9151220344041fc51518cea19a415c83a8a29f0c8435c834907f9453686f8d091a5208e48818095004a0b9435e86b906620c1c19382e30066324c666808f229a44340818ce4a29b1ae41939103012a0b8c01480ad09a243e4078821b1b114436189806b0d72034c884870708061b841fc8743071a0a1286fd103004a0b9435c82fb05fe34ec6a8809106224434101821b042e36246598ce521f201a408180d30e0e1b843a190df1a5244248a5d10f0806445e1c683f8a1bf44341019103004a0bec69d809105fe3544188821b1b1243e410b8cb300d2339408180d30e061b643aa82e5067a1ae420190df07f14436881802505fe1aec35c910d0656444620083fd072e1042886cce52206009417f8d512296316417d8d3b1a5201ac188809105ca1ae4888910d07f2100c88b5127a24e1cfa897c20b02e54436881802505fe354417d8d3b047a0c441c6912f2219452e1598d68a2930cf48548284a28f1e5c39f51458d761ae48a1c40107fa)) (q (ReplayFast.packedGroup 6 0x2f41a68d448dbb1adc8578d74869b024419f80bd004a0fec18a800b0d6e0d3468e8c9d19a242bc19c84e31a350d361fd82bf229e0ad4048833f017a009418a86b70dba0b9c64d8cfb0e9a42bc1038cf909c633aa19fc3fb229a4604012834d0c1e1d5c8a6833f09be024c1fd831519d6081c36e82e70e9b0ad466746dd847a01ac35c82cf0e961d3436c86dd0eaa1d048a5833ca1eb1ae41e483b707f133ae03583150d72034c38187070db21b843aa8743221643d4887434d8eae453401284df01260fec18a834d13ca334c67582bf186d33ae1039155056a33aa1a6d14d0d7a0d348c3c2b5060d0d361a6809505ca1d5c8a6833f004a137c04983fb0d720c9c1718033046e324c8b1910d2303040c07f82bf1859458e103820b19691d5e8a6833f004a137c04980bd07f61ae43ab8c9f01320c9c16f82e305ca00cc11b8c971926040c64a820522191d5e04983150c1e08f415f82b5184e326c07f82e722860b3c314874d0eae0d028a6c00b017a351219fc00b067e344a419c03f00f90cfe0058cd1004a002c1fd80bd193a137c04983150673081c15f82b5186a455467440bd801620cc05e42d19a3a17946b840bd817a085c89180250016456c19c9181230e0cfc68e862f05a1441e3cc86f89093441c1a042d180160fec42480250c520b42424c1071a410b46012800b0d6e42bc68d84e3229a0fec18a884906821d5436c82d117e121261738ce9056a344a19fc0250016085c89180bd2302461c19c915b07f61adc19f90af10920b9c67d82b51ab10cfe01285e5047a01ac1fd83150d72458c8c582cf0e961d3436c86dd0eaa1d04887838d07f2100c19f86471ae9462e3178024a2c700942f283fb062a0b9c67c82b71aea453c26c86470c5e08f403586b90d6e2fc4566916303861b6406987550e0e0d0c37084030e860fe48c4c38d221d461e35b8cb9198a17948578cc2a3030ce405e80250c1e45de3148bd885a31c0c3a582cf05a208ec0e18ce901a60adc07f8c34a2c71c0c3a580d303860b4a393cd750ed2361219cc2172246456c05e802507f60c5400586b90d6e342c65d806b0bca34c485787690e4e34cc69c84df041a15a406987030e0a1c1c36c86dd0dc21d543bb874306720a1487ac38d07f2100c314834286731adc2f28d31215e34cc26f80170c5e126a066c059016d02f610b9123004a0fec18a800b0d6e03348578769067220cc6858d39197634cc27280930e4e01ac10b87691a721ae410680bd01a6442438384030dc20fe43a1838d05151c9e0818cd2817b085c3b48d390ad20834049806b22460b9405e80d301e603fc07c8c3718da45dc8c740bd85ca024c03586b90e0a1c1c36e86e10e4e1ddc3a1828b050e0e34009801721ea10040e4849501c20794256809f017a31b2419c6b901320c9c16f9181042e1af435d86b9056e0afc183832721dd0ce610b80cd0ed2448c01283fb062a002c19c88490c1e450c65c88331a49450e048806b047a442c167874118c31e643a64833804a002c1fd80cd042e0ce4424860f09be0b0c04883150d7a1adc10685691066274418382b5056e318406987070dc2344c3a1910a98c303fc61f48498122085c3b486b7215e448c6628d1d1afe083411e84e5230d0ce604887690d6e42bc891831505ce21243238337067231846628d1d1afe0834035910b09ca4462697d1630e85318635b860f1b0a31840358d2f1065318626f860f1b0a024435d86b718c21b843a1910b197233a42b482b508222bc2630c70701a608341048cb490931da4891831518c2137c30786390f221b843a188491a4a440e035910a90931adc4248bf1221634be2b48cb898c302443b486b7215e448c18a8cc51a3a35fc035910b09ca08343a186e10e0e34bc069476989da4442066c217224600941fd800b0ce219a43018769019a318418a86b70c8e463419c82c917da02448a68d211aea331c88584e323121d0a630c6b922063052066c7690016453433486710c06085c891802507f60c540668cb922161cfc36c8755198e041c3239150819b1af43b482c3019a0c1c128826b18c20244005914d0cd219c4301802507f60c548c9918b2286191c690823d22161d0436e874d0c4a0b3a8a1c095042e448c18a86b90d6e25d460a8bef159602a48bb80b50c62453c25380ef2285462e04886b90d6e35f48c58d1d020e191c11e910d17de070c56551938d721adc3078b3f15922fb460481bf0baa25cc21d80b516ed033600586690ce2180c0668024a30f4434697c10319b931863b4800b229a19a43388603042e448c01283fb062a0d348c38d2f012231ac6308c632216040c1029118a30f138c63b8d2f85d203364f0862501991da6005914d004a0fec18a8d2f2302342c6988c3709c603fc8c38c6d23261da28cbc20503d2034c05191958e061e5c37b51879a5e002c8c08c371a62461c8c9c4811a69460635c8099064e0b7c8c0834c9a5f085c35d86b91a5e0c9c1fe8401073210428c8c0f905da0d028c7c095009e02da8c6c6b90c4a2b224bac6b90d6e2fbc56581bf12e945de0388d370116067c0fd4d37809e01440ff4d2f804a34c427182172246456c005914d0cd219c4301807107f60c5435c86b71a6a041c3238bef15962d048a1847f08f2036c69b8d2f034e45da3b4c03d0dce020414386eb002e1b643b48468a317) (ReplayFast.packedGroup 6 0x33822ffc5ff0c890cfe35b833ea37b168428551bb8be21912889c0eb01be1ae488782852226334a895c06722de1e343a382850026001c895516f80ce1bcc390916ea1f3139487c4d2f9a5e0a2a672c64119c946e63208cb28eb71d6c3814c5fa352317a8dbc6b709ba138465590af195146d635c913786420f626c3c01901a644dc36d47538f1a1d4a677c6b919de34ac04c8d86a3670e644f051b1824246ba8d0c23f234146be038821903011d963ca8764a35b08fc18451ab824233fa3b9c75f0ee546a604a86b905f20b7a8d3c3230c8146568ca80d2a34b1c14069508b81a6142c8458702a347026469f51a18d72026417b82e0a33f1d34115519d80ce03d4050807f23371b8437d5199823605ca8c7c6b922b7084c87ac32107f90b3604882cc9a7f1ae469f50efa24645340d850df80ce03f4103822b02e643768b387328ea31e4c3a84c81a1ce048c891918f1902065c64b50a78f0a1d7c38042498d120922066c09502160bfc06646e98dd21e1269fc245064a0b8a372c78d0dc9278635c840b07f11c2e38580d28e97448c65f463986ae0dda1eec74b214e0cf2162c35707b90a6e14d8d3f13c632f214dc2c50cea19a435c8a530536448c1fd82130c720ff41d48349052a279c31e919913c10a6e35c829b07f222762058cbe85370b14529829b069227944f38cbb054a32e418b91430bc218a431e80ac8537294c33a86690d720ff410b829b05760ea214dc6b914a60ff410d8ccb042e325410180df196a0a6c15190dd21be32dc61480251976456c272831922a90b1633a86690d720b14529889d22460fec109863907520a545668ac90c7a466244ed19b058a32fc65a8a530d7243d415c915921de22728cdc2c52335442e885863b8bc218ea8cdc2e50d7227945298d3f197632fc87a9159233a227465a90ef992a06446144d3f94a6084c87786391a7d0d7604b86b906b90fee35c8a5307b3084c200435d85c20b7c01980eb21cd0b161ec83db06ba0d6c1ab82c523360fec6148cbf233b0ae41598cbd05ce32da891c2112245466e03380910d72294c1fd919b07fa080c10b821b192a332c65a80fd032205cc38f87930e12034c27084dd09ae1b74662519b997e0ecc1de89f487f7294c35c821321de0fec1fe4a53865e198619080bc87f7084c891914d0cc219d433486b907f60d1c2058401070a0ea414a8a570c7a294c8ccc62900490fee10986bb07f60cbc31c8410a1df084c35d86b9066202f4197863921dd464e1ad83d8a31f06440c68c848e231c443cc86eca3170d5c1ec51819976183c66251658a1e1972878c0d921e142168428c28a21b13f42498d7c93c7443419886bb0d72278c8869165066202f419786750cd21aec35c83a9042e43ba8bcc5ef0c8945c618883131a15459619880bd0d76104486e516380d234e48b8820f02f1437635c83f9052a437219fc4e109ba0cfa8acc6b9042e0e6420051518212463a8a6c123192543ee06c80df21f544366a2832f0c7203b432046398d7218e267fc071042e33fa6a2c331017934c666e8207195533fe1cc817e99d70d5c1ba4ccfa2c632541028c969937080c6698205040e32ec8918c9e95fb1e5c3a548478d6e34cc8578d309067026419386b905be0b8c172823722191e460698d2f221d1d5e3ca87428e9b1ccc370c7950ddd1b660358832869b0644115433f9a3a42bc68d433980d2034c8b28178817b0d34005833f1a3a00941fd80bd1a8a1b6468580910d6e42bc68d84e3193a0c5419c8cd0869b02f40058d45056a0d3236cc09b0d721adc19382e3006e12ac076863987fa0ecc200434d80d60d3419f80bd004a0fec18a86b7057e18e48578cab19f6312c11c80ff00821d5c37083410c461b62370c06b0eb21b84377874c8eaf0b9417389e51a6518e615f802507f6002c33886690c0618e467c8c310bca33fc323848116811b66143873f0db21bac3a6c07d0322337231cc02507f602f431c834d0c5e0fec8a78239001619a4338860300d6009418a82870e7e1b64375874d188e010403e819119b51d3601284e30e7e1b643aa874d004a0fec18a8c4f0c8e0d048a882e513ca30da3a6c73f0db21bac02086e700fa12040c88ce08c7301ac18a8c9b184e32a411c80ff09c6179414386e7090232ba1a6c00b0cd20fec19f86b90e9a0fe433a80bd07520d3401286b90eae18e46998d1d01320c9c16f82e307fa0b9411b8cdd0406086c10981031afe3314272808f221918e603486b907f20e3401283150d6e19c4334809b215e180c66780ef064e12ac6858d31006a138c2f28c9315fa211c14591590e861b84383879101a60cec31c4ccf8d6e42bc04d86b907fa03b4255803705c6333c68547578d721adc6558c9f01360c9c17183fd006e03b4255474d867e02f400586b90d6e1d343ab8cab193e026c8a647578e9a0cfc05e83fb0016009435c86b70ce219a43ab809b215e180c6758d0b229b0c9c17180371a8a12ac1d9914b81da1002675c6750cd2452c1d4917919d5452e35b90af013601a418a83b319d603bc19384ab1a62334c01a841309c617940818207192611b43b6915b230933ae35b90af01361ae420080ed095600dc1718ccf9a6217945e947578d7234cc68e8099064e0b7c17182e5006608dc6a28cdd19260ecc0818207198a1004047821b221a13946bf474d8016))) (q (q (ReplayFast.packedGroup 6 0x180c87c820d011e019c06987030f2e1bdc3be86ef0c5602d42c38c9512ea142469085e51ae932563128629231a06fc4b94847838243e4106808f00ce34ec685831b108e31e48c28c94908f070469d8d0b0636211c238809b0d6e03bc2558413194e34d264ac71d02f21ae4200838d22c6327c8ac8d2c98fb03fc66a4c7981fe03d40808d351a9646a463e46ef807a0292315cc7d18d631dc24085e50ddd11c652981c10ad236042388d33063243e4106808f00ce18ac06980fd19b918ae0e085691b0211c46998319041a05e403386b90e0e1e5438e874308020e346a6862b1a3911c60e085691b0243e4106808f18f2346c2384c7981fe03d46a391a918f118ae1d18c950c563372238c0670d72026469f82e31a3a00a401b82370636106c2f0847105a13536033910e9a37038c0e085691b0243e4106808f02f2019c35c8d3f05c6347411b831b01a61c1c3ca8743050a0e3420041c1838234162758cc88e9f1b843a741c1865e070432041c589a6019c20c81c48e3f019c0e2c48108d107060e28d7f1b0a038c2778d79083212040e08d390e3e346c8af471f8d7205e42008481038a35fc20c84d300ce1c7c6a647918816359238fc38d1afe134c080808f00ce1db43b787950f261c1c38f80d3062e34941d18ce30c5632520e0c1790d7210041c683fd1b0a040404780671a7e0b8c6928237047e341402080810dd61e5c36b801903821e426a6c469196f178431e41c5838a1aec35c85870b6a2af20e2c1bf038a32dc6a6832f196205e435c840107fa0e3420186c519c535361978ce50ad232dc0e281bf02f21ae464a832f08020ff41c684030d8a337265bccb7065e346e8ac8d648f23361404784d31a3634e418b87909a373614269808f0d72026416f88330692353265bc32f0ad232dc672c4eb0c8132de1978cb699930cbc3204cb7a2b23562659c6b901320ca417180370d6e13ac2554ca986521902653c08f0202120489d4ca19aa234b2386c70d01a5325665885691955320e35b8d7a908f211c2b48d3898ff034c38187970dd6020236ec067032205d20bcc179054a1b72638c29b2302333262fc60f09352b162d0908a8eab35446b247198dc21e02377c06722f91b760bc80ed01d6190400546c58322437a315c1912331107638180d282f3085c0bc43d5a2e635fa0bcc21b02f2084c10180eb01be019c35c8c95193a32c4047862b236e0f5464f82e3006e0cfc659831b083a106c07f80f518be328220ec0ed01ca17842f284771951106e88c828687ab05e407680eb237205e464e8317043632c48db8213192a023c10180670d6e1ae436e8cab0ad2183c56286c507aa325c07e80d30e0a1e643bb849b0836107432e46dd84263254047820301da037c03386b7215e12ac654841308421794653847d08d21db43ca870701a603f464b462b81d6037c35c8237047a0b8c64f433f81da03ac3204179867e084c65a817901da03ac66c840b19ca188405e41798c560cfc07680eb0d720fe41c68179063633920bcc0670236080c88987470f1a1c840bc462b99a20cfe88b862b0dba0cfc1c689e11a251b7610d91170c5603b407580bd0c8a349435d85ef1a4216d468d85a109022c7a315c19101fa019c31587330f2a1bbc38e807d0322080c033800502e918ae36e821b032203f41018067046608ac0f28c710e321c7c3cb87930dd61d54384874500fa00ec0018007007a18ac6a685a11a9518ae10180ed01b203ac06f8313067a0d0c069828705ca18ac05b864118fd31c610180fd032208ac0f28233238e1aec35c8c71071a0fe436e84110436084c033912d196e332c2cf8cc902ea04440898c8300ba0e040d68162a38f1ae436e819101fa084c07580df00ce342437586ef0f2e1e5438c8759225a32f4189833d05ca0b9c16f8cbaa25b080c679c11b02e91b76638838d0436064407e82130406019c4f08cbf1aca046c36e8cf31a121bac3cb871902e91b761098cbf011e064407e820300ce4684696912d062e034c26b84dd09c21b746ac4d0980ce34228e2c6e10eb1445e35c8403222e0cfa8b7c0fd0107019c0414cef8b36163a19fc19101fa084c1018067238e31c465c808f23321c6438f87970f261bac384833f01a633bc6748d09808201f2677c0fd01b2037c033807d007600f463580cd016e343c17d9170867f0cfc8e24c71832203f41098203239631c465e8cef196e46848e48cba99df064407e8213040603b40758067047244ac8b7831b0f1a33343a391cc98e3080c8e58cef032203f403391990e321e5c3758d0918e200f403e51cb832203f4189912a9a13019c0c8820323321c7c3c987450e321e5c37580fd01da03ac8e5912b00fa0c6c00380411a12473614485e10c89342669d91a11a11472e0c8820301fa472618b912aa38f471c10981fd19df019c0c882032392466438c87970dd61c7c3c98745032203f410180ed01d6019c895807d06260c5c18d8007008233bc14491a90bc2191469d51c9832203f4109820301d644ac1898317197a46a465d51c7842607f40f2819101fa080c07680df00ce1adc65c808f0236466438c871d0f2e1e5437587290392471c68e90af094e130468d8d211a2e1204021807ea38f15a48e2c21b1a49470e35d809119a616d469a85a1103947060339152a37f168455e475b80ce1d6a670c0fd0202) (ReplayFast.packedGroup 6 0x10041d183fd08061d548d181bd011e019c35b862b004a0f5423584e908e20c6406987030e0a1e5c3cc872f0eee163c2cd86f919ba32ac0c882328df3106462f44718df2070a235c4711a710f5624081bd011e019c2c2846b0632034c38387950eda1adc1ea462b838635442788d65038605e418f84f10eaa468c0de808f00ce1adc235862b01a618cc1658bba8c671adc35c8aba8c5713ac0e18179063e1ae420083a30eaa019c38387950e3a18ac66e8cab032233ca315c7070f2a1db40e1831f156111ae35d85b50d6e334c2d08bb487ab2eec317846a838705e40e184d107aa469c01290f909c61c9a1eac4d109aa44441ea41c383861da41908179037a1adc35d91110b6a18ac6688d250b422f7c3208be10c4a0092315c62b064218cc631c64100491da63b481c38d720c840bc81c28ed305e46448769040a336c31547699912318c01286b9064205e41fe840b1a261ae4190817907fa102c31987691aad18ce650817906421ae4200838d0d7616d464a8632994305e419086b907fa102c66c4c95811e019c18d81bd0d6e16845ef862f18e932260bc83210d720ff42058c89040a3362644cc63004a1ae4190817907fa102c689817906421ae4200838d011e019c18d85e518e9318e0bc83210d720ff42058c631ab931d669780d298c713c431584ef0d720c840bc83fd0816318c6ab462b841a18aa631c6b9064205e41fe840b18c6344a635c317221d318e27586b9064205e41fe840b011e318c18b8cb71ab210640e286b9064205e41fe840b037a023c3b587990eee12542588d2d0cc231d2631c17906421ae4200838d00ce034c38387950eda1d0c566871f002e0a32566c321196d2b2e3cc87769593026418e80f0894f026c25343d58d6e135c26983d4957f019c06987030f2e1bac040800708352ac665b81c4837b33840de4975804a07061978179228906f60e086b702f206f42cc479181a61c0c38387970f2a1bac3b68ce908cd1d560dd86b9199e0e8c20044918d6e0b4604d84aa837b070427880bd02f203bc35c81c109da329c0e084f1017a05e407786b9037a070e1fe840b1ab906f60e084f10922002c0e084f1092200940de8319090213a427684d1011e06ec03386710cd21ae430182d10c1e1d5406981c3156218a456642d182f2019c6a382d1227d1d5638387950eda1c0c3cb877d09021adc0e285e51a1e163c3238c8889230a940e081bd09d203bc0bc86b909221d541fe840b1ab11d560e084f10cd213b43388603004a03bc0bc86b90c1e2b242f28974892307042788025037a0c6426880ef011e05e403386b90386034c38387950e862afc64a41bd838213c40de800b038213c40de8481004a13a427684d101de038c0dd86710cd21ae4301879105be0b9424881c3156217943aa8d0e95631ae455844919566023c03384911a8e191c4244ab3862a0c6c687479180ce01dc6958d0b0bca45fa0dec1bd0df3468c65041bd838213c401284e909da134404780670ce219a430186f915661e440de86611a160c6c6908c9b22b906f60de820518c51e4635e809d0962132c3c84ab38d720b44558d18d15951e4635c8ab30c5e2ac237cc1c109a203bc04781790d72070c0df87910df206f433083fd081634b20dec1c109e2009427484d118da06f46354791838213c401284e909a234cc68e81bd863606f237cc03d0962028c37c87990efe1e4266dc76919b5211e24385048bff026c35b84ab084200ac25386bd063e211c078432d865a17fa674c009010132262cd850a98ef13c4633c32d23751e4635b848119de1412248c08f00ce034c0bc86b70832124489080990e0a1e6436d87030f2e1ce4375808f00ce1ae416f82e305ca00840198237047e33a4020801900fa095c040811503120dcc241847d1912348c8798d168923026403381790d6e1ae42f2859901de0b8c11b841a837b0264047806701a607040bc86b9063a468433082df05c60b9411b81bd0ed235c438287990db61c0c3cb86f7011e019c67c8c77008212420dec08f00ce034c38287990db61c0c3cb86f718ce01043c88d1d18d610640de479180ce1e42633c7050f321b6c38187970dee023c0338cfb18ce106401e81bd837a0282690c5e5038a34d268dcd1b1ae2134c6ba4d1b89b613546be4cd5865245e263cc4f10b3111c66c484710632138c0478067047a1e462f2841a8eab1ae4323862f1599198618e91a888e334943aa800a8383070423880bd0c6705e435c83210f220ff2315c20519c5124637780a1092206f60de801888e333840e086610016070487c808f041a18ac2388661004a0c6403380d30e0e1e543b687030f2e1df418f86331aa23572330c1c10cc233840e080bd038243e4047820d0c56009418c806701a61c1c3ca87430eda1c0c3cb877d0d6e11c48578c790c671adc85781790d7218cc653c3fd0816355a63ccc791ae932560bc86b912eb25d41fe4c79863205e403386b91a422afe11e85e508020e3414648478216133a319c0670902026c35b858708ce141420984ad095118ae0e090f9041a023c0bc86b9004a18ac8d1832b08020ff463c838d0746100c64f8cd302361b1419c81bf0c662afa315c847064e211c0e0802508e205e435c8c790c560c5418d83fd1a1e25d62058d128c571adc04d86b905c600dc25484ad05be0b9433490af0ce2)) (q (ReplayFast.packedGroup 6 0x12a604d84a8853301cc14c42e381320b8a16dc09905b50b7604c82dc85bf026416f4ab1813241ea170c09905c114d634185348afb1adc2be457f8d6e15fa2c0c6b70b0115ee35b857a82ff01c40bf418780e2061a05cc095017102de04a80b6830301c40c045df8d02177a29cc6830a7114ce34185328a6f1a0c29b43858d0a0e121c5c68507150e0e34283828d6b19fc35a49e1812e41ca0eec09703b9076e04b81da83c3025c0f045838d6e160a239c07508e511d603a8474815b123c05641a1834246aa4bac6852135227e2139096913b01cc83548998016316244bc00b18a9224e0058c5290d7002c62748338016312a3bdc00b188d1dde0058c428edb002c61d4769801630da3adc00b18691d560058c2c8ea3002c613474b8016308a3a3c00b18510f761ee82ce8e871864361473f83121c92395d19f00f91c9e047811503ce071a392c121030701c40c146d981fe1b620c2c07103091c7630e83068e07187426341e383c6135c2d087030f2e1cbc3be8233066e1422315c08f0c5511de03a84768e2b0bb412b462b839618ac16947098d66158237cc0dd0b2d18ae3a8872a815b19d433480ad22461cfa056c0ad13c218aa330c75f0ef502b615e84ab05720e3405686b90642102c1fe821b0662002c35b9085080a2bc2056c6f90d720c8420583fd043646cc6678093015a468433089e505ca0ae40058c29185a42146188c1f0236011c0f480f70142072437b87078f2e1c92056c6b90642102c1fe80df2366333c15c800b186a30dc18b860f015a316237cd1b300160ae461346e5811a03e4176804701411b1600c86e50e8d18ce089818b02e518ae15e84aa8bff00d400f845a8957002c61f40d380d201ac64e40ad812601ac00586b90646313c05684d301a61c1c3ca8743159a0a3411b823d05c630da238c09920f90cb6347865c863f0ca432242cb89da180a143c06b050d022e037808a83c7041c26b80d2837b1c240694179a32a0292064c34701e102b60058c2d020a313a005c6b902f2002c056832b07fa1004201838d074606f40f18ccf019213a423841e383c606f605681790d720cac200839707fa1aec20882cb015a05e435c832b08020e8c1c683fd0806468c23881bd019213c401242cb815a05e435c832b08020e8c8d1800b22c231dc31540ad8e4e02b40f1cd05017902b6056872703c602f2163c7930e2906f600581bd0536326c3078d3083c705e435b86b9065e0ff42008403071a31e4064c6b70d72025c0bc81e3022243dc0f2912300160324362820f19c5032664b8209196102b6393800b0186033c0de817900ce1ae465c8cbd015a02644f2832705c60b941fe8401046e34a2056c1bd198a002c0bc86b90c5632ec1978401071a03243a386410c7a1e3427785e10ee2331c0e28cc280170b1c67080ad05961be400542cb858e338405681790d720cac20083a3071a0ff420191a301361adc16590f703c61d5423881e5022213ac2ff831900490b2e0bc8ce1065a02b6163809b02f21adc35c87270596078c01a84ab01de134427580ad0e390b2e1638727037a32e465e83130c6602f2163cce1063e05e435c832b08020e8c1cb83fd23461aec3a584110d6e1ae43ad809702f2078c08890f703ca4534200838d07fa100c0de829b00ee1aec2388c8121de17fc100831905960b1c012889710d613c405a85b51126227c88688988eb706f414d862b19760b2c3208cc7196a1aec35c84f1199616d48df474b863e05e435c832b08020e5c1fe86bb0e9610443aac6b70d72025c0bc81e3022243dc0f2914d065610041d1838d07fa100c8d1807300ce11c464085ff01ba134404890fd01a6321401f875a8e970c7c0bc832d8d720cac2008397037a32fa18fc6750cd20c7c196912318fa1cfe8c791b508160ea2196c0fd037a32d218fc1790d6e19d433486b9065a0c3c1fe840108060e3439f8097224643dc0f183a903ca00cc088840b05c60c7c2ff473f8d7205e418783fd037a32e4189889d19790cb639380bd065a1cfc529871d8d6e1ae404b817903c6044401990f703ca448c03383fd08020b8c201838d190217fc04880d30e061c1c3cb87950e5e1c741158173192d1cfe39381bd197a331465c873f09be25d239fc1bd198a024c0bc80670d72034c41987070c5632ec3ca832f0e8646242004727837a05e433a86690d720c841fe840108161d2c1d447058c8e141a37cc4eb18cd18ce35b90af037a05e403384eb1966124401a842121ce330465e8cc3197232ec021847d01fe020437587970e7e442a238c6b70d7211c2315c1bd18e117fe64f86c519a511c604b90f703c6009c09180f102160802235d13d0dd50f56033809322ba07120decce103790cb62688cc8838313446598cd51a3506f60de80bd037a0702056cab301590c7e8b883171a1d070e2df8612837b05e40e1831f037a13441968641004a137c2ff8d7c865b134426a84d909a6320c19685ff1ae106f60e1831f02f21d540e18179063e1ae420083a3071a0f548d181bd011e1adc69a8caf0c66046c5dd82cb06710f560e1831f02f21d540e18179063e1ae420083a3071a35441ea91a308e2318a1eac1c3063e468c0bc86b9080235443aa838d07460f54235802508e3023c0338d2d0632034c38387950e3a32948cc819119b111ae2778d5687ab070c0bc831f0d72) (q (ReplayFast.packedGroup 6 0xdda90fc095243b025c0fe4e6b83da079c735521b8c4a410290cc50f0a4939de0f58e76a42f44a40b9521580b602ea909c62f21d50f5e16483d68497092c126867ca42319f412683e6a41f0244188870a8daf01ac11c86d6a41b08e412b520b877e48260aa838aa40f042c17c80baa40b084c1f181daa40740842439036a40313bc23a51ff806a47648378164a3fb014c04551fb887a17528fcc50f0ad947de2dd85d2a3eb018467951f3a3ce03c404b83e6a3e30cdc2024d899b12119a8f7c03d0962028a8f6c05d02d1071e105811b038d475e02391d6a3d731c437d51e9a336028264fc04d193d479e04c832701e1479607f807ca3c7044c08d8e3ea3c304bc87251df8db61bb2899c06922651d3e3a782cca3bb0ba48edc23d059947662e386950cf9475e25882ed014a45a41a051d58c8e0d0a8e9c2110252061a8c6c4e72319474610983e3064e0fda8e7c3e305c1473634983b10d69472e04f84bca3930ff41f08d24a38f0c048e1c10b017546fe1908400a37b13c484451bb8b7217428dcc349082146de1e28384a36705441c251ab84ce0e0a8d4c159077e0e128d3c6d10d8505b609181da82cf05b400f8166a3431894364456f811e024c2b7519f864e0ffa8cec58b094946662888532a32f1b448c7c3cd0d6946362138476a3131adc3615185811a024422fc25505e5115622a802308bd460627f864ea2ff130422f517d80b613042108456a2eb19e42ef51738a2214d28b5c36107cd458e2888536a2c3023404890fca2bf0d841c4515d816a08028acc3bf0715455634490eca28b09bc1c5514386aa0e4a89fc44d0bbd18563128614a27710cc299513183ae15f2897c35306ed15be2c3856ea127023c0499092a25b1a2434d5127864e0ff2890c5250ca61a6a88cc2290b55445e0ae8536a22717142e18038a21f14442bd510d82be0e22885c1530a6943f619b82f0a1f304f40f950f787921042879c6810d8543be34186c2a1bf08fc16e509f8126023484f50dd877a25d285cc0930122426a84fc4fd097107c6047808d044e07c284dc5bb0c2d424e287857087b30c9c1f183d88ee301ac3b8917b223e460c0078286a11742f4078809503f9421602d80b88ed7441c3b5507d88d211ae2358080a0f7011403480f720e618cc8ab86f6a0e707b4050506b808611f42348d8988d601fa6c2c04f01713606108812903b535fe30e84cc93c315d44f04d7d81ba036c3204cf9814233e41164d7b825e0d840ed42cf81fe0c5c11e82ce9af3076c0ef81310af51b1636282869aeb085c0c04d71808202026acc5650b31355e2e5867c9aa30c841a8442b885610a433e4d4da24e0a1a6a5c121033e06026a3c2391a12449c1424d3f86be0e0a69dc4d7083934d6038821701e134c601e8487096a01fc697d19b0145325618b823d012201ac8c1870b0eae1d4c64a4d2b8b72174a694c0f5007a01f2692c3fd07fe348e1b383e69a430fb40784d1d8436338268dc16502da04941c14d178b461412687c41508cd342e09081869a0b00d42374cfb845a028c67cd1070e6133ce62c845a99df13c464d4ce9874a0e7c33e4ce389da11da670c32f21253376276847499b71c4c37d4cd5842e310a3a6c74d0459334e20f8cd189da11ba633cc670dd5332e25a80a2998f115c22d8cc18c32132a65fc5a3045932f61ab83d6996f036c06c83fc996b0c0c3614cb1883e11ba657c03708b132ae2cf822d194f43740ba4ca5883a44c2650c03304f5327e2908140993b07940b54c9b865e190a64bc2e50175325614282d3071a0f4c1fb42cf85d200f41674c89848609ea642c6e10101320e20a8468990304840bf4c7d8efa141263cc5dd08b531de1e9840307ed31d6370808298e31b8403e4c6b840a079c01f872a98cf455c36e4c638bba317e20f845a859f0b3c3a7807c98b31094211867c98ab083420e4c5380fa44a455d4c4f865e0ffa625c35506e930a618980f9008e0bb46144c47887612de27d84b6988704840c04c3f8a1e10e42914c3b8eae2b3261bc757050930d617284ad017530c61458c2da2ea11a20f1c10703c50f7618883dc985302348b54179811a05e220dc06b0835309e0358c74984703dc8cb4c1f80ea427a1eac4db07a91b9e03686e697c3081c8aa48478202211a3ccc4d723791e5e2c291c28f2b02348ce4633840e18ca36ec2070db91e4e10391ca8e3f135438f46ef811a1bba3c7c31722851e3600590848103019c040407d80ce01f203fc06700fd071e04781c6850b01ac14240a5811a0292167c091059d072604781c88397023c0e5446980da11a2050c08d0141125e049849688cf01b4233446d80da11b2144c06b05110a36035828c851701ac145417580d205d20bbc06902ed05ce0348172892b024c24a449981261262051c08d0145029e04680a68f1713f425b42d381220b4a24dc093093500663ca80188e271e54389441d8f2e107236bc7970dad1dd63cb87748ebf1d7c3c747878ebe1e1a3c2c75f0f091d9e3af87668e7b1e3439e47638f261e2a39ac7930e691b6e3cc86da8e771e643b146df8f321cea00cc6df00311b6e36d80188daf1b5c00c472b81fa019c3954acd80d631aa55dc11b00d244ba393c2050e4d2ace04c90b886ff01741bf44a38136128a05fc095017d02ee04a80ba870f1a141c343898d0a0e22252c09b0949) (ReplayFast.packedGroup 6 0x6c82790391e7214c40d6820718f205947e181e51d631d346844dab801601d4038802b003636ac298845b08ae1a0430c86c30b5a3abc0c88f3309023ce2757cf9b09023e526d5c07500e236ac24092db1e5136ae79581911f1d324632a83768f6701d40398fdf0f663f72647cfbd09163eea3a5c5e71036323c03a806f1b563b9c2458ee91b523244775874b0b5a4b7403780751b5601c47578ee91d82064476c86b325bd36c63da84fb0f85323e6d885e7191e12040388eb11db63b243df81911d853b2676483c905763b3c76a4c8f9b6211f46478483090201bc3a580711de23b9477785ad1d861f2c3dd92dd8aaa4aba96ac60708b536c66d8806f00e236846d38da5256636bc969c6b3259b41d4416438f8bca0c6c8c1917b08da005419c838f0d354ace0c987ba9b6301bc6d8807118421d2c0d98ef30b5a15546d68da9255f4af43614ef38bce206a3b7c76f22f642848c1800d02e9179e2cd8ef28bc7009c00d922502d1047e15d8e10823b0c4c03291a525361b6c2f385e3023a047c32e4c23811e308a835c2bb20253bce156879b25aa1692764c2b51d913b3e0398ecf062603fc11c80711d62039476187cb0f2634241c686eb228e313c14385e51de5404635087e6991f00ac00d86830d02116c6474f3f840e3cfa7f0c03d22a53d8e78e81911efd3d0e79181911f0d3a8e8148cdb88fa407a63cc02b003631e2156c79b00ea01bc96682ad1c2e122c95f902b19b63b64298855a99b70ab40378071026606c496e42c7828214742ad42ada59a01d403882ad255e3cca156d2cd20d603a40728075055a165c77542ad8f36140427c92cd25a64b84959855b0a3a062424380e501ae01d4013801b007e044c9578f95208e14ac66d8ea3055a07940f380b91ec613042bd81dc855b01cc03a8fe1007e050416386f11a121b647df82ad2021336e0f68cda9ccf399c7a181eb1ce5399e0f681e71ccd4ace24592b2a5c341ac969848b259a1e6c03a80710ac23cc4774818d25bf1a843e2506b81d20394969848b25ba06b483552dda5a6122c3cd80e901ca1584835c59720d54b6e0c88f8ca5b301d40388f01031a3b0296bc6890d8d4b562a4882ca5a74b340378075255e38c2968c5770b294b3e30e80b5099d4b3627f879b08fe1a8442852cb8c1a0aec15a85e11c1a37b4964c23925354b1e20c8494a26b082c89a4da38a1e148a6c7cd8f1b4a362c0f48da29b1f363c6c881eb1b91363e0f681e71b1d4b1612a85d499b7028c66d81408f4301bc04680930f42365c2608e18a5871e8c89952c1a57e385a83ec017000e41f2954c071036136a603a8da90902121c7714da980ea01bc6d584791b51209e038806f25511e6e402879b103613fc413416f82e205bc6c352bf8902121c80d476b8ed6028a95ec02b0036176422d52bb890240b295cc61b0d854ad609d8528a5674abc835c07500de38ec240905a90133424375828308391f0620a906a8f6701d4039806f08fe122c6fd479ba5660f3c40492b5256601d4039807100de0aec15a8609257238d479b8fe320ae3f047cc901303221ecc189879b0f8211945f052b98f76206c2a58804a56f1cec22152b587964ace9579038a5631a3431486c6a55f03a40728596a55b38740c98dba901303a4072859710114aa695392a91b4e01c403792ab831636ea954c071254e01bc6ed52a7a54e06440cb8eaaa54f3af40c68efca54b37040c58dac90131acc81c47fd83223e223d9c8090f6608a43fe52a3822644ca3e5c191032e3ac2388c1410e2201f23d6c7cb0f594a8603a807100de3c7c70b81911f0109d630d827522eb45d41c1529f80e201bc7908e1b03223e1294ec6f10ede1204233800900fd4a6e189841a8dcf1b9c14352998cee19ec127529784224a560d38180a527105423d8466a52308e4947c31b050d4a362998168a5171414642cc850f014a26027810901151d9626984af092a110c3b28778a50f426423b528589de11da322c0dd01b61912941c42109454a062ba90e4a4ff0b9417482dd1c1149f62b481ca928f02440478e0907c6374a489c069041e1c2a43ec42f0cf91fbe2bb9086851b0c5c14647d383fa080409190e48f6f13ac21784a48f631ec43db88610276251a3dbc137027a23423d8c87d122604e451247ad8f5a1edc09e87b08f971fbc3e5813b0fa51fbe09c81370fdd49ee35c86c2a4f31a4c1dc86b4a4ef10f493ac5bb0b9d49ce1d790d4a4e310ec2e7526f8ad6195c308526d804a18f6197863c8a3f195c28f85d2a4d707f40fd8057017549a62dc85cea4cf1afc26752658c4a4472931c365029a0e222b5c5870ad5498630e80b50611497e02d80bea4bb4094710847d205d496e6fb8fc908fa3f2a92ccfc51f9a183c7ea525784ce0c1292ac2670715494e36885570d6935366a6808086b70d6c1eb525185da3a02927c4fb0c91493604d80970afd492e20c8d86a49313fc3244cc1813602546605247887e173a922cebd1d6a07a472551218266448291fc355247d490e1aa8376a483025404b81fea47f04dc1bb523d84aa33aa91dc0e101be1002890c53f224148e62498610a46f150490c5235826607fa919c13d06ed48c60ff922f82660dda916c4930c2d48ae2f4867ca45316ec2e8507f8a1e161c83f43938d160e4a913c2af0821489634286c2a447161c2b6522186b6))))) (q (q (q (ReplayFast.packedGroup 6 0x14ec350882c8f4f0c4c2f287a708350a06038806f0412083c6d9411d80e601bc6ff81051bad01e618980ff00ca38948c1807922f60474236801305020ce26f4c6e90a11323e11c82848f4318a4875425b8b3e01d4037825b0a620e3e6d38ed909023b6a12dc06f0bc601cc038806504b613841c78e1b1e423f3c1078c791f5a4a7c7c2804101fa01f4375913d22ae05dc36e800d002a2024236438f8bc6096c270802b0036115c256806f0b3e16140398071090237dc6dd87a1041e376c08285a1103616d4356853b00ca0e3c416425b8bc601d476c90291f02168403780751c2e4a8412d8f808f6711f4810459f8bc61614039807100de37a46f787b3191e13842cf8e131c6a370c700810706261e8c15a89131be2447c11c8285071a3b5477885ae8b3f323c2c2806f08fe16c42cf881a991f01d403785851c5a38bc2ce85b110351ece6f7858500ea01c477987b309163cbc0ca87bb079e20b42d8854910351ece03a87b30b0a01c482b900f1e62135c18982b5191e16c47c985a10f4a2f82779cdef00e601c4270848309023f8c79b9013056a083c07f8ee91f821e8c03c82392536118c08e4ef181ce039436983fe9dd31384032820f0f46389607f8313083a44cc375800500f90e3e1c790e08b3f167c6f14de980e201bc15d8de900ea01c40378e2520563c7c0ca81b70f753896038806f090606dc7a187ba9bdf01d46f78e2509063b9624090369ad735cc2438d6a9dab01bc6f28e350b42206a758c23d08351eae12a837a8bcf0bb43f045e39de6178c2f387ab0b6d3abe18b910298a700f462947ab80ea1eac7578e2500ea0aec806848b201d3abe240848320d640da3d5c0730f5612042418fe30da6039c07280711f323cdc71587928f5701d471287ab0f6538968158df3891640a23d5cdf31c4a01d43d582b51f791eae0ca86cf0da61eaa712c07500e23cc42458f2e9be70c4c07f8df30da6039c07280751c4a3e4c0ca8d471c570e341ff4e2580ea01c47804df3862603fc36980e701ca01d403883ff071a1e4c6a3819d1e61179e2f18ef300ea01c40378def0bce38bc6df85b70da61b3c6ef81930f57389407380e51c55179e6f7806f0bce38d426a82b51be216dc039806f1c0208e40388dc301ce039403286d30d9e0aec6f28e13040e041418983ff071a0a143ab91830f531eac3d4886b8c8e43822f3cdef00de179c43580e701ca01c423f847b1b82389c6f986d30d9e378c0c98e251c570edc1ff4e25a1ae1f126f9c06f189a039c015801b00521b0c2ec82bb08b23844262861d0fc249fc6ce4def80ea01bc70b8e1d08fe386a6f4cdbb1c3a376c0db92b29b570bb44244ccf862608e41768179014a119437d8c9d8eae0a1a435c0e901ca444240ac07300de0c4c1888df28eef0ba41768de88e9700ac00d86830d02116a2f3c07500de38ec718847f1c6d178e2f3874b00de32742f18e371c3e11e40d686b31c5614c42af45e38e963bcc2f38c9d00de16b440a84790bc606b42aa84ab187a4abc70a45e380de00ac00d87770bc612ac7748e148eef01cc037802b00361d6c7748df88bc7333c71287770a62178c6d589e310d51dde6f7806f0eee1b0a712c00309aa035c038806f00363abc6de8ddd0d66081c08292cb0c32186c2ed80bb1bda011c6cc4ccf80e201bc6678eaf1b7a377410381050d66135403780651d6238140488317083a1bdc96580e901ae01bc015801b0c32186c2ed80bb094a37b46cc8e2505d612c40524eb181ce01bc01482dd0c360bf4965808d1b313abe29892bc999f039c03780291d5e1ae41718ccf0ed137be013801b0d0a37ba667cccf057621aa667c23d0122135407480e500e201bc0158027020e3abc3a884911066439c667841902393abe9128027003643bc0b44def8d0605a26d5c0e900e601bc0158491015b02b4419486b80de1db461c86c2902b3bcc2d685e700de21ac62686c30bce01bc70d80e70052205430e82dd05760ad47048e111bde0b9c3f048158bce01bc3a58e1b1d5e14c4713852d0d6606b407480d70056006c6d5881502be02e46ce8eb1094a38ca758c4b31019205603780270036058c40a8eb10aee07dc71984b31b393ac6074802b094a160240ad07510293abe35981ad0abd36ae07480e50b3132762f3806f00ea4b4c70b45e78a763bcc3a585e700ea01c464e848708fa36ac2aa85531e5e3e440c892de9b5711f4243843300ea01c4013801b1d463cbc0d6816902ca3e441c081e501fa06441038eb11f7532760058ef30e96179c03a802b00363abc2d68dab035a155476a845b257a43ca12dc02b0036116c2e680fd00ea01cc038802709023c7c7e5820718f23eac02082391a121bb437886df0e6a096c1168373193936ae77985e70e963abc2d6800b00ea00ac00d8dab1dd23b5695f901e9b571d2c77985e71d5e16b47728dab0a763b5407e800b00ea01c4013801b02d20594342838103ca1b0c95e8f3309023ca47788fb49e6703f40388f2b1f6e3bc61038eb09dcb002c03a802b00363b24775853108b6115c0d68ee49dd73e142408f809d933e342408f8e9d5f01d47648eae9dd314c422d84571dcb18642f14ec99b5601d40388027003603f47649047205a3ccc29881ad040e05a40b2838103ca3ac47df4ec99b5612047644ed58aa64b7a767c6810e853b2607e8071004e) (ReplayFast.packedGroup 6 0x19411c871709820aec7cb8f7b012610648ef86d88daf08e404680f51a121bac8ab91470dae05d423180cf050d20b60f681e71cd91e3603c878d031a209c416878d022e120c350482d905a0f3c3dd478d80f221ac0c7813300e201bc3c6486b80f204cc038806f10d61e3273fc103226539ce15d882690d701bc03c818b1bc9209e03c8133104e21aa72fc5550f7509fe022808d0226081c76680f70df61bdc8b38019083a09fc0b9486b80de01c403c813303621eea38bc0d70056006c22c80bb10d6173417287170e7a0962707d041206a183c7f94e07840e37ee08981749bdf083c0ba4c678226319a435c0d70056006c05c845703ca37ba40bc2ed01411e9610781728e9f0ad41c44393866e102208bc075022e3e041c982bb1ef113d628e8456872701e403a811700e63dc4099881725b2039401386d906261bac57e839303ca13d47398e67240a076c7ba83d323b913d603c8817022e01d41c981e502664b640398f710db21bcc3ae831301fe035c00d80b705ca101c19e439380ea01c4780811302664b640398f710db21bb436f911b220e00fc0a0851d1f2201cc03a8f7101fe035c015801b0052121c7648c7908ae116c7b584ad0b9a08e405182591ce60b9417380b71eea473c0fd411780f2205c01f807500e601c407e819709ea1d3c3d280cf01a2081c78f8f0f1e5e3c5c243848b1ad61b647948f310dd61bb437886f50d66451c88d86df0e6a1e1411a886b0a3a05040098117050a0e4c42085550f8921ae038807500e63c3c015801b18f2115c22d8f09095a173411c8509066e09623d2c81700f2065c03a807300e221ac7ee8f2f201a044c3d2486b902e01e40cb80fd007e35ac4354def8a3a05023a7c4f5102e03f403c803f00ea01c43a78d6b0576383c78f4d6b8b36381a3d6c2070e551d3e03a82bb205113d640b8079032e03f407280d700ea01cc013801b03ca07b40f384f51fba3a7c7b080b703b60b941e987ad019a0be47dd8ff91a1208e418b874e8f5b009c07281db07a601d40398fdd201a3b9c36c86eb15fa48148ed8ff889eb01e40f681e5102e065c07e807501ae01cc03880650036121c75184f51e3e3c3c72f8f29017202dc26082e505763cb478b8ee70126134c36c86eb0de610743ae821d067913d601381e501ca01e440b84871d46076c0f6807501ae01cc00d84f51f9639fc7eb80b9016e13141f182bb230d13d603c811303ca205c2438ea303da065c03a84f51d220aec74587a598ce1b6227ac0e5004e077440b807500de1dec03c813301ae01c400d80b9016e187427a80cd05760e2c6f78d55036237ec95f86c30f5a16b4260852b0af513d627a8ee701ae006c05c80b70c3a039401381dd090e01d4037877b098215dc6b59007208e1b0c3c985a109ae0e347718ef10f4913d677380d7003602e405b861d01ca009c0ed848b00ea01bc3bd84c70e961b0c7748ee309ae13d426984f720aa414c2d6883c9dd3024404983e31fed3b9e03a802706260c5c9028fe69dc7081c0cb80fd007e01948a94ea383ce07940cb80fd00ea035c039807100ca006c7338f4b1ea63be47ae80b9040e13047af82bb0126134c7a786d906264412707c2071d4537ee40b8079032e04cc03a807100de40a40d88e070f7d374610380fd1d45366e8cd86d8902f01d40378079102e38bc6ef8dfb1c5a166c037807500e236fc1038113031605d48b387330e461d7c622877b01ca035c013801b020a08b40f281ed03ce366c6e880b9016e077430e85650d8616b471884d70b1137ee037807500e236fc03c8ddf040e044c0c5817522ce1ccc71681051c0e08b40f281ed1bf6366a703c5a1055937ee082806f00ea01c46df82070226062c0ba87210eba42840398dfb01ae019400d80b705ca3b9c7038ee305f213fc27b8e0f0f4a0c4c0de4ee7820a01bc03a80711b7e081c089818b02ea459c399871b18c201cc6fd80e5004e024418b823d22660b3427a83d3045a076c0f38dd09dc7035c00d80b705ca01cc03a806f1bf60be4707831302060d02766c1ed1d993b56048823d0db53b4e0228ecd81ee028a40bc06f00ea01c46df818f0a7604cc3c6c1b30f75178e30e80b684b707b467d41ad8cee14da03cc07904b601d4037878d04b601e40d6459f80ea01bc6ee8de308f2377a0d6c8170b3e06b42f187089b33367423c8d989d5b383423c8e109b5b0aec6ec45e380f2096c03a806f0bc61e3670b8e1508f2386a2f1c5e30b0a1e346d4c6bf0b693086038806f1b7a11e46e0478d80f2167c61085e30f1a1b0c3588e24902f01bc6d48dac8f1b161407480e500de00ac01386b70922439c3c68816984301bc013801b0d0a1a0c61081ad02d138ae6fd807b9bf211e46ff407980ea01cc03c807b090e3f7403d848700f2167c2f1858500ea40a477381ad0d660aec806856100e201d479780e701ca3e442da87930da638aa751c19110d71d3403e47c385da029203dc07904b6167c03a8f8d00ea406c35990431dc606b40388f2903221f1415d87c310d6401a03cc25b00e211f47518f631d4601ec240847d0bc6138412d807300e23cac7ec820f0f460ad415d80789d47120412d80751d46178c2cf825b08fa3ab403987bb035a3b3415d8ee91da53ab629d80711e3a3ab435981ad25bd01e67db9009047201e4231929a84b7167c969825a9c4b)) (q (ReplayFast.packedGroup 6 0x208a3f9c4fb09711fb63f686190fea42e43f9480d8cf60ea23f0c1851a1606e218fc4eb063d1b9e83e86e6851b08f414647c580ba05aa3dfc43f23ed1eee42d88590a86219a3dac82d1cee3d1a3d4d2a71c391e9e9538dbb254e064c6ed47a3a37617442dd8b768f3b18a43128b3e85ef0f9c17b90b28f1b2eb421f8b78891b00f4246477782624a023a5c06f0212338238bc1091b091c26288857c8db308540b646d78cfa3164362c5c90071179e20b84af0929167e2f792848a030914559448d81ea47a403e42ad89d24b42140c12919fd09fe01f91e4823f085c1ff411d8c521b2208bc05b016d039602a808a80f70d5432e40798bca4a3a00dc01b00f6045c03880790906120479b407980e201bc6e1847f1b81019636786c2803701c4037807b022e006c6d9848100e23c0a00dc11f00e201ec413811700f201cc13f803f0902065c00d84ad00ca3c4473082bb1d9a366c78c4065803612b40cb80fd090201c407480e500e6019408e8f1109820aec79a8f190126136c20c83130db21bac3ba841d092a08242b285951e71006e0cb80fd090200fc03880d700e600ac00d811d1e2211642e685dd05763c2c78c82391a121bb488386df04b6096464b8e6084ff01bc03d8071023e1b146e0425b83da205a08fc53b00e201bc03d8827022e00ac00d811d023e1acc15d8db904b6176422c84c50c3a0ad46c68db505da404212dc07100f601bc08f8dc1104e1d4408b811d0e961acc15d8db900e636dc15a8db504721b0c08384d500de01c40398db70b5a3714140825b0bc21ea494d425b80de01c40398db701d2039c32187a71b8d047e08b807b023a14ec038882700f204cc07380730056006c014803f09023c443598f030f9603f408f855508b631e42e68f0b0472342437686df04b20b9415d8f1905ce0b74789411f80f6045c0388481104e1f1408f82bb1e31047e03d8071022e12040398f11104e0c4c15a8f0b0d3e351a08ec071184211f42408f2a80f701e408e818d00f5047608e807900f6062c2cf411d80f61e3429d811d086601e40c6848c80f701ec3dd411d80f601e408e818b023e36c20b8c04504b5047e3c688270d6601ec08f844d0abd047e03c811d031601ec3c68d6b0f7e00ac00d8e5f08b5047603d878d104e1c2408e811700f61e34413807909aa12043a580d700e601bc015801b1bae1d546c882bb1bb2041c189811f08b202ec2e685d90bba0b946ea86c3009608e42d682591bce1cf43d18912823f1204037811f00961c5a08fc06f090236442608de108321acc089811f216e157a08fc09300de01cc6eb82bb1bb20c4c03780731bae019430685e1056a09fc6ea411d822e120403d8079104e039c0378029013a011407d811f1bc212c408e84cb0c3a0b7415d8dd9056a05c208ec06f00e6375c032802b003611643da85dd1baa04746d6417180de1ddc3f0411f822e209c08f848105760ad40378dd9013a375418685e6823f03a401584bf0949047611c83130f86333c37d8171186d01ee08b8079104e1b5c03d811f09aa01cc03782ad023a375c6fe8d6b0126140415d8df48a0301bc0398dd7040e0624089802702ea44cc8b388150e6608b40f281e7240a372a156c78d055a156471242ad822e01e441386d700f6047c26a8189022601bc3ce8de10126206c1568501041e44cc1898dac8f3b01e408b88270dae01ec08f86c59ad6206a13fc2390d89047e0378de3023e01bc71984db012601cc6ff818902261e7203dc07b0dae1e340c480790226045c09980e901ae01cc037802b003609fc22b84a30a3a15544068dff1bc6081c7398e1110d60c4c0818d9d017207ec2bb8e3709c24b0a406c80d09f213ec41e486b808a15940898de3040e07b40a0870f22ae1c1c6f781c91c6e15dc6e9427f9ce61e8c03d84c1095a1b5c413811700f204cc072806f004e09fc6f18dd91b221354083886b041e082c6f38dc90aee08040ee486b808a01bc0398dd7062601940bc82ed0e2d09fe03d84c1095a1b5c0c480790226045c039806f04fe36746c98d9509aa1e7618982c68e3715dc0ee427f840e062403c811303da3b4c883827e8e2f0ad46ea42c7840e39fa13fc71b02e901ee08b86d700de39cc75688270b3e040c103818900f2044c13f807b1ad6329c119407b80f60c4c2cf810300de389c02684150b3e01ec0c483c9040e044c03780650f3a329c119822b0b3621ac38b8e091daa469213fc06f0dae045c07480e704fe138c26a86411c7109fe03786d71ce6045c756878d104e167c13f8d9900f60c4c0818207031201e407280d700ca009c00d82c708f235ac4a3822d03ca079c05b8dcf05ca076c90283d31c0a08f43a9c2cd0ea6483a4a3c2070226329a1fbc38d23a10b1e2cf807b0626040c35982070312044c03780651c4e105402683f7194e469476a8e0910d608b42cd82c690d701bc01381e503ce48146e943f78806039c072806f128e0edc1fb42c78226107438782c684ff045c36b807b00de39cc75683130b3e040c103818900f2044c032808d008a07b4653822d0b3635ac71384150e2e107413f870f0872050238bc06f01d2039427085971c6d01ee039806f00f51b5e08b8079007e209c0c486d701fa319c03e46d788fa120401f811300ea01cc7648f730e2e39d415a86d71ed91c5e38b82b51ed91c5e0398f73007e) (q (ReplayFast.packedGroup 6 0x248e47b8e05177523de5ca92231751231e73b8bae911b0fa454d878ba0a607ea25dc25523750c9635c803906da1b5a0f7cc4b124503a6929881b0a2215f40dd8683091e41d425d8bc501d210cc192861f10e6279c3c581ef16f921ce4a0878b12ed0c962198683097e21cc8f281ef83de0c92439c909258a25b20f7c6d124f503a692985110a6614dc0998bc5097641d42be81bb10e6231c192855707d2271c0f7822311ee03a444648c793d21eac6084873a4a6206c4ac44bba0ea494c40d848f16f612ec219844d24de1e2c5af44bba4a6206c288857d20ea2dec0dd848f0a6e14cc099927d12b207bc11188c7097621cc4f448c796fa155c463527da4a6144440d857d0a22186429b8133037625640f99273813a133a5bdc60b1809279e5bd89e7097625da937cb7b13ce25dc9068b42a4a7123c5e2856b1775488e2c392b08ad7161c2b5920f8ca61b2a8c2c9d117ce3dac54a442f889a14dc30c802b0cf21714217911705a2048c076918503b944ee02b80b695f3161c36548a982a614e2439c55710e50c96192851115f222a44cc8255227522a6099813722e6155c454513b83de0de411186591152174c2ab913a864b0c94099813722e6155c470520d89f2472a901cf6b155147a62a48b24a3cb304496289e8a3bf09544e751dd8b0e2eda8edc255208d475629b81530ac1473e54c8f6b13a9469e34a85c90cf9461e2c38bc8852f19dc3368296a30b026c78580390842133c8a2c1f70a6d445e1f39111864e0b72882c65b208d0a5e14b8602992314cc29b853b02663242881c2270811411e1bc90470ba543ce2198536a17304dc0f9507d887649d2839c5110a6645cc835c42120ab017c22c50538266490a648cc910d35413e21991f68977027c25d81f3208f10cc0998536a06b09449144c019ebe3002808c10325914036099912ea00f1a5436b4ff980c2017429b4ff78cfe1ae41b386930cf9263634f825513193f9e21f8da29f872db47028b669f7f16ec03d898a9f7714f421e85229f6f10e429e8da28a3f147c32e4fb593a238144ec4bf797ce38145fb4f9b887e149a7cbcf5d10793e5620482f503da0dea7c6cc4b14f93dee0eb857d0cee19ec85985df098207f27bcc69507513dd62a18b1e9ee309541ba4d2b84aa34aa7b6c25524513dae12a8c4a9ec310fc84d84bb05d61efa43ec42d10f93d7e2df862f0c213d763f98dd28ccb075c93d86650af903a612a80e89e9f027c25d4f4b852a180a7a3c13d1e613d0e2dd92469e7310bc2e54f3584a20dd2799c48f213529be9218a6e9e6333842934f2d8d720d9c8ec4f2b884e139c2524f2984d60c1a736c6d11cd93c66301860c91db089c11088ec9e2f1ab43614f13844616aa453c8a7125d3c3e07683fe9e17113c88b4f098246058a780c68323113be6019803505c603bc1684ec981d603b47644ef384260ff2778c1330c713ba601a802302d13b9e3178be481d30d541bc402b805603a2032c67f00c939fe52d8e7f14993b8e34786c89dab10cc93a40e981d20b42769c54322593b3609e86388ae315c430b4ec985c600dc1684ead8a862c92751c53f17893a7e108812903b927d634f89f49d1738145f94e7f9976291a73bce0517e139ce3598dda9cc339845d74e6d8cfe49ea730c62917512d06312862f16812ffe312862f17fd397e312862f175538e62c38b809a8f15046a34e338c4a18bc52a4e258a922c3a704c06108b53816287856a9bfb161c8624df5a40638726f3c50f2445378629f85289bb31f840db4dd7842607f26eac67f234d374e0eb81fc9b9f189496b4dcb88de180a6e4c79d1685371e31290e09b8b41d45ed4dc18a7a2c926dbd243151536d622882770bbd36c62948dad827a25626cec65906ed366e128837a9b331e9c46d4d95827a0dea6c9c53f2259364629e853f1689363621e91f6914f088c4534325844e07ba122c245064a0b8a6c2c12302d535ae29e853f1651351e29e88b29a6304f42944cff8f4e233267cc52519c3196c1bb4a118a7a14fc5084ccf844e16aa666c1012515332e07b8cf89957082465543dd81220f7212dc10304b505c607b8170998b040494e4765882e1d92661c10723a90f5608083d48e9702543a547c3808e1f0a65dc62524dd32e6106927c996701049064ca781f6332a64bc04520e531e607d8d3098d7065c6354799820a1e623cac03d0f29179e26985e6855b08541564c67842a1c6a627c0451d9930de1e69252984304a494b4b798436313a5bbc3bd228918ce03486328ddf03d437747f5811e1adc0498cc5215e330c0488cbb234632e46598ccd0ce219a43fa4b3f8d6e1ae410981de8eef08543bb4ab182a249ca4f0c21513c1244e1928ab08fe71fcc48980ba9567016413d4947884214da489c02100460b7407784a490d7179437345718cae15c2421c1d70afd20f60eb882d8afa19ec1f347f381b6037416e803709491f8e3f9884b0fd61fcc3f147f58bca180c41147e38fc620b4256861f0126024430b85bf0fe920b630d90b910891fce3f987ea900f09542e847f38fc6024c04687f3100d209e099837a9037075c38447e3812602443f18619102f204430a88128fc71f8c42288430fdb024c04886148fc746143f1861d0fd91f8e85c87e28fdb42e440847eb8fd61fb240ac5530d691fae049808d0fd61fcc3fb47f58c0e) (ReplayFast.packedGroup 6 0xf84685908b00de06da039c02b11de035c2ee85d72482163c228844903f603a410081cf03a602ac8be88f300e619bc2f685f30bea13cc3cd82d98052093c16c80f080e71a045968325213201cc03a80e70c82180a479c697165a1e6e9668dc08d571aac3cd48ef87d2114a402c79b1ad638945c6479b97063dd45e444538daa24ca017c097005e445a015c0d708a61e6c01586ab9ad6372c5c6402b88a600ac01a89330daa18642e185df00460ad415b80d702d2156c01a83e903061ea489688e480571e6c22989330daa186406b84cf012a02c4944802b07d237040198169030610343558d6b19fd1aae30c84cf012a02c40158dc112661b5420680d70d562cb4343845307d200cc0c181692512156c3d4869b11c91e6e22989330daa035c30c86810d72201401a80230b8605a42ef8607056a0adc3cd83e90d2e19f41f081fa8f3700d401b855b0cf6445c0e781811b321ea43cd48058c32133c04a80b1005620146e0402b8056131a402c5c504c2177a3cdc8f111e6371c47746ab8cee19ec28d85df03a642ca229c9330daa035c2ad861908a6170c2ef82b5056e06e40db83e907da342a229c9330daa035c30c80e9098e186426783e9016202540158dc104cb2cb40d9c6070d2d03a683b851a81af285c226844b08a603a41b0815f0712099406b40e9942e11344028b5b08a6112c074858f146238146008f4f0f3606cc73b90610a5614c49208dc1165a1aac81c41b382a6155c8648201242a04240d981b90776474a402ca1708a6112c52b836102be49041c482651b82006e00d880494af285c52b8b5b8a22206c0eb858109d22d6a52bc0e9142e112c22684a90b1e28c46008f3514ae16947a7c4fd09fe281279aca090a9228ea796c5bf0c46184a745d1d50a65285e5fb8a169cff13a42cb4e779412152c43d4e058c0a381252bca1d148a295c50784931535285e3058a169c0b28745228a5714de29526f0c62520ca30062c38a2e949728745228b2f14ad285e525815f02a630040748e051cee285c2a6887a949714e46f08560942f28f450b8a4912e6292a6f0cc010a6e19dc33d90c91bc214e429d80e90bb60e2473bc6a11c0b29645238a1f092639fa6f0c6810d721b0c2ef86d5040201641f480bb23a6042420681b0980324cc36a8de11c0a300430c86770cf644fc85981f7099d38162b085389bc318640a9853703f619dc89f82b707d2474c15a81b09b9715342a488b29b8336b401c8db783a6445a6d8c8db0a9e2c7a25bc4b717c5035e920820103f648540e980d7007136b61b6836f0071366e670869a8367080408481b299c31a2c5424c91828244941164c018ac214ca074c0e917ef144440d81d7174b16042748b7b8436165a5adc44d16a710842524b2f892615aa596c6810d720db42e2867c896f301c5b78b37092612da4ccc493197503a60748999165a2d4c5ad8b7b09fa13e45974b7b92ee2ef25adc44d16b12d4e2c3856b09262b7c2268b609687152c88c4b2d81d226645dd84330b0e2cb45a184bd013a07f410081bb026633842b64b4389fa13e45a14b2d889a2d7a32dd12d0a922c72074c65b133203a45de8bbb0c4a2d6427e864881d303a485b465b8cb6266256fc6250d99196e2c3865b0ada06ec0fd813315af0ddc32a86ca953713e482e494182a6080232dc50d0cb62502537c4931ebd26665da8bc501d242dc5e3897316b525de312864892e7124c0f749678266366a4acc6290c91252e83a8b6e81d303a4274821b0b29251e7718a7692671a0430c927a885f41d45d040e9885e206c074848f126618142b58f5f177124ce217881b091e15ac32848a985ce192a328d075177d10be40d80e90ca20fa4247893306aa10bc4544941a45e14da217c3550c3211342178f350bbd24ce0f78a9c885f19dc21746519036182c34086b90daa194436183550c3222a61bb84a9026610b44a346518d021ae424786d50d861864254842d084232446008f2d153d07d62ab88a883df189430886510d9103a64e380e903ea19344998941179a09541f481ef027a0de41aa8a8a92832f648f88aea92672ebc4dc894b174a095449983e91f1924ce56f8909866e3e52463c35505e70de4179809d246921ce09981fa8c9b03a45c48873121210b489881f5091e19345fb843f1f8521ce43981d7107a12742be867b222e0c9c01490bd23e607ec1fa81331b6d21ce24780e903ea2f145c4864d17ee10f47028b2c8c9b07d42478fb5091e4b145fb44b98d22075c41e849f093a15f42808ca90cee372a0fac8c7097210cc074848f0c9a24cc5a98bd9091e21cc09e8de103e924ce4ec89671e9e2db2326c8c7097210cc0748619126619346e084331b61193635c8baf1372252c58b8249176219344bb4933973a3d1c4b349099f2e12a2326c337220512e646380e9091e2f1454d8b5317b2364c0fac48f03ea256409e83e914de12e44e341f5891e193409e81f5133212e456b41f5844e07d44e3809f16bd1936484893312f2250419b84fd0c9a18a4302897296a72ebc4dc8b53129612e627e809f09712a6e30c90750d722a6c6ea8bda95372f1407488c7171218646d6895915d6089c93981f493cf0cdc32649779baa2b7a4b6c3370c95248e27e864e918f231c47bc83d1eba18647bd48c781d22f1483a848f118e23dc7458605124523de5d8860511ed)))) (q (q (ReplayFast.packedGroup 6 0x161c56f46418a8204ec67c44b98b0e1b32204c48f066e0bd404e91f7086613220d9c02b03662f3c0d980e90056477456f8bcc836706cc0dd80e90812190425c888d177a379c2b68b8b0a1a1a8a5a6c4330ba512e625c8b4d0b0e379c2b6850d0ca61a8c363862517112d361e38b4d15be2eea5a6c33718022eec12a862505ea47dc88e809d0866123c26446418c822b8c2b68de70a1a1a8c56d440981d210244e484b9969a2b7c4e34409836606ec07484b9081222345738bbc911b161c5de4409911a1024573d20f0ad9102619b840911b1223619b84090c9912e6576864115c615b45758653111906ce25c802b138600ac07484b9036647746f08ae70cfe0d9c34983e716da0b0c0a981ff013a43f45e74e25a3ba378636589ef8d1e2a1a25cc1b301d219fc25c89ee987f189465d49ef81d206cc4f780e9169a1b2c3478986969b161c4df49ef93de095441381fa93df0f1c33f89ef06ce1a4c5b681f51daa28da4f7c3c712fa3004365497d8d1e27ba3f9c25505e51a8e0a985570a6912e61b3869321922db20d9c4b9036640340fd464d8b0e2362320c58715c512e607481b306c230041b783670306163c0f283d3146e12e473b86411e7a3d9c1ff8069038e082c197808f061e452483386311f3a418408281bc897303a40d98361146e0d9c25c8641946e163c07580d901da0d4432086a30fe625f432689828fe7300451c8625066e4062351ca0313fa193627f8de0897330042c783ff065e1acc90d8a38836706cc0158c3e8367445c25c81fd0cfe06cc01981fb004242cc3268b4d251a1314351927a8c9b12e433f86a7036512e6074858f03f6445c01b80330a36057c29686090c9a0f9c16181fd013a117c25c464d8c7a39dc6008a371c66419a25cc9c90f422712074c0e903ae2e9433d87f283671ae4908911681d3075c0158e250cda19ec2888517222e0f9c010850108b606cc25c821b0b2e284407483bb1da60ea40d181fa8973075c712867b0a2206cc1e383e705861434015857f091e12e40fd81330c9a3e347bd8f750a7a2c827c6c1d71e673ccc2bf4f7b8a4a3dd67af8ba28c9b193451b41b383ae389433d9117004242cc28c8511169a06ca7aec1d71eba15fa5d2c1d7174a44c2769c67b0cda1afc70283bb0d693a8e0a780b103fd38160eb8e049c4b075c2c09131093a2dea702ca11043615fc6e7c4c303f9371e12a8d9186ea33fe32c85d0997716ec309459189d2164261fcae7138647c45e74a6589d621f41684a0d9daa07d24d2ca65134a3dac5064be3887a368a5cfc13b24852e3e30f86c296db1ae488b83e700662db223bc42b08ed2db601b851b04952d361e2897496230d841e08b10966707ec0fe840d80ae05a206bcdc7161d00ae01580d703ae0d848598975166624cc357840d0da92cd66e78b1e9667035c1b081d70fe70f9c67f857f0fe607f258bce7f0b011d3e3a7838494af04b40c145a7875a0e12229c3c323650c961df91b2849313a425340d78c160c941b090e90c16114c06b82490b4e2e745c78b4d12e62e7a2d3c2490c16295c2d38c0516da2ccc7518c3e94af2cac7698be28b4f09243058b350b4e3b4c5b745a79da625cc603424981ae182c19285a714ae32ec58b8249176132ee7128cbb092609245ab4cbb997609245d945a78c16169c6c88e05225a2fca702cd91225a2d147db8b7c8b4f182c2d38e050a7a44b45df45a78c16169c1924b11a1660e0a2d3c587162214f47db912d15b2169c11490c511962ac45394b11a0fe364c5864a5797322b745888b4b0a921a7c52b8ab114ed38965978b029c0b364c5984b3596662c1c4b98b349b9f151446d4dc78a9623326ccc361005e00e407383fe968714f45934b0189fa13e458c4a579622233c27c8b42928f18944a34a178c4a3b8a508d19f07cd23ce3468b2291df445c01081b28f1718a4325402b8c16035c01583250f1623bc50f8a2d149a296c27e8a11160123be50b80d7064a075c3c588ef0b0a23cc52b4d6b8d7e104267fc21b0df249aa52bca291b9e28aa3c5c32514ae0fa447785850f162f6c56f90c515552d6e347888d8c4a1b1a3c5c32514ae23bc2c2888d03ae0fa406b878b11e744840fd478b8f16373c83888f28f171e2c53e488d864a075c52b83e916b623bc2c28dcf11192d6e3c58a9c94af41d452b8a169603075c2d2858503fa20b43f9857e94af00ac19288ef0b0a295c57f8adf1601295e0eb821b14ae2cb693580db07fd295e0eb821b0b0a0d9c1f3832717ba295c27e8bdb0b2e272c31280dd09e20cdc1a8901494af2b7c5be4a17a0ea0c946038c0511de161456f48f789d21292479c69f14fd23be0eb88f70afd1e6e27d906c896f0f240dc440984521022192c02b0f36035c47784b711e60c9428781fb026614946c8853d161a25cc5a348f38376379c5df44b796de2cdc6028439096d23be5cc8ba117622cbc5ab479b81ae17d6402912c88a318640588451099d0c965f98b3117ea09963129248836705a40fd407394222882015c6190056035c03981d70436165c074849d0b02143421988050d42148c5c640e9893a131a039c6191ef6210a015c0d70056156c228844908a623bc039909101d206cc84885d70d021ae433e836f079205a2074c45108920994074802f222e37040e991d300de06dc0b440e986de05a484c83eb07da) (ReplayFast.packedGroup 6 0xb648b28a3c80e70bcc33d80e900e619942b6853b0a6a054c8f488fd0a962d122b6c2f300e616a42b6836706a626341ba456d8b5201cc07489e90cca0bcc33d856c8b5301cc179836101d216a452c466580e60bcc1b38361049a17d429f865b945229f47b589b88b530d9c4fa454d84aa47da25cc3531ee101ce03984410b760bcc1b383530cf612e48ed86650cb512e622082f306c203a479a912c80e701cc22082f306ce3db4393865a80e71104179836101d201cc89642d985b20bca220c0e91396110412685bb05e60d4c33d91da88830bcc1b084b885e70bcc5e282f313821d3c220854d0b5244b2362c5c70d891efe82785388e9f03a41798bc88beb1a84126454d81d217d4126444185e611045184453a34e00e2220c45302be0e141de844108a6057c1c28689071242cc0e789230d3614ec29a85130a99114e1798a3108a61104179874f14962e0a3a7d12d088115ae223853688830bcc0748a4d05e603a4126815f07120e14420802f08810bce2b582f30b0e435a332c549133916a629d825506f647dc09985a88cb71a7c4c342f385e62fdc32d856a85e715ac34482f30cca1a6c29f8b808ccb15ac0eb83e70586199489687278a7e26c2332c25503ae33fc3f94631a3b2469c6e042f385e628bc2b582f303ae0f9c16190d70b0a3ccc51b456d84aa0dec1ba81330cb22d3429b456b8ad6093407482f31476161c57382c30c6206ec4e5856d04aa143432b91048c631b2c4e586550fe516a621985388ad709340748bf7177d0bce28f824d1b260bca2a6c25f04da0eb46cc451f82be1d3a220c3c304da097c83784378ac214d2192c25f04da00e2179c2f3049a0c9455889ef22590c963448af90a990bce126868903ae42cc1c4815113de1a6a126c24d05df03a40158bd0849b03a412689db064a293412a92291809093612680e9139509365858325049a0d9c1a9867b1ee203a452c89f70b761a3c5d29165148d09361268b0b064a03a417982ef17e6161c1f490c515510bbe1f485bb01d207941e984b904aa1efc17782c315ce2a641aa868f0a3e0de2177c25523ee110421b843d0b76426c309845f05de189431880f901461bdc38087070eea1e1424a85070b0e379c2d4872706f512e60748a3a85e70fa425c8a591552095417944b983ae0f9c1618a3b0fe6426c32a848f16d1093607489cb049a03a458583250cca0d4c1b38ae515be379c0dd850f0b7619742b584b90d1e183c3f989f68ccb03a45ed80e916160c9412686650376379c7b68a468ccb03a4192824d0cc91efe59787bf04aa291a332c3e705862efc2c386cb0caa1fcc51d424d849a0b6633d8ba4849b03a45ed81d707ce03a4585824d1eba07ec2c2813316c610fc36586530a4d0936074802f03ae0f9c16191170052093428090b3217a19941fa82d9093a16044218d1d09da32ec14b862f17ad19960eb80e91422381410d86d50cc90c960748325180e03a460289db105b18943254325961620b41b0832521ba2a2c859432581d22c2c41688ad06c22bd41b0832511d604cc4be4af5877a0e12456c361162120b6456882c951706ec6f348ad956203a457790cb11c920b60748b0b151e0d84545882d206a0d841c4813302a21a3c45684070d9608a42c388ea915b22b491b8af4905b0d840eb83e714220b0c10d857f091e426c54542f383ae1a3c1aa82f30d960b0c2c2882c9623075c85990ac961703a45c64affa14e1412572d20314b12b7e8e78a46951b0b0c65d464ba452192c1738cba95172bfc203822908a623f2542c26d07111d4e188875294ef041c32383151091153653b869f0a9a114c4674a7984aa47dc290837a90e706ec4394a4b8a8e236a4f7c54d119925f691b8bbe91df10fc21e8b0a81d323bc0748bc48ec706f43b185888813102488e48ef91de0fa40748a85142e2f1a477c0e911dd248e0198db691df2b945e391f11381231e7718a84879b02c410043c79ed629e20d9c1d7093e3a8c6d640e9805606cc5e6802b01d20fa40d983c713de47743638625179d0f1e47781b381d206cc1e383e9079a271c7b58a8a879b0fa41e68adf13923dac54643cd87d226fc7b58a82878f075c5d2867b07ce0b0c07481b307d20f1c4e38a8b04aa231a1e3c1d707ce0b0c84d8cbb091e18944218585078d06ce07481b3079a30041f4897d0d8e28dc3128a38879b03a41f481b312fa0f320d9c0e907d22c440eb892303662eea477c02b01d20fa44f78a4b079b1b4433f81d7174a49ec33d85110a320f9c88b802111de0f3420881fd240e130c5b448ef83ae23ba5b4c84316bf16143654a4b81d20fa40158b1103ae3892506c05d19411a8e61b866d0d45248e07483e91246161c8628a8a9247161c56f83c7a18a2a320d9cbbd0c4a3b8c54140e981d200ac0d983c7176e2d745978bcc878f06cc0748923078e28345b689ab16be3db45254a0d878e248c0d980e915e626fc5b48b61177638cc5068b809c671efc12a8a2e96c3432c46c43c7924606cc5b083c69bc3124c7b04b6196c22db65978bd8878f0f1c1b0892301d222348628a830d260ec41fa8383070a05240c089e785420ea2491c1b301d22db449189e695cf161c1f381bb15cd33e6329856c9247248c56f89c692470cdc56f892316bd279e07481b316da26fc4f386251775279e4f384fd16b12db65718aeb15bf)) (q (ReplayFast.packedGroup 6 0x2f6a505c1fd229a08024fdc421007127d64fa8ec51b5e064475949f593e6370c0cb8f0493e7062c0c68de493df0c9c1714923924626124ecc033192527566ba83a893a3461c5df49cd9fd6380c23e8fec8883036422041cd839a07ea4e0c68f228526e67758dda91ef23dc2c049a583a215f23c9cf231c3a40047e887931f0d265e84088ad132d267e34a88510cf9265e0a48384931b107c456498b9b9636c24c4c3a912fb04b433e4947a0023ebc1738ff0924727ec1648a5891c3268429f899a915b0d8c1b2803890a30da442848719352276c29e89bc90a30dac01c484d9fa6387c8018f250f263e22421ce39170521060af838a905b41bc01c814b0a69209e05a84ca8fe705441c5464d8c9a236a06bcd4701ad1efe09281270cf90bce34482f28cb3048c0fe43eb89f20faa2b3c0a903f9153628c857c8a3f287427c8a0e87d710e429e904c865b0fac690424d805214ec1969075005214ec28f824d10822f6a126d075005214ec28f824d1082272a126c24d0a3e159c3f98028849b153428f83670499153601486590f7e15345ed4659a0ea00a428f865913961fce29d88408cb3147c01487bf0cb2159e7b685668cb32ac432c87f30a8e20b447147f3905a2e2a3dfc0290a76210428f45a98b522e2232cc53b00561964558874f971a23942a28b288cb31b3c8e6451fa0ea147a325c5430a9e23322a6cead1711147e2a6851f005214ec01586b9115a0192318c67b0a6516a62d488e08a9b00a429d854c8b531514592454d86c200ac2d8821b1422075c2cc80ef07fd0cb601582978da616da073d1d303f500a63508028805f0bb424640298fe62f6c073884306ce00a401787f3065a192c42685a90f7e0cb43f9802910860d9c073802f109a16a4413402f805614440eb9117006e1d3a014c7f3065a192c073802913d2296412a837b06ea04cc32c8b4d0a7100a6073884306ce00a401787f30c9600ac31881530a6a14e40fd854d0a26113c0e78dc10b62166487182968c63210c1b387f31246192c428863103f608040e7928903021ea447f882d10ed2146073884306ce00bc3f9864b0c6214d429c81fb0cee144c22783970a9a0f8c4388dc08c6300ac073832d0fe6210c1b385670c961a0c0ae885103ee22b44a3854d0c6218324a3c52f099d22b635f85b690a30f9c0fe82c3013a2142438c2b5049d214622f8cbb0c4a27aa014c02b03ae206c88b83e7217a086c2c5802923cd213652d8a4712e6287a421c32d0fe6147a332c6471bd1147e28f86650acd210601588078d9e49e23f9c02b0d9e192c2db47e78d1a2f5a3a7c81b233a1602393c3e124d519964e58f7106aa2a3a32dc0db01b20ffa325c0e70056154c1968bdb0056154c2b385a9245118c601786b90c6116a612a89ca8acf296c41689848a9b2144426882d0fcd147e57289e8852f13c414b860c8a1f12bc66644b9883e11ca196c32d01cd10262498b62865b0d8428f42ef86420ffa073c6a101cd0b661928382836710fc16c40e785de10241b383610cce0d4c35c80e70c3e1b0c25c81b30a9a473c2878da3087e2df453985bb0659153650f8a59130a378452344b980561b4c1b3867b097106ce5d88a8117662e642dd832d0c4a44742b38b5a81cf0d9c33383530cf600ac35c80e70da61b0c3258bdb0b760bcc2a680e90cb9039e1b3836106a616a407381b30b762f6a0d9d1cf01d20bcc32e40e786ce0d841b7867b0056075c89885810b1a026c1ff80e703662cca2d4ca5914b6285c4fb44b983ae44c42c68b2c8813102425c836706c2196c33287270b524612393c02b0d7201941a9867b03ae160426192308ccb0d8451b45a98a1e16a225cc02b06ce0d8439386650e9e1fcc25c88068e9f1d3c4df82551b1a09546258a62900f368c21e899c8fe72f8c504474fa4ee282a393c361136216ec4038a208ccb1ae4032867b0c97075c6e785808beb429c28445a98a4610f44d245a78b0a16ba177c2ef08122e342d38bbf1fce2d8a2d3cbdb03ae0f9c1618b8d197618947a18b7e8adb18945d9440980561ae430f806485df0bbc204454d93aa20b45fa440997b62f74312864b13950bce3478a8e85df0bbc1798b8917c62c92179c2ef08120bcc5f18b2688130bcc93b86250c962672179cb8b0c4a192c4d842ef85de0bcc2048bba888303742cc4409881226cc93b899e881320b45de43c78c122e4a179c3eb07da0bca177c2ef07e60fd417983c7137e47c45de42ef80561ae40328e05078e0bbc4e891f117e10bbe01586b900ca38141e382ef088210247b58ee30c4a274a204c989152e09543128408888311044c48a9700e6182454944418882194c8d08bbc8883149409991b7142e29121e3caf315e220b44cb42ef80561ae403282ef07e60fd41798b97136647c456e42f3805e00ac0eb9117217a00a4078849d0b16210a177ce05172e251c5ca42d9887a2c32074c50f171901ce311864a805701cc0158bc101d201cc015912d0a922c82126c15f0b4d03a6177807385e60d4c1b0807301d229247b889d881d301cc179867b01d21104126853b0a6a14cc0a9843305b21534438854f13410b66179807306c228c2126c44100e60bcc1b38d9a81d303a42fa824d00e60bcc1b382d9078e26d44c589cd0d16143c7df43c794f20f1a074c24d0b7601cc179836706c20d4c4f98a230d16) (q (ReplayFast.packedGroup 6 0x39440498e410412460c8bd8daf08f211fc7268e5523e60392917c1a71ca948ae0808080a4470ae4725521b85ce0d021cdc39b1c9515ce2748572872f0e5c7254eb181223ac2908ce47241f474471f42b390d60aca901c5e509c645ec3ab846923ff005c03c51f3835e392a8f4d0a9051521ae083831b090221aa3c7c2e70f1d479626a8e5290930c4c035841b109208dc11e82e52222391a159cd8b0566392a6a6c003001e35328edce49062a041c240886b23ab39148e7c2a91c95471610b81a5830a392c0d281a91b16120c72a51b79c8208148e98e3ea34f0afc7254c35820e13643238509186a0d0277ec5ed24553aa60a9816c9207240c71484812099240e23c847d1c6924061c190d500ba05922dec5bd248921a67c38ddb032a3bf20cdc19503360674754434d81fa0d3242ac85510d2240c09d890090d304dc09c897e90ab21b442a813d10d13d8e7b18e149ddb469c77684b31ca5469e25a84af1ca132160808c850a0d467e4618a19827628623c6c78d181946761038176a33713542d1847f0a15461602b816aa2ff016c340868322fd45ae02f816a8a0f12bc2835165841642840ba514d8202122c285871900fd403602d900ca287108422d513fa2661dbc890c01508cd252610983e6922b218c4a4813b1229446621d91ca8b2b165452680f0a20b04bc0ed5103804200dc22d50fd8b7e48e275dc15f24812be630c8af88f6b1ed475d4af9889a2be2526c0e301be026c04b8a4ca1c70b2465d50dda15648ea75bc4db2495348e04c80971a45399e7338eb6a19707a411650bd8a62116a573c0e315cd42ae04c809722d542468c684caa0ff00dc01a8370835b11340d68ca0a0e3054c8ae506d821602e21acc267060d04d61ac813506ed419e2c585b499ef082439548858d02198c32f867f0c1a0a9430146efa3361bba43cc48119ed215e43c8885027a215a832c10101fe352282fd1c506850a2611c8288a0a70af42084d6d8912122c6b64d4f86360c4c6a7504f847241261898286a06b0ad461e476b81f636bc258876aa033441c0515015a0ea2f225fbc10117ed4036340868318bd401e441825511f5400e4a7813b12313fb651d813b11c93fae43d885d027a23322b9c42d0ae60b427f4c3a9042e26240c046d98b021b642bd4fe7892612a48244fe585ae0f9a657c021195d3f0e07f8d089f7f015c05f4fb7890e402a7dac44d0a653e9e42890069f3b16841184f5d9eba3422648c113040e3242578c04f15e13d0602f85329ccb13c466445bd9f3a3d04732443585da005c0048741220e1b7c3e182590b7a10d42e74fa38246049c2be4fa1875a34fa7cec1ed1cc921ae271886a9d8b03d40404ec186520b8a67cc58719f21b1a75bceb71c9d3aee72a8ebb03d23b1275bcec103d23ada732ce7103ce39927a0c1eb1e813c6e956819d03223c8a6dccdb9033a064478d4db99b72064c7094f97823607227cac24b05b53e36274857725053dee27492829eeb0ba4188833c9ee317747024f6184960b827aed1c506793cd601e807e9dd71a2c5304993803e3baa4c1c9830c72264a799c21903093c16048808f1cc53bae01a84589da700dc01a837118b125960c58e4a9277178411c82868ecf1d9c380493192ca218c1148930927324ec2c389389d671b3c2db4cbf820a32fa523c129148d3ab602890aa9d4701440b44e8d830a060c06c8e7b803e022a73bc77108d238e6008892d802e106a451c8a30452089c42e48a39146088c4964d1788fe345a719c6bf060d38962c585ae9c0f05641c5450789a6141a702c06104f5380e3df81689bf722b401c81450709379e0af90d49bc313a42514a8b8d0a2a2a4b5d06f0a6525a683a896b0c1225943d0896887570eac86a4dd7875634fa6e7c10709ae44226e5c06113f5370e26e84d709ca417a6e0c5691e911c1608387049b6f07dc0ee4c7f80ce31fa6dac20f1bf536c626a92929b5f136c20c84669b37045410281c89b3304a46334d938376462a6c6c3670751314e07a8c528ffb3c943fe8e1e985b138c11c8c2c9b130f240db4d7f8cf219ac1d44d479bee179470b4d258d0619f4296838884b7011412d4cc3862a330a690c18b1c0d33fe05a8d7e998b1b4c2da4ca78c3a36d2650c619227d1d2e10d874a8f8703e43e14c9781ee325a649c6930d9e0eec5994c37806e47fa404c06b101105be034816e83c708240f1476f80d21dba616c5e5185a01e25fbc487008601fa5fac7450de201f400382868dbb0644662848121421b7400a80051b112f3604791349733014c8664b8980be42d40b24b6d8d06157c6af4b6980a2022a5a6c3310c9d2cce2ac86b4965f017c22b4b2d86ca0e12588c05b00be07e2585d0011f5e3a5c6148fd095f3025404d84cc95eb05ec1d44af3812e026406f80e11a492bc608480ba95cf037c2cb47e78d121f9a2fec5fd0cf92b9610d83fc95bf144428a90e495bb375c8934a9980be05a24cbc36b21c909e613c899695170d7c8ec4a7da54e376c9558da694f3112c289853694c73f949288fa093f7026c4fd4a5994b23fa474682eb1f4d296652c82e705da3a1252cce7b05d23e8a4f1c9e30ed915360ea854c949b165c2bf4a4b863a0b6a524cfaf1d2e0bb48004a478422060251ec049194d28a61b0838482ff0844094817e9447084c8724a0f85920b12204cbbf0812) (ReplayFast.packedGroup 6 0xacc72c84eb09e2394472b809308320bdc3c39138818f0c4c2758e5109e2395c17b8093253e13449188d8b00821e1c63f4027a40a38fa00bc41f0b3d003e0078e4f23ca394c06580171cb2072c2fd800f1c9e069471e80c70222390410386dd22664a3c6c54017801e393c00b8e450bca17ec0d28e3d018e0a9c01340cb802e39140078e4f065e39642f283211c923d7472940178656005c71f8131025e069471e80c7022200cc62e8c5b0bf60b4472c80cb03960a641c682a706710b4672982ab1b16003c2fc8e4e8397005c71f8035006602440498e471ca213ac17181d905a1009e3b88e3908d9005e0078e4f034a38f403480c7011e082c8e78e45002e392431592810bc2009c72b84e10e1a1dcc1cd4027801e393c8f2802d002e3924234802705724a0438580f1034a38f4105808f00d2031c08891a522821ca41c6840107a618040e54729811e473c72281a51c7a082c00b8e49250218ac2f080c7184d005e00b8e59034a38f4047800f1c9e031c01682b9064617ec38592451b163904729819109aa44d2385c0171cb2069471e820b011e003c7278069018e1344275870d1ca2394c3b987288c57005c72c81a51c7a082c047800f1c9e01a40638e4925021c2c38687730c5613ac7288e530e53106417b84668c570ae400b8e5908d200b4013862a8e1711a400b8e59004e00b415c84d10c57191407846018aca1102234c469002f17ec0078e4f09c6473c72285e5034a38f4105808f00d2031c385870d223e1dcc03c801708d90d0e2018b78801f18ac00785f71c89003e0d28e3d054e1804063862b0bc21ca4496838d0572392c0078e4908160ffa007c0350b3e031c94087290c5617847588e470c020e341a18849001e023c201920e868739643238e52801f4a044248343001e32743ac492d86420c9c7248e4725023ac2394c03509a211ba315c03508e5180601a84731a0a13b472b81a51c7a13441078e53253e031c2738e51012601a4385911f0bc217dc1458e448be338f4153c2071c81069615381a508d30cbc72c41a5854e06941908e48834b0694722832b054d069691c928108d201ac0948e3f011e031c8c182a701de00d415c846f1c9e17949018c27071a0692234c129072f0e5c71f42a7825a04ac01a8c5d18b611a41538c1f1c9d126e72885e123190a9e2f88e59005a009c15c846901e203cc1538e45025238fc06385e509c6126a2f8c469025a04ac62e8c5b1dfa326a24dc397011e309c73b838d238912661cc8e4a88d30a9c72285fb0936391c11e84d100d604a471f808f025a031c08882b908d2393c27684e709de395c2c18e511cb208342b4860f0e161c343158c95223e1984566849916ee488452144699ca60a9c72285fb0936391c268806b025238fc04780c708d2396427884eb1cae394410682f7230645ec6d74469847a13440948e3f018e007c03c85e50e923ac43b9820d08d2395c20c84e91ca1126e24d8e4b073246da24dc4d1054e391403581291c7e023c063801f037a1c2c8c19149223e45ec2f88e590936139c7278e530bca47fc234c4d101ba11a438f847f1b1648bc045449b825238fc04780c709a20a9c722806b037a45242f88e59230645ec06e8111003e00cc72882e307a632e472b84ed1c9e394c2f28419038a11a46c591c502f6022a24cc4d1006a007c24d8499082e12b422c8e4c8be3044401984f109d6395c72885f1197117f62be82d08bf74a7c729439b925a11b2153c39b025a04ac0198c5d18b60a641538e4f0bf6180433e42a798b63174096812b00660a640658e59054e362c72985f9854a476a2f8c3d305c50e5e1028e40818f0c3c2fc8e590066031c1cb85f105310e5e1cb80c68bf3486c06342f7890249f2065c5f90bf9031e1878027005a0ae4722831b1cb2031c6be80f0818f391418b8e47061e00cc171831b1cb213ac72884ef1c9e10642788e57004e0c5c72383131c92032c0638111006a007c01683d31b5a0f8c71f8cb90e520bdc7218239003201049114787841239023b7c20915891c8e07e819d00fd15463b78466857349f415c8e53251a393c076848724dd0ae672982b909a63944946889f1c9d0ae6729929f239e3914101929d1c822afc6c59285042e084c10d8e3d23c6395c2d082b912ca3954899817506361c8c3c390e10aa1259655f8d8b23e62afc6c5928d1c9e03b406c92ac85734a14729929f239e391410180d9031225948fe82b91c864b2472452ad88de4aae011808a957f2afc942c08f042638fa55fce411ca64a7c94e91cf1c8a080c10d8abf1cae0c4c2d0928501061bc439a92a7880a08ca950c7850a094a7e080927ca53b17849468e4f252f03b423a528da51a085c71e529388f2343a947c2bf12c94a367298e4109aa041436e927ca447488c6c5528b83223902942c2171c82064471e424b84960b8a940c0ff24f949fe6588e4ea4fb469c6c55273885214da91cc4e309be48e290dc315243549be6588e4ca4a7085c0c3525189a6492e20b8496a4370a9472442a7854e392a854ce490576392a7aec647020e0c3c19583271c8a391c1598e431d5e42a490d497d825625f263bc31105ce3d7463b82cc958b135c562524580de04340785237a46e394a91cce4f113e394291bc4d509a613647278e511cb248d62f7918ca4630c4c26a806d020e037427884eb1cae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e660188c3680df01bc5cc4e4189c244d24c4c36b131129de26c8a7693e703e48eb474f8aaa0a5a0c7c18f13e5151e2a3874e9c7f107c9394e39913e132a716c05d2199330e07b90ca986b058c0b3805f23310e9e01a818307420e9c215421f986a087c74b4c35847201e48a386eb008e0a9c70e813505670af4800421f847201e43a487730bca032c81087570eb20c6c128827d043e40cc2608e2d20020b04083864705662bc210fc23900f21d243b985e50196408402d8e3f0eae1d643c2831b09c610640e28e391c3a40040848107198630d420d821f1f0d38fe11c80790e921dcc2f2808d0126208c74b90330c0e40dc06590211c7b016c21084c108b138b62f29291228e1bac71c8009054e38b271cc5e525221d243b9871f1c5b0af470e4dab81f236aa713c21323cd388e20786c2995715dc84a4b83832632aa481c31b17052036336880c8937126c481848308fe11ec713449b8936388c24484851c59388e821848b1c45126e24d90449c5f4b0481446718cd619e433887289bdb05740a586c496ab1b445aa4db7993e00aa6c5c6b31f0935f62a985349a9b060464981869a7715548854d058b8232825a6cb4d082132e6348918e993f187493d4c9d8d024ae2618c61d21dd126e24d90569837186c1a48f2898333fd474d82e920091b6e36d8c190c5e306a36dc6250c52305a266cf8b1e4e064471044358c32127c22484cc8507023403380f51fc1095e07a803d00fa1bac8ab913d011a019c10784e11bde454c00a8177050611b209ac23900d60bb4023808d0e8210d488386df0db61b9409a82569707138c2f28c30875f0ebc6fd815521a90bd604f82f4966b17241714b0f8da648922a3c64b1166151c58740d781ae2cd45c14c958a622812642c05f2179320e83f842a98ff017c29890b502d131de0eb911698bb3dbc78681911bed316e1608c1f86560a625f0c21307fd0ec61d88d3e96ab0f0457ec3830cde1ad24d1caf10361266e4cd853f15fa272c30489a30c5219242ce92b09337266c57ec53d13611d9e02484430ece028a562c62f038523be4778b1908762d52529cac51afa294a562d2cd0c1233ba55fc59903ae100236ec4d50db92a2e103822c94a7487468e47ad83221eb2521c5fb0b9642fc0108162931b01d44c64a0783b6078410a857a940b017c774845a934b02741748a62932f00f402380491bd92596215846e925b00840198164922b281421f8a0690ff056c0a486c490d3017c6794849870247b2413c915104e04e409e887e904f234c09b8a269013066465f9125193d1ea60fe805703f51e9e0498eb68f3f0b247964791878a46aa229c35f1516114a3c3c12303b91dc602b80b88e7b0ec486a4729885611ca386c58d13491c2e7738be68de7113c29b438786be0ebc0aa83868dcf0884203462b84ce3e82300c61d061917ee01a802302c517e62fc81390276245a2fcc94d026e28aa2f8c367132d15463d387a88937240c2438e2e804b39940124499862e3ac2234cf1b10d1118635c8a5307f90fde30d85de873710cc2478cfe81cf039c0d8427384e605841c44397807241bc2b5434d8c3a00aa19cc6bf098d0ca630e8826864706240b38a7c8573048c6db4131820604c2145c21303f1072e1918350818b041469d407180b627ea013c4c12429003e8ea8e4b001e0c4c15d8e48801f48dc8ea81cb1c7a01c407980db234e362c00782b90672390c11c83970dd61bc457e91470e6a0a141c6828b0652392463b8e47018a100c7208207069a2f840f2808f004d03168d38d8b05720ce4721823900e203cc06d83970dd6451c142838d05162bf41948e4918ee391c14381cb1c7a03148e88809041638fa1cbc3391c86469c6c58041039638f403880f3251601f219cc2b51c9503160e58e3d00e203cc8d38d8b0122023c0628e471c7e0fdc8954329839638f403880f3234e362c72082072256392c1c6840b0652024404792108653072c71e80711c82081c72980f301ba469c6c58067083a454c375804301063934240927e85a305cc8948d088517072c71e91a72516362a0e5c00f057212640c3407180e2393c19c81cb09da1e1c72b41cb867217c472982d100e2393c03a90a9239e391418991a71b16003c15c8187071a0e5c3759147159a0a141458e47000e178404c918d0b2603c47288e4d0652072c72c43979ca601c472791a71b160bdc93743399ca60b440388e4f2152473c7228313234e362c94083391c9a010c2438c7f1a9a024c24d433980e2393c20f80711c9e11bc72982d100e2393c85491cf1c8a4a0427784e71cb23944323809308e6178442442f78086121c91542d1a47239640388e4f018f17bc90040719ca6118485491cf1c8a0c4c8d38d8b25020ae443580c70902135472c86e70bc20bdc7238099065203c40388e3d06721e7c16842f7a39e39148d38d8b21520c4c26a928109021b9c2f0886b1cb21184063832f05ee0ce471e8d35012e0e5a19cc20f19de395a17bd1cf1c8a024426a91a71b161204854831325020b46033879085670b941a042a7890248aa0e5c4871dda321420b922b0c461bac3ba8496834b08e4020922b04b21cf43794131862a460a008c4d5040e064c23f8131002244fa098c19308fe081c2a840cb89aa11e464140c79c9e39140658e43018e3964435927c81970c4c036929f09a2) (ReplayFast.packedGroup 6 0x170c2e291d49d4f16342da4c5388d219347538e3b1e7a314c7b352119c3a3b740cb8f86a41f42fc3df520d803e02ea902c70909d2480e28886d8a3ff0e641d446f981b21be28f9c6830d6e144433e51e780a214da8f2c13712a52cd61938b3487e70fcc1fa80f09733008c5cc439986be0e640c08121070947560b091d4a3c7165c10a8580a3b73c840c88e1a9e833d0429a51d7843603c28eac14d00710ede34a8295076e2bd4342838708a52bd61b58af4a39f162c66251cb82420ea21c3c26d070d42b61b090ad077a471613690b314522c0e091816496032c0458151b789fa472a8d4c3c91eb932461b083bd23552c7e0c58c90963b2c742c38b1e9d633aec758519d82be3aec8ce51a7816a07f28ceceb10a69466e1de9254a3271a745945191a0ea2ca26e8c0411ba13bae4c9801a8d170564345469d9dd61a728c7d06f0a690d2e1a2834b01e145a63b8830494cb1a0c33e8a650a56131a8acc05b238d12ce2598e939d2612c42578e8e9d27407425a8e9289673a5481884b3203d455622c805b0401454e0af8a289efb3b4c22c4db99b723df28a8c851075144fe839910ea2730a4494c5135821a022a899ca4703f5368633b867b1b4144c694482009deb084c0fd492d925a0e22064c34f0191006e00d8ef49b9f006c6e7451980361462716c01b1c593ac600d8eb084bb006c12e417b803605ea6f6c01b1bd9389e00d8e26875f006c1d746c580361b1243fc01b10fd114e00d845280e3006c0384dcb8036372a1cbc01b072d267e00d899ea227006c889459580361652064c01b019125ae00d896a9bf7006c6fd49fb803627ea13cc01b04f10cb600d832c905b006c41648ad803622b2428c01b10a10c9600d83249b5b006c6d646d780361b5a564c01b15912e6600d8b98a257006c8f3508b8036422a68ec01b1a39420600d908081e3006c0784039803600e2837c01b20dd44a621f88aea24b0d841e191aaa1e72d1c58690bd21e62cda88ccc9f049944361648612a21718746ea50f389fa4132439c873231543b630e80b506154386249911c96032c0458950cd8cfe1832865c3c312e942f658d81b3167942de1b7836102c542a60a282d980360b6241ec01b107a44c416b8518a14f111c29942d181fe0b4284ac3e303bd25f64be8180a0fb11f47ec505da38e0802822c2b11bad410e20a8442985b105461650038c322c3a7aec6d3082108d60af8f5d221908be6ed8e1f0b42386a061c235018608ba7f3c15f0a6d338608d8ce09f4f13542334f958aca128a670c56503912fee0af85388c0302d43004a87841208b2535c15f0a6e19ec1c249a38b7210f42e749878d221ad24b8c67d07ca3e52345c3c90d0646a48ac8fa70cf619d433783650d160c9403792a88d170f2492a91a90cf615ac4d18f750aae1554345898717f62dd44ef8b3d12e243cc9064987a35219ec2b583c924aa268c7ba85550aae25744e58b2916c6400c5e4468b879249548d4867b0ad6268c7ba855521aa3f9c3458ce1150e29845358987123e400e27c91189fcf43b47ba4fe1879243627d3c159077e435486e4f7582b246a47aec67b0a693cfe193812a9e6b03bc20049a382b20efc86a81fb0402474c4d14e759cea07ac0f48ec29ceb003c0f38e749e5b1c5c381c70322a130066008a309cf339e474a81071d1139e607c80fb1ffd137e26c84e509be4172173c2e71cf13ca620f80dd08dd39a604680931cd13c6e7c48e9903d23d62782c0df21560ff277dc4d30962141485380a49deb41bc29b4e41811e39026e7c6b70cfa146628c85170071315626c86470a151f163e2916b0bbd300e601820504163bea601cf3f1de92dc61078dce96a32ffc6014283831a0a0a584c4eb094926860478c549103084c1f091048a872c245a8843d16e114fe2a1853f134121962fc8865027a2202776c2b71c353b9e01f80fd032e01f2762c0910622460a10fd03f1f5e40dc815821f1fa13ade1d690d49d6319ec2898515064a4432756c98b11ca2ca42a58bc88923085427490e7006a124273bc26b07ed396604482c09b4325943014c639f6a19dc6504c058f8645a48c841bf837e464a5b5c1931b412cc601a802302d5220e0308c6284bb0974134803890cf219c8018139026e28b2433c8d710ce04f44414a9ba20a43040ed4667887a34c22f1c2a5048a0c12113c8f11156089c432415783ce101a095c66f0cce19d433d824a80eb04ac9294021a2aa155c594889f08e611bc06e84ed00ea443c01081570aae181c59885e308b22f6c5b184f91fce10ec5e845e3913e11bc06e85550aae178c54d4b318aae443c5f98b3117d6396483e8b6a82af155c2aa8c0502ae2dbe3038bfa82af15542ab8b370cf616ec2e7927108662dbc2f1853680eb15542ab807508de038c0ab91551537227c23784ed01c601d4887867b17922a6c4e886f310a20bcc3654a9b88122ca45b189d11535055e0a3815700713966887867b216e178c29b8433177649d45db417b82f63e9a2f1c53102ae054c26485e3098d330e1028cc2802304140084e578326467272ac1052335394e07c8f749ca303fc041470589b21c12126c5cd049900a62e680289c9f136c9634e4d895e4942338c6630ce132e63688cb89c9713549494e4983562da2723c19f1d59391607a8f349c8700f47624d9b83ce366a61bc08d1e09)) (q (ReplayFast.packedGroup 6 0x182c12290ad16422ab4871899c84cb0554304860b04ca49dc9098bca84cb0f0412290ad156e0f043048245170e1e7c4d84155964e2e2c3059277179d03361de815504ca035c2ae80cd1f0d099606b855d0da21ad457e866f0d220e1431e85490f3a40fa0aacbdd01ae157436886b515fa19bc34883850c7a15245a0903e819b23945e4822312b9027e13283170ca62ca41df8f5d12420c5c36988c7126e257431280cd1ad20554801906d16c63a6c64e809f139524de5c6927717a1248673285b08ca70994463853b062e0efc7ae8b8d12ba033409985250ca6468248dc2c91379231e5ee8317877e3d743698c930ab22bf41578d8884cb0efc13283171652231c5d0927716dd231e5ee855b100a13fc81b462389f22dfa18bc3bf0ab62014480426584ca465c343831723422f1a281c4890906409425c902e862f0efc368826516aa465c3378385197218f418b85030f3a40fc0aa83bf1fc2099c15880b7133642c460c450389fe40dc29e8b870c4640ea18bc3bf0da22d548cb866f070a489c0aa8cb9062e2c645a08b43207d0c5e1df81890a063f8413382b1054202dc18b45038a7a2e2a18bd03f1c3a40047e88e97063603fc82f8d2884cb1b441df826521fe375a132c3170a0618144638265142e2482132c265142e246a463c94d1279140e18b89530c7a0c5c1df895b0c4a40ec27f8936862f182418b8bff118d0c5e36883bf1a36269c7ba8475077e491479a863d0da2062490590dd23723f846fd87c9016e00dc01a8bd9183e494c27f85030f3a3c9c7ea8f5b205e3fd482083171c81299e95f84791c29269e1df86d12372269c9058fe1016e3cd49228f7508ea30545ec49a794ce2abc1ad89a6982b0efc60a4f7581de452a79ac21b1e6a2dea60ac4111e360af42d089b897b32f646c5494d92de49dc4a64bd99eaa07a474a4bc5890e3dfa5d7d2bb20712bae1678a3693470e0c1c2805d2119240636d88ec859f2bac2d482cf17b614ec1df86d1219e2d549138d88819b28a41c59245019a16f2167cbdb059e155c7ba42cf92020b3a3c8ce1d08fa40aa167c3bf232e19bc1c2815516aa1b440c48fe10f220ac415082b704be02dc8008fd11c3a3a5c16791111fe12406592860b077e1b44304855908220cc44808c15181e268c5d74901a3022f122d4caeb12022f6c29d83c10da21ad42d486698cd2432a480caeb12022f6a2edc5db0bb218c6318838292032f644808b24a2f31a4c1af8dd707820fc415091fe99233374218490187821b444808c909a3743fc4ba4c91978a2d3627f8b4c848b0d248cd8c9104ce091468d4f1389fe3c4a8b2c43d0a47148c32b85ce92031b441e0890116aa358435a866f0d220e1431e903f219615246e450cb87821b4435a866f070a19b45aa90cf0a66053491285dd21ba04ac12f927d088e187a2a4c05d02ca00d4239902b0c160adc22d85489203154c48083c10da210441588975237e39ce10d85b492030f046eb83ab06be1a4c480812113cd37967398de491ef144447b84210b0142a68ec90958d8a267a0eac1d50071055e8c581570c713f9e2ad8fd09d6309bc8654ca19e7e0e1247bc51111ee1c2257cc83f0fbb07c43ee4af7830629f221bc133086d219690781648bf321942fc88d491db18f481f45c59d623f9a0e6c183039a06120d6cca115f217140d648a799ba16d23d9c7b311da229c57b4f9d88e610a42994f3f8cf649c279ec361215120f6926883c98ab041c62a48e1820a2382438c10510e11b7607e86dc846b3aec11a4e698a5e3cf2703c2132129345e0478e6887bf0f7c79f4075873e01d22b5c5130ad51e9e03687a688a71a1422949e589de45e2480c35f120126d608d9164934b42ac196496386622692062c209018924be4f28f6091c3135468b487184123e7229fc53f10e109e613c90808f6724bc430822912c515263d98e1c8a7f238429f854913691a2e1de8e070d154a161588f5c965b1c945968182825732440955257913e131a902c2bb0c01178e21e843b16910d664a483fe848b015c02885e3058104ae1a4919b077a058409582451ad60d62185c30d06160d14171412ba356099c16092890116495c06d812aa0a34134805864720a1463e90184a501da05b49024a8598b2117602f845c917b10f421d88bc90d31a144348a8519e536ae0468daa9e0b097c1368381231d03860708f0487330a541d4821707314a0694c8038a4ff09b402f838aa4fb4754192838aa4e70d843428cf310d209b48af527186c6475437988aca38b47144ba4dfb878622b46fd4515877a19ec28a851305b1093e148824e81cf0f240734dfb9bf600cc16c51c3843646fa02cc05905fe470a937c1830e4a145429a5251836e494492950a9878642a45144d898786376410b8d88a41709b4905424f85ae093a89cd13920dd0bd619b82f4a4ab0d248d45251837204840db513985ae44e2655ccab24a147768ee8bc0a4a3086c5084bb99772161c5e152459102084c0b68384a1030e0c1c5815b11592f861b0897517c242ca53cc05d007124b61b1892c846b057c53c82350a6a14548405239a40645ca91bc44b06c64752703c26f1c0d48c6192915ea45f03741a8522388622142910c7bf02c9016602c805d0401487628a8260a43714642bd4f6784de3e82138c3491eb90986138826100713cf60938a988b8b) (q (ReplayFast.packedGroup 6 0x21043f9855e82a308d40a883bd00b202641d5838506ca080492981b5251105461de8059013205440ad808b01b6036415b8dd712ea100202cc099034a0fb402c82cf0782112c2ae928507823d7490f86d11bae42044ba83830cf619d433c8065226e07f426284c30c1232442da444b9d76152c535405981320fb41e0844b096e3d741c58059040112de1f683c108963d74822809902b60fb422583c1250a0f047ae8975070619d403291c7226e07f2225c09907da0b3c0d2855d0da20f040af83850cea4894535927f20ba2baa1f6c1a501321a141de8235243e3d74167855f02be29ac6f3820103f649fc8da90830a96471a11ac55b0d1615820d2c1a516ee2d520d2c1a501320ef411a83ed0bba1124660908087db08d404c83ed077a18344638b2d21ba15241f6919308d241d447e88fb24ee235a1b1c88d13d108d604c83ed077a0a5c75681a524fe0d8c11a85dd216a115c6eb8183083e112c45981e508062adc0958e351e6e01043d68f988897069404c823507da375c85a818308d10d8e8ce845484eb384c8098481201d06961b18f6706c602641de90dd04f2170c0d286bf04de177a0d2c09917f60a5c402889306c6112c1b18099077a09d486e8279004600dc5fd8297100a173425b826f0c0e45d462d8631238e0a9470e90371f5e3fc474b8fd105d6069225bc099077a2fec14b8a668897186491243ed82a212da1dfc69d21e50d8e04c8bfb059e151c30683bd118e37d48c942d9968e2c3427e8b36859f05441df4099877a0262066d291050e0c4c80b409f917222bc27e88b48133027c34580990bb603541a783ed0a2a2bac2b08535029a033401b836305b1033604f868b0132176c06c80d5010a036c06682cf08020adc4ba42cf813e1a2c04c85db069e104406a851507da2bac2b08533089614d435d868506be2e6430642658916120475041ad8a062c9a095c8c911e213ec4604099813e04ac13282cf1bae0e0c1c590dd0cea0d8c0b08b0f019a026422392370c3d02661678afd05820d1c04c8ce504ca0b3c6eb90dd013e0e2c0b0838306c603341f68afd05820d1c04c85a9113e1b4c33d85330aa619e433786030c1a06b412485b48b531b4c75384a101e1026657e82cf05820d1c132809f07061b4c095838b02c2194c33d85330a76375c86e8363019a25d417086790d16100c21889e501321a842d440998992171c7498099160906fe4bc8acf037e2fca57ec2650da644524d2cafd1bed231e14a88c68c630b7417080db01de2692167d28504cb027c132838306c60e2c0b0812b1bae25d491d80cd05c219d434582cf0a6248dc2238b550c3e02fc756922520ea272c2078a58859f09941678631013d09965ea826517912f5683a82cf130e2ca404f868b059e261c7568099a0ea02624f1c9e310d504ae04f868b02550b3e04f868b0ac2099634c809f080609941674b4196823722066c8ad0199232627c84ff1191261e36889868133100c04c82ce979309bc30648bb8d3a22ea5e2c5c9133a2c7474c8ba19f620bac7f94b7785622baa5b7cb6f1bfe12247ec4b6f891612146fc4b4d91e61b2a5a1d06916fe2ecc1f58c06964f40ac7728e1c95fb3f2c2408fce95d70f043074ab79be23f042408fbc955f017c22d479d9f6e404a1dfc3bf0f392ab67008fdb090e3f8a533c8051be929865e28f84934f3e7c73e82eb1f89266e7ba8474929b38047ef84811fc51e463c88e2a813f100c1b9809f1299256e2948bb0929b41d4575493d806a008c0b249378be6259204fd0750806027a463c3f106be1a548ff488d937a49dc4ef486b8be610ac84c89648f3b0e1403a81b08f231e4424384811fad1e4683e8fdc8cd300fc01e800e8c1f1b442084099813e09941de80988bb747f4045816107150fb636990d881330fb4369905307da1b4c25592250c1e176c70e90370c1a120404c902a8c1f0fb436984ab244a1a2c09586850c1e172444f86690992187c5bb826f21d2181c29689750cde48047b086db0b8e388424390248cd31b4c04a85150a6e0584329d0d9016d183e29885d91452435430f923b0a9517267178a6719b6386a2a5c531088e32821f6c68b07da2f242a588e48b8f40ec818860f1fdd152628a85330a6a111c0a68f3f05b1140e2818e1b08fe385a281c4831be50fb61de868b0ac224042f0868b013240ac7728e1d25120adc15582bd1d2e3ebc7e8900102ab08e409a904881331a2c0958d61113e17bc2f99033207e183c7f880990d0a055428a867d06c23d82132c68b07821b44132853b0cd21ad2132c3ed04ca18243459179164e1e747718a6087db0f0434585531ac2432a132c6d1078209945aa86b50d2218f415b903f05420ac470e8df5206e3f44800886b097240aa132c2650d16182431e917921ba0fb434591790a050fb628a868b0256182c1e086b906c225d451490b307da09b412f814d0a621e1c93e8dd50c3e127c2bd84c90df202da281c6091eea11d41e086d10c12104415882bd071614c492e8b4d17fd0c5e4468bc684cb18249098bd4832b19e421841558cf2171c2e480cda3aa0e1204fc09f019a1b4c0aa853b0a8e47345aa83c1165a1ad4348863d056e09945a08f271c420654459426584ca140c71042658c4a18bc5ea415582aa2ca41de81550abe24043038936848b1e4481041558c1209940aa879d0782) (ReplayFast.packedGroup 6 0x5341b181610cb602dc93384c9093e32ac2da43638a6212dc87d92671ce50d662d98bdd1396311c8f88ad882a3059415a805902a209d2167c0ef1b4109d68af83f882a301640a883f8837f11bc27685b082a301640b283c50786033415d82b50552054483a81bf08661a945e842738c4a2f6a11ac8fd0c4a23fa0a8c3f9125a0df434286b904ea0a4413985db0d3e04cc167823509360c4c2f585ef0be63cac910867d00ae14341b1815106b223ec46b8f9b11950d8e8268fb91d3a41444f9904a84e709d4148869f04e50d662a286e715c10a4632988ba84e71ae424d85eb0be609cc91087bf0d7e187402b85af222e319c26442758d3a192c3504273a4ae126a066c165078a18340b282bf0199099685591d5246106fe0b290ab1e0a457c1b0926300b21a14345829104c903360b283c500b21b541e1868505760ad415481bf07f2327c36a8685019a0fe46db915f125a0d8436a8db70d56158c83a91171606015c8e88a5906c626a2066c6d50d0a03346db83f8819b178436a868506e60fe435c90ab06c2457c877926302c241d42b08ead04ca10cc29784c50dae3bf42f980cd168a49d459e42658d7214cc8cc866d096e03b419f8da0837f05941e283c3037e1aac2b18455077e1a845a185db209906fe0b283c5078609940df8165056a498c15482bb0bc20f1402c86d507861a141b983f90d7242ac1b0915f04e641d489c86c51dfa1584756867d165217cc06687710d86036c17e8358837f059402c83c5078606fc132c561233906fe36a86850c3e3c0493d9075232606fc2d99275087616a2066cab704ea253411c80cd0e821b7c13280470e2909961328d9e8f47450c265479da21e19323cdc8b1225222da34fc93d155d1a2e0b0896a8b672dd460989df0f362bea2d4c68b15690e0e215909908ed05963ce85a906c225d412f8a2902ca46cc39280590d3e04cc13791ab22a61ae434290b317c231dc0e780db01de0e0c30686cf00ca166430f85b3223214ec46e863d099a149490c870a8f3b059430485a906c2454c4ba8a29235646cc303825f0e4a41d463b82b70a8e157c23488fb11ae23ac5f188ba8d3f16a40b28361235600aa34dc0ef1e1d1a2e53989af06b62df22cbcbb112362ae2292ce5f1cc1065633d819485eb17543a341b3804600dc04d8dcf094d05962d490ab02ca3cf401a8597030e06cc4ba82b7036d06ce0d9852505ea16a485581651e7a016401a83610b2e12dc28b857b0b0a28a40998eb12186449435c869b0a76156483a8be101b602dc264843324e6256c34386c70a5215b22cbc05902ca16a489280eb17c1149617a85a92156059479e8975224a01642cb85250f39165e01a8361096e145c2bd859701de2f82292c5a902ca430c29286a70ab514962d490ab02ca3cf489281b305ea0d8451490fb0d721a1462c84c885eb06cc2d490ab02ca3cf401a912506c2016424f8be101d612da0d9c525036616a41b086b90d0a42ac0b28f3d085600d402c85f30d161a5c367847505ea389425b468b8ab21a5a17ac21b0b6106ce0b285a91d62430c22a852512ea094415b81b30ab2182424d87f310821a2a0d9c5a912ea0adc0b28eb121861154892869b04a242ac79e8035006e28a41b080590d0a18340d987a30d3a26a449f8b0d15aa0bd45a341b3826614ec22a869f0b9244b459e81b30a511a7e22a85c916361a7c52f452582ca16a43d685250f75210644685d48a4b01644ba8eb121563cf41b086b90d0a0adc292842b0d4e11d40768dd88a4b430c22a8a29026625d4128852509361fcc42086570a4e2c84446d1bb087e150a420c5d10d151fce58a87a1163114968618a29026625d4128853b08aa1fcc2e485250cae174459047f388aa17245808ad3126a333c58947bb80b205942d48eb1224a1b5435c8685171d1eb630485a92156059479e8eb10d3600d401b897521860d8434284550ab620141df87a3856e0ac44f1849a877f11541df479d856e49422e1c6210b851d1e60987a118191a9693a8bda8d3709b4904468b9672484c59d4689a0ea1b6c7718aa68ceb46ec8fb8c168bb72f4421d843d16ad0b6683482d88b870bcc364416582ca0e0c02c865a82cb170c2ed8eb30b520d84514897504da170c2ed855302ca048c8d590b28bb7170c2ed86750b62161483a88fd11fe2d6c44846758b52176c514872508d1194e49f86e715a9176e2af91930b5228a429885c9145242ac4ba825f23aa0d8435c86850bb610aa318c6cf0d69153e344854f0d35176e2f986968b87016407085c323560d842d445c38b8616a41b091c48b87016434285a90d720d844ba8a2917c2097c137826d029a475407580ef20de12dc2e190a70b2e44fa2e1c5c310fa127c30f8f010d4a1b522e1c597221d16a602c83f88a9703bc9174549856e126a28aca611bb513f607580d906a112de0ee8a10889748a42ea87a3237610fc5d44401841e3d621f6c52917190eae2c783aa878318f415880bc877b2c5c2be43ab93a240f21c5c43f17650e0e8fe808b00a20e2a1b2cb4118322672164c2c9125506fe0df8aa8859f2dbc556426584ca3a9211ac235059e12242459008859f38442428e0c846b1e7470941b5840a081c3a391230ea106962988b8882a31eec2a2854f129d02662578b0680b3016404c82bd15d502661de80590132054414b8f5d055e)))) (q (q (ReplayFast.packedGroup 6 0x9be8b185111e16052c01c849f04de160421884c88ba710f450945d1996e34d440683628b670ebc416844f02ba14e2225c36b024216ca00fc01f1e8219ec4ea443f88aa156c22543bf805210fc47783bf0b72178c2e8878b133a150e12a833713f910fe014843e8897143440282d92099072e32281ca887f112c93a85d2877f17342a1843f077d0b6616c8c070c462d1a2e9ca3704aa271a2e2c5110779170e27f89588b670a547bc405d80ba09ea2d7cf79024227522d4c3672151158e2fc87a1104d02ce059801a867b47a419e4549a45228da296c03306d20a3c4ea45278e32020a28cc047096f03dc67d447183a60f9a230c20103fa050c511445388de13b46624431898a4512200c153128207ec2628adf0a6d08361a490f68417082c2008ef68417082c1068f248813041c07f8e1a879b053c1e643ed90e618e2038ccaf132601c20d0c1a1050207ea1e2c2150b690f0e288815a84db49ac13690e487831dd463e43bf88762c521dbc8c311a210e445b43b1917a1e6a1d7c513214d0eb68f98a6487332cfc54d438980d22dc21c3c02919110e0e1ae897086c304143b743398402048c511415ba43e473c0ad43259bd611f47d542f5862a199216ec9fb24350b4e07d8efa859f03bc86d42998a6a3d0478441598a2205648f9426da41a1f4a133c6950a020b7c23882cf1ec1097e1f489ee849f163c81e902b206e38742408b1c8487086438441d9813e40da0dfc3490179056688283bc829b1bbc6944149847204d403c4145977218a418b40e198b2090c6ab402980b2051407086b921560d84014862b075a1a5414a8f7921aa3e84090825f04da27542298ab107da06fa070c267028a0164342814900520d7c34a82951ef205f4070846107fa0edc077832f1b410526133814500520d7c34a8398828b0a641e2814500520d7c3498ab11d6e0ec40a482dc828b00a4169814d02b2076414c869306be0f14305814500b21a1469f83a904be068c07083c1075e21a48e6887d0671056601482d3029a093c14c414d85321a4c1af83c5029a05644ea82a10761093e34983c503b2093a169c2990e7a00a214cc0291ece1832137c519093e16040fb84ca82cb32dc045416181aa022a0a2c161028a099c83a816506be3d9c5588eb71f4204cc0a48251077e1a4c16e41d985423e820b0c14504ce379c014414582c20a64133897506c246ac859826d14522c0c855814503b20c940b2826f0d7241d434282d30d262a1421585270a922d0447986c885a71b6c3f386c882c30b4c02c829904ce05144ba90ab06c246ac0b2826f04be28a435c861f1e021b5434986ad02c10b4e133829912ea0d848d5826f0d72187c032860c8533099c0b282f50d26182c0a286b706be1a141e1838905a6097c13688651926293428c82991b9d0bd61c1907504ce05941c38f6705a6094417a43ed81c214621c3c15908110e0e83a83870a8e0e0c286840902660fb21c3c1450d6e0164133816506be1a1420483890d0e14441b180eb02da2d7c2be438384ce3d9c0b2424f82ca0d7c4d183a8828b12dc1338165049e182c349840906be1a1422a8431070e051464982d304a2097c29692790d760adc1c1844b093647745a6452d85a6099c0b2824f081212dc218835f0d26149e0d189e6886310c41d844b784ce0594127869308120d7c0a6815913aa0a84169424fa0ea0b4c1378251096e093c594843b16c514362ed90bc896f19d412743bf877e1d1a218c69306be268c4f342f585ea1e348dd87468813099c1e1d0d502c90efe1df83c287170e2c5bf43c38ba6195c2dc852717590efe8dd878c8713463c43e920286fb1f2c952409f8256027a153c041054d0dce2c78c5286c73bcc572857c86b339640784161829a0584342803918b21a2a16ec2a113a90b4e7d0802885333ce436c42918c5225b213ac98b0d41099e1d6802884cb41cc91c424f98222dd46068a6f17d506fe88b878701d60b744a44029805205941e29075037e2aac36d8ee2847b0b0c30941bf82ca0f1401487a10d1100a6303802882b71c34078402982ca0f14014860c82a303bc14c402982ca0afc01440cd8c4a2df2014c0cd00520544133815b071219bc0b283c50cf249041548201015e26342e1860282b700a413380cd02a205940af920508a900a60a8816507860f1402c82bb056a09d40af855f0a8e1c941fc9075049a00a447d40cd80b20334133827500b20fe40b28151019a099c15d860120ea0f140a4815b06fa17141e186850d7242ac43f824f0abe21ac24d8b3d168a2c6c7a18b0c819b033402c8165056a09d2066c15102ca01641e285c5019a0f0c0df4029805236e46098afb066e277a0dfc37d0d0a0fe483a86b9037e08f424d85b1168e29a45a2858516b508f683a853b005208f44ef41bf8be610ac2af81be847b304c8f88afa82a3059402c82b504ea01641fc8165078603340a88059078a0aec15a82a90abe14b4298814d02c20df42f086850d7242ac3628d250be641d41b18291047a093c1328431091e41d41b9865b058645a211ec6b90a5a14c430f86c30b5a41d43c883d306b21c242bd8213091e0ffc1b9830f1d5e08f43a08c6105a616cc9328bdc86b341d4204835886c701640b282bb056a05441e283c3019a157c298837d06c61c7430e82c3098e123c83a837397ba18545ed43638a62) (ReplayFast.packedGroup 6 0xe8c7ab81c71e4504b68998f23025a081c7c3422782ce484476e8f87044e1ec442a8543066e19d2159c38f071a26e453e809f1c363ffc7d68f210226081c1684265864a3ea205fc0bf0a221a0c14a860d0d2619ec394851305560acc147906f052a1834155844f0a221a0c349867b0e5207862e481de817f07840158265052a18347fb82a1054a0aac14785010b96290c1d1802314fa02fc16542b38b1e09bc15985c9163a0e8c3fe42b384de41541d18a7c84df163c04f864d2071099601582950c1a3fdc147856b0b95078614a860d05420a941558293051e0b6c13781e10c3e0994159836b06ca46621b5c24311ee32540fb846905950ace1b2917284cb0a54341860d0d26078419e863d05260a3c16d82ab0b1e077c132813302ba00e412785c9231a10ac89782b2849f12e464a8503049d0996341860d0c3e3c5c29a41e185260a3c16d82950c1a0a84155868300e6187c0f0826506cb1ab478041e18d26078423982e1873a10aa165c09f10de3ffc4b18e9483c3163c0f085fb1f7e41545e241e18b1e07842e48b1d1c3e3b7c7c49039032e027a0f0c4331326497c0f085bd059626e449c8f8885971ecc934893084df0a4c14782db052a183434982a105561a0c1708f0b0b661ab419e8039072e111c1378133088e18f434986830b1e077c1b2867d06a60dac87784c305950dae223858f0c7a13248c6870c86cb19c42e4433d86d64302170c293051e0b6c14a860d0d260a9415586830ad611cc2e5863d0cfa214422786f300ae17241b242cb86ee0ace51b8c011c1d01ce83a80730596182c159855f052d0b2e30583b30ac23ab43038900856701cc2f1860b0766158475686ab00c70b6481b401b80c6006a146c135191d02c62c780b1207909fe7e98fb1208240b4616902284e7401c43b425f8cda10c211ad0750db504b67918e1d071a154476e827f0226485a058c64d180204ec421407380e60af41d98f5d016101ce1d9828d0d2a02c4369829507e2097c06480731afe16d427882ca80e70ecc05883f100e6097c0c08c43025a09cc29a89210a8e40fc3509211046909ce1f88181076602c4369812d148e310c039855f0d0614dc71181fb132613142da85bd0b0a435c139897a851b01cc306425f87663d720b6cfcb09c23f4a058c0730766100c2b08ead016207941f883e90c1a178434a82950a5a05b494486651ef20dac1008ea302ba022c1a782b7161505b61d98f8704be3f4470e816d01fa0d2452580c91fe2134424c425f840e08147918a471ead05b61c686230f2502c60398ead0ac20ecc201838d01624a2474b83ef07d23e1c07b860d0bc21a5414a852d1fa205b4172834920020c4c19e416d8766100c1c682db1fe20a343ab87591ca60aca058c0731d5a1584058860c82b341d443340b18766357c1c68695052a0fa429683f101623fc41708b35069225f43c940b187e20ecc14a8fd107d238741c68acd228e1bac7c38ee71dba112c621816d02c630d402b837280e70ecc36891b90d2619fc30483f1076614b412f863d02b202c41e1816707d2100c0399289057a0adc155849f07320ef47688ecb1d6a3b1c0078ebd03d230a21dec85504163062039c3b302b202c4349867f0c120fc41de83c302ce29f446e83b307861824039420b8bf218a441341d592b2209a039c56300e505661d986930c121b44867867f0aba0fbc1f8873d093e056487790d901e20ef48dc81d483bf163c31e8b41163a41020eac3b30d260ea41b586090c7a433c2ae86d121b21dbc0f2852d07d219fc20181d50c3e163c8f085c5041632540ef864d17720c5c31484cc83bf387c8118f890ffa1b5a0acc3b30da246e41d9873d0d260fc433f8609077a0ea41b5835307d2433c2ae815903be163c2018715069e0af43a381332276058c01d872b06ee3002395c20b1c3e3e2478d87fd0e551dbe04580e523cd1d1e2c78a7d0c9a387c7c48f5918d63b7a39ec2a50e2b0ecc307470d8b9226745a08b1d17423a6a184d12721ea0c22377c4ed0b691b9e73a8f451cea39ac75c46d98b0e25421f5c45517822e1459083eb16b91b1e66e918d08e610a42bd468ba31a12e426343c38d261a2a058c297078602c42af45e38c16181c36d87e70d8e161466243c38bc60f0a36bc0430e551aae1d78c63243a3ed2130c41f04c11a9611089528b5f1a542d7469f92f204f45d8469d937a04f4485468b8d9e2052344c625249d0e6e93a839b0c2119d68b288a083ab46240ea861e8ccb310c10046538bf638fa311cc43226502c631180b080e7433c2a9853b0c1200a403991650ca62c947b68a0880e701cc3d589b08ca745944ce4073946e28ac513807312fd0ef64be90bf030105661de81588ad717ec2b5464b90fa12a2315c7e70d9509b60ae8b110a6d02c636983e90d26182433f8f5d21b20fc41a482a5057a03243e9826d0162331427484ed015a420c24f84c50c5635fc91183a88c5719fc6a690bf19d1188e7ae83f10da6419c06443bd8cee35fc52383bc84e71b4c2da858504e61b322e2c56b0de642621e1c6d31eba43641f883e906920d1c1e187d3019217146628e6509da18343698695052a180c33b90bb1bda131429b41d58a220fc4785826f077a111c0ea45e38aa6433a2e2c6d31eba43641a383f1078609b224fc6930cfe10c633b867b1fd1090e52382430b89)) (q (ReplayFast.packedGroup 6 0xcc48ae89670c010e3e778915c86ff09ac876434f876646e21a3cd9d0c2509162ee8454844f249c09e8a80835b15dc6f0415b83d6011408a808f00da138c18a81bd234a452488381c90146159425684a2828706ac061c5311531018e295845a80bb0f24192805d05620a9415e851513723da46ed82271edd017615e834f072a0dfc1e4834f064a06b425585c90692221402e921512820e8202ec32507920d1c1a78399110a01741f485c9086606b428184ab0436388c2628401040207f423081330eee056c2ad86090a52149202ec32507920d3c15289a5035a017425585c9081e086c0c481e50052100c90f838f019234740d884d1073222140a1815306360e843a18e23190a131401b806303fa023407b824518b21a9c34b855b0bc2166c0618ca50e6a081c5fa8dba8743115430585d92106156a1ccd03b1c421204817437fa43e0dfa1cbc74b14a50e5668e809514a50dfe276837e871f342c073437f843603221b9d07515550dc62b2858e86b303241ac436b8d3a26121b2cfb3200a0bb474d415d82ba41ba1b1c21b22550d163678b32867b0ee41e14325964a0c949098b22864b18248c842df89020b7a0b0c01d02c109de1ca83d084c709dc131803885c3044c3d242df8cd201fa168c19117ed0b2e2f284e325350ace036809309b6460a147c313191d0a3606b820085131ae469185a884ff00ac16f427b9c3209d670f85691b9909ce11f802904f509be64a820084cf18940f786cd0ad2462a12bc25504ad09763698ece84af00a44fb424f89a612bc423424587c20dc2121c3e123c1089e7c28101047201040148cd719b2005c7c5831b097217842f585f3050e451c375922b1a12122c0c48f87044e25f40768cb0844f040403b8cd719b20bdc6848f7f031229f464a853100be175c70141e1a2ae44f427091211bdd066e021807f17ee03f47b9418f93ea066c0f0818f033236ca0f0c19b16d636920efc8a311b507663778964838f1ae41fc41959d86378c0c68f02825b11d423980dd255503fe3498630817f3a446cb847d1d1d02c6329847280c73a446cb84811d290176033806d1c2d00ee13a801a803f0c4c146401b803601cc1c6805d003e178434a86090a5a3ab47e883ab1abe097c031844b0b5e30d41b381e5016228140b491ed081a408401d8faf1d2e143425680bf1d46387205fc28901ea40643a040b19e8204b474540638c123ab41d58edd22e6219c89886091d5a0eac6af825f22e63b744338ba50d2a14b476e8e1d007e18248b9886703ca357c7e8838d00c61b54256907901622acc74b80f50146099c37d8c3b1fe102c67d7921104e5007e02e801b00e602c4306805d003601cc349849f0a5a007c0b380bf2512035e32c8ea2817f03fc349852d003e035c8158a05204210547e8838d048a240c476401f8d26007c29980b3029627541b3812d017e4a243b781fd01b24782096d0d305b902fe12781de816717ec0b18851239502c60588ead017e0eaa058c693093e1ad435f853501ae3b740589289057a0adc1008a49061a2152058c53501ae3b7405880b3025a2e94800832106c501762b0860900361584349855d00e601740ca913100a2052c04589d501b603641b383fc832b01742b08693003601cc0ca8e4700a217ec8a841958ac2157424f86930a5a19fc29b8055011632dc1b38ff718b2172a02ec0730036158424f80ff0d2614b42ae838d038e076464a805d02ba052c01c89d506ce06540f08243094218f42e88b7b0b920d143848b41109a07dc7ea8e21205e3c9c26682571d350766349852d093e19fc29b91331afe0ea477a8ff7131207ec86990f50be2443c6e582c0838f01cc00d8561093e03fc349855d03b2071c64a85fb00ba089c12e837f2395089e2ae858f0ac20b043568c3104de172458e827f0ffa42240768c4280bb1a4c296805d058213f46218d8d21e9076634982431afe0ea44408ff721a615f20e3c0730036158424f80ff0d2614b433f855d038e15ac379822681ff19c423a8ff7059d02fe8b98edd1fda2e3200dc0bf00360a54306869300e60aac15282a101fe0764147855d01ae1ad481b86bf013e0c34206812108d10a3e0398293052a006c15582a5054203fc0ec828f02ba41bc1598ba506c50ace1478073052a183400d82ab054a0a8407f81d90296057401c86930cfe09bc15981df05c21722159c6930cfe325462c83a108d1076689982cb0d8e18f453e82b3013e2d0481d40ff85420a9415582950c1a0a4c14780ff02ce17ec239905503c214440ec85cb1fed07660b3851106c503fe07f855d01ae48440ec40ff8c1a19fc07f918d19ba11cc1d3910f059729f413740ff838e090c15980fe838f163c13781c7163a387c76f81971f11006e1478295054a0a84300801b05a2059c30e860d0d2619fc267805720de0b2a168c1670c1a1a4c33f844f1cd20b2e19e816280370a941508601052a006c2ae80b381ae158c76e401b85420aac14782cb0166006a165c295054a0a84300856b0c1a1a4c33f828f089e41bc113c33d0071071e2c789b9071e071c600864d114647920e3cbaf1c3d03fe53e88b2817f03fc0398295017e15741df83ea81ff0a54306869300e60aac15282a1017e157406b86b51f5e387480086bf01fe010411381e50d1604b45028245133a02044a38a490dd6244c0fb870707a6) (q (ReplayFast.packedGroup 6 0x71689e81b3047e042413981311f92042c7e38df71f9e3f2c6888d130c8e3f5467785e11dfa0714295917d1f9904c60858fc7021237dc7e78fcb09aa029407980dd01b6010c3e0807f0bc21bd437087850262191c31f8fd482633f3c7b7810b1f8e135403680a501e6344468985070a163f342cd82ad1e92023c10281311d8a3f541d68fc484e73dbc1d58df6847f06cc06e8d111a2624dc66e41b383663f3c7e985a11edd06ce7e983431f9609cc73e8f6f011a01b47e784d7014a03cc06e81b3018a1df428284ad096212d42238fcc83670a9c7e784d7014a0d846fb810d1f8e0c447e281b30f021dfc8bd9107047e36bc7e6423f9f9e03cc06d83a10f863e7c11f90df1d820b941f1844f014d0e8625684b5161210847e441b3814a3f3c07980dd1a22141425684b103663f321b0c2091f9e135c05280f301ba0c7c3c087890a0a12b425884b51f9a3f2494185650b110c7e03b80a501b20d82153cfd5054e3f1c0868df71ede01b40528fcf01b20c7c31687990f020d8637083a2863f3dbc0468fcf014a036406286eb074d0a9e046806d1f9e029418a864706c23dba139c3431f9601b47e980a51f9e042c7e38f6f063e3f3404982731faa0c54323836084e73f340848df71f9e3f4c05282a704e63f22153c4d70086143a139cfcd1ede08240858fc7021237dc7e782731f8a0c441df83d484e7016c7e681091bee3f3c1d082a705f6177413942a79bee0a9c7cf43a19f9e1bac89e83bf03890c7e0858fc71f9e135c05280f3063e1bac37a913d0f0a10d42828c55082612b45848fd4863f3dbc104810b1f8e01b47e784d7014a03cc06e8d110742141462a84ad1faa06cc7e28ec5089245ec21a41b38f6e2c2418f85ed0365112606e8415088f2d4c7e44435814a3f3c0858fc718aa3f540848df70e3e0efe2f0864487433dbc0848df700da3f3c26b80a501e61e043be917b0892042c7e381091bee3f3c06e83151faa0e8425284130c761c7a1d0c1091bee111c7e743439f9e3f4c21a83a11f9a109c1a18e7d0212042c6fb8fc7062a0efc7ea878116121b84223c4c108950d0e7e9843507423f3405283430df61c043708785077e3f1c0868f6f1bee391422381971d950d0e7e9843507423f3421380d5068637dc0868fc71ede0c541888fd51f8a2c2425690af0f86313c7cf8ecb1f4608fc53c4343819e02940798f6f06863b2c0cb81ed0e9a39121a1cfcf09ae029407980dd088e1bd43c28505096a0d0a227c1e91e91111e03b80a501b2114472243a19f9e135c05280d9088e1e043bf86e11596441c2278fc70216043473e8f6f1bee12c462783a11c8911460c48c4318b9113e7e783111f8a113c73e84511e523f22228c5e7147a15942b481e51c0e3d22227c0a5021237dc7b78e511dce062462e8cd51d95112e17b8fc8888f02947e780f30a0a12c42578e7d1f92042c7e38315088d10d67e78fd3014a10d473e8109021637dc7e3844b18aa0efc7ea8fcd002e093c7e4444b9bee019c7b78fcf09ae0294079877d089311244d0818918ba291c7a4444980ce1e043be86e1018a000c03f43bf814a3f3c62a83be886b10d47b74447802e3f5221ac08d1f9e3f4c26b80a501b610d40628067000237dc0868fc7113e3f3416982e505da0ba47cf90df1f8910d60528fcf01e61df428284b10863227c7e640a59f9e03740528fd1090a11fc7e48cb11f95103e76581a587d63f32052c0a5018e029406e8fd5034a0d0e6588fc8834b06947e98fcf09b203cc2438df7021a04247e38e7d1ede191c25a83430b4217d20d2cfcf09b2029407980dd01b2334c44f8fc91f9a11bc2438093095e00d46fb810d02124a547b78fc71cfa3c341a1831500d2081c8ca40a59f9e03cc4d28fcb021a042403684d508f23f1c73e8f6f1f9202340d29107014a3f5418a91a5040a081c200cf4918423c32052c0a51cca3f4a052cf6f041202921d6c3df0ae63bf4322437f9f9e037425684b116a63f320d2c055068612b42588fcd0842069422b85311d950d0e3e182b71f3d029602a81091cfa3dbc0868fc71f9e135403680f308023f3421080a5031206ac0d38ecb1e1a07b408981a50df61bf48b387350c6637bc115838d06863f4a0d2c37f04b617747cf40a580aa042473e808d1ede04347e380f3056e3e7c02382ed075a1bdc0528c970dca12b476581e503490eb621080f31a22344c20e83111f8a2c2418f84bf07be17b42f48607075a33ca200c1091cfa04347e38fcf09aa01b407980dd09620adc7cf804705da05e41888ca91f890fde1398fc487df3f246698fca87d707940f48f4902461c6a1dfd2351fa90ef60d18c42873737dc7b780d907350eae0c48c5d032e46c476543a79bee3dbc1d1ce450737062462e819707350e860c48c5d0737310c765437f88b232142568c4f1d950d2e7b78df718ba065c6408eca865316ec1cd41bf8c1218f40df431d891633320dac1b50ea909ae34080b504d6282c83c426b86fe09ac35d915d234e048c04b80b50d020c741318449086a33fc43e83e51d92478218ed15d234e048c04b831d08a2444c1d0431d8c020c748d3826b0d7602d430d868103ae092c2bc84ca84d7469c04b826b0c020e8c0e88329093a0d2a1d1c37f234e025c8ae81230cd6329c13583a187ee112401c82d721ca3b2419443998d723b248734395880a) (ReplayFast.packedGroup 6 0x3dbc7e785a109ae0294079808d00de14143bf877d0f06441c39a802110e2028c0008047007a03147cf8df7055e3f1c19980a6804300847658f6f001203640f281e9045501be7e784b506fe3f22010cfcf000e3f4c7b785a109ae0294079804503da00847e4837f15fe028a004c007000619ec2b2857d000600240f2888080133dbc0088e7d1f9e001c7e984d70006029407985a1041201d478680211f9216243c4875f22ce1cdc690822d1d9631740c980091fa1008625a8aff1479004600180751f9e001c7e98f6f0b4204240798f0d18ba2a2c39986e102b5001e00180a501e63dbc11f80071f9202246fb839b03361bac37887070e6a04347a4806f088202ac73e8f6f021a3d240f38ecb00ae000c09280071f9202241cd8131014a37dc0cd86eb0eea00447e780d50aca179c7e68427115a46140b18021233104360038fc9014a02241cd8df703361bac3ba801100063f3c06c812f03ba319c0d940ab800e3f240528089073637dc0cd86eb0eea00447b780031f9e03640f481431e923f3409781dd0aca179a044c011000e3dbc00180d9021239f404481e903da3d24765812f220a35ec0ee805102d642dc0d591988113001c7e48fcf021239f400880031ede08fc51e86f70e0e01d444084411e1a33847a4401180220224050c10903f902260088f4903ca001c7e480031ede08fc05280f31bee0e6c0cd86eb0de21c1c39a806f845a166c852856500ea072408d8f0c802307940038fc900063dbc11f86790cde19ec0528fcf01e6036c68880111bee0e6c033819b18f21b8473e810b026202a40558fc707061fbc7e28fcd09a63b12008c1e5000e3f240528fcf021a04247e38e7d096a28f438087850e0a0e5c7ea400780063dbc11f8fcf01e6043c6fb810d021201547e38e7d011a001c7e88cd31f9601b426a806f0022002476581f9008a069405086f7083a0c545298fd480233dbc0878df700aa042473e80071fa201bc00180a500ea3c34008808910b101be00180d903ca07a40f68f491d9635ec2988d84800f043c6fb81091cfa04347e380031ede08fc0528fcf01e603642d1806f03ca07a40a18f491f9a069488284d305a60f4c1f28001000e1d4c7e2406f835a043c6fb81091cfa000c7b7823f1f9e32fc39b8785046201bc20f84211f963f3425888e084633f3c0d68f6f000608fc65f8731220e168c0878df7021239f40868fc701e6332c0518231096210847e6423f840e01d4786406f821239f4001866f0cf603546888d13008e01147cf8ecb024a01ba0d6cf6f000619e433780d91a22344c0c4819312fa3c320a1c1ed0359043e00180771ede334c7e5810f02163f1c033823f1e1a081c7e784d501e60e6c0a186e11d8a0f7c7e2423f80ea000a118c00301b6035417282ed05d23e7c7e2824100c236b416d41b38aca06ca0d2c0030cf219bc33d80db1a220b9417481a48367179c7e641a587063f120adcdf7028702948b74011800609cc7b7818b1d96002601481250285000e1188fc902b63f440048df7034a39f47b7819d1f9e168c0858fc700ce06cc05280f301b203546888d13047e3f2c26a83111faa0c543238c55002245343be8f0d000600fc020841d0fc23b2c7cf820502420e947a48c591c5a15d415c43119cca06ca118c15b1fa200246fb81a51cfa3dbc0ce8fcf0b46042c7e381b3014a04c40cd86f50f0a31541278fd51f9a109c2f78ce2838b134c7e641a59ede00246fb803d02b63f440d980a51f9e168c391819d0dda1bc437a91070e6a1e146618f49038a3f240d284ad09620d820d2c0a51f9e03cc06c8c4f0146141476584d3034907160048df702b63f4401e80a50e461bd43c286ed220e3f3c2d181b301b212d451e824f189e103a0d6c3eb1d9500260ad8fd1036602947e780f301b2042473e8f6f0b4606b47e484b5001207940f681e91d963d241f587871f9a159426983c10bcd00260848e7d1f9e06b47e484b500123f2c0868fc7014a28f438087850e0a06f60638fd4835b00247948fca8013042473e808d1ede04347e3815b1fa206cc7e780f3038a3f2400484ad09623f342108f7b035a15947a481e9040a06f46cd81c91d96044408d8f0d033e46ba0dec4d500da168c39691490e0e1e140de872f1caa0cd411840099f9e13547b7815b1fa206cc05288e10f021dfc8bd8acb220e0c440048466863f352c7864311821239f47b78c4f1d9603cc06c80a3068607940f4856504571e1c7a441c59ede042473e8fcf096a23843c0917b1b61056e0d9823f1f96071473e822b02b63f247e784b50621056e1158f6f021a3f1c0e28e7d1f9e08fc7e581b301e6037402a831f095a12c47e68421035a115c7a48531040a3b2c0ad83a11fa90c7e11581c51cfa08fc7e581b306233dbc7e784d5014a03cc06c86f90882166c2b285050efe450456591070686393c62780051f9a3b2c2bb83eb035646c47a48c03039108ae0d981c5047e3f2c7b7810f9cfa37dc01e8fcf09aa0294079831f021e09cc37d87330ef21e0419883111f9208ac2828cc3095a12c41d1cf4906c33e347e6422b9f9e03cc2cd90a50aca0d0c2588fcd0aee3d240f48205080a08aa1a1c0f301b2313c0518e4f081d0c4672282a78dd644f472541c5836602940848df71ede09cc8b78fcf036608fc7e584d5014a03cc37586f50f0a0714285859b0df1))))) (q (q (q (ReplayFast.packedGroup 6 0xe03780751cfa015c00380151f923f3c7b781f71e9208142cd81e5020a08b439987370f0a45ec29d8485000602647258fca813302648438505095e3f32001c007002a3f247e780751cfa3dbc0fb8f49040a01bc2cd81e5020a08b439986e117ee37dc39891410aca46647cb80031e1902662698f2b1f99015e00380151f923f3c03a8e7d1ede07dc7a4820500de166c0f28105045a1ccc3708bf71bee1cdc3c284ad00ae3f442d884850a0a13643a58fd480af001c00a8fc91f9e01d473e8f6f03ee3d24102806f0b360794082822d0e661b845fb8df70002392200ac0751cfa3dbc0fb8f49040a0794037859b000e3f3c082822d0e661b8402b80151bee26948b740159f9e015c7e584d51ede01bc2cd800703ca0414000810f1fa216c423f80151e1a067c8d8405780ea39f402b806f0002107c04c8df7021e16c40458ce302a6181c62f409980ea39f47b781f71e920814037859b000e07947e78105045a1ccc370809922dd031625684c1038a141204cc0751cfa3dbc0fb8f49040a01bc2cd800703ca3f3c082822d0e6a122c7e88531018901d603781e50b36027403a8fc9013237dc7b78fcf007a03dc4d2848b0d7e107c7e885311c722cba01ec0f5000e391401e86f11fa61cd454340f78b6a334c4d240999ede3f3c03780751f9203dc000810f1fa202740f2859b000e16c40fe821501323f2c23f84d5063e00561038a8b002a1cba04cc05f0132054c045407580ea03de07b8f6e80eb01d47e881e5000e00047248df718f23f3a03ac4331a22344c29d81431e1a01d40a78df70006067c937825f0a65053e7a4806f0b36001c2448e450de21cd4068ccc31edd01d60a18f0d03ca01d47e5847b082a056c024800702621d9c6fb851d000501d67b7809702863c34090804903ca01bc2cd80070002344468980d1095a028c37e8735045a08247e984ed23a6335403a83a507e6053c23b842b0eee4252068cf6f012e01240f2806f0b36001c000815b01461bdc37e87750e6a08b406882091fa613b43f78e271a3a3f3492c924a82b712d47e7414383ca050c37e8a3d1f9d050e0f2806f0b36001c39a8a8b1edd04c672280f51a5d005689e915708ce00540ba403d820a001c01e8e450dda1bc48838735014647bc66184ad074504be08280070a4d000e0908051033e000a08dcdf7000e31d2044c001095a12d43b88e7c80df0c9408d806f1f9202247e741258c12337208dcfd100de3f24059cfcf014b1214192406f80de3f4405280b31f9501be037855d1ede068c7868001021e37dc0528fcb0dba3f3a087c1ab01c9029602f806f1a22344c62f80a501aa12e42e087bf0d2220147f34011824e049420f8d111a26004206ac02922d50296037805f083e115c62f8cc1014a01bc02f8c5f0bae107c6888d130f7e17cc23940a580de017c62f841f04f2115c13580a51e92023c256800702d203547e880171faa043c0cf82bd1ede182c6688f0d1f8e14fc7e98069062a078c7e7410f84c2005c7cf8fd1083e12b46fb80410c0e33448c68fd31f9e370c2ce831c81ab01bc0528f49000e000472481a31bee3c347b789b5018b220c37880fd000e34247cf40a580de026602f8c5f012e048c889841f08ae186404c81f70c0e424204cc05f18be107c22b861900521f12037c0071f9e01bc7e880c51f9603547868109013202940db88b4814b03147e580a5083e3f3c0378fd10b3a33447e940a5813237dc7e7806f1fa203147e58fc9014a001c086cbf70dea1e14127843081333f3c0378fd1018a3f2c06a8f0d021201a47b781050b46081c405810f1f92043421383af01323f32087cfcf00de3f440628fcb01aa3c340848f6f0b46202c103810500d2107c086c2bd0b3e3f1c7ea8c5509b20c54374410980d20004242848b1f9237dc29782b7057a005c3b78f9f1f8e3f540a98f6f020e136418a86470b46081c6d58e7d210a12b42608de901263f3206ac06f1fa23f3c00080d5090a122c7e48df70a5e067c3b740d580de3f447e780c51f9604247e9859d000e22d40a9889f01a904266699199214503567e68fd3221e2cac74f8dc0818b01bc7e880b39f9e02ae23f8324814f1c0c26440a58b463dba037c0a5095a01ba052cfcf0a623f24044851d000e029c0d580a4814f3f3c2988fc901121474003800116d202966fb804317ee1bb439d904308863f2c20b8430811300042438e491bed01be2988fc91f9e1474003800100de3f2c724889f1bee3f34243804317ee12bc20b808880df14c47e48fcf0a3a000423c841500de054c0d181ab0ee23c347b78df71cfa010c16884b501134adc376406f800e027a023c47b0649001e0038f6e804304840614011a13a11ca003c1890002001c6fb80111e1a062c5b48eca8023001c6fb81890013000473d8d74800f062403b819718ba3b2c09080070012060c0c085af252d002603b819d1fa209cc0cb8ecb18ba0624014812100ee030c7e4925b02da3f2c02180fd08d6343a003c07718ba0e7c03b81971d961cfc62e4003805205a2000c0d501b2000c3378f6f000239f40848df7002207940038189032e0d2c765835f00ae02ca003c0011cfa04246fb806702163f1c0038fd31ede08247e785a10012135c00180a501e603648b786eb0de21bd439a8785048608cc3cc8f49066a2682008c001002239f2000c0071fa6) (ReplayFast.packedGroup 6 0x14dc2ad40138026015c73e401381323dbc03a8fcf095a000c76580131f92001c02f8f49011e045410281e7009a00bc037809b0002029a026c47909aa10540368105009a10748c18d870e1e1d848bd813f088a0224065405f805e01d4261805f1a22344c36185ad055900be03a8fcf00263f2423c84d51ede04142568fd30b421414017878080df01d47e780131f9211e426a8f6f020a12b40018ecb000e13a424e8fd300de08242d0822d0a0a07940f3877d1e92078474f8f0c80eb3dbc0098fc9000e3f3c082807509a2139c27484eb1f963f4c0378fd508f208242d0822d03ca1c5c6fb87c1025e18a43cc4075813201d4001807f1bee1c5c0fd8577049101fe7e780131f92001c1538bf680eb3dbc7e78105000e00047e982090b4201bc11681e50172008c252406f8132004c7e48733005f45ec725401380063b2c009802f1cf9004e7e780010982485402d80b90842115c71e85cd0a3a000c765806f1bee00fc0f2889f1f960b9404d80070902040403f86ed22361b7c0a081110026098c12c8f9e80df016c00084c100be108407284570aaa155c83a82d91f9d017e7e880c51f9d015e0018ecb005f00bc7b7403d80063b2c017c1ed005d002629b8008805f01bc7e3805f1bee015c017806100063b2c01e81151e92044c78680070bba01d43ca82e505d20fda03acdf700c2025c7e78d111a262694245841f11063f442398a4723a614ac0bd406f856200ba02fc2b7005f00bc7cf80031d9600f408a8f49012e044c78680571f9e03ec022800700020af40728fc7034e0bb43728fd11ede1bfc2d18ccb0eba033c10483411fa63474059402f805e37dc003848c805f00bc6fb80031d9600f40898f0d022a3d2410880571f9e03ec022809d000e00044d38ac900fa1bb488391ef1f9a01bc2748fd300be3dba01ecfcf007a3f4403a80c5864a11fc04cc89f1f9501d601e8fd100ae3f3c07d80031d9601140038fcd0962028c37d87010e261e140a080751bee026423f853d1f96423c15e80171f8e02ce3238fd48133015c00380031d9601147e78fd11f9a12c403a8df700aa147404e876b1f96107c6634075891604c201ecfcf01f6000c7658045000e01d46fb803d1f9a47ac8f7403d80ea37dc29d8fcf01f6000c7658045013a001c44f8fcb134a0b7c37586ed0e0e446c0a08f6f1f9e000c76580570866017c01e8fd30b360ab46d18d9b1e9101d602b8fcf01f6000c7658007000201540728f6f034e3c3403a8fcb09aa02647e684210166081c0228171163e12b427a40b381363f3c2cd85a11fa613a41568f49016613e419240b380d2000c76580450002308c053c30f23ad026607d80450962028c37d91671a4101d602b8f6f000203940d38f0d040e3f3c0018ecb000e334c7e9889f0b423f34258817080af3f3c0018ecb008a02740038fc918f228f46fb86fb0e26459c1928479090a3f2c7e88075113e0504264851d001204ac0d380571edd022612991ba80eb000c7658113022a1002037c89f134900be6fb8f9f000e00bc7e3405f80063b2c0f685a10079015e6908f0c802336d478640098012107c008805508b6013e30384b880233f3c004841f113e3f340088df70202000c765803f0b36001c027908f18e21e02027c0091f9e107c44f8fcd0022167c7ea84b908de13b4027805708aa41d430280cc80af36a471c404f883e016c96a4011895a12c422b805b1cf900262cd8fcf000e3f240088009009e080c0768fc90b363f3c0018ecb000e000444f846f1f9a008c04984d3095e022c7b781a7020a05c47868e7d00d23cb40f28a8b194a1cc439b8acb0f0a39342848627067e3f52004c0111f92166c7e780071ede013c44f80571e1a069c00440579f923f3c7e684af09a6024c082859b00063b2c003800100d2081c0b88e7d012a3cb40f28a8b194a1cc439b830f15961e140788e4d0a1213bc3138fd4809f04346fb401597ee1c64127401180063b2c7e4804d1f9e3f44290848500223c340898f6f0b62081c276880903ce3d2410a801480233f247e78fd1090a000c7658521009a16c42768219002207ec00ac5990aca15dc3b28fcc802316c47b78fc91f9e3f4424280031d96148400881b9126a000c765800103da079c73e8f49009e02e46cc80a68023000c7658007148e216c0f38f488007000c7e4801501663f42001cfcf00063f2c00a80ab1fa1000e02f80151fa2000c000801100ae37dc04580d5033e3c347e781090649015e7e780571cfa004420f806f0962425c7e6406f800e00547e8848b1c8a1bd43c286f10e6a03d4001806f0b36141426b84d31fa63f3463380d11e91015e00a8fd1000e3f3c03a8df70202122c293805680eb000c7e7841f00be004404a8001002a3f440378d111a26022c06a819f0b623acc2978f0d19c60424362899f2325015e0018fcf00021dc400a8fd100de166c080848b0189005600a8fcd113e015a00acfcf0002000c7248df700ae134c00a8fc90a62004406a4057800201bc7248df70b363f2c7e789a509aa040400a8fc90a62015c256850502361e0202bc0151f920404001806f0b36001c0009085165e39f42108e451f9a1bd425892a0802b000c037859b000e02245fb8719108d000e037859b000e00040f280751cfa07dc7b78f49040a00547e48fcf020a08b439986e117ee37dc0018e491fa1)) (q (ReplayFast.packedGroup 6 0x360c68181038a06940608591001903060e791a6801b07148d381c50cfe36dc0c081e501820034046809107c6498474382ef03363a0414086b11cde396c5c18e84834b0d34265419b811a02441dd8e80831b06046e9818d030218740cd81d10611066e047808d0122066a0c6c181011e0234048818d03372b74731418d833606ca0c0c18d035a02d40db818110260c9427c80a9015e023c04980911eca3d3419381a5107a13a410d8594830302d40498091213e06020d9c08f012206f20d6c093012206340d981d7016a06b20c6c81d016a063404780930122427c4258571106907160db818d213e20a20cdc18d011e02440eb819a837b0f6c55e41b7812602440d9c8390c2a20fa0d6c18d034b023c048819ba13e0f6c3fd418d8126024440b41818c2a20420bdc6cf0b69000e0ba87f513b2000c3fa8093012234cc3cb84911a7105d6014818c8273182c3ff40cf8c16211203fc175105e04a42ac855300b201fc01780930122063435c86b70fea1da44198ef9019d01fe0ba882f00b205ec0ca807f0fd6375203fc195027204a402c85590a761b4c0cd910b00fe06020cdc08f011a43e43e34195967e1fd203fc67f0fc6462403f90930f790606047808d21f21f420bdc175105e04a42ac855300b2023c04687f103021ee209cc12900b2154c2ac808f011a04e43f887b902f6060685c87d482f704a402c85530ab20b940ca413985ca04a402c85530ab219fc09c817b0fd61f34841802f030105ee094855900b204e4172855302f606543d7417b811a024422f817a832b00bc0c0818d8fc601920bdc1290a76424c33f86d300fe05ea0c0c0910fea0d743b4417b9032207c4078619231104e6047808d21f207cc09c887a82eb20740ba856f103105d60ba884f0fda214a0bac0290fc61adc6ea416da0ea143208dc11b14610286050808a82d70df40ca4169a35a0c320b2c0391b5a3f92029c6b900a612aa0b1d0751395056e4f0829882530f2c094404f90ae013c48e813b1219053e2ee91f4827f182c5194129827e04a40148a38825304a409f860b179d04a609f8129219e053c0a087ab131d04fe368813f0c521ad434386c882a7415c83185e51fc505463058bc0829f04a4921403788e611d401b8150827f261c09f90cf0252490c54441438f56302a0a0c6d1237104fe4c3812b805228d2094c12b0da21ad4099866d130e04a429a8b8682531b4435a866f02660e144c3812b146a04ec09488de82571b4409586b5026619b429a81318f422e2a095c2970da21ad43378133070a04ac5188a39025f170c192412b82760c9409488db0b86238a094c6d1219e414c928411b8c722af2088cf110bca3cba087ceff1bba063475f410d80c20e1a084c13b1e6104060148a2681f72ffc5fe401b8d261a641dc860b00361aec35a40f780520f4207ac3b9005200ea06ac86f0c3a03540df8dd481ab1b3c33f8c9f0c120fe41dc83c30f42226c469835724660e3c43140d1880a101c19d80b8819f1adc1cc40638846018a066d07514b5032e109824280a7014c0b240c58ab20a5a05cc3551dc64314625839109ca082496440b784aa2422059cedb0d663bba053c53b22c9026643b8985027626f2044c48f0c21019e033899080ff4ad403ac439064901be11389f68043068c010406784ae2a9202fc6250651015e39281cc809f04e409b89ec807b086c55f402fa5120a3200ac0b503fa0d241ec92608027351c7104009802600245cd40138c1210ba008c5bf0c5e4432004d2131739001e6c88548800300047b7400387c627ba000c0031d96001c000800904123f3c01e81050b4239f400a8fc9002612b484281e5045a1ccc8b3804f005e0042027c03d1cfa00547e48013095a016c20f804f08b1004e01e8e7d002a3f240048fcf0b421614009806900ce01b47868df71f964a240d385b1057a005c7e38fd50c8e20ea009c0091f9e168408280131f9a1374104809300063b2c003805723064694652916718c207940f38f4900be00bc9518f0c80bf00547e4841f00be01bc786405f800200f473e80151f92016c05b82e5012a04a46c0803907a60f8c11b82cd1f89015e00a8fc900ae3c3403a802f002e3f5418a805f1f8d00be01e8e7d1f9e3f2c03f89a508fe00bc944407f80263f3420c917b1f4e3f3a03ac03d1cfa00547e4805b012a00247e785a1020a08242c280131f9a000c765800700021ccc3c0822d0466423c0f281e7066a02dc7a48fc705f20bfc0948e9f05ba4a642bd405780123f3c2d081050412001c02b806f22ce1ccc953406f80063b2c0898009000e37ba02fc30f007a39f400a8fc900b600046888d1306323f1490382f9098a388c1a8405780063b2c08980091f9e168408280131f9a1374003805f0a12015c3c0405f80063b2c08980091f9e16840828209000e0cd4119873300af459c6f74015807a39f40048fcf0b4204140098fcd09ba08240498007095e00546fb928900ae121423c8fd11f96069c15e8f0d1f8e01a417a81bc80af10cc08285050f061cd411681e51e5900be0d38fd0801300247e98fcf064a3f44242847f07dd00267e980131f9a024c0018ecb000e00247e584db064a00f44d28e7d25120af40d38fc71e1a044c3a58fd5062a0b1a004c00319a613b4237842900123374304802e809b478c2c7402f89da11bc214800319a6) (q (ReplayFast.packedGroup 6 0x41c0398083158e18e409e896080e701cc083808107d2020c08d895f1d9a2af208dc32509fe25dc5dd410781020c940658073025214ec1f483b50c1623642c7819102361f5c1198106823700a409b8f13023506462c78837062e041e6b280f480e7032c04081290a76154c64983250c16041c304863d0052059c1da80d1191a3b84039870b0456199c3eb4107805221ec47388cf0cce217a068c13702762512040d07501022efa065c029145d020604080a78c162eda041c1ad1701020604081ad17020c940538128810300a45178a8312a248fc46c405f80be093200bc0cb1ab60c9400b847f090a35540418d52802f005c04082bf020e069c13c4081820e064404080d08323064400b86810cfe1a0c3608cd3113e0c94263855f035e41d42ed8d5283231a0433f860d0bc2005c15b808104c20afc1558cf11ace328c6b18d3d00021394107820519ad034600b865f0cfe0aac0684107802e0afc6af40818102032e15f801681030c941308d3d1ab6041c00b86810cfe183415582b70bc217bc0008cf11aaa0c4c0aa823909aa11fc63981cf1abe4a240d38cd7040e328a00bc32501020924340867f002e313461980cb18820644617860d0472178482481550e9230743b9900d22fe311462484d5083211b20c8c0172069032e00b9035002e313423c8c450d0219fc30685ef18ae13642f0848518a202040838249186609841608c2f03520a340f140178102092413086810cfe419400b8d1f019635b46c1860d0bc2356c15a81a919fa32b482791470dd634240c88cde8197005c0658d730906360c14182b51ab50a0e340867f0c1a17841248d1f04c24194040868319fa413c8a386eb1a1206242af40cb8d021a0c22a82491a3e0204360841f201a38248488c7b19fa17840aa4017810209243408683090e12040658d151a3211548068883002e12b46348ce71a4e0c543238c048197120424380cb056a354c34188831aa9032e04083130916121c12482610d0219fc34182c10c1a032c1568cf51a02107c806801719a606a45578c651a0e340c64c8c8709b2083c14140cb8bc21204245848704c2419433f8683209e451c3758d090312032c2af8d6e8197062433f86830106157c6bb40838d061a0422a86c10531020612482610d0219fc3418d491872343483280810dd6451c1928487090235046a18883002e18346768d4f1275020613086810d061a1417b8d41055e35c47218081010633b4637803f0312322c69e80cb1dd2059c05a845c855f098417b8d410d021a0c360848108aa350c14cd00d1c710a3661282071855092614682990bee0aa412442ad90f233f2124c24906490a9e83a89da85330aa461e41a98cfe1a0c0d4855e852f15b45d8428d8d024332140c47d0649098613082810d82227c1468e39201a131a146c6810d06115415d8d53064a0aec2438d5a85030aec6aa82bb064a12046ad42798cfe2db2139d07511c9098615d82bd187909665688625159d093e317824e84af30243128c0a849f18a460742499ab612046aa41e1805201ca08cc3b91ad101ee34685b900f63b8c92189c1080e101408c86370c6a062c0f040658d7201920dec1bd1461090e9448b690401000e3d0800284830d4c32e411182223cea067ca63019e0b9c744423f867207f202ec05d21ed08de0c480c315ed08ce36c8952825708c4029c237046208fc0298b870256237c6498bc303030604192412b847e0ee40298b87005228d43208bc301fe029c1924053847e014c6498bc304662ba409590c712ad04ae02981f51daa2f4a029c23f0d2608cc01485cd025620941dc83c30a5a00ec35c86bd00a612ac944830a847f08cc5748a89005228d405cc405080e040c05c412b8256271411f8dc7179508fe3058230846708c411982378c162f2a119c029146a08cc6e389c4846708c41e58140846341d45eb422d87762bd2115cb950c4a2e5a113d2490011034633186811e31000e00180d08173000c05c421980060b2a108c00307110816001901083e7000c8e041f180061d8a0f4c0031b0d079e0018a7683c7000c96441e180060b1a0b7c00302dd077600191a483a3000c8c14019800600620e7c003083507360018c268393000c88441c594fa06c447241bd9e9e147a0dbc69b16f506ce48a843b0ba506b62ab8128834b477c520419b8d6617220cac22112a1063630588e6830314f48b241758aa604a209cc6091481033e531896305d63e92065c84907022832049c97b0c4a25e2048d24f0649023e91e8894811b1e7c3038bd680ff1194192400d898a07f410081230185000e83a807f001a000c3ef882f011a024401487e908be04e2006c00d00061f9441786090f42208a006c00d105e0234048916108be033a006c02922c21fda001c82f00060654006808f0126032c3f681751071032e84f81f10fa1024e047884b019620bc0c08003032a024c048909b193a21120c0c6cf107d032e00187dc811f01fc40087ed1005003603f8093012200344008615100500364178003032a1874032800d0fda1f6c0f88838801b2be4001c82f00fe000c006802b0ff2023c04883da801b06340c080cb1a2e023404980911d06003465b8e26831b00340c080cb01de3bcc68b40cb8336060461b808d012231b4006818d0cfe456c1fc80cb24c21a4c325419b801a449c006818d1d91) (ReplayFast.packedGroup 6 0x1514192436189fe0c921afc48b06490d762b2851a86b7159425343558aca12a21a8c56521c900462be8010869f15fc008434d8b0200421a5c58300210d1624e80108687162c00843418b1a00420ebc1d700210cf628b801086731adc008415182a2405212fc6b904bd092e211824a845b1a4c11643338b9a0ec2185d2130621070e1858dc503863714185860706650cd62b085b28387032c0e1823085cf3dac173433399760c3a194cf810d663e4a15cc35706aa0ae218fc16d03350c761b784708633206c00843178c0e0c3a188c6070461068683a81a0852f41d414b430fa0ea2f4212cd07504b1015e83a8056811b41d404641c5a0ea0712037d07500dd024e83a809280cf41d40334099a0ea0262186d07506d50c2e83a8922861341d421f42d9a0ea0b62183d07507150bfe83a856c81d341d407442fba0ea461a17cd07510550bde83a8b8c85eb41d45ee42efa0ea2a3a175d07515810ba683a8a3a85cf41d453942dfa0ea287a16ed07516c50b6e83a8b7e85a741d44fb42d1a0ea28b2166d07513790b2e83a89ea859341d454f42c7a0ea265215cd07514b90abe83a8ab8855b41d4495429da0ea246214cd07512b90a3683a8926851341d4126893317a10a0e83a802901960d2413c80cd17a2095414b91fb064909e683a89eb0c4a27a2066d0750c0e1b6a065c0cb019909c60ca8d5084af1534008424f849e095a11fc5110021083635c836700e5074e8b18010839319cc0e941c18af600420dac7090021049609483250d7a05d40628027005e04920d0c36b0b2e248c09e82c90d3d034e06986bb057e46e2069c0d30d7a0d2418391a305ca100c3b6875b00d60c4c0da914f1a8a07040e440d38d76083415b84ab0d6e1ae4172823f08160a740d081b505f61db48b88d45229e034c2018cc909a20722132c27107961b4c1a7907517b641d417991a117b909861028ea2806700cc775425f8f9234b2125c52f155d049636781250b69066e811901d0ad23d42092c1250335021694480850f46133a124c49b0649091e192802319a2066a11bd243003d08ce4aa891f1ed6241206ac0d510e902b60569054845721849348862844b0894576422792b204aa112c10d0c1208763d0812a821b41d45774017802e0432102c017241d07d600b8f7c829f005c0a740e1802e03820f8c0171905078e00b828883b3005c0ec41d3802e097a0e7c017150906be00b8728835b005c88c41a9802e092a0d2c0171b6d065600b8e228323005c769418d802e24ba0bdc01720f1051600b8cf28273005c3df411b802e420a08cc01724f5041e00b824681cf005c21540bf802e32d2056c01718b1029e00b86c280e7005c33e4057947604dc4ae4053802e3fe41c34027802e003484140158da601742da4011814e00545da8011064a13e4328860900a625645de4015802a194406288d8802b01cc32883cb04e2004425686d121b249ac08c83c50dc6074c1ec80c50252015c2a98059005e0c9453e82371dd210348f68f6308a602fc21c89cd04ca0bac4d9401180222d6400b86510252154c03980c500b21b4408c8015223224cc51f8a9117222e7c473401587963d748e1817a80230044083811b0ca201cc08c81390c160f2c36890d90c120164094855d21ee0054230899b054a0af40738141002e2abc01380ad1da505062e4832482731a9c094411b80221944094853b064a2d2c8b2811a820f005c03986510da2041a008c0170ca21b440398011020f36dc5ac40118ca201cc35186d116b2182c30483cb21b204e48858bb7020e2b1c5f88bef0022274a083c0590232041c0a092b11526273c5f68ac306aa0f5a0a0cbb9237609544df413980e619cc785858f0c7a022c44b81451131041e08c810713e1046e3058b648233194405383e900521824305811917ca2904561811b034a33aa08dc0a70ca20ed40a041198ca2029c1da860b0da200a43d08be9148a46e425d89d2814f2b8c01480a70ca204e405387a11489041e4c08a3706b627e2065c625146d029e0c68bbd01962a0c0538107080a0cdc3288c93064a046408d85cf0cae06447dd8bb483230f1c328411b80e610cc21d843d16964b3c4d941198c5249a421e8226820f194403981f50866182493480530ca1032e0538dc701962d845da40cb8196041c4e787a113a5032e32880cb0c12046c0538119064a1944367927917e2154c93b8b9682330c9432886cf0c7a49e42a9811917da49dc5c94119802e0c943288629249e046483c8b6724ee2d2a08dc0170ca21b3c03984030236064488c83f883230c940c68a9714da1a2454a418d80062ef208dcbe71522285c5f441078c121942065c60b0ca1029e0538650817310ec192408389f60c92039d075177e01cc0418c9301722a5c30487a1152502e6041807301960d5405c896124662e5c92181331afa0f3c33683448173041c00180ca80e702e483a88e5031a02e4474802900e602e443d88a50236000c444411b817241d404188e5067a02e4467885f005221ec7a380d1887a0c9205cc3250a9e2efc4a880830172032c403923f150502e605c8073032a2b8a05cc0cb0106154c06881890052059c3598ebc80f701ec05c408392a2020c083c07315c5020e5de90c717be20c4312840703de1014112821d066a1b3426e81f08103005c64f40738ca200a4517808107d2)))) (q (q (ReplayFast.packedGroup 6 0x24c05b405f80be0bd205bcd91061d024e187825502c5017e112805f02be02dc0378dc50126189436486552465024e6e282ad0126462c13381ef0d9a06ec2478106816f017c14c80290066033418782e9016e058a066c02902be371406682e9006604f4086816282bf371417f815f00662b6c4b682cc82bf0abc0148adb00be250c0ab82d080bf00a4060805f05d60fb4174415d940e0d320acc11b03360df413d414b86fe3e4208ccde51bc602ac6ef40738236018613d8381205a3d4c2b49026802f18242ee83bb09561a4c00b86770cf2038200bc0610bba0a8411683691b961a4c1dd84ab0cf6046400b40618bba01841dd84ab0d2601cc12580630371049e17a8dc5006646841f482f282331874265403385ea043c1878dc50052189417283d305d2447465d91a10caa0dd411282f90d9a1014203823b09ba0cec019410f86163712086c37b11520d1a083c585069d03de1b0837281e30b2c1b082a681d33a547aa81eb1db5039e1af8e1681b7041c16040c9a03e386c1409028818304348f882f4815f016417440a9861e0044126409989d63e5202fc01102c500ae008802a806708243a940119b8a00a4174801103ae017c132822505ea25cc1ca82dc8023469c02f80f104ca00cc10d8011061e030434d8d58806703c418791a71b8a00cc05c82dc8067017c04c80a91a760994579826d01e2469c019802904e602bc00881fb014203241b382770d360b741ad84930386030c0cd40c9861e0f9c50882c303c608d465d4033829600ca054d1a703f604cc05480f100220c3c060c36707ce371416185bb0c2648b406d40af81b20fd410b8ef50266017c8d3826501e20c3c054815f2192090c13980f70b620b7463f80b91ec502a600880e905e603c41878dc50b760904078830f1b8a16ec1f382c300520ba405486131e620a5a054cc3f060d026600886b900be099457980f10cda19dc33d83e705ae02a419f8ef501821ea483b815d013205940e780b501ce180c154831e815319ec1f386770cda1ae402f826501e2284405480e7016a02bc3108f4a815f0c3c5468dc48153004433d805f04ca2bcc1f382d7015202bc83b8164816b08c411a90ea815307fc0ae812706b902662168354802307f402f826515e602bc00880a90131004612b8011067a059204cc05f04ca02641a183630169017e02f809900be043c1f482f302322d7c064411980be075c087856701e2026c19684e9036a0c22087c6d50232017c0eb80b505fa07f205acdc503ae0f9c33d866f0cf20d9c1a68011091e3cac0878b791ebe0cac301823080bf0bd402f91a701e20c3c6e28625016a43844a540b582b2371202fd01502d6069436a816b016a187435c805f032a05a202fc0f1061e06ec6e2816b012e05fc02f858723f22e2a0bfd071066905ae6e282f502b3266416e40f18c0e03c46e2826b046208d487e82dc821f0f9c10d91c881e3049457986b903ae043c64e86d506820d0c3d481fd015203c416a831d07ce444c33d836d069a27ec73b41258622178411a8dc50b7e08f460d411b872240c2087c1d70192095c008809b0cee10b430d816504c62c442ef40c983ae0d3a04cc1d7234d005600a805780ae3312033cb690955015e014802700ae0ecc2c28067218a0b4a02bc0571eb9019e2c2802515ad015e013806f004e0d2402b80252486009431c837b0c0e0c3c03387ab07d20b1a042c2b906ed015e02b8027010a08d404c82bb20760af42ec8e2106fa409204cd101023502168de8cc480af009c306402f86660eda013c60b02ea0f2c014802704ca00bc7ae84ab032a049430f4027825214ec0ba8609079600a40128167004e3b5c059838506fa3b640968da6804f05d401481670796009430481290a76115425c8ed901660e046d382bd01ca35ac0424025804a009c02b8609018a00a42b1405780ae01be01482e880af015c0378025027a0ab4013802902b249541868dc503422b14118923d062d01be0148027004a0fa403786d30d1e1b2c2c285b480af009c012802900ae02641f4806f05063b8a04cc027004a00a40ac925505a2250c02b8331055e03240f5809881930094014802702b249541868a0f1b89026618681a105e1015e0148027004a46a40ac40258da616d409981fb0376085402b86d300ba099490f83b31eba032427481e1053600948b6825e80af04cc369805d03f60fec08d805704e605fc132820101322bc40c780270abd0266099811b00ae1b4c02e827300520994013809904ba0a2418780cb04aa04ec67582ae80af1b4c02e802904ca08041e5812921b2049494480bb242a091a013c1330e9e05d4139802700ae05d4100874f251207ec52381c4804f1b4c01385b481bb256411840db8c4a0b6a01ed275061d009e1e4802707663cca013c6d302660f240ba8273004e14dc33686730cf6076415f816b007a043c1be83851bbd00f60cb818b1b7a0e146df4027857e04cc36983c902ea09cc2db8029073208040fd80270eaa062c3a8402780b6099401380bb01b603741d9803c873305d41e4827300af00a402b428d9ed60a321cbcf2103163e121c8d0390ad23d521c5c1bb06990e2611f8534838740cc70c819d1f05032e06581c2870f08fc0e0432588c60c921c2c47906490e0e27b832487031204192437f89060c921bec48706490dbe244832486d7) (ReplayFast.packedGroup 6 0x104401181e500a6100c22a8141231a12cc03780671d1e3dfc811899719ed019e1be806680df387c6f58ddb045e365c104851880cf386c81c80991f09008e003810b01764854011806680af001c02b80070da20174049821303fa02a420882a500dd02a600386d10672029c261834e80df001c09486d101263bd40d5821303fa1824076847521b201bc20880a9098609c4095926d0eb617943bd40a9800e04a436880931dea06ac109860901da11d402e80728127001c36880c5034a024c371409984121b5a049c0070da20174208832100de031413f81a5079a1a4c1f882b1054a0af457a84ab1baa024c04c835103fa131426181588133038c1a281c1067a4a02049c0070da2104415282b107e20c84845809706b10236003802900a601c40628a311442060409f407180ae001a037c0070da2034c0bd4027804e001a02bc05300ae04a2013c0c5004d015e02b855c80b3369c1c08ed880a7001c1e58007025201c4029855702ea00f425c8059251201bc92f8117098a130406c8e6d0df235e4039838680df001c02c86d100de3754180841080b3001c36891b900b101be0df800680b301644e4800700b21824037860b000e04a42ab886f000e04a403885310aae05d44e18433011a49a44eb408d800e14ec1b080b3015e3ccc7468d8b032e08ba037c00700b2182402981290aae05d405b886f015204dc4b4812f120d016600380710866014c09480590aae023434983e90c1614b47b880b7012601bc43d8895247a2372049c0b50132024c43d40b7800e04a40388609097214c42ab8edb191a3b640f0838102c2369a05ac96f122e48f4494406f800e04a4038853100a601640ba853b015201bc05a836112d102d6003860b025201c429880530aae14ec6ae80b31f5a078409b82550fb102a6003812900e214c402980590aae05d451883611aba02bc0f08a4701d21f3a046c0070c16023402c8053015228e45e78f6b0f5604dc49240b194622a747b58bf8815f001c29d8397016502a60038129011a0164038853100a605d429d806f04662442037c06f026e3b6c3d5836102a101be518822300dd026609b8a38811b023400381290aae01c4219805910f6113496288dc81274b1447c408d800e04a42ab805300e210cc0ba885d11c6236c8db88be8117182c0034071800e04a403882bd0d66183a038c0070c1204a4359805300b2155c058814080cf18240384053800e1b4409486b300ce1824029855702ea4364046816125121dbc15e82b70556022c0968b6903c20a2c2898a57047e34dc0dd8adf034a0cb41f18007060a05d41b8860902521acc20180cf0002024c04c809d063602a478f90291ffa084481640a98bca04aa04ed02520760e14817409389e612cc3108cf913590236003808d02ea04a402986b30c121a9c36890d900ce01640a08473035e07c40d291b90e4d023600381290d66019c2ab921f03c1022666e8140810b075c1a64067800e014c09485570da219cc29b90d900cd014e00381290aae1b440298dd50d66436407284aa80a7001c30481290d4e1acc35e8531248214ac02c85570da243640f080e500a60214100800d22b1014e00381290aae1af4298924103c2176430486a70a560164368805304d20c0c61881f503fe0f84070408581b6316a038c473028101be1b085aa80bf1e845e3404d8b0e236a01ec609000d00ce82c906106fe38da015c0070aa600567598007816a181c003401182261c42003c00700220fb40374011800e02a41754007800e0044019801500520ba414c815705d5005600382248023058c06080078056001c00890151bfa0bba008c04d000e017c014801100e2021400a8dc501960ae40448433089a00f2044c0111b8a08fc0e98533026615841bc814704a20574682848f061e447412a8278802b0214038805f05ea181c00a4085802208fc7458433010a1134044830e810b001c00882d9047e3a2c219804d00520b7425e82e9013a02144a0843680e3017c18b807105ba02e4044d2751b8901c619c8011186200a4174804d000e0ae4008823f1b8a16ec8238251069238cc1618cbb0c2e0964247838b05890136093800700be00a4038804d062d01c6014808d061e001c174816304aa17540448433026601c2044c30f0f5602ba038c0110a72074c29d82fb218a03dc2d2401580520c3c003807102c6005417382de80e300a4187804d94620b247b582a6802b00a4187800702c60054146829c802b0c3c05c91b6800f0fa400382d90766017c34a801101120ce411f8071070e005402684f11b8a06a42e340718022017c00383b30112023434a809b01260a541f88af500e239fc0da4071847e3aa40ed853700e22502049c08906720782044c3b301110236303805e81130bec1b89038800f017c30380891b8a00a41a482e9061e001c128871d058632ec65e825881130c3c0b180291b8e0ba202fc23500563714118862b0b7e004417d858501120e1a015c0110e9e015a00ac0eb21a100460378015024e058c0088255021e0c3a008c2f70022365414c401585d600441ab82f724660a62008c01500220bac00a838f002a0bd402f826500560c3c1728403016e05b422a82d90c9e094c93a8f8f02060f7465e402b824a017a00ac05f002a024c0668dc500560bd4049808d01e1033630380dd05e900ae01582ea8127)) (q (ReplayFast.packedGroup 6 0x37c70e837d070240842c9902a81bf02941af80ab1c2a164c70b40d39f0e02ac7c0402781a60d7c1c08026806700cc06f8e31015638ea06fc35f0702416a06ec0150c420044010864901b602544718229178d036e6f1814b1f3103664ee817b16e50356095815303260442003c0d5000d034e08c800680cb0194003402380460b3a066c023036d006e00d800681970f0c00340c98046077a063c023038d031607f80068187008c0e540c18046228a05fc0230cb502ee7fb8006816f49e400340b58046434a059c559000d02be357800681531b3c00340a78d52001a050c6a7000d02663498006812b008c112407f80462b6a03ec02307f901e601183f880e3008c455406d80462802031c0231405016e01189fe80971acc00340478d5a001a021c557000d01062a980068073161c5e040378046152a004c1e5001100861e78006802f00244874011800e35740148011008e155c01b804b004200e406486ad0c1609148818e05017e005a01cc2b7006d008601b8eed000e01047ff807f0072000418980370022011c2ab80210c12220c23a8cdd203e134481c804303e608247c2404b806e0adc003803f006e004402385571aba00a435686a70c12182c23a8141048a053c8818e091c0a020483f4041856200da01fc0230d3500e61508037800e004402385570c12182c01b80c70972012c81d4037800e00dc01c86091f5a386c0208239007e3e1201cc2bd0071012e02a901e8073001c0238011034e3c840d58edb02263eb40258f85040e00e48188037047201ac7ff8313020618243d3902924023374239903b09be104c0f4403f9c3640a401080fd00fa1bac8a3806c80730044023889f20523eb401b823904fa00f401c8fff0582069c7908f85040e040c10c803e8073001c0118011008e227c81485570042182c15e8e1b028238f422a8e95095a053469482e50dd6072c8a38079207500de00082ab000e3eb400880470aae008470d86a7054a18243058fff1f861bac3768775220e00dc81481410bfe115488184ad0f863a5404a805b1c7a00e403190310826109426d849700e218f444e85c680e30a4c10682e30c7a171a01bcd5d006e0e740d74047800e1824003804700a601c404c903b0972407c3058054813313bc321407181de11d202ac24f01a21492023c007206e40a41bf80471c36407c15e8fff00e2182c15582b71c7a00047d6903100aa0cbc193903b1fde171c2f2878e80ab008c02a838d09b640dc1bf8e1b057a3ffc000831300423e1408180991e422f341ff82131ea90266011811e80ab008c003903706fe386c023901f057a3ffc000831300aa00446ae828f0e8a1d5c8508f851d66040c72b82b31e42080c104819f023e0ff481c869306ce0dc4049c389028901fe0818f8480e340dc1bf8e1b057a3a547ff82b71f5a0aac0008239026a01b603c803f8c7a40ea008c011206e00f401f902906fe011c70d901f2512039415e8e9505560adc3228fff00023eb40a4903a807f00f401f812d1c3500fe01e8011206e0dbc25c901e803313140534011800e004400c803f0d9e16d403681e50b363e140388edb004200a430585ff220611548d784ad22ba3c847b882071f5a05c46e88e952512386a036c007003200f4367803f0b6a33740389131028100fe00880711db600840148fea80331574008c0070046154c0108f85002207940ef40118032386c7c280fd00e23b6c01f851d004200447aa81150e2100460108f8500e2147400c8e1b01fa3b6c01f8a4700223c8200cc007007a01fc814806d0aa601c476d8d5d02c24a2415b82bd1d2a182c1558fad1ffe3e1402280f50002096c746823902aa1bec79083250226006203fc007113e154c0108cdd0f3a40e2038c00700523574028901f0d4e01c4010860b0c1233748c6903900fe154c3ce407f805e1324102840c80e304cc014802110f63574028814125120adc15e8e9505563eb47ff8237000101460618c95000e1a9c2eb813880433e1401480511c3606240ce819723b640dc76d8021024205048d7889f148e0ef408d80ed036a3ba42374051800e00a404983971db60144038818900fe154c75181670246028203fc0070312024c1cb8edb00a244d47ff92891d2a2da40798f2100e21574298901f0092182415582b7025a00047d69029047205541898135082a01fc0b782848127001c04980290312023476d8a47251207e42fc860903a9024e003818900e235742a981611d1a182c07a408d988603645b44071800e00a47c28189206e064c0cc8f211db6310c3928eb301be006a037c2ab0001014e25c8f9c804f0ca400340098052002400180258772001a004c023000e2b6c01280091442000c6498167119a04dc1108ebc804b008c8638ada8007008c56d8b8b14ea000c5104023800e0f2c011802501a201bc0458bce804b0094013800700a61b448dc803d00e20232011c0070da246e4029803d011a008c0378071975626ec04584bb174d01be0128027807a0d841134023804a001c04681290a7634c4003860b004606044aa4025800e182c003802700a6002401281290a7614a40688bc080cf12e476b837d1db500960128023011a014c004813d12d10176068926880af1a340954023800e1b4420882b1000e1b442088349000e1b4420882bd000e182c00386d100e201740c480570c12) (q (ReplayFast.packedGroup 6 0x32c01e801b0166022c15582b7057a4a240098099005200e405e80cf04c2000c002808b007a032c01880550039001e004800701a2022c01e863d049e38841be8010800f12ac003803d0439001e002803d002600240458029000e29449348a54800f12b400d80b3015200a400c80d9000e06b409d89828033006c05980a9006a04ec00c8142806b23e40d6808e803334ac5e7401380120014045803d0c7a004c06880190256007e31791768033000c06580a91ad240940bd8454802700140548003007a18f4004808b0196093c6b4817b08aa409403a8b5c8013000c00280cb0052288400480050152000c01e80cb011618f42928d6902f611548128013174e02445a7401381722d22004c003000a032c03f803d003602cc00488d311aa0a4443640098006001406580091362001401e80190026007c016c06700b2004200fc4ab007a006c059802900a203140a04019803602cc94482bd056e0aac067800100720234005400980060014065801b0166007c0169289057a2e2c09980030196002403f801b016600640c58035066e3c5452381f9128500d600180cb136100b60028003019626c4009c005005a000c065807f011600f419b8e0b05620a9401b80c31bd611d40098255174500b600180cb1715007e00180cb032e2e2c00cc03d0006032c03f83930f4226da007c1c90005003604a80c901821a92002c03d0009002e001838d1da2003c00f8ec6800b00140088381001612e4016863d205d002e00180770016026403e8140800b006c006804300760dc466e833900222dec27480351c2e022470c8047011611542568e4f0ef219848b38701000a068c6d38ddb189e00646cb40058116000c1c681891b762aec6e6801b0086115425680291bb606c40828207155e2cc40b981e503ee00140518d96806b00ec006801b000602640d38035016900ee31e803a8047008c64d403b807e0adc01f800d1c3e388415082b11c1600ec0018001062601ac04c8af51c42387c27284ab071a05f46ed8103041207740e68acb0026227c25c8473035e386470a841306ce0044257849506a209d201fc003071a00fc15e8deb1c3e388415284e5000201ac11c831b050a1d5c6ed820903a20414008403f8006006c0068189071a00b4710900520823ecc0d381ab1e4e3b841708721223e0a3c037403b801a06246dd820f00d20c542728003071a05dc8b3840903a100e600180991afe2034106818c806b0d9c15583a8805b022c016403180060e3478e8ed71d1e41ec7bf402d801a006c021824f01260604292401d80060e347938ee11f1641ec74d400d8036157401f8011007217340018099005214b4006803b006a025c00e802d0062026c0b0928700c100fe33984ab21e21dba01cc08b000600a40068035104200ec01c8d64806b006c2ae800300520ce40da809700750036001802906e22b9c19c803a8007000c045801b006a010c01e803f001a05042ff9252806b000c0c18035030a03b42378a571e66474c00685fd00e60d2a006c003001a006a01fc47308ea00d40768186801b069c74640038116003401e80030256017c01f8bcf06c2004201fc05d0255000e01f8029000500fe01e800d0036010c01f812b00821e844784041825e238a01fc011007a006c021803f025a4a2415582bd056e000473c8041008a013c0248f771efe39c47b480e5029219147c5404f8036010c9448f1d1cba3c5478380e50292191479340498036010c0969289031601247fd8e8f1dae3ea40a48e490c8a0272024c01b008602fc072404580363c7c80d8f810a62062c76c404180d60e1478f8f811d223ff47d58207096a012418982ed180a0e0c0bc403f8052006c021803d14fa32540438140801b00f40438045007e003400d8041016600a41918fea808b006c05980410052003401f804f01420004032800d00360104059859b008a3c7a050d2890052227414f82a3019e0c1442a4045a51201dc74880bf008a03a47c0818b03da081c42d8075096d019641385e51dc500fe014801b008202cc00681671d5600fc23a8ed91d7a081c0329289056e0af4155800f1d8e3b4400080f9193608e410c8ee080cb00a400d8041016600340b38a7d10f6490c443400d803602ac0638041016e022c22a8029016601440508a7d001a21ec03288950322116c6c98b10816f00f405b80c58152229a05bc0ab028102c600d80b3251200a413740ab803602cc94480410052035c00d80b32261024e07d862916a1006e008801b011600f40148093002a12e406980b701560d7c2d18e17057a0aac7fe800100d603348168209016200fc64d902e8163191c05881e6816f00f404984b9003640ac07082b70556087c01f8c9a8127006c01e809320420e14043902a8127006c01e80a50156406c043c03f08e9006e01e8099016e1aec00d8087014a02ac80d807d88ea06bc07780ed06ce01f2043c01b007a022c81083852056014c23a84ef00aa40fa00dc03d01be0aac000801b010e0adc15e808b016e1aec25c80d3012602ac31e821e8127041403580c501320e347fe8fab06260a3c3ab81351d2238f481384d303a20824103902d1e3e0e7c1b8819f0125037e07580e10972039c815401b818a00f4014801b01c6058406f40eb81d602941af8e1481d740841be8e1c81d3406c0728e1681c302ac1c08e1c81bf) (ReplayFast.packedGroup 5 0x52022c01e80090002002c04a8007000a01ec0014009800a00240038001001a23d45cf8aa0801b0024003800101a20034084888a801b025403d80068007000c53d400b80062e8a000c0030116001400380110036000400588930f4200345518a7f0b7203449238d2b14e205ec4c7400d803e3b8a005c00b06d61e8404580050012001c006888e8017000c0984007807a002c00180070012022c43d836b144a28ac93480a512b1002e0018007020200241b5887a800f008401e808b000e00743d08a4e800f00f4007800b000d003e001801b01a206cc0d680168017000c009800b001e000404580150036004400c8455035a148c00b4019a01638a47ed8fb9066e0c4c11c8cb30e72451c9348286802b005451880a900c6004401e806d0b4e4ac200ac0030116016c03f80d1000601fc004887b0a82022c291805a801b23e403d8070800f295400f90ea800700240158003002200f40298001001a001a001c02b002a004401e805301160004010801b034a000c835824b00320dc4042401980421ae40008011007a014c015801b0006006400a808b034a02b41a9800702660024002926f001600a418c80330046037406a804c80470ddc0de4015802a001405f4015802214d428985390116008400d8023002a06948aa4023804600560088014804700441c4803d00a60024002926f000200a40c7802302b60134019402380120044002926f0002063c29c8433007a014c04580210036008c04081170456363c733837f0f69008e219809f210a1b9c1154021800a01e200ec08b14a1000615f8000803702bc0004019814e0002009c2b5000100460258000801f0aec000400b85520002004c0210001001e01380da800b009400040038002012c1244001802600040018005000e26ac01487ab1429001e002808b00022d72002c01b0006002429d80750a51000e00180050116000400d80cb001202cc0148007001604ec00d853b0052148c519400b8012002c001801b000a022c0658001005202cc003803d001e006c059853b0a4623e2007c083044d002e014801b000a02cc00180cb011600240008007007a467c00592691189002e0148009000200f409d8a1b143a015c08e4007805e034403a8a18800300f431e8029003600140598003019600f40458009000e003c0b380010015003e3d8805d104d002e0168da6800300a400d80050166000c0658167002600f494482bd056e0aac000800b10aa082c1b2400780060014045803d003602cc00382ab0162003c00c8d7f0176008c0084019803602cc944808d148e07fa008c003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35903 : (runProg 6 (evenMask 217) (s35903,get4 s35903 0) p35903).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h80 h84 h94 h95 h100 h104 h107 h110 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u31 := (R u95 Z1553 95)
  have u52 := (R u116 Z2666 116)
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
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s35903 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4455 u117 117),(R Z7693 u28 28),(R u1 Z3 1)⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5347,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R (R u95 Z1605 95) u127 127),Z5845,(R (R u95 Z1605 95) u127 127),(R (R u95 Z1605 95) u127 127)⟩,⟨Z2659,Z6814,Z2659,Z2659⟩⟩,⟨⟨(R Z164 u20 20),(R Z4796 u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z932,Z5471,Z932,Z932⟩,⟨Z1825,Z6104,Z1825,Z1825⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6972 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4921,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1118,(R Z5650 u120 120),Z1118,Z1118⟩,⟨Z2048,Z6386,Z2048,Z2048⟩,⟨Z3380,(R Z7195 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R Z541 u107 107),Z5200,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1328,(R (R Z5753 u43 43) u107 107),Z1328,Z1328⟩,⟨(R Z2346 u110 110),Z6672,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3691,(R (R Z7446 u28 28) u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4600 u43 43) u107 107),(R Z7744 u28 28),(R u65 Z22 65)⟩,⟨Z770,(R (R Z5373 u43 43) u107 107),Z770,Z770⟩,⟨(R u65 Z1692 65),Z5958,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2825,(R Z6847 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z268,Z4828,Z268,Z268⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5494,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1908,Z6192,Z1908,Z1908⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z7018,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z415 65),Z4959,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R (R Z5674 u43 43) u100 100) u107 107),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2151,(R Z6432 u104 104),Z2151,Z2151⟩,⟨Z3428,(R (R Z7252 u28 28) u104 104),Z3428,Z3428⟩⟩,⟨⟨Z575,(R Z5251 u100 100),Z575,Z575⟩,⟨Z1381,Z5772,Z1381,Z1381⟩,⟨Z2463,Z6731,Z2463,Z2463⟩,⟨Z3931,(R Z7502 u28 28),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4666,(R Z7767 u28 28),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),Z5392,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1732,Z5998,Z1732,Z1732⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6886 u80 80),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z302 7),Z4852,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1017 84),(R (R Z5557 u43 43) u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1957,Z6264,Z1957,Z1957⟩,⟨(R u126 Z3204 126),(R Z7075 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z462,(R Z5008 u117 117),Z462,Z462⟩,⟨(R Z1205 u20 20),(R (R Z5699 u100 100) u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2255,Z6502,Z2255,Z2255⟩,⟨Z3500,(R (R Z7297 u28 28) u80 80),Z3500,Z3500⟩⟩,⟨⟨Z612,(R (R Z5278 u43 43) u107 107),Z612,Z612⟩,⟨Z1433,(R (R Z5796 u43 43) u107 107),Z1433,Z1433⟩,⟨(R u121 Z2535 121),(R Z6759 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4030,(R Z7557 u104 104),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4745,(R Z7843 u104 104),(R u65 Z71 65)⟩,⟨(R u84 Z894 84),(R (R (R Z5445 u43 43) u100 100) u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1765,Z6040,Z1765,Z1765⟩,⟨(R u121 Z2950 121),(R Z6912 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4872 u43 43) u107 107) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1074 u117 117),Z5615,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1995 7),(R (R Z6332 u80 80) u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3322,(R Z7136 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z486,(R Z5033 u120 120),Z486,Z486⟩,⟨(R u121 Z1268 121),(R (R (R Z5722 u43 43) u107 107) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z6556 u28 28),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3632,(R Z7378 u104 104),Z3632,Z3632⟩⟩,⟨⟨Z650,(R Z5303 u117 117),Z650,Z650⟩,⟨(R u95 Z1485 95),(R Z5820 u120 120),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2613,(R Z6787 u80 80),Z2613,Z2613⟩,⟨(R (R Z4218 u43 43) u107 107),Z7615,(R (R Z4218 u43 43) u107 107),(R (R Z4218 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4486 u100 100),(R Z7707 u104 104),(R u1 Z7 1)⟩,⟨(R u7 Z714 7),(R (R (R Z5354 u43 43) u100 100) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5853 u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6824 u104 104),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u84 Z184 84),Z4805,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z941 u20 20),(R (R Z5476 u43 43) u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1833,Z6120,Z1833,Z1833⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6982 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4933 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1126 u94 94),(R Z5658 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2054,Z6400,Z2054,Z2054⟩,⟨Z3386,Z7208,Z3386,Z3386⟩⟩,⟨⟨Z546,Z5214,Z546,Z546⟩,⟨(R Z1339 u94 94),(R (R (R Z5757 u43 43) u107 107) u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2423 u43 43),Z6708,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3753,(R (R Z7450 u28 28) u80 80),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4611 u43 43) u107 107) u120 120),(R (R Z7749 u28 28) u104 104),(R u65 Z26 65)⟩,⟨Z777,(R Z5378 u117 117),Z777,Z777⟩,⟨(R u65 Z1700 65),Z5968,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2830 63),Z6859,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z287,(R Z4834 u117 117),Z287,Z287⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5504 u117 117),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1922 u117 117),Z6208,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u116 Z3106 116),(R Z7038 u80 80),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4976 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z5678 u43 43) u100 100) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6448,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3445,Z7265,Z3445,Z3445⟩⟩,⟨⟨Z582,(R Z5256 u100 100),Z582,Z582⟩,⟨Z1391,(R Z5779 u117 117),Z1391,Z1391⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6740,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨(R Z3963 u120 120),(R Z7523 u28 28),(R Z3963 u120 120),(R Z3963 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4709 u117 117) u120 120),(R Z7803 u104 104),(R u1 Z42 1)⟩,⟨(R u65 Z853 65),(R Z5399 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1744,Z6006,Z1744,Z1744⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z6890,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4856 u120 120),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1032,(R Z5577 u117 117),Z1032,Z1032⟩,⟨(R (R Z1972 u104 104) u110 110),Z6280,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191),(R Z7090 u104 104),(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z472,Z5016,Z472,Z472⟩,⟨(R u84 Z1219 84),(R (R Z5708 u43 43) u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2259,(R Z6514 u104 104),Z2259,Z2259⟩,⟨Z3506,(R Z7322 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z621,(R (R (R Z5282 u43 43) u107 107) u120 120),Z621,Z621⟩,⟨(R u84 Z1437 84),(R (R Z5800 u43 43) u107 107),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 Z2548 121),(R Z6764 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4056,(R Z7589 u28 28),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4768,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z902 84),(R Z5452 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1788,Z6050,Z1788,Z1788⟩,⟨(R u121 Z2954 121),Z6926,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4880 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1079,(R (R Z5620 u43 43) u107 107),Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z6352,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3328,Z7154,Z3328,Z3328⟩⟩,⟨⟨Z490,(R Z5039 u120 120),Z490,Z490⟩,⟨(R u121 Z1276 121),(R Z5729 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,(R Z6568 u28 28),Z2310,Z2310⟩,⟨Z3642,(R (R Z7401 u28 28) u80 80),Z3642,Z3642⟩⟩,⟨⟨Z654,(R Z5308 u117 117),Z654,Z654⟩,⟨(R u95 Z1580 95),(R Z5825 u120 120),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R u116 Z2640 116),Z6794,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z4263,Z7639,Z4263,Z4263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4539 u117 117),Z7715,(R u1 Z14 1)⟩,⟨(R u71 Z742 71),(R Z5361 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5858 u117 117),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6834 u104 104),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4811,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z947 84),Z5482,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1876,Z6142,Z1876,Z1876⟩,⟨(R u121 Z3046 121),(R Z6994 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z387,(R (R Z4943 u43 43) u107 107),Z387,Z387⟩,⟨(R u7 Z1132 7),(R Z5664 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),(R Z6410 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3413,(R Z7222 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z551,Z5220,Z551,Z551⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),Z5762,(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,⟨(R Z2449 u107 107),(R Z6716 u80 80),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3821,(R (R Z7469 u80 80) u104 104),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4621,(R (R Z7754 u28 28) u104 104),(R u65 Z30 65)⟩,⟨Z782,(R (R Z5383 u43 43) u107 107),Z782,Z782⟩,⟨Z1706,Z5976,Z1706,Z1706⟩,⟨(R u63 Z2839 63),Z6866,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z291,(R Z4839 u100 100),Z291,Z291⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5537,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1928,Z6224,Z1928,Z1928⟩,⟨Z3116,(R Z7048 u104 104),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z431 65),Z4986,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,(R Z5685 u100 100),Z1182,Z1182⟩,⟨Z2177,Z6468,Z2177,Z2177⟩,⟨Z3470,Z7274,Z3470,Z3470⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z5268 u43 43) u107 107),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1424,(R Z5784 u117 117),Z1424,Z1424⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),Z6745,(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,⟨Z3986,(R Z7528 u28 28),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4722 u120 120),Z7814,(R u65 Z63 65)⟩,⟨Z864,(R Z5405 u120 120),Z864,Z864⟩,⟨Z1757,Z6014,Z1757,Z1757⟩,⟨(R u57 Z2939 57),Z6895,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4862,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1047,(R Z5584 u120 120),Z1047,Z1047⟩,⟨Z1977,(R Z6300 u80 80),Z1977,Z1977⟩,⟨(R u126 Z3303 126),(R Z7118 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z478,(R (R Z5021 u43 43) u107 107),Z478,Z478⟩,⟨(R Z1232 u120 120),Z5712,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2267 u43 43),Z6532,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3522,(R Z7354 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z629,(R Z5288 u117 117),Z629,Z629⟩,⟨Z1443,(R (R Z5805 u43 43) u107 107),Z1443,Z1443⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6772,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4079,(R Z7593 u28 28),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4777,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z906 84),(R Z5461 u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1814 u100 100),Z6060,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2958 121),(R (R Z6936 u28 28) u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4886 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5628 u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2023 71),(R Z6362 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3355,(R Z7164 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z499,Z5045,Z499,Z499⟩,⟨Z1282,Z5738,Z1282,Z1282⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6632,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3649,(R Z7416 u80 80),Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5319,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u95 Z1585 95),(R (R Z5832 u117 117) u120 120),(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R u116 Z2646 116),Z6802,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z4275,(R Z7648 u28 28),Z4275,Z4275⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4591 u43 43) u107 107),Z7731,(R u1 Z18 1)⟩,⟨(R u71 Z749 71),Z5367,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),(R Z5866 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2815 126),(R Z6842 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4819,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z969,Z5486,Z969,Z969⟩,⟨Z1895,Z6178,Z1895,Z1895⟩,⟨Z3071,(R Z6998 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z396 1),Z4950,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1145 7),(R (R Z5669 u100 100) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z6422,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3422,(R Z7243 u104 104),Z3422,Z3422⟩⟩,⟨⟨Z559,(R Z5243 u117 117),Z559,Z559⟩,⟨(R u95 Z1373 95),Z5766,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6723,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3868,(R (R Z7479 u80 80) u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4659 u117 117),(R (R Z7760 u28 28) u104 104),(R u65 Z34 65)⟩,⟨(R u1 Z814 1),(R (R (R Z5387 u43 43) u107 107) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1723,Z5986,Z1723,Z1723⟩,⟨Z2848,(R Z6877 u104 104),Z2848,Z2848⟩⟩,⟨⟨Z295,(R (R Z4846 u100 100) u120 120),Z295,Z295⟩,⟨(R u84 Z1013 84),Z5549,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6244,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7063 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z453,(R Z4994 u100 100),Z453,Z453⟩,⟨Z1198,(R Z5693 u100 100),Z1198,Z1198⟩,⟨(R Z2188 u110 110),Z6484,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3488,(R Z7284 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R Z598 u80 80),(R Z5273 u117 117),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R u84 Z1429 84),(R (R Z5791 u43 43) u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2509 57),Z6753,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4011,Z7542,Z4011,Z4011⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4739 u100 100),(R Z7824 u104 104),(R u65 Z67 65)⟩,⟨(R Z887 u20 20),(R Z5413 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1761 u100 100),Z6028,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2946 57),Z6900,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4868 u43 43) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1060,Z5606,Z1060,Z1060⟩,⟨(R u7 Z1987 7),(R (R Z6312 u28 28) u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3318,(R Z7130 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z482,(R (R (R Z5025 u43 43) u107 107) u117 117),Z482,Z482⟩,⟨(R u57 Z1245 57),(R (R Z5717 u43 43) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2287,(R Z6548 u28 28),Z2287,Z2287⟩,⟨Z3547,(R Z7359 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z644,(R Z5294 u117 117),Z644,Z644⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z5811 u43 43) u107 107) u117 117) u120 120),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u116 Z2598 116),(R Z6782 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z4100,(R Z7607 u104 104),Z4100,Z4100⟩⟩⟩,⟨⟨⟨Z156,Z4784,Z156,Z156⟩,⟨Z910,Z5466,Z910,Z910⟩,⟨Z1819,Z6080,Z1819,Z1819⟩,⟨(R u121 Z2962 121),(R Z6949 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4891 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1105,(R Z5639 u117 117),Z1105,Z1105⟩,⟨Z2041,Z6376,Z2041,Z2041⟩,⟨Z3373,Z7181,Z3373,Z3373⟩⟩,⟨⟨(R Z519 u43 43),(R Z5052 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5745,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2339,Z6644,Z2339,Z2339⟩,⟨Z3665,(R Z7437 u80 80),Z3665,Z3665⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5332,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R u95 Z1601 95) u127 127),(R Z5840 u120 120),(R (R u95 Z1601 95) u127 127),(R (R u95 Z1601 95) u127 127)⟩,⟨Z2652,Z6810,Z2652,Z2652⟩,⟨(R (R Z4387 u43 43) u107 107),(R Z7668 u104 104),(R (R Z4387 u43 43) u107 107),(R (R Z4387 u43 43) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4459 u120 120),(R Z7694 u28 28),(R u1 Z4 1)⟩,⟨Z705,(R Z5349 u120 120),Z705,Z705⟩,⟨Z1606,(R (R Z5847 u117 117) u120 120),Z1606,Z1606⟩,⟨Z2665,(R Z6819 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R Z166 u20 20),Z4797,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z935,(R (R Z5473 u43 43) u107 107),Z935,Z935⟩,⟨Z1827,Z6108,Z1827,Z1827⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6976,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4927,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1121,(R Z5653 u100 100),Z1121,Z1121⟩,⟨Z2050,Z6390,Z2050,Z2050⟩,⟨Z3382,(R (R Z7197 u80 80) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z543 u107 107),(R Z5205 u120 120),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1336 u94 94),(R (R Z5754 u43 43) u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2347,(R Z6674 u104 104),Z2347,Z2347⟩,⟨Z3692,(R (R Z7447 u28 28) u80 80),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4603 u43 43) u107 107),(R Z7745 u28 28),(R u65 Z23 65)⟩,⟨Z771,Z5375,Z771,Z771⟩,⟨(R u65 Z1694 65),Z5960,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2826,Z6856,Z2826,Z2826⟩⟩,⟨⟨Z269,(R (R Z4829 u43 43) u107 107),Z269,Z269⟩,⟨(R u84 Z1002 84),(R Z5496 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1919,(R Z6194 u28 28),Z1919,Z1919⟩,⟨(R u116 Z3102 116),Z7019,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4962 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),(R (R (R Z5675 u43 43) u100 100) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6436,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3430,(R Z7253 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z576,(R Z5253 u100 100),Z576,Z576⟩,⟨(R u95 Z1384 95),Z5774,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2472,Z6732,Z2472,Z2472⟩,⟨(R (R Z3939 u43 43) u107 107),Z7508,(R (R Z3939 u43 43) u107 107),(R (R Z3939 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4679 u117 117),(R Z7798 u104 104),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),(R Z5393 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1734,Z6000,Z1734,Z1734⟩,⟨(R (R Z2876 u120 120) u127 127),Z6887,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4853,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1023,Z5561,Z1023,Z1023⟩,⟨Z1960,Z6268,Z1960,Z1960⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z7077 u80 80) u104 104),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z467,(R (R Z5012 u43 43) u107 107),Z467,Z467⟩,⟨(R Z1207 u20 20),(R (R (R Z5702 u100 100) u117 117) u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2256,Z6506,Z2256,Z2256⟩,⟨Z3501,(R Z7300 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z615,(R (R Z5279 u43 43) u107 107),Z615,Z615⟩,⟨(R u84 Z1434 84),(R (R Z5797 u43 43) u107 107),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2541 121),Z6760,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R Z4038 u120 120),(R Z7558 u104 104),(R Z4038 u120 120),(R Z4038 u120 120)⟩⟩⟩,⟨⟨⟨Z87,Z4746,(R Z7845 u104 104),Z87⟩,⟨Z897,(R Z5446 u100 100),Z897,Z897⟩,⟨Z1768,(R Z6044 u80 80),Z1768,Z1768⟩,⟨(R u121 Z2951 121),Z6920,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4873 u43 43) u107 107) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1075 u117 117),(R (R Z5617 u43 43) u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1996 7),(R Z6340 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3324,Z7145,Z3324,Z3324⟩⟩,⟨⟨Z487,Z5036,Z487,Z487⟩,⟨(R u121 Z1270 121),(R (R Z5723 u43 43) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2294 u100 100),(R Z6558 u28 28),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3633,Z7380,Z3633,Z3633⟩⟩,⟨⟨Z651,(R Z5304 u120 120),Z651,Z651⟩,⟨(R u95 Z1487 95),Z5821,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2629,(R (R Z6788 u80 80) u104 104),Z2629,Z2629⟩,⟨(R Z4239 u117 117),(R Z7623 u104 104),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4487 u100 100),Z7708,(R u1 Z10 1)⟩,⟨(R u7 Z716 7),(R Z5355 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u95 Z1637 95),(R Z5854 u120 120),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6829 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R Z189 u100 100),Z4808,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z942 u20 20),(R (R (R Z5477 u43 43) u107 107) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1836,Z6126,Z1836,Z1836⟩,⟨(R u57 Z3022 57),Z6985,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4935,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1127 u94 94),(R (R Z5660 u100 100) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2055,Z6404,Z2055,Z2055⟩,⟨Z3388,(R Z7210 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z547,Z5215,Z547,Z547⟩,⟨(R Z1340 u94 94),(R (R (R Z5758 u43 43) u107 107) u120 120),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2429,Z6713,Z2429,Z2429⟩,⟨Z3754,(R (R Z7452 u28 28) u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4613 u43 43) u107 107),(R Z7750 u28 28),(R u65 Z27 65)⟩,⟨Z779,(R Z5379 u120 120),Z779,Z779⟩,⟨(R u65 Z1701 65),(R Z5970 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2831,Z6860,Z2831,Z2831⟩⟩,⟨⟨Z288,(R Z4835 u120 120),Z288,Z288⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5506 u120 120),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1923 u117 117),Z6212,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3107,(R Z7043 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z427 65),Z4977,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5680 u100 100),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2164,Z6452,Z2164,Z2164⟩,⟨Z3446,(R Z7267 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z587,(R (R Z5259 u43 43) u107 107),Z587,Z587⟩,⟨Z1421,(R Z5780 u120 120),Z1421,Z1421⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6741,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3967,(R Z7524 u28 28),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4711 u117 117) u120 120),Z7804,(R u1 Z43 1)⟩,⟨(R u65 Z854 65),(R Z5400 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,Z6008,Z1746,Z1746⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z6891 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z312 7),Z4857,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1038,(R Z5578 u120 120),Z1038,Z1038⟩,⟨(R (R Z1974 u104 104) u110 110),Z6284,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191),(R Z7097 u28 28),(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z473,(R Z5017 u117 117),Z473,Z473⟩,⟨(R u84 Z1220 84),Z5709,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2260,(R Z6516 u104 104),Z2260,Z2260⟩,⟨Z3517,Z7325,Z3517,Z3517⟩⟩,⟨⟨Z625,(R (R Z5283 u43 43) u107 107),Z625,Z625⟩,⟨(R u84 Z1438 84),(R (R Z5802 u43 43) u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2556 u117 117),Z6766,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z4058,(R Z7590 u28 28),Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4770,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z903 84),(R (R Z5455 u43 43) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1790 u43 43),Z6052,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2955 121),(R Z6927 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4881,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1082,(R (R (R Z5621 u43 43) u107 107) u117 117),Z1082,Z1082⟩,⟨(R u71 Z2019 71),Z6356,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3351,Z7155,Z3351,Z3351⟩⟩,⟨⟨Z491,Z5040,Z491,Z491⟩,⟨(R u121 Z1277 121),Z5730,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6602,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3644,(R Z7404 u80 80),Z3644,Z3644⟩⟩,⟨⟨Z657,(R Z5310 u120 120),Z657,Z657⟩,⟨(R u95 Z1581 95),Z5826,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u116 Z2642 116),(R Z6796 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨(R Z4267 u100 100),(R Z7644 u28 28),(R Z4267 u100 100),(R Z4267 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4543 u120 120),(R Z7723 u104 104),(R u1 Z15 1)⟩,⟨(R u95 (R u71 Z745 71) 95),Z5363,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1659,(R Z5860 u120 120),Z1659,Z1659⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6835,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4815,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z948 84),Z5483,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1879,Z6168,Z1879,Z1879⟩,⟨(R u121 Z3048 121),(R Z6995 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4946,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),(R Z5665 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),(R Z6412 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3415,(R Z7233 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z553,(R Z5232 u120 120),Z553,Z553⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),Z5763,(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6718,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3823,(R Z7470 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4633 u117 117),(R Z7755 u28 28),(R u65 Z31 65)⟩,⟨Z783,(R (R Z5384 u43 43) u107 107),Z783,Z783⟩,⟨Z1712,Z5978,Z1712,Z1712⟩,⟨(R u63 Z2840 63),(R Z6869 u104 104),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z292,(R (R (R Z4840 u43 43) u100 100) u107 107),Z292,Z292⟩,⟨(R u84 Z1010 84),(R Z5538 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1931,Z6232,Z1931,Z1931⟩,⟨(R u116 Z3117 116),Z7049,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z440,(R Z4987 u117 117),Z440,Z440⟩,⟨Z1184,(R (R Z5689 u100 100) u117 117),Z1184,Z1184⟩,⟨(R Z2183 u110 110),Z6472,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3471,Z7275,Z3471,Z3471⟩⟩,⟨⟨(R Z594 u80 80),Z5269,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u84 Z1425 84),(R Z5786 u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6749 u80 80),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨(R Z4002 u100 100),(R Z7530 u28 28),(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4723 u120 120),Z7819,(R u65 Z64 65)⟩,⟨Z873,(R Z5408 u117 117),Z873,Z873⟩,⟨Z1758,Z6016,Z1758,Z1758⟩,⟨(R u57 Z2940 57),(R Z6896 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4863,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1049,(R Z5588 u100 100),Z1049,Z1049⟩,⟨(R u7 Z1981 7),(R Z6304 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3306 126),Z7120,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z479,(R (R Z5022 u43 43) u107 107),Z479,Z479⟩,⟨Z1235,(R Z5713 u117 117),Z1235,Z1235⟩,⟨Z2280,(R Z6538 u28 28),Z2280,Z2280⟩,⟨Z3524,(R Z7355 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z631,(R Z5289 u120 120),Z631,Z631⟩,⟨Z1447,(R (R (R Z5807 u43 43) u107 107) u117 117),Z1447,Z1447⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6774 u104 104),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4082,(R Z7594 u28 28),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4780 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z907,Z5462,Z907,Z907⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6062 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 Z2959 121),(R Z6939 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z334,Z4887,Z334,Z334⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5629 u120 120),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z2024 u104 104),(R Z6364 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3357,(R Z7166 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z514,(R Z5047 u117 117),Z514,Z514⟩,⟨Z1288,(R Z5740 u120 120),Z1288,Z1288⟩,⟨Z2332,(R Z6634 u104 104),Z2332,Z2332⟩,⟨Z3651,(R (R Z7418 u80 80) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5320,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u95 Z1590 95),(R Z5833 u117 117),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R u116 Z2647 116),Z6806,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z4291,(R Z7649 u28 28),Z4291,Z4291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4594 u43 43) u107 107),(R Z7741 u28 28),(R u65 Z19 65)⟩,⟨(R u95 (R u71 Z751 71) 95),Z5368,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u1 Z1677 1),(R (R Z5869 u117 117) u120 120),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 Z2816 126),(R (R Z6843 u28 28) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4821,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z997 84),(R Z5490 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1897,Z6180,Z1897,Z1897⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7000 u28 28),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4954 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),(R Z5670 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2131 u107 107),Z6424,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3424,Z7244,Z3424,Z3424⟩⟩,⟨⟨Z561,(R Z5248 u100 100),Z561,Z561⟩,⟨Z1375,Z5769,Z1375,Z1375⟩,⟨Z2454,Z6724,Z2454,Z2454⟩,⟨Z3895,(R (R Z7480 u80 80) u104 104),Z3895,Z3895⟩⟩⟩,⟨⟨⟨Z35,(R Z4661 u120 120),(R (R Z7762 u28 28) u104 104),Z35⟩,⟨(R u1 Z817 1),(R (R Z5388 u43 43) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,Z5988,Z1724,Z1724⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6878,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z296,(R Z4847 u100 100),Z296,Z296⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5551 u43 43) u107 107),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6248,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3195 126),Z7064,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z456,(R Z4995 u100 100),Z456,Z456⟩,⟨Z1202,(R (R Z5694 u100 100) u117 117),Z1202,Z1202⟩,⟨Z2242,Z6492,Z2242,Z2242⟩,⟨Z3489,(R Z7286 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z599,(R Z5274 u120 120),Z599,Z599⟩,⟨Z1430,(R (R (R Z5792 u43 43) u107 107) u117 117),Z1430,Z1430⟩,⟨(R u57 Z2512 57),(R Z6754 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R (R Z4014 u43 43) u107 107),(R Z7547 u104 104),(R (R Z4014 u43 43) u107 107),(R (R Z4014 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4741,Z7827,(R u65 Z68 65)⟩,⟨(R Z888 u20 20),(R Z5415 u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1762 u100 100),Z6030,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2947 57),Z6905,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4869 u43 43) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1070,(R (R Z5608 u43 43) u107 107),Z1070,Z1070⟩,⟨(R u7 Z1990 7),(R Z6324 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3319,(R (R Z7132 u28 28) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z483,(R (R (R Z5026 u43 43) u107 107) u120 120),Z483,Z483⟩,⟨(R u57 Z1248 57),(R (R Z5718 u43 43) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R Z6550 u28 28) u104 104),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3548,(R Z7361 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z646,Z5296,Z646,Z646⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R Z5812 u43 43) u107 107) u117 117),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u116 Z2599 116),(R (R Z6783 u28 28) u80 80),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨(R Z4107 u117 117),Z7608,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4790 u43 43) u107 107),Z159,Z159⟩,⟨Z915,Z5468,Z915,Z915⟩,⟨Z1820,(R Z6082 u104 104),Z1820,Z1820⟩,⟨(R u121 Z2963 121),Z6955,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4892,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1108,Z5641,Z1108,Z1108⟩,⟨Z2042,Z6380,Z2042,Z2042⟩,⟨Z3375,(R Z7189 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z522,(R Z5054 u120 120),Z522,Z522⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5747 u117 117) u120 120),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2342 u110 110),Z6652,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3670,(R (R Z7439 u80 80) u104 104),Z3670,Z3670⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5338,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R (R u95 Z1602 95) u127 127),Z5841,(R (R u95 Z1602 95) u127 127),(R (R u95 Z1602 95) u127 127)⟩,⟨Z2655,Z6811,Z2655,Z2655⟩,⟨(R Z4411 u120 120),(R Z7689 u28 28),(R Z4411 u120 120),(R Z4411 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4478 u43 43) u100 100) u107 107),(R Z7696 u28 28),(R u1 Z5 1)⟩,⟨(R u7 Z707 7),(R Z5352 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z5848 u117 117),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R u116 Z2694 116),Z6821,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u84 Z179 84),Z4803,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z938 u20 20),(R (R Z5474 u43 43) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1829,(R Z6112 u80 80),Z1829,Z1829⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6978,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4928 u43 43) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1123 u94 94),(R (R (R Z5654 u43 43) u100 100) u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2052,Z6392,Z2052,Z2052⟩,⟨Z3384,(R Z7198 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R Z544 u107 107),Z5206,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1337 u94 94),(R (R Z5755 u43 43) u107 107),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2401,(R Z6680 u104 104),Z2401,Z2401⟩,⟨Z3696,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4604 u43 43) u107 107),(R Z7747 u28 28),(R u65 Z24 65)⟩,⟨Z772,Z5376,Z772,Z772⟩,⟨(R u65 Z1695 65),Z5962,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2827 63),Z6857,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z270,Z4830,Z270,Z270⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5497,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1920 u117 117),(R Z6196 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3103,(R Z7027 u104 104),Z3103,Z3103⟩⟩,⟨⟨(R u65 Z421 65),(R Z4963 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),(R (R (R (R Z5676 u43 43) u100 100) u107 107) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6440,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3441,(R Z7254 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z580,(R (R Z5254 u100 100) u117 117),Z580,Z580⟩,⟨(R u95 Z1386 95),(R Z5775 u117 117),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6733 u80 80),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3947,(R Z7512 u28 28),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4683 u120 120),Z7799,(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R Z5394 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,Z6002,Z1735,Z1735⟩,⟨(R (R Z2877 u117 117) u127 127),Z6888,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z308 7),Z4854,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1025,(R Z5562 u117 117),Z1025,Z1025⟩,⟨Z1969,Z6272,Z1969,Z1969⟩,⟨(R u63 Z3228 63),(R Z7078 u80 80),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z469,Z5013,Z469,Z469⟩,⟨(R u84 Z1209 84),(R (R Z5703 u100 100) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2257,Z6508,Z2257,Z2257⟩,⟨Z3503,(R (R Z7302 u80 80) u104 104),Z3503,Z3503⟩⟩,⟨⟨Z618,(R (R Z5280 u43 43) u107 107),Z618,Z618⟩,⟨(R u84 Z1435 84),(R (R (R Z5798 u43 43) u107 107) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2542 121),Z6761,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4042,(R Z7568 u28 28),Z4042,Z4042⟩⟩⟩,⟨⟨⟨Z88,(R Z4748 u120 120),(R Z7847 u104 104),Z88⟩,⟨Z899,(R (R Z5450 u100 100) u117 117),Z899,Z899⟩,⟨Z1771,Z6046,Z1771,Z1771⟩,⟨(R u121 Z2952 121),(R Z6922 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4874 u43 43) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1076,(R (R Z5618 u43 43) u107 107),Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R Z6348 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3325,(R Z7147 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z488,Z5037,Z488,Z488⟩,⟨(R u121 Z1271 121),Z5726,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2295,(R Z6560 u28 28),Z2295,Z2295⟩,⟨Z3635,(R Z7383 u104 104),Z3635,Z3635⟩⟩,⟨⟨Z652,Z5305,Z652,Z652⟩,⟨Z1490,Z5823,Z1490,Z1490⟩,⟨Z2632,(R Z6789 u80 80),Z2632,Z2632⟩,⟨(R Z4243 u120 120),(R Z7633 u28 28),(R Z4243 u120 120),(R Z4243 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4518 u43 43) u107 107),(R Z7713 u104 104),(R u1 Z12 1)⟩,⟨(R u7 Z720 7),(R (R Z5359 u100 100) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u95 Z1639 95),Z5855,(R u95 Z1639 95),(R u95 Z1639 95)⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u120 120),Z6831,(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R u116 (R Z2713 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4809 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z943,(R (R (R Z5478 u43 43) u107 107) u120 120),Z943,Z943⟩,⟨(R (R Z1844 u52 52) u164 164),(R Z6132 u28 28),(R (R Z1844 u52 52) u164 164),(R (R Z1844 u52 52) u164 164)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6988,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4937,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1128 u94 94),(R Z5661 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2083,Z6406,Z2083,Z2083⟩,⟨Z3390,(R Z7217 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z548,(R Z5218 u117 117),Z548,Z548⟩,⟨Z1341,(R (R Z5759 u43 43) u107 107),Z1341,Z1341⟩,⟨Z2431,Z6714,Z2431,Z2431⟩,⟨Z3756,(R Z7461 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4614 u43 43) u107 107),(R Z7751 u28 28),(R u65 Z28 65)⟩,⟨Z780,Z5380,Z780,Z780⟩,⟨(R u65 Z1703 65),(R Z5972 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2834 63),(R Z6864 u104 104),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z289,Z4836,Z289,Z289⟩,⟨(R u84 Z1007 84),(R (R (R Z5523 u43 43) u100 100) u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1924,(R Z6214 u104 104),Z1924,Z1924⟩,⟨(R u116 Z3114 116),Z7045,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4982 u43 43) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),(R (R Z5683 u100 100) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2166,(R Z6456 u28 28),Z2166,Z2166⟩,⟨Z3449,Z7272,Z3449,Z3449⟩⟩,⟨⟨Z588,Z5261,Z588,Z588⟩,⟨(R u84 Z1422 84),Z5781,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2486,(R Z6743 u104 104),Z2486,Z2486⟩,⟨Z3974,(R (R Z7526 u28 28) u104 104),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4714 u117 117),(R Z7808 u104 104),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),Z5401,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,(R Z6010 u104 104),Z1755,Z1755⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z6893,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z313 7),(R (R Z4859 u43 43) u107 107),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1044,(R (R Z5581 u117 117) u120 120),Z1044,Z1044⟩,⟨(R Z1975 u110 110),Z6292,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64) u191 191),Z7099,(R (R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z476,(R Z5018 u120 120),Z476,Z476⟩,⟨Z1222,Z5710,Z1222,Z1222⟩,⟨Z2261,Z6524,Z2261,Z2261⟩,⟨Z3519,(R Z7338 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z626,Z5285,Z626,Z626⟩,⟨Z1439,(R (R (R Z5803 u43 43) u107 107) u117 117),Z1439,Z1439⟩,⟨Z2560,(R Z6769 u28 28),Z2560,Z2560⟩,⟨Z4059,(R Z7591 u28 28),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4774,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z904 84),Z5456,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1791 u43 43),Z6056,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2956 121),Z6928,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4883,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1088,(R (R (R Z5622 u43 43) u107 107) u120 120),Z1088,Z1088⟩,⟨(R u71 Z2021 71),Z6358,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3352,(R Z7158 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z492,(R Z5043 u117 117),Z492,Z492⟩,⟨(R u121 Z1279 121),(R Z5734 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6610 u104 104),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3645,(R (R Z7406 u80 80) u104 104),Z3645,Z3645⟩⟩,⟨⟨Z663,Z5317,Z663,Z663⟩,⟨(R u95 Z1582 95),(R Z5828 u117 117),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u116 Z2644 116),Z6798,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z4271,(R Z7645 u28 28),Z4271,Z4271⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4546,(R Z7726 u104 104),(R u1 Z16 1)⟩,⟨(R u71 Z746 71),(R (R Z5364 u43 43) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),(R (R Z5863 u117 117) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6840 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4817 u43 43) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z952 84),(R Z5484 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1893,Z6172,Z1893,Z1893⟩,⟨(R u121 Z3059 121),(R (R Z6996 u28 28) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4947,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1139 7),(R Z5667 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z6418,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3417,(R Z7238 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z555,Z5233,Z555,Z555⟩,⟨(R u95 Z1368 95),(R Z5764 u117 117),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R Z2451 u127 127),Z6720,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3854,(R Z7471 u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4639 u120 120),(R Z7756 u28 28),(R u65 Z32 65)⟩,⟨Z784,(R (R Z5385 u43 43) u107 107),Z784,Z784⟩,⟨Z1718,Z5980,Z1718,Z1718⟩,⟨(R u63 Z2842 63),(R Z6874 u104 104),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z293,(R Z4842 u100 100),Z293,Z293⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5540,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1937,(R Z6236 u80 80),Z1937,Z1937⟩,⟨Z3120,(R Z7058 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z446,(R Z4992 u100 100),Z446,Z446⟩,⟨Z1191,(R (R Z5690 u100 100) u120 120),Z1191,Z1191⟩,⟨(R Z2185 u110 110),(R Z6476 u104 104),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3472,(R Z7278 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R Z595 u80 80),Z5270,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1427,(R (R Z5789 u43 43) u107 107),Z1427,Z1427⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),Z6750,(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,⟨Z4006,Z7539,Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4734,Z7820,(R u65 Z65 65)⟩,⟨Z882,(R Z5409 u120 120),Z882,Z882⟩,⟨(R Z1759 u100 100),Z6020,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2941 57),Z6897,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4865 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1051,(R Z5596 u100 100),Z1051,Z1051⟩,⟨(R u7 Z1984 7),(R Z6308 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7123 u104 104),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z480,(R (R Z5023 u43 43) u107 107),Z480,Z480⟩,⟨(R u57 Z1239 57),(R Z5714 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2281,(R Z6542 u28 28),Z2281,Z2281⟩,⟨Z3545,(R (R Z7357 u28 28) u104 104),Z3545,Z3545⟩⟩,⟨⟨Z632,Z5290,Z632,Z632⟩,⟨Z1464,(R (R (R Z5808 u43 43) u107 107) u120 120),Z1464,Z1464⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z6779 u80 80),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4083,(R Z7596 u28 28),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4781 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z908,(R (R Z5464 u43 43) u107 107),Z908,Z908⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6064 u28 28),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u121 Z2960 121),(R (R Z6941 u80 80) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4889,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5630,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2035,Z6370,Z2035,Z2035⟩,⟨Z3359,Z7175,Z3359,Z3359⟩⟩,⟨⟨(R Z515 u43 43),(R Z5048 u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5741,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2334,(R Z6636 u104 104),Z2334,Z2334⟩,⟨Z3661,(R Z7427 u80 80),Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5323 u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u95 Z1591 95),(R Z5835 u120 120),(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R u116 Z2648 116),Z6807,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨(R Z4299 u117 117),(R Z7651 u28 28),(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4595 u43 43) u107 107),(R Z7742 u28 28),(R u65 Z20 65)⟩,⟨Z761,(R Z5370 u120 120),Z761,Z761⟩,⟨(R u1 Z1678 1),Z5954,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2818 126),(R Z6844 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z247,(R Z4822 u117 117),Z247,Z247⟩,⟨(R u84 Z998 84),(R Z5491 u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1899,Z6184,Z1899,Z1899⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z7012,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u1 Z401 1),Z4956,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1158 71),(R (R (R Z5672 u43 43) u100 100) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,Z6428,Z2136,Z2136⟩,⟨Z3425,(R Z7249 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z564,(R (R (R Z5249 u43 43) u100 100) u107 107),Z564,Z564⟩,⟨(R u95 Z1378 95),(R Z5770 u117 117),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2459,(R Z6726 u104 104),Z2459,Z2459⟩,⟨Z3923,(R Z7483 u80 80),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4662 u120 120),(R Z7763 u28 28),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),Z5390,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,(R Z5990 u28 28),Z1726,Z1726⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6884,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z297,Z4849,Z297,Z297⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5552 u43 43) u107 107),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6252,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3197 126),(R (R Z7072 u28 28) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z459,(R (R Z4999 u100 100) u120 120),Z459,Z459⟩,⟨(R Z1203 u20 20),(R Z5696 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2253,(R Z6494 u28 28),Z2253,Z2253⟩,⟨Z3495,Z7287,Z3495,Z3495⟩⟩,⟨⟨Z606,Z5275,Z606,Z606⟩,⟨(R u84 Z1431 84),(R (R (R Z5793 u43 43) u107 107) u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2515 57),Z6756,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z4019,Z7548,Z4019,Z4019⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4742 u43 43) u107 107),(R Z7834 u104 104),(R u65 Z69 65)⟩,⟨(R u84 Z891 84),Z5429,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1763,Z6032,Z1763,Z1763⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6907 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4870 u43 43) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1072 u117 117),Z5609,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1992 7),(R Z6328 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3320,(R Z7133 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z484,(R (R Z5027 u43 43) u107 107),Z484,Z484⟩,⟨(R u57 Z1254 57),(R (R Z5719 u43 43) u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2290 u100 100) u107 107),(R (R Z6552 u28 28) u104 104),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3550,Z7370,Z3550,Z3550⟩⟩,⟨⟨Z647,(R Z5300 u120 120),Z647,Z647⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z5814 u43 43) u107 107) u120 120),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u116 Z2602 116),(R Z6785 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨(R Z4111 u120 120),(R Z7613 u104 104),(R Z4111 u120 120),(R Z4111 u120 120)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4793,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z917,(R Z5469 u117 117),Z917,Z917⟩,⟨Z1822,(R Z6084 u104 104),Z1822,Z1822⟩,⟨(R u121 Z2964 121),(R Z6961 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4899 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1112,(R Z5643 u117 117),Z1112,Z1112⟩,⟨Z2044,(R Z6382 u104 104),Z2044,Z2044⟩,⟨Z3376,(R (R Z7192 u28 28) u80 80),Z3376,Z3376⟩⟩,⟨⟨Z525,(R Z5196 u100 100),Z525,Z525⟩,⟨Z1317,(R Z5748 u117 117),Z1317,Z1317⟩,⟨(R Z2344 u110 110),(R Z6656 u104 104),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3689,(R Z7440 u80 80),Z3689,Z3689⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5340 u100 100),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R (R u95 Z1603 95) u127 127),(R Z5843 u117 117),(R (R u95 Z1603 95) u127 127),(R (R u95 Z1603 95) u127 127)⟩,⟨Z2657,Z6812,Z2657,Z2657⟩,⟨(R Z4422 u100 100),(R Z7690 u28 28),(R Z4422 u100 100),(R Z4422 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4479 u43 43) u100 100) u107 107),Z7705,(R u1 Z6 1)⟩,⟨(R u7 Z710 7),(R Z5353 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z5850 u120 120),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6822,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4804 u43 43) u107 107),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z940 u20 20),(R (R Z5475 u43 43) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1831,Z6114,Z1831,Z1831⟩,⟨Z3018,Z6979,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z344 7),Z4932,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1124 u94 94),(R Z5656 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2053,Z6398,Z2053,Z2053⟩,⟨Z3385,(R Z7205 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5213 u43 43) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1338,(R (R Z5756 u43 43) u107 107),Z1338,Z1338⟩,⟨(R u63 Z2404 63),(R Z6688 u104 104),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3732,(R (R Z7449 u28 28) u80 80),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4610 u43 43) u107 107) u120 120),(R Z7748 u28 28),(R u65 Z25 65)⟩,⟨Z774,Z5377,Z774,Z774⟩,⟨(R u65 Z1698 65),Z5964,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2829,(R Z6858 u104 104),Z2829,Z2829⟩⟩,⟨⟨Z271,Z4832,Z271,Z271⟩,⟨(R u84 Z1004 84),Z5501,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1921 u117 117),Z6204,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u116 Z3105 116),Z7031,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4964,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R (R (R Z5677 u43 43) u100 100) u107 107) u120 120),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6446,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3443,(R Z7256 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z581,(R (R Z5255 u100 100) u120 120),Z581,Z581⟩,⟨Z1387,(R Z5776 u120 120),Z1387,Z1387⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6738 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3955,Z7518,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4695 u117 117),Z7800,(R u1 Z41 1)⟩,⟨(R u65 Z851 65),Z5395,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,Z6004,Z1743,Z1743⟩,⟨Z2888,Z6889,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z309 7),(R Z4855 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1027,(R Z5563 u120 120),Z1027,Z1027⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6276 u104 104),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7085 u28 28),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z470,Z5015,Z470,Z470⟩,⟨(R u84 Z1213 84),(R (R Z5705 u100 100) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2258,Z6512,Z2258,Z2258⟩,⟨Z3505,(R Z7303 u80 80),Z3505,Z3505⟩⟩,⟨⟨Z620,(R (R (R Z5281 u43 43) u107 107) u117 117),Z620,Z620⟩,⟨Z1436,(R (R (R Z5799 u43 43) u107 107) u120 120),Z1436,Z1436⟩,⟨(R u121 Z2547 121),Z6763,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4055,(R Z7578 u28 28),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4749,Z7850,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z901 84),(R (R Z5451 u100 100) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1787 u43 43),Z6048,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2953 121),Z6925,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4877,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1077,(R (R Z5619 u43 43) u107 107),Z1077,Z1077⟩,⟨(R u71 Z2016 71),Z6350,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3326,(R Z7153 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z489,(R Z5038 u117 117),Z489,Z489⟩,⟨(R u121 Z1274 121),(R Z5728 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2306,(R Z6566 u28 28),Z2306,Z2306⟩,⟨Z3641,Z7392,Z3641,Z3641⟩⟩,⟨⟨Z653,(R (R Z5307 u117 117) u120 120),Z653,Z653⟩,⟨(R Z1498 u94 94),(R Z5824 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2633,(R Z6790 u80 80),Z2633,Z2633⟩,⟨Z4246,Z7636,Z4246,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4519 u43 43) u107 107),Z7714,(R u1 Z13 1)⟩,⟨(R u7 Z723 7),(R (R Z5360 u100 100) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u95 Z1641 95),(R (R Z5857 u117 117) u120 120),(R u95 Z1641 95),(R u95 Z1641 95)⟩,⟨Z2735,Z6832,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4810 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z945 84),(R (R Z5479 u43 43) u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1871,Z6138,Z1871,Z1871⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6993 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4942,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1129,(R (R (R Z5663 u43 43) u100 100) u107 107),Z1129,Z1129⟩,⟨(R u57 Z2089 57),Z6408,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3412,Z7220,Z3412,Z3412⟩⟩,⟨⟨Z550,(R Z5219 u120 120),Z550,Z550⟩,⟨Z1361,Z5761,Z1361,Z1361⟩,⟨(R (R Z2448 u107 107) u127 127),Z6715,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3757,(R (R Z7463 u80 80) u104 104),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4615 u43 43) u107 107),(R Z7753 u28 28),(R u65 Z29 65)⟩,⟨Z781,(R (R Z5382 u43 43) u107 107),Z781,Z781⟩,⟨(R u65 Z1704 65),Z5974,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2836 63),Z6865,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z290,(R Z4838 u100 100),Z290,Z290⟩,⟨(R u84 Z1008 84),(R (R Z5529 u100 100) u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1925,(R Z6216 u104 104),Z1925,Z1925⟩,⟨(R u116 Z3115 116),Z7046,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4985,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R Z5684 u100 100) u120 120),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2171,Z6464,Z2171,Z2171⟩,⟨Z3469,(R Z7273 u104 104),Z3469,Z3469⟩⟩,⟨⟨Z592,Z5266,Z592,Z592⟩,⟨Z1423,(R (R Z5783 u117 117) u120 120),Z1423,Z1423⟩,⟨(R (R Z2501 u104 104) u110 110),Z6744,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3975,(R Z7527 u28 28),Z3975,Z3975⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4715 u117 117),(R Z7809 u104 104),(R u65 Z62 65)⟩,⟨Z859,Z5403,Z859,Z859⟩,⟨Z1756,(R Z6012 u104 104),Z1756,Z1756⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z6894,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z314 7),Z4860,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1046,(R Z5582 u117 117),Z1046,Z1046⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6296 u80 80),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u126 Z3302 126),(R Z7102 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z477,Z5019,Z477,Z477⟩,⟨(R u84 Z1225 84),Z5711,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2262,Z6530,Z2262,Z2262⟩,⟨Z3521,Z7346,Z3521,Z3521⟩⟩,⟨⟨Z628,Z5287,Z628,Z628⟩,⟨(R u84 Z1440 84),(R (R (R Z5804 u43 43) u107 107) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6771,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4060,(R (R Z7592 u28 28) u104 104),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4775 u43 43) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z905 84),(R Z5460 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6058,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z2957 121),(R Z6934 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4885 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5623 u43 43) u107 107),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2022 71),Z6360,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3353,(R Z7163 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z496,(R Z5044 u120 120),Z496,Z496⟩,⟨(R u121 Z1280 121),Z5736,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6614,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3647,(R (R Z7413 u28 28) u80 80),Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5318 u43 43) u107 107),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u95 Z1584 95),(R Z5829 u120 120),(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R u116 Z2645 116),(R Z6801 u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z4274,(R (R Z7647 u28 28) u104 104),Z4274,Z4274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4590 u43 43) u107 107),Z7729,(R u1 Z17 1)⟩,⟨(R u95 (R u71 Z748 71) 95),Z5366,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u1 Z1666 1),(R Z5864 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6841 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4818,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z958,(R Z5485 u120 120),Z958,Z958⟩,⟨Z1894,(R Z6176 u80 80),Z1894,Z1894⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6997 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4949 u120 120),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1141 7),(R (R Z5668 u100 100) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z6420,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3418,Z7241,Z3418,Z3418⟩⟩,⟨⟨Z557,Z5239,Z557,Z557⟩,⟨(R u95 Z1372 95),(R Z5765 u120 120),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6721 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3866,(R (R Z7474 u80 80) u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4640 u120 120),(R (R Z7759 u28 28) u104 104),(R u65 Z33 65)⟩,⟨Z811,(R (R (R Z5386 u43 43) u107 107) u117 117),Z811,Z811⟩,⟨Z1720,Z5984,Z1720,Z1720⟩,⟨(R u63 Z2843 63),(R Z6875 u104 104),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z294,(R Z4843 u100 100),Z294,Z294⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5542 u43 43) u107 107),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6240,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7061,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z452,(R (R (R Z4993 u43 43) u100 100) u107 107),Z452,Z452⟩,⟨Z1197,(R Z5691 u100 100),Z1197,Z1197⟩,⟨(R Z2187 u110 110),Z6480,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3475,(R Z7283 u104 104),Z3475,Z3475⟩⟩,⟨⟨(R Z597 u80 80),Z5272,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R u84 Z1428 84),(R (R Z5790 u43 43) u107 107),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),Z6751,(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,⟨Z4010,(R Z7541 u104 104),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4736,(R Z7823 u104 104),(R u65 Z66 65)⟩,⟨(R Z885 u20 20),(R (R Z5412 u117 117) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1760 u100 100),Z6026,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2945 57),Z6898,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4866,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1054,(R Z5604 u117 117),Z1054,Z1054⟩,⟨(R u7 Z1986 7),(R (R Z6310 u28 28) u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3317,(R Z7129 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z481,(R (R Z5024 u43 43) u107 107),Z481,Z481⟩,⟨(R u57 Z1242 57),Z5715,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2284,(R Z6544 u28 28),Z2284,Z2284⟩,⟨Z3546,(R Z7358 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z635,Z5293,Z635,Z635⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R Z5809 u43 43) u107 107),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u116 Z2589 116),(R Z6780 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z4092,Z7605,Z4092,Z4092⟩⟩⟩,⟨⟨⟨Z141,Z4782,Z141,Z141⟩,⟨Z909,Z5465,Z909,Z909⟩,⟨(R Z1817 u107 107),Z6076,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2961 121),(R Z6942 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4890 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1103,Z5632,Z1103,Z1103⟩,⟨Z2036,Z6374,Z2036,Z2036⟩,⟨Z3372,(R Z7178 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z5051 u117 117) u120 120),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5743 u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2336,Z6638,Z2336,Z2336⟩,⟨Z3663,(R (R Z7434 u28 28) u80 80),Z3663,Z3663⟩⟩,⟨⟨Z683,Z5325,Z683,Z683⟩,⟨(R u95 Z1600 95),(R Z5839 u117 117),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u116 Z2649 116),(R Z6808 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨(R Z4303 u120 120),Z7667,(R Z4303 u120 120),(R Z4303 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4599 u43 43) u107 107),(R (R Z7743 u28 28) u104 104),(R u65 Z21 65)⟩,⟨Z768,Z5371,Z768,Z768⟩,⟨(R u65 Z1689 65),Z5956,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6845 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z267,(R Z4823 u120 120),Z267,Z267⟩,⟨(R u84 Z999 84),Z5492,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1902,Z6188,Z1902,Z1902⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7017 u104 104),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4957 u43 43) u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1161 71),(R (R (R Z5673 u43 43) u100 100) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2145,(R Z6430 u104 104),Z2145,Z2145⟩,⟨Z3427,(R Z7250 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z574,(R Z5250 u100 100),Z574,Z574⟩,⟨(R u95 Z1379 95),(R Z5771 u120 120),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2461,Z6727,Z2461,Z2461⟩,⟨(R Z3927 u100 100),(R Z7491 u28 28),(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4663 u120 120),(R Z7765 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),Z5391,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1729,(R Z5992 u28 28),Z1729,Z1729⟩,⟨(R (R Z2874 u117 117) u120 120),Z6885,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z298,(R (R Z4850 u43 43) u107 107),Z298,Z298⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R (R Z5555 u43 43) u107 107) u117 117),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1956,(R Z6256 u28 28),Z1956,Z1956⟩,⟨(R u126 Z3201 126),(R Z7074 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z461,(R Z5000 u100 100),Z461,Z461⟩,⟨(R Z1204 u20 20),(R (R Z5698 u100 100) u117 117),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2254,(R Z6496 u28 28),Z2254,Z2254⟩,⟨Z3498,(R Z7294 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z609,(R (R Z5277 u43 43) u107 107),Z609,Z609⟩,⟨Z1432,(R (R Z5794 u43 43) u107 107),Z1432,Z1432⟩,⟨(R u57 Z2518 57),Z6757,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4022,Z7549,Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4743,(R Z7836 u104 104),(R u65 Z70 65)⟩,⟨(R u84 Z892 84),(R Z5444 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1764 u100 100),Z6036,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2949 121),Z6910,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4871 u43 43) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1073 u117 117),(R Z5613 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1993 7),(R (R Z6330 u80 80) u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3321,(R Z7134 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z485,Z5029,Z485,Z485⟩,⟨(R u121 Z1265 121),(R (R (R Z5721 u43 43) u107 107) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z6554 u28 28),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3613,Z7377,Z3613,Z3613⟩⟩,⟨⟨Z649,Z5301,Z649,Z649⟩,⟨(R u95 Z1484 95),(R Z5819 u117 117),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2611,(R Z6786 u80 80),Z2611,Z2611⟩,⟨Z4203,Z7614,Z4203,Z4203⟩⟩⟩,⟨⟨⟨Z163,Z4794,Z163,Z163⟩,⟨Z928,(R Z5470 u120 120),Z928,Z928⟩,⟨Z1823,Z6100,Z1823,Z1823⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6964,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4901 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1114,(R Z5648 u117 117),Z1114,Z1114⟩,⟨Z2047,(R Z6384 u104 104),Z2047,Z2047⟩,⟨Z3378,(R Z7194 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z540,Z5198,Z540,Z540⟩,⟨Z1322,(R Z5750 u120 120),Z1322,Z1322⟩,⟨(R Z2345 u110 110),Z6664,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3690,(R (R Z7445 u28 28) u80 80),Z3690,Z3690⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5346,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R u95 Z1604 95) u127 127),(R Z5844 u120 120),(R (R u95 Z1604 95) u127 127),(R (R u95 Z1604 95) u127 127)⟩,⟨Z2658,(R Z6813 u104 104),Z2658,Z2658⟩,⟨Z4447,(R (R Z7692 u28 28) u104 104),Z4447,Z4447⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35903 ok35903)
