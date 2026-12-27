import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s24101 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265042150715703230492) (lf 57349) (lf 57349)) (node (lf 15772016811) (lf 9150566961834990714964) (lf 15772016811) (lf 15772016811)) (node (lf 104576584825608357357895706) (lf 1071964475802632260) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326231)) (node (node (lf 1695889) (lf 1008922871206674472) (lf 1695889) (lf 1695889)) (node (lf 4228177943) (lf 134702523580428) (lf 4228177943) (lf 4228177943)) (lf 123709890961617) (lf 3211601)) (node (node (lf 14564139157) (lf 9150566939844758159404) (lf 14564139157) (lf 14564139157)) (node (lf 954873085387358340) (lf 828753600296828940) (lf 954873085387358340) (lf 954873085387358340)) (lf 1941613) (lf 3441021)) (node (node (lf 10625756967207516225552) (lf 981894675970048072) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1712209) (lf 972874287273082912) (lf 1712209) (lf 1712209)) (lf 7986798679) (lf 14630469639))) (node (node (node (lf 2483134469) (lf 85768618557468) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 1053962166686400598) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510321755) (lf 999917877686157380) (lf 6510321755) (lf 6510321755)) (lf 3309861)) (node (node (lf 10805715085) (lf 123152013983784) (lf 10805715085) (lf 10805715085)) (node (lf 4362592303) (lf 134702523777060) (lf 4362592303) (lf 4362592303)) (lf 6913024035) (lf 3440987)) (node (node (lf 14698111123) (lf 7822320312737077985344) (lf 14698111123) (lf 14698111123)) (node (lf 180325276262468) (lf 8781559983183671934988) (lf 180325276262468) (lf 180325276262468)) (lf 16040943791) (lf 954848888546885639)) (node (node (lf 123708011454609) (lf 1144024264971419720) (lf 123708011454609) (lf 123708011454609)) (node (lf 6107619411) (lf 828759099465662500) (lf 6107619411) (lf 6107619411)) (lf 1007725) (lf 116554944118795))) (node (node (node (lf 319495) (lf 11543085096) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 1008926170010091610) (lf 7449600047) (lf 7449600047)) (lf 53332690001999) (lf 3211569)) (node (node (lf 10403111059) (lf 109962706092076) (lf 10403111059) (lf 10403111059)) (node (lf 175926223028272) (lf 134703329247300) (lf 175926223028272) (lf 175926223028272)) (lf 1892455) (lf 3539301)) (node (node (lf 121506572230797) (lf 954868680830386240) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663051) (lf 936849887495585812) (lf 1663051) (lf 1663051)) (lf 1941681) (lf 123151745089547)) (node (node (lf 6778298403) (lf 15704342614) (lf 6778298403) (lf 6778298403)) (node (lf 12544200348022960848916) (lf 828759099599880230) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 140204310257855) (lf 136347495727115))) (node (node (node (lf 9887580933094851559428) (lf 954873077803057192) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11215908654132681342992) (lf 1144037459110953056) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1144037465621479582) (lf 3375425)) (node (node (lf 14295408773) (lf 8043735273822407524396) (lf 14295408773) (lf 14295408773)) (node (lf 5570617411) (lf 828743704692031500) (lf 5570617411) (lf 5570617411)) (lf 16644882632) (lf 3391859)) (node (node (lf 10805829787) (lf 9150639008433912496192) (lf 10805829787) (lf 10805829787)) (node (lf 5302214727) (lf 7231844337501482516506) (lf 5302214727) (lf 5302214727)) (lf 2023635) (lf 105558888153099)) (node (node (lf 6912598055) (lf 16643981412) (lf 6912598055) (lf 6912598055)) (node (lf 136904298930389) (lf 891813893100847152) (lf 136904298930389) (lf 136904298930389)) (lf 3195149) (lf 94568469331996)))) (node (node (node (node (lf 1204357) (lf 10469687324) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 9150593983432754987092) (lf 26941055131685) (lf 26941055131685)) (node (lf 122610379350171) (lf 1071965575314260038) (lf 122610379350171) (lf 122610379350171)) (lf 3277083)) (node (node (lf 1433759) (lf 1144030862041055272) (lf 1433759) (lf 1433759)) (node (lf 170432221462550) (lf 1103475377126588436) (lf 170432221462550) (lf 170432221462550)) (lf 1013431976714764496) (lf 3277139)) (node (node (lf 1777849) (lf 8634085127377715462188) (lf 1777849) (lf 1777849)) (node (lf 47833655337027) (lf 7453277316283856453644) (lf 47833655337027) (lf 47833655337027)) (lf 1941739) (lf 3359103)) (node (node (lf 12953329823) (lf 8265123239698251857992) (lf 12953329823) (lf 12953329823)) (node (lf 1513262256791076880) (lf 118759605141536) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 16712130791) (lf 15033524320))) (node (node (node (lf 4630814725) (lf 9150566931048665137180) (lf 4630814725) (lf 4630814725)) (node (lf 1062946280693907620) (lf 1053965465221333078) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6510321693) (lf 8781650087062056714310) (lf 6510321693) (lf 6510321693)) (lf 3457321)) (node (node (lf 1450129) (lf 126450683117608) (lf 1450129) (lf 1450129)) (node (lf 8523341871) (lf 134702523793446) (lf 8523341871) (lf 8523341871)) (lf 15772442819) (lf 3277151)) (node (node (lf 18143888236557) (lf 8486403099391829803072) (lf 18143888236557) (lf 18143888236557)) (node (lf 14027399367) (lf 7231817312605183361044) (lf 14027399367) (lf 14027399367)) (lf 140203773485287) (lf 85768618082315)) (node (node (lf 2885984291) (lf 14227783764) (lf 2885984291) (lf 2885984291)) (node (lf 102157552558725185994768402) (lf 882806693040783396) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2007277) (lf 128649974693899))) (node (node (node (lf 1138699) (lf 1008900880973791272) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 9371954915616207143002) (lf 16040468655) (lf 16040468655)) (lf 69825364451415) (lf 3391797)) (node (node (lf 1220629) (lf 8486403088396713525292) (lf 1220629) (lf 1220629)) (node (lf 106115691389105) (lf 134706147819630) (lf 106115691389105) (lf 106115691389105)) (lf 13208400242012121219110) (lf 3359083)) (node (node (lf 990879889489084556) (lf 1053947873035206720) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 129207314800843) (lf 828752501456273430) (lf 129207314800843) (lf 129207314800843)) (lf 1007735) (lf 136347495235595)) (node (node (lf 3020201989) (lf 14630551642) (lf 3020201989) (lf 3020201989)) (node (lf 119311307415701) (lf 882806693175001126) (lf 119311307415701) (lf 119311307415701)) (lf 140204243140798) (lf 864776894657396764))) (node (node (node (lf 95118293082253) (lf 1035937872303685672) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953460911) (lf 9150639026026098540640) (lf 12953460911) (lf 12953460911)) (lf 1843297) (lf 3522881)) (node (node (lf 5838725143) (lf 8634031084182186917932) (lf 5838725143) (lf 5838725143)) (node (lf 15235326147) (lf 6272586616372495335436) (lf 15235326147) (lf 15235326147)) (lf 109412288176133265261609034) (lf 3252619)) (node (node (lf 12819095707) (lf 119860189937736) (lf 12819095707) (lf 12819095707)) (node (lf 7449731143) (lf 972865490777276442) (lf 7449731143) (lf 7449731143)) (lf 1728691) (lf 105562445217856)) (node (node (lf 15436406946) (lf 139653412798566) (lf 15436406946) (lf 15436406946)) (node (lf 15101272265) (lf 1071957878195994672) (lf 15101272265) (lf 15101272265)) (lf 3162383) (lf 7379562406379015110684)))) (node (node (node (node (lf 1335435) (lf 126454307012636) (lf 1335435) (lf 1335435)) (node (lf 59926672416805) (lf 1144030862041186388) (lf 59926672416805) (lf 59926672416805)) (node (lf 122610245066907) (lf 122060287705182) (lf 122610245066907) (lf 122610245066907)) (lf 3473693)) (node (node (lf 1187857) (lf 126450683002920) (lf 1187857) (lf 1187857)) (node (lf 12819259547) (lf 134702523662358) (lf 12819259547) (lf 12819259547)) (lf 1013430876934635680) (lf 3473749)) (node (node (lf 85232590831888008332066826) (lf 1116987273641754668) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98531217785703672605851654) (lf 936849886958714892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 69826438324327) (lf 3473791)) (node (node (lf 12953329821) (lf 9150566955237920948296) (lf 12953329821) (lf 12953329821)) (node (lf 15101206729) (lf 972886381901168672) (lf 15101206729) (lf 15101206729)) (lf 25233924214) (lf 15704342539))) (node (node (node (lf 1613957) (lf 1035913683048103964) (lf 1613957) (lf 1613957)) (node (lf 1433647) (lf 128649974808662) (lf 1433647) (lf 1433647)) (node (lf 14832853149) (lf 8781650092559614853200) (lf 14832853149) (lf 14832853149)) (lf 3309867)) (node (node (lf 14027202705) (lf 1144040757645852712) (lf 14027202705) (lf 14027202705)) (node (lf 17114341567) (lf 936839990213214246) (lf 17114341567) (lf 17114341567)) (lf 59930162520101) (lf 3440993)) (node (node (lf 10477894764999764770828) (lf 119859653066816) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 119311039013061) (lf 7231844334202947633172) (lf 119311039013061) (lf 119311039013061)) (lf 9372022478413690945710) (lf 94560953106443)) (node (node (lf 15235063971) (lf 126458065109076) (lf 15235063971) (lf 15235063971)) (node (lf 14698569923) (lf 999900283352629284) (lf 14698569923) (lf 14698569923)) (lf 2089087) (lf 1053962168901124186))) (node (node (node (lf 614411) (lf 1144008871808172072) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 1144034160576069722) (lf 12819226791) (lf 12819226791)) (lf 140202833862875) (lf 3522869)) (node (node (lf 5704491029) (lf 119858310889516) (lf 5704491029) (lf 5704491029)) (node (lf 106115624272032) (lf 118760410144836) (lf 106115624272032) (lf 106115624272032)) (lf 16040911047) (lf 3506539)) (node (node (lf 2214846487) (lf 1008911876358930496) (lf 2214846487) (lf 2214846487)) (node (lf 1053962173398212746) (lf 972874286601994262) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1007699) (lf 1053936877918584839)) (node (node (lf 11544076450) (lf 139652607492186) (lf 11544076450) (lf 11544076450)) (node (lf 9002984002601856041108) (lf 118759605190694) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227907) (lf 85767678656540))) (node (node (node (lf 774704907479523466) (lf 15033172008) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12953460881) (lf 1144040757645852772) (lf 12953460881) (lf 12953460881)) (lf 1585320401457348640) (lf 3342663)) (node (node (lf 1319063) (lf 1008900880974135340) (lf 1319063) (lf 1319063)) (node (lf 14161633475) (lf 7674539165976971395084) (lf 14161633475) (lf 14161633475)) (lf 109412288176132714901618730) (lf 3449251)) (node (node (lf 14966841503) (lf 128656283091016) (lf 14966841503) (lf 14966841503)) (node (lf 14966989007) (lf 7453277323980437848090) (lf 14966989007) (lf 14966989007)) (lf 2023543) (lf 981894675969933323)) (node (node (lf 1333091880732508196) (lf 981901273039814740) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1794139) (lf 882809992917844030) (lf 1794139) (lf 1794139)) (lf 3293455) (lf 8265006121918684200988)))) (node (node (node (node (lf 1597603) (lf 954848889621086236) (lf 1597603) (lf 1597603)) (node (lf 11068532859376786292772) (lf 9371999948313946046548) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 999920078253801626) (lf 8781541996272953114686) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211553)) (node (node (lf 3288604689) (lf 119853479051304) (lf 3288604689) (lf 3288604689)) (node (lf 12752142490) (lf 747685507328426016) (lf 12752142490) (lf 12752142490)) (lf 6778806339) (lf 3424599)) (node (node (lf 120407060603027) (lf 9150638997438796218412) (lf 120407060603027) (lf 120407060603027)) (node (lf 126457663258823) (lf 972885281047347212) (lf 126457663258823) (lf 126457663258823)) (lf 13503584176538181550126) (lf 85764591550475)) (node (node (lf 123708011454621) (lf 9371954905720602493000) (lf 123708011454621) (lf 123708011454621)) (node (lf 1728595) (lf 8191291205416773091360) (lf 1728595) (lf 1728595)) (lf 1121531563521802424) (lf 16644137080))) (node (node (node (lf 11074183301) (lf 9150638988642703196188) (lf 11074183301) (lf 11074183301)) (node (lf 7449485359) (lf 1144040757645852758) (lf 7449485359) (lf 7449485359)) (lf 1008927827197329564) (lf 3457325)) (node (node (lf 1812127763) (lf 105564659515436) (lf 1812127763) (lf 1812127763)) (node (lf 17114325151) (lf 1103489672254357546) (lf 17114325151) (lf 17114325151)) (lf 1603340847750594596) (lf 3391845)) (node (node (lf 10478164982626875768844) (lf 128655746220096) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1646789) (lf 828752501322055700) (lf 1646789) (lf 1646789)) (lf 1958097) (lf 327691)) (node (node (lf 12013887651) (lf 14630469718) (lf 12013887651) (lf 12013887651)) (node (lf 51132995625029) (lf 8191246171619522560036) (lf 51132995625029) (lf 51132995625029)) (lf 14093884496544902529086) (lf 1035951068926492768))) (node (node (node (lf 1663115) (lf 1035933474257109032) (lf 1663115) (lf 1663115)) (node (lf 35737416622125) (lf 9372063002007264231514) (lf 35737416622125) (lf 35737416622125)) (lf 140202699612367) (lf 3473719)) (node (node (lf 14295408787) (lf 128654404042796) (lf 14295408787) (lf 14295408787)) (node (lf 4765294659) (lf 134704671621200) (lf 4765294659) (lf 4765294659)) (lf 2040039) (lf 3309935)) (node (node (lf 4228112411) (lf 1053947873035321408) (lf 4228112411) (lf 4228112411)) (node (lf 5436465227) (lf 972881983183503382) (lf 5436465227) (lf 5436465227)) (lf 2007267) (lf 900825483422728203)) (node (node (lf 2751782947) (lf 136354475212896) (lf 2751782947) (lf 2751782947)) (node (lf 47834326425623) (lf 972886382303821862) (lf 47834326425623) (lf 47834326425623)) (lf 3449251) (lf 1035913683047612444))) (node (node (node (lf 81605370723245044590002182) (lf 16643981352) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 2523172) (lf 9371999958209550696550) (lf 2523172) (lf 2523172)) (lf 123710025212113) (lf 3195211)) (node (node (lf 1319061) (lf 8265123224305089069100) (lf 1319061) (lf 1319061)) (node (lf 55531042021443) (lf 7453205258689818394636) (lf 55531042021443) (lf 55531042021443)) (lf 1071986469458690250) (lf 3219847)) (node (node (lf 53330676293661) (lf 8265096218100487585864) (lf 53330676293661) (lf 53330676293661)) (node (lf 16040714443) (lf 828752502127362080) (lf 16040714443) (lf 16040714443)) (lf 991351) (lf 1053952273296474184)) (node (node (lf 10994466657705893576714) (lf 8265123246295321624660) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 52232909840411) (lf 909834889216999492) (lf 52232909840411) (lf 52232909840411)) (lf 3277077) (lf 9150449837458353291292))))) (node (node (node (node (node (lf 548871) (lf 900805694092541980) (lf 548871) (lf 548871)) (node (lf 15771984035) (lf 9371927890719907987540) (lf 15771984035) (lf 15771984035)) (node (lf 104576584816600607743361050) (lf 936857586492899398) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3162395)) (node (node (lf 1302667) (lf 116554944118824) (lf 1302667) (lf 1302667)) (node (lf 170428463366166) (lf 1103489670241091596) (lf 170428463366166) (lf 170428463366166)) (lf 123709890961569) (lf 3244369)) (node (node (lf 1515681) (lf 9371927868729675431980) (lf 1515681) (lf 1515681)) (node (lf 109964384813188) (lf 972868788372684812) (lf 109964384813188) (lf 109964384813188)) (lf 7315742821) (lf 3473789)) (node (node (lf 10805829789) (lf 1008916274136924232) (lf 10805829789) (lf 10805829789)) (node (lf 53331750412361) (lf 882806692772347936) (lf 53331750412361) (lf 53331750412361)) (lf 974951) (lf 14630469643))) (node (node (node (lf 4630618117) (lf 8265123215508996046876) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 1117012562409111638) (lf 97318390292621) (lf 97318390292621)) (node (lf 6241869909) (lf 8781650085962545086532) (lf 6241869909) (lf 6241869909)) (lf 3162407)) (node (node (lf 11879456909) (lf 1035951066443415592) (lf 11879456909) (lf 11879456909)) (node (lf 4362592287) (lf 101166076616740) (lf 4362592287) (lf 4362592287)) (lf 7181459523) (lf 3473755)) (node (node (lf 8043492070650799079562) (lf 900825484362317888) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 119310502125765) (lf 972891878117212172) (lf 119310502125765) (lf 119310502125765)) (lf 17114718439) (lf 954848888546885643)) (node (node (lf 8265006124671624773776) (lf 8634112164368642523208) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5839151171) (lf 7231916400593078714404) (lf 5839151171) (lf 5839151171)) (lf 1007709) (lf 1117009263874179083))) (node (node (node (lf 581639) (lf 954857684640038952) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 8486511200076538052698) (lf 11879702699) (lf 11879702699)) (lf 69825498701911) (lf 3244337)) (node (node (lf 12013723795) (lf 900814489246040108) (lf 12013723795) (lf 12013723795)) (node (lf 175926223028256) (lf 134703463465030) (lf 175926223028256) (lf 175926223028256)) (lf 61029808365607) (lf 3408231)) (node (node (lf 121506840682637) (lf 9150539929242110165056) (lf 121506840682637) (lf 121506840682637)) (node (lf 12175256455500754599946) (lf 972891878654083092) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 15906513073) (lf 6711214087)) (node (node (lf 3020234789) (lf 16643981398) (lf 3020234789) (lf 3020234789)) (node (lf 1531274456545656852) (lf 7305703377987562766374) (lf 1531274456545656852) (lf 1531274456545656852)) (lf 140203773386943) (lf 136348770959460))) (node (node (node (lf 9887652990688889487364) (lf 981894675969933352) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11215908654132681310224) (lf 8634112177562782056544) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 9371954918371161129118) (lf 3408193)) (node (node (lf 117108525670533) (lf 8265096202707324796972) (lf 117108525670533) (lf 117108525670533)) (node (lf 13356277955) (lf 7305577262904345001996) (lf 13356277955) (lf 13356277955)) (lf 1925227) (lf 3424627)) (node (node (lf 12819112095) (lf 9372062987713613070400) (lf 12819112095) (lf 12819112095)) (node (lf 6375989323) (lf 7305631313796454940698) (lf 6375989323) (lf 6375989323)) (lf 2023603) (lf 981890277923356683)) (node (node (lf 88859811084653856798556166) (lf 17046683748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15101272277) (lf 936849889374634032) (lf 15101272277) (lf 15101272277)) (lf 3244301) (lf 774704904525938716)))) (node (node (node (node (lf 1335429) (lf 119857237147676) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 1035944469373681748) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510733439179) (lf 118761215950928) (lf 121510733439179) (lf 121510733439179)) (lf 3375389)) (node (node (lf 1695903) (lf 119852807929896) (lf 1695903) (lf 1695903)) (node (lf 16711688377) (lf 134702523645972) (lf 16711688377) (lf 16711688377)) (lf 1013431976714764448) (lf 3375445)) (node (node (lf 972878685320429716) (lf 9150593961442522431532) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 47834058006599) (lf 972874285930905612) (lf 47834058006599) (lf 47834058006599)) (lf 15906726061) (lf 3383707)) (node (node (lf 15100813471) (lf 981894676641169480) (lf 15100813471) (lf 15100813471)) (node (lf 12396644407632502259728) (lf 999900283084193824) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 17114783975) (lf 819211))) (node (node (node (lf 1155205) (lf 1008892085149630492) (lf 1155205) (lf 1155205)) (node (lf 1062946280693907596) (lf 1117015860944044118) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6241820701) (lf 972891882277961802) (lf 6241820701) (lf 6241820701)) (lf 3522857)) (node (node (lf 1712273) (lf 128649974808616) (lf 1712273) (lf 1712273)) (node (lf 11732696719620923834398) (lf 855775196920397862) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 15772442787) (lf 3318163)) (node (node (lf 15944730714125) (lf 8633977051981774651456) (lf 15944730714125) (lf 15944730714125)) (node (lf 14564270279) (lf 7305604288900155785236) (lf 14564270279) (lf 14564270279)) (lf 140203773485263) (lf 1053928081825431563)) (node (node (lf 11208532131) (lf 119860995244116) (lf 11208532131) (lf 11208532131)) (node (lf 14698586323) (lf 891813892295540772) (lf 14698586323) (lf 14698586323)) (lf 2007261) (lf 139646433148939))) (node (node (node (lf 106507) (lf 1035922479140667432) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 1035947767908565082) (lf 11745452199) (lf 11745452199)) (lf 69825364418639) (lf 3424565)) (node (node (lf 1946329107) (lf 8633977040986658373676) (lf 1946329107) (lf 1946329107)) (node (lf 106115691389089) (lf 134704671473726) (lf 106115691389089) (lf 106115691389089)) (lf 13208400238163494748198) (lf 3391851)) (node (node (lf 990878240020267148) (lf 981890278594658368) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 129207314768067) (lf 828753600967917590) (lf 129207314768067) (lf 129207314768067)) (lf 974947) (lf 139646432772107)) (node (node (lf 6778363941) (lf 126458467762266) (lf 6778363941) (lf 6778363941)) (node (lf 121510330671253) (lf 891813892429758502) (lf 121510330671253) (lf 121510330671253)) (lf 140203706269886) (lf 900805692213231644))) (node (node (node (lf 95118293049477) (lf 14227767336) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751766673) (lf 9371999954911015813216) (lf 106114751766673) (lf 106114751766673)) (lf 53332690051105) (lf 3547567)) (node (node (lf 10256777031044682629126) (lf 9150539918246993887276) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13624729795) (lf 7231817308207136849932) (lf 13624729795) (lf 13624729795)) (lf 109412288176133265261609002) (lf 3375481)) (node (node (lf 14966579355) (lf 123158724870216) (lf 14966579355) (lf 14966579355)) (node (lf 7449862223) (lf 972867689800564762) (lf 7449862223) (lf 7449862223)) (lf 1108019663920054450) (lf 1144019866924613643)) (node (node (lf 15436464295) (lf 136355146301546) (lf 15436464295) (lf 15436464295)) (node (lf 16711950553) (lf 972885283463266352) (lf 16711950553) (lf 16711950553)) (lf 3211535) (lf 105563585773596)))) (node (node (node (node (lf 1597579) (lf 128653330300956) (lf 1597579) (lf 1597579)) (node (lf 59926672416781) (lf 8634112170965712289876) (lf 59926672416781) (lf 59926672416781)) (node (lf 122610245001371) (lf 130856380727406) (lf 122610245001371) (lf 122610245001371)) (lf 3490077)) (node (node (lf 2214731789) (lf 128649974693928) (lf 2214731789) (lf 2214731789)) (node (lf 12819194011) (lf 134704671146006) (lf 12819194011) (lf 12819194011)) (lf 1859683) (lf 3490133)) (node (node (lf 10404368998033136959498) (lf 1144008871808630828) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 113263121064130) (lf 118759604977676) (lf 113263121064130) (lf 113263121064130)) (lf 69826438291535) (lf 3506559)) (node (node (lf 15100813469) (lf 9371927884122838220872) (lf 15100813469) (lf 15100813469)) (node (lf 14027399313) (lf 8191246169420499304480) (lf 14027399313) (lf 14027399313)) (lf 25233924214) (lf 15704612970))) (node (node (node (lf 10000375941) (lf 1053928081826021404) (lf 10000375941) (lf 10000375941)) (node (lf 3288719403) (lf 136347495727190) (lf 3288719403) (lf 3288719403)) (lf 15101305045) (lf 3375405)) (node (node (lf 1543675923) (lf 1117021358502264872) (lf 1543675923) (lf 1543675923)) (node (lf 140200686117039) (lf 134704671277094) (lf 140200686117039) (lf 140200686117039)) (lf 55531981545509) (lf 3490145)) (node (node (lf 10478164982626875818004) (lf 123158187999296) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14027399365) (lf 7305631310497920057364) (lf 14027399365) (lf 14027399365)) (lf 1958125) (lf 105557411561483)) (node (node (lf 11476983971) (lf 128657088397396) (lf 11476983971) (lf 11476983971)) (node (lf 14698569875) (lf 1071957877390688292) (lf 14698569875) (lf 14698569875)) (lf 69826975227999) (lf 1117012562409111563))) (node (node (node (lf 1155211) (lf 900825483422728232) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 9150621008329054142554) (lf 16040452263) (lf 16040452263)) (lf 123710025195679) (lf 3359031)) (node (node (lf 5704425477) (lf 123156845821996) (lf 5704425477) (lf 5704425477)) (node (lf 106115624206496) (lf 134704671539270) (lf 106115624206496) (lf 106115624206496)) (lf 16040911015) (lf 3211631)) (node (node (lf 4228128799) (lf 8486511185782886891584) (lf 4228128799) (lf 4228128799)) (node (lf 1053962173196812426) (lf 882806692101259286) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 811091) (lf 1053936877918584843)) (node (node (lf 11074289796) (lf 15033204832) (lf 11074289796) (lf 11074289796)) (node (lf 9003002017000365523092) (lf 999900283486847014) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260675) (lf 981870486713860124))) (node (node (node (lf 774704907278172292) (lf 819240) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 864788446912544912) (lf 1117021358502264932) (lf 864788446912544912) (lf 864788446912544912)) (lf 12986944728738600452128) (lf 3424585)) (node (node (lf 12416458903) (lf 94564711579692) (lf 12416458903) (lf 12416458903)) (node (lf 15235375299) (lf 972862191302819852) (lf 15235375299) (lf 15235375299)) (lf 131407411962059) (lf 3506553)) (node (node (lf 1318945) (lf 136352864600136) (lf 1318945) (lf 1318945)) (node (lf 16040730831) (lf 882806692369694746) (lf 16040730831) (lf 16040730831)) (lf 8523817079) (lf 981894679258415176)) (node (node (lf 162730472685604) (lf 1008922871206690900) (lf 162730472685604) (lf 162730472685604)) (node (lf 52233044189267) (lf 891817192172601406) (lf 52233044189267) (lf 52233044189267)) (lf 3326223) (lf 864776897073512476)))) (node (node (node (node (lf 873787397950750852) (lf 8486457122796149047324) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11068532859376786292748) (lf 9372062998708729348180) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 990912328639266970) (lf 972891881472655422) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244321)) (node (node (lf 5436088337) (lf 1035947767908483112) (lf 5436088337) (lf 5436088337)) (node (lf 12752076954) (lf 134702523744288) (lf 12752076954) (lf 12752076954)) (lf 6778806307) (lf 3490135)) (node (node (lf 14698127515) (lf 9371999926323713490988) (lf 14698127515) (lf 14698127515)) (node (lf 1646665) (lf 972886380558991372) (lf 1646665) (lf 1646665)) (lf 16040943847) (lf 864776894657298443)) (node (node (lf 12953329809) (lf 1035937872303915080) (lf 12953329809) (lf 12953329809)) (node (lf 5839167571) (lf 828753601907441700) (lf 5839167571) (lf 5839167571)) (lf 1040507) (lf 17046683659))) (node (node (node (lf 13221666949) (lf 9371999917527620468764) (lf 13221666949) (lf 13221666949)) (node (lf 4228243499) (lf 1117021358502264918) (lf 4228243499) (lf 4228243499)) (lf 1826911) (lf 3506477)) (node (node (lf 5570224147) (lf 864785693166534700) (lf 5570224147) (lf 5570224147)) (node (lf 1144019871287591070) (lf 134704671309866) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 1603336999258325028) (lf 3424613)) (node (node (lf 88521223397525) (lf 136352327729216) (lf 88521223397525) (lf 88521223397525)) (node (lf 14564335817) (lf 972867689397911572) (lf 14564335817) (lf 14564335817)) (lf 1958065) (lf 116553870016523)) (node (node (lf 15235113123) (lf 15033172054) (lf 15235113123) (lf 15235113123)) (node (lf 51132995510293) (lf 972891879727824932) (lf 51132995510293) (lf 51132995510293)) (lf 14093884496544902398014) (lf 1117015860944044043))) (node (node (node (lf 1155085) (lf 1053947873035026472) (lf 1155085) (lf 1155085)) (node (lf 35737416605737) (lf 1035951066443448416) (lf 35737416605737) (lf 35737416605737)) (lf 140202699612319) (lf 3522871)) (node (node (lf 117108525670547) (lf 136350985551916) (lf 117108525670547) (lf 117108525670547)) (node (lf 5033730115) (lf 134705074339934) (lf 5033730115) (lf 5033730115)) (lf 1892553) (lf 3342703)) (node (node (lf 6375596059) (lf 1116998268758032448) (lf 6375596059) (lf 6375596059)) (node (lf 5436465223) (lf 972886381230080022) (lf 5436465223) (lf 5436465223)) (lf 2007251) (lf 12885426183)) (node (node (lf 3154452519) (lf 139653010145376) (lf 3154452519) (lf 3154452519)) (node (lf 52232641372183) (lf 972891879862042662) (lf 52232641372183) (lf 52232641372183)) (lf 3547567) (lf 1053928081825529884))) (node (node (node (lf 1187979) (lf 17046683688) (lf 1187979) (lf 1187979)) (node (lf 2523156) (lf 9372063010803357253738) (lf 2523156) (lf 2523156)) (lf 123710025212065) (lf 3244363)) (node (node (lf 12416458901) (lf 981879283478380588) (lf 12416458901) (lf 12416458901)) (node (lf 55531042054213) (lf 7674566187574735667212) (lf 55531042054213) (lf 55531042054213)) (lf 1071986469458690218) (lf 3375485)) (node (node (lf 53330676293649) (lf 954873078876897352) (lf 53330676293649) (lf 53330676293649)) (node (lf 14966972615) (lf 828753601639006240) (lf 14966972615) (lf 14966972615)) (lf 8523800679) (lf 1144024264971190283)) (node (node (lf 11745468587) (lf 981901273710936148) (lf 11745468587) (lf 11745468587)) (node (lf 50033349713947) (lf 936856486981271620) (lf 50033349713947) (lf 50033349713947)) (lf 3211543) (lf 109961632350236))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8633977032190565351452) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633859947400709554314) (lf 1008922871475208276) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 104576584825607806998102042) (lf 118760544862278) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3195163)) (node (node (lf 1433739) (lf 1035944469373550632) (lf 1433739) (lf 1433739)) (node (lf 170432221659174) (lf 134704671064076) (lf 170432221659174) (lf 170432221659174)) (lf 123709890896033) (lf 3260753)) (node (node (lf 1777825) (lf 1008900881242652716) (lf 1777825) (lf 1777825)) (node (lf 954873085387358340) (lf 7453250294686092181516) (lf 954873085387358340) (lf 954873085387358340)) (lf 7315742765) (lf 3506557)) (node (node (lf 106113677910173) (lf 109957874368584) (lf 106113677910173) (lf 106113677910173)) (node (lf 12396644407632502259728) (lf 891813892027105312) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 974935) (lf 14630871130))) (node (node (node (lf 2483200005) (lf 981870487385358364) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 1144034160575987798) (lf 95119232770189) (lf 95119232770189)) (node (lf 6241869853) (lf 972891882009526342) (lf 6241869853) (lf 6241869853)) (lf 3309863)) (node (node (lf 14026940557) (lf 1117015860944044072) (lf 14026940557) (lf 14026940557)) (node (lf 8523358271) (lf 1103489671851704356) (lf 8523358271) (lf 8523358271)) (lf 7181459491) (lf 3490139)) (node (node (lf 1286173) (lf 8043681241621995257920) (lf 1286173) (lf 1286173)) (node (lf 13490512069) (lf 999917873928060940) (lf 13490512069) (lf 13490512069)) (lf 17114718415) (lf 85767678558219)) (node (node (lf 1335331) (lf 9150639012831959007304) (lf 1335331) (lf 1335331)) (node (lf 5839151123) (lf 972874287541518372) (lf 5839151123) (lf 5839151123)) (lf 893021) (lf 1144030862041055243))) (node (node (node (lf 1646737) (lf 94563771711528) (lf 1646737) (lf 1646737)) (node (lf 11879702695) (lf 8634085152666482901082) (lf 11879702695) (lf 11879702695)) (lf 69825498701903) (lf 3309873)) (node (node (lf 12013756563) (lf 8265042159511796252716) (lf 12013756563) (lf 12013756563)) (node (lf 1441187619047604256) (lf 134704134553680) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 61029808136231) (lf 3424615)) (node (node (lf 720662262378037388) (lf 981890277923536960) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12175328513094792527882) (lf 999917874464931860) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1712305) (lf 6711214091)) (node (node (lf 55528357437477) (lf 17046683734) (lf 55528357437477) (lf 55528357437477)) (node (lf 121510330785989) (lf 972874287675736102) (lf 121510330785989) (lf 121510330785989)) (lf 140204243271902) (lf 1117021358502264843))) (node (node (node (lf 9887652997286160605194) (lf 1008916274136809512) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 106114751783085) (lf 9150621011627589025888) (lf 106114751783085) (lf 106114751783085)) (lf 1144037465621381278) (lf 3440961)) (node (node (lf 954848892909928580) (lf 954857685714108460) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13624713411) (lf 972858892767887372) (lf 13624713411) (lf 13624713411)) (lf 59930565173323) (lf 3506547)) (node (node (lf 14966595743) (lf 116561655005256) (lf 14966595743) (lf 14966595743)) (node (lf 7449731147) (lf 7453205266386399789082) (lf 7449731147) (lf 7449731147)) (lf 1859795) (lf 1008911876090232843)) (node (node (lf 11678310562) (lf 128658296356966) (lf 11678310562) (lf 11678310562)) (node (lf 16711885013) (lf 118759605272624) (lf 16711885013) (lf 16711885013)) (lf 3293453) (lf 8633850931400998748188)))) (node (node (node (node (lf 1597573) (lf 123155772080156) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 1053958868151599188) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510733373595) (lf 999913478834339920) (lf 121510733373595) (lf 121510733373595)) (lf 3391773)) (node (node (lf 1695919) (lf 123151745466408) (lf 1695919) (lf 1695919)) (node (lf 16644571321) (lf 134704671129620) (lf 16644571321) (lf 16644571321)) (lf 1013431976714698912) (lf 3391829)) (node (node (lf 1269787) (lf 1035922479141126188) (lf 1269787) (lf 1269787)) (node (lf 56630687899719) (lf 882806691430170636) (lf 56630687899719) (lf 56630687899719)) (lf 1941677) (lf 3408255)) (node (node (lf 123708011454623) (lf 8486484168583169130568) (lf 123708011454623) (lf 123708011454623)) (node (lf 14027448521) (lf 972881983854592032) (lf 14027448521) (lf 14027448521)) (lf 2039929) (lf 15435874315))) (node (node (node (lf 1220741) (lf 8486511165991677591580) (lf 1220741) (lf 1220741)) (node (lf 1062944631225090188) (lf 1144037459110920278) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101305051) (lf 999917878088810570) (lf 15101305051) (lf 15101305051)) (lf 3195179)) (node (node (lf 11879587985) (lf 136347495727144) (lf 11879587985) (lf 11879587985)) (node (lf 12953575599) (lf 882796794684669990) (lf 12953575599) (lf 12953575599)) (lf 1053968771877191842) (lf 3342687)) (node (node (lf 18143888187405) (lf 116561118134336) (lf 18143888187405) (lf 18143888187405)) (node (lf 14564270279) (lf 7674539170375017906196) (lf 14564270279) (lf 14564270279)) (lf 140203773485231) (lf 1116978477548142603)) (node (node (lf 11476967587) (lf 123159530176596) (lf 11476967587) (lf 11476967587)) (node (lf 14295916739) (lf 936849888569327652) (lf 14295916739) (lf 14295916739)) (lf 1941725) (lf 1008926169741606923))) (node (node (node (lf 221195) (lf 1053936877918584872) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 1053962166686482522) (lf 12819226795) (lf 12819226795)) (lf 105784551419033653416149022) (lf 3473717)) (node (node (lf 5704425491) (lf 116559775957036) (lf 5704425491) (lf 5704425491)) (node (lf 106115288670369) (lf 118760007491646) (lf 106115288670369) (lf 106115288670369)) (lf 16040911075) (lf 3441003)) (node (node (lf 990879889489035404) (lf 8486484164185122619456) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 981897982089117834) (lf 972868789043773462) (lf 981897982089117834) (lf 981897982089117834)) (lf 974931) (lf 11543085067)) (node (node (lf 6778298373) (lf 128657491050586) (lf 6778298373) (lf 6778298373)) (node (lf 9003002018649834406084) (lf 909828290939273254) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3162371) (lf 10469310492))) (node (node (node (lf 702640716170477700) (lf 704552) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12953460909) (lf 9372063005305799114848) (lf 12953460909) (lf 12953460909)) (lf 53332689952801) (lf 3211591)) (node (node (lf 10604437650) (lf 9371900847131911159852) (lf 10604437650) (lf 10604437650)) (node (lf 14161600707) (lf 7305604284502109274124) (lf 14161600707) (lf 14161600707)) (lf 109412288176133265261412394) (lf 3408249)) (node (node (lf 12819095703) (lf 13422592072) (lf 12819095703) (lf 12819095703)) (node (lf 14027448523) (lf 828753601236353050) (lf 14027448523) (lf 14027448523)) (lf 2040053) (lf 13422911560)) (node (node (lf 126455515504802) (lf 139653681234026) (lf 126455515504802) (lf 126455515504802)) (node (lf 16711885001) (lf 972886382974910512) (lf 16711885001) (lf 16711885001)) (lf 3244303) (lf 864776896133988380)))) (node (node (node (node (lf 1335443) (lf 136349911810076) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 9371981933915436531796) (lf 59926403915789) (lf 59926403915789)) (node (lf 999920078253867210) (lf 972885284402790462) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522845)) (node (node (lf 3288473613) (lf 136347495612456) (lf 3288473613) (lf 3288473613)) (node (lf 12013887643) (lf 1103472078994309146) (lf 12013887643) (lf 12013887643)) (lf 6913040483) (lf 3539285)) (node (node (lf 10671595675) (lf 8634112148975479734316) (lf 10671595675) (lf 10671595675)) (node (lf 1035941177416278210) (lf 1071957875780075532) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 69826438291503) (lf 3539327)) (node (node (lf 106113677893777) (lf 1008916274405441608) (lf 106113677893777) (lf 106113677893777)) (node (lf 15101206673) (lf 972888580924456992) (lf 15101206673) (lf 15101206673)) (lf 16712130745) (lf 16643981319))) (node (node (node (lf 11074117765) (lf 1144000075715608604) (lf 11074117765) (lf 11074117765)) (node (lf 3288719399) (lf 139646433263702) (lf 3288719399) (lf 3288719399)) (lf 15101304989) (lf 3391789)) (node (node (lf 1812111379) (lf 1144042956669141032) (lf 1812111379) (lf 1812111379)) (node (lf 140200686117023) (lf 118758396878886) (lf 140200686117023) (lf 140200686117023)) (lf 59930162274341) (lf 3514795)) (node (node (lf 10478164982626875817996) (lf 12885721152) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14564270277) (lf 7674566191972782178324) (lf 14564270277) (lf 14564270277)) (lf 16040960209) (lf 105562444922920)) (node (node (lf 12013854883) (lf 136353669906516) (lf 12013854883) (lf 12013854883)) (node (lf 981901281160872082) (lf 972885282657959972) (lf 981901281160872082) (lf 981901281160872082)) (lf 69826438225983) (lf 1144034160575987723))) (node (node (node (lf 1269899) (lf 1008911876090232872) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 9150639022727563657306) (lf 16040583343) (lf 16040583343)) (lf 140202833862863) (lf 3408183)) (node (node (lf 10182981046450943836164) (lf 11543543852) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 869299194036617376) (lf 118760544362566) (lf 869299194036617376) (lf 869299194036617376)) (lf 16577781959) (lf 3244399)) (node (node (lf 6375612447) (lf 8634085138372831739968) (lf 6375612447) (lf 6375612447)) (node (lf 8634058124478159274122) (lf 891813891356016662) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1666398940256026706) (lf 1116987273641295883)) (node (node (lf 94569074278532) (lf 126458870415456) (lf 94569074278532) (lf 94569074278532)) (node (lf 9003002018649834291348) (lf 1071957877524906022) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3293443) (lf 1008892084880736284))) (node (node (node (lf 139275) (lf 15435874344) (lf 139275) (lf 139275)) (node (lf 1466531) (lf 1144042956669141092) (lf 1466531) (lf 1466531)) (lf 1585320401323032608) (lf 3457353)) (node (node (lf 1515671) (lf 1053936877918928940) (lf 1515671) (lf 1515671)) (node (lf 8338874188302428700867) (lf 7231844329804901122060) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407411962027) (lf 3539321)) (node (node (lf 35736342749213) (lf 139651399532616) (lf 35736342749213) (lf 35736342749213)) (node (lf 13893198023) (lf 7453340374375221149722) (lf 13893198023) (lf 13893198023)) (lf 8121147495) (lf 1008916274136809483)) (node (node (lf 162730942472228) (lf 116554944135252) (lf 162730942472228) (lf 162730942472228)) (node (lf 51133398278219) (lf 118760007991358) (lf 51133398278219) (lf 51133398278219)) (lf 3195157) (lf 8486367050803601473564)))) (node (node (node (node (lf 1089541) (lf 9371900838335818137628) (lf 1089541) (lf 1089541)) (node (lf 11068532857727317475340) (lf 1008926169741606998) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 999919527894007962) (lf 999917877283504190) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277089)) (node (node (lf 5436219409) (lf 1117012562409111592) (lf 5436219409) (lf 5436219409)) (node (lf 11946770586) (lf 134704671227936) (lf 11946770586) (lf 11946770586)) (lf 7181492323) (lf 3359067)) (node (node (lf 10671579283) (lf 9372062976718496792620) (lf 10671579283) (lf 10671579283)) (node (lf 44535120453701) (lf 7674755338759085572108) (lf 44535120453701) (lf 44535120453701)) (lf 17114718443) (lf 900805692213133323)) (node (node (lf 15100813457) (lf 1053952271081832520) (lf 15100813457) (lf 15100813457)) (node (lf 6107603027) (lf 972868789983297572) (lf 6107603027) (lf 6107603027)) (lf 1007723) (lf 116554004594699))) (node (node (node (lf 13221798021) (lf 9372062967922403770396) (lf 13221798021) (lf 13221798021)) (node (lf 7449468971) (lf 1144042956669141078) (lf 7449468971) (lf 7449468971)) (lf 53332690034775) (lf 3522861)) (node (node (lf 10403094675) (lf 8633941012189639344172) (lf 10403094675) (lf 10403094675)) (node (lf 1581121) (lf 134704671359024) (lf 1581121) (lf 1581121)) (lf 13134568224772871192612) (lf 3457381)) (node (node (lf 88521223397517) (lf 8043735284817523802176) (lf 88521223397517) (lf 88521223397517)) (node (lf 1712329) (lf 828753600833699860) (lf 1712329) (lf 1712329)) (lf 16040730801) (lf 119852807553035)) (node (node (lf 8338730055520019054755) (lf 819286) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1531274456545771588) (lf 999917875538673700) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 14093884496544365527102) (lf 1144037459110920203))) (node (node (node (lf 24740957921293) (lf 1116998268757737512) (lf 24740957921293) (lf 24740957921293)) (node (lf 35737416605713) (lf 1053965465221365856) (lf 35737416605713) (lf 35737416605713)) (lf 1144037465621479630) (lf 3162431)) (node (node (lf 10537312389) (lf 139649520484396) (lf 10537312389) (lf 10537312389)) (node (lf 5570601027) (lf 122060287205470) (lf 5570601027) (lf 5570601027)) (lf 16711999689) (lf 3482023)) (node (node (lf 6375596055) (lf 1144019866924908608) (lf 6375596055) (lf 6375596055)) (node (lf 6376005711) (lf 972891878788300822) (lf 6376005711) (lf 6376005711)) (lf 2007219) (lf 12885426187)) (node (node (lf 6912548903) (lf 15435874404) (lf 6912548903) (lf 6912548903)) (node (lf 12618104422856248672326) (lf 999917875672891430) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3383707) (lf 1116978477548240924))) (node (node (node (lf 1302673) (lf 116554004594728) (lf 1302673) (lf 1302673)) (node (lf 20669825044) (lf 16443441275) (lf 20669825044) (lf 20669825044)) (lf 123710025179345) (lf 3293515)) (node (node (lf 1515669) (lf 8486484153190006341676) (lf 1515669) (lf 1515669)) (node (lf 55531042021381) (lf 972865489837752332) (lf 55531042021381) (lf 55531042021381)) (lf 1071986469458493610) (lf 3391869)) (node (node (lf 10625612834976808796176) (lf 8634031099575349706824) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 16040714439) (lf 972868789714862112) (lf 16040714439) (lf 16040714439)) (lf 8523800663) (lf 14227767307)) (node (node (lf 11611234467) (lf 8486484175180238897236) (lf 11611234467) (lf 11611234467)) (node (lf 104576584825608357357961290) (lf 118760410644548) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3227927) (lf 7822320292945868685340))))) (node (node (node (node (node (lf 1138821) (lf 116558702215196) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 8634085149367948017748) (lf 1417261) (lf 1417261)) (node (lf 122610379350219) (lf 999907981276201030) (lf 122610379350219) (lf 122610379350219)) (lf 3244315)) (node (node (lf 1695883) (lf 1053958868151468072) (lf 1695883) (lf 1695883)) (node (lf 170432221659158) (lf 738671711003901972) (lf 170432221659158) (lf 170432221659158)) (lf 123709622460577) (lf 3342673)) (node (node (lf 14564139169) (lf 8486511174787770613804) (lf 14564139169) (lf 14564139169)) (node (lf 116561655931012) (lf 828759097855049740) (lf 116561655931012) (lf 116561655931012)) (lf 7315693613) (lf 3539325)) (node (node (lf 123705863954589) (lf 1144024264971305032) (lf 123705863954589) (lf 123705863954589)) (node (lf 1513254010252492816) (lf 936849888300892192) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 17114800375) (lf 15033171979))) (node (node (node (lf 4630683653) (lf 8486484144393913319452) (lf 4630683653) (lf 4630683653)) (node (lf 792728653582860428) (lf 123152013983830) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6510321749) (lf 999917877820375110) (lf 6510321749) (lf 6510321749)) (lf 3408169)) (node (node (lf 1319057) (lf 1144037459110920232) (lf 1319057) (lf 1319057)) (node (lf 69823350956079) (lf 134704671260708) (lf 69823350956079) (lf 69823350956079)) (lf 15772475619) (lf 3539291)) (node (node (lf 18143888236565) (lf 900825485301841984) (lf 18143888236565) (lf 18143888236565)) (node (lf 119311039013063) (lf 972859992816402452) (lf 119311039013063) (lf 119311039013063)) (lf 17114718383) (lf 981870486713761803)) (node (node (lf 2617548835) (lf 9371999941716876279880) (lf 2617548835) (lf 2617548835)) (node (lf 6107586627) (lf 855785095276511268) (lf 6107586627) (lf 6107586627)) (lf 208915397443676) (lf 123151745466379))) (node (node (node (lf 13422952580) (lf 981879282806915112) (lf 13422952580) (lf 13422952580)) (node (lf 12819243183) (lf 9150593986731289870426) (lf 12819243183) (lf 12819243183)) (lf 69825498701855) (lf 3375413)) (node (node (lf 14161240211) (lf 900814490185564204) (lf 14161240211) (lf 14161240211)) (node (lf 175926222913568) (lf 16443441336) (lf 175926222913568) (lf 175926222913568)) (lf 13208400242012121219142) (lf 3457383)) (node (node (lf 990879889489084564) (lf 105559827857472) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 99740291233317385788735498) (lf 972865490508840982) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 130857723101360) (lf 126450682626055)) (node (node (lf 6778331173) (lf 123159932829786) (lf 6778331173) (lf 6778331173)) (node (lf 117112149942421) (lf 855785095410728998) (lf 117112149942421) (lf 117112149942421)) (lf 140204243271870) (lf 774704900767809564))) (node (node (node (lf 95117487743109) (lf 109957874253864) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702701) (lf 9371981940512506298464) (lf 11879702701) (lf 11879702701)) (lf 1144036915530023070) (lf 3506497)) (node (node (lf 5838659603) (lf 8486457131592242069548) (lf 5838659603) (lf 5838659603)) (node (lf 14161584323) (lf 972859992279531532) (lf 14161584323) (lf 14161584323)) (lf 61030076801099) (lf 3539315)) (node (node (lf 10671579287) (lf 13422477384) (lf 10671579287) (lf 10671579287)) (node (lf 6375989319) (lf 7674566195271317061658) (lf 6375989319) (lf 6375989319)) (lf 1859763) (lf 105559827677195)) (node (node (lf 126455515504802) (lf 136354877866086) (lf 126455515504802) (lf 126455515504802)) (node (lf 136904298930377) (lf 999900284157935664) (lf 136904298930377) (lf 136904298930377)) (lf 3326221) (lf 9150359765465805717532)))) (node (node (node (node (lf 1204363) (lf 10469802012) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 1117009263874310228) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610245066955) (lf 1071971072872398928) (lf 122610245066955) (lf 122610245066955)) (lf 3440925)) (node (node (lf 927837191354318986) (lf 6711590952) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12819259563) (lf 118757188919316) (lf 12819259563) (lf 12819259563)) (lf 1013431976446263456) (lf 3424597)) (node (node (lf 10404098780955983101962) (lf 1053936877919043628) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 98530627489893313900199942) (lf 891813890684928012) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1957999) (lf 3441023)) (node (node (lf 10805813393) (lf 8634058121173113978952) (lf 10805813393) (lf 10805813393)) (node (lf 15101206735) (lf 972885282389524512) (lf 15101206735) (lf 15101206735)) (lf 25233924214) (lf 15704342535))) (node (node (node (lf 1351813) (lf 9150593952646429409308) (lf 1351813) (lf 1351813)) (node (lf 1062946280693858444) (lf 126450683117654) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14832853205) (lf 999917878491463760) (lf 14832853205) (lf 14832853205)) (lf 3244331)) (node (node (lf 14027071633) (lf 139646433263656) (lf 14027071633) (lf 14027071633)) (node (lf 12953575583) (lf 891803993939427366) (lf 12953575583) (lf 12953575583)) (lf 59930162520133) (lf 3408225)) (node (node (lf 51129505521685) (lf 12885606464) (lf 51129505521685) (lf 51129505521685)) (node (lf 1646791) (lf 972862191839690772) (lf 1646791) (lf 1646791)) (lf 140203773452495) (lf 1144000075715018763)) (node (node (lf 12013838499) (lf 14227898452) (lf 12013838499) (lf 12013838499)) (node (lf 14295916691) (lf 118759605174308) (lf 14295916691) (lf 14295916691)) (lf 16376496348) (lf 1053962166686400523))) (node (node (node (lf 352267) (lf 1116987273641295912) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 1117012562409193562) (lf 16040452267) (lf 16040452267)) (lf 123710025195727) (lf 3506485)) (node (node (lf 1946329093) (lf 11543429164) (lf 1946329093) (lf 1946329093)) (node (lf 106115624272048) (lf 134704671522884) (lf 106115624272048) (lf 106115624272048)) (lf 16577847527) (lf 3457387)) (node (node (lf 2214846491) (lf 8634058116775067467840) (lf 2214846491) (lf 2214846491)) (node (lf 1053955576127045770) (lf 7305703369191469744150) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1007715) (lf 94564711235595)) (node (node (lf 88255274378863047984037892) (lf 136354072559706) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9003002018649834406036) (lf 936849888703545382) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195139) (lf 954848888546983964))) (node (node (node (lf 774698310208405636) (lf 14630469672) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879686289) (lf 1117019159478976612) (lf 11879686289) (lf 11879686289)) (lf 1585320401457348688) (lf 3227975)) (node (node (lf 1237141) (lf 981879282807259180) (lf 1237141) (lf 1237141)) (node (lf 15235342531) (lf 7453178237092054122508) (lf 15235342531) (lf 15235342531)) (lf 109412288167125515646877738) (lf 3424633)) (node (node (lf 14966579351) (lf 126457259802696) (lf 14966579351) (lf 14966579351)) (node (lf 14027448519) (lf 7453250302382673575962) (lf 14027448519) (lf 14027448519)) (lf 2007253) (lf 981894675969933319)) (node (node (lf 26940786663461) (lf 139654620758136) (lf 26940786663461) (lf 26940786663461)) (node (lf 1117015867454554312) (lf 972891880533131312) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3260687) (lf 8043645193033766928412)))) (node (node (node (node (lf 1597587) (lf 139648446742556) (lf 1597587) (lf 1597587)) (node (lf 11068262641749675245580) (lf 9150639019429028773972) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 999920078253867162) (lf 972886383914434622) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178785)) (node (node (lf 5435957261) (lf 1008926169741606952) (lf 5435957261) (lf 5435957261)) (node (lf 12752142506) (lf 118757591572506) (lf 12752142506) (lf 12752142506)) (lf 7181475939) (lf 3359063)) (node (node (lf 10537361555) (lf 9371981911925203976236) (lf 10537361555) (lf 10537361555)) (node (lf 126457260597442) (lf 7453340366678639755276) (lf 126457260597442) (lf 126457260597442)) (lf 13503516619794991923246) (lf 85764591550471)) (node (node (lf 123705863938193) (lf 8634085142770878251080) (lf 123705863938193) (lf 123705863938193)) (node (lf 1008921229322158224) (lf 972891879459389472) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16711884985) (lf 16643981323))) (node (node (node (lf 13221601413) (lf 9371981903129110954012) (lf 13221601413) (lf 13221601413)) (node (lf 4228259887) (lf 1053968763756265558) (lf 4228259887) (lf 4228259887)) (lf 14832803997) (lf 3440941)) (node (node (lf 5570207763) (lf 1144050653250650152) (lf 5570207763) (lf 5570207763)) (node (lf 17114325167) (lf 1071947979034574886) (lf 17114325167) (lf 17114325167)) (lf 1603340847750594628) (lf 3375461)) (node (node (lf 10478164980977407000588) (lf 126456722931776) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14564270277) (lf 972865490374623252) (lf 14564270277) (lf 14564270277)) (lf 16040960177) (lf 109960491499560)) (node (node (lf 15235080355) (lf 139652204838996) (lf 15235080355) (lf 15235080355)) (node (lf 1744981) (lf 972886382169604132) (lf 1744981) (lf 1744981)) (lf 14093884496544902529118) (lf 123152013983755))) (node (node (node (lf 1400971) (lf 105559827677224) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 9371999951612480929882) (lf 1450033) (lf 1450033)) (lf 140202833862815) (lf 3424567)) (node (node (lf 10537312403) (lf 126455380754476) (lf 10537312403) (lf 10537312403)) (node (lf 106115221553312) (lf 118760812798026) (lf 106115221553312) (lf 106115221553312)) (lf 9076870067985174806694) (lf 3285391)) (node (node (lf 2080595991) (lf 1035933474257403968) (lf 2080595991) (lf 2080595991)) (node (lf 1695823) (lf 936849887629803542) (lf 1695823) (lf 1695823)) (lf 2023669) (lf 1116987274916986924)) (node (node (lf 11544076420) (lf 128657893703776) (lf 11544076420) (lf 11544076420)) (node (lf 52232641470487) (lf 972885282792177702) (lf 52232641470487) (lf 52232641470487)) (lf 3318163) (lf 85768618180636))) (node (node (node (lf 253963) (lf 15704342568) (lf 253963) (lf 253963)) (node (lf 1466515) (lf 1144050653250650212) (lf 1466515) (lf 1466515)) (lf 123710025212121) (lf 3162443)) (node (node (lf 1777815) (lf 1116987273641639980) (lf 1777815) (lf 1777815)) (node (lf 1613893) (lf 7305631306099873546252) (lf 1613893) (lf 1613893)) (lf 131407411765419) (lf 3187075)) (node (node (lf 53330676293663) (lf 8043735289215570313288) (lf 53330676293663) (lf 53330676293663)) (node (lf 14966972619) (lf 999917874867585050) (lf 14966972619) (lf 14966972619)) (lf 8121147479) (lf 109960491728968)) (node (node (lf 1400875) (lf 1117009263874195540) (lf 1400875) (lf 1400875)) (node (lf 51133398212635) (lf 891820490707484740) (lf 51133398212635) (lf 51133398212635)) (lf 3227925) (lf 8633941003393546321948)))) (node (node (node (node (lf 1409392645) (lf 981870486714236956) (lf 1409392645) (lf 1409392645)) (node (lf 11068532859376786243596) (lf 119853479051350) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1810525) (lf 8191291225207982391364) (lf 1810525) (lf 1810525)) (lf 3326241)) (node (node (lf 1187981) (lf 1144034160575987752) (lf 1187981) (lf 1187981)) (node (lf 1564735) (lf 1103475378200330276) (lf 1564735) (lf 1564735)) (lf 6913024067) (lf 3391835)) (node (node (lf 14698143899) (lf 109964048269376) (lf 14698143899) (lf 14698143899)) (node (lf 180325276262470) (lf 8191264172823892541452) (lf 180325276262470) (lf 180325276262470)) (lf 16040943823) (lf 10469212171)) (node (node (lf 15101075617) (lf 1117002666804543560) (lf 15101075617) (lf 15101075617)) (node (lf 5704933443) (lf 8191102056431446442020) (lf 5704933443) (lf 5704933443)) (lf 1007707) (lf 981901273039798283))) (node (node (node (lf 188423) (lf 864785690750451752) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 1144050653250650198) (lf 7449468967) (lf 7449468967)) (lf 69825498701915) (lf 3178801)) (node (node (lf 12013707411) (lf 9150449846254446313516) (lf 12013707411) (lf 12013707411)) (node (lf 35738356162593) (lf 134702926594110) (lf 35738356162593) (lf 35738356162593)) (lf 1603340847750348836) (lf 3506533)) (node (node (lf 121506840682651) (lf 8265096213702441074752) (lf 121506840682651) (lf 121506840682651)) (node (lf 1777865) (lf 972868788909555732) (lf 1777865) (lf 1777865)) (lf 1941713) (lf 119856096297000)) (node (node (lf 1351717) (lf 15435874390) (lf 1351717) (lf 1351717)) (node (lf 1531274456545771540) (lf 828755801064947750) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 140204310388959) (lf 136347495727111))) (node (node (node (lf 80999653353768227677749252) (lf 13422362664) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215841098488869093392) (lf 1117015860944076896) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1008928926708908190) (lf 3350935)) (node (node (lf 14295474325) (lf 954857684774584364) (lf 14295474325) (lf 14295474325)) (node (lf 5033746499) (lf 130856380227694) (lf 5033746499) (lf 5033746499)) (lf 2040009) (lf 3359091)) (node (node (lf 6375858207) (lf 8634112159970596012096) (lf 6375858207) (lf 6375858207)) (node (lf 7449747535) (lf 999917874599149590) (lf 7449747535) (lf 7449747535)) (lf 2023651) (lf 954868679756480523)) (node (node (lf 6912532515) (lf 15704342628) (lf 6912532515) (lf 6912532515)) (node (lf 123709622493385) (lf 882806693846089776) (lf 123709622493385) (lf 123709622493385)) (lf 3178765) (lf 1144000075715117084))) (node (node (node (lf 1433745) (lf 981901273039798312) (lf 1433745) (lf 1433745)) (node (lf 20669825044) (lf 1103475376589717516) (lf 20669825044) (lf 20669825044)) (lf 123710025113761) (lf 3178833)) (node (node (lf 1777813) (lf 8634058105779951190060) (lf 1777813) (lf 1777813)) (node (lf 116561655931074) (lf 828752500785184780) (lf 116561655931074) (lf 116561655931074)) (lf 1062978719843958954) (lf 3416479)) (node (node (lf 10625756950164884652048) (lf 9150539933640156676168) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 16040845519) (lf 828759099197227040) (lf 16040845519) (lf 16040845519)) (lf 1040503) (lf 704523)) (node (node (lf 15772000427) (lf 8634058127770183745620) (lf 15772000427) (lf 15772000427)) (node (lf 104576584825608357357961242) (lf 999906881764573252) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3277079) (lf 8043681221830785957916))))))
set_option maxRecDepth 524288 in
private def p24101 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17a1a2c05106890c3e021830e83c701040f140eb807e03aa1a1c05106850186025806080cb012c032434780a20d1a2dbc59b0b6d100e2cf840287ff167c1ff45b98b3616e22dec59b0b791b1637886e28d771bc436246998de21a62339c6f10ce5195e37886568d6b1bc435d46778dfe1b9a31ac6ff0c69183637f860c8ba31ba42e845f78dd217da2f4c6f70bd1173637b85cc8cd71bdc33b46698cd619a2328c66b0ca118f6335863c8c5719ac31546158cd61852359c6b50d651a9635a86a48d371ad434d46938d6a1a4a309c6b50c251b3e36e86ce8d8f1b7436346758dba19d235ec6dd0d79175638585d48d931c2c364465f8cbe1b6a356c65f0d591a1e32f86868d571aac36c46218d5618821d4c6d707511aa636b86a88c3b1b5c30e45a78e0e169a37ec7050b4d1b9e37e85a68dcb1c0c2d346df8e02169a2aac6e70aa91a2637285548bab1b7c2aa43a98d120ea2002c5d50009174e2e980048ba3174400245cd8b9a0012652c437194934ce0a78d329a0b167c68245bb8b3616ea640c057190131fe02b8c7e869b01641a6407380a601ca1a7c059069d0d4e02c8352840b015c10243cf8ade0f3a038c05300e10f562b783d487a315bc1e843cd8ade0f321e9c56f07a516662b68598818f0154063412380aa048a633c2eb18cd34d60178c5499ab02ac66a4d33809a02d4093810e9a6312a400d4d2f8c9a18e636e863898c307bc12f447f88fe318233fc67f0711098611b82609a5b14742e54d2b888623ba301c6f70c0534a605e801a9a4f071c61e4d2580fa02042334d238afe30fa690c24f0a610fee017804687ef0fec1fb8c3e8bdf0dc42a340798bde01e266dc09319b5347e0588d1d86e2023a68dccd900c5346623683888bf31b5c2fc417d857e05f2336c6050cd90d4602c8350871719fc1c546f98cda19e637c86789a2f09bc0474cd180f23344075435580b20d523f4c2bf0fd134561b884669a27139c61f4d118b0a30fa1a8c36d06a1343e02c837906a117ce2f9807898a311b462845e98bd201e20ebc1d703c51b8637f86e10aa9343613682d284c70afc1314d0b88da0e2a661c07919860602666c5fd0c0d173e0028079199a173a318c6ab0c6134260d6822a8ce3197c3384cd999b201e22f5c5eb00f1333e03c8ccf021d314603c838b18a217a2683c0a304e5341621083a1087a0ffa681c43d14c107e602781f89a03096c1634cff8d0e197c2f34cfd8dde199267dc24503c916462c88cf98b4e1bb437f86fc99ef1934314c6dd0c5133d663d847099e715cc2c84cf18e1a1a7e37f869e8ddf1bc437745f18be201e2677c391092133b6233837109211a3637f868c99d7066416945bb8afa110c2dd4c45988a169a384c70b0e1232ca674c39d187d339e1b9808e99cb15e46704ce380b20d42670c279196332c42c84cdf805601be029806e8bc31be42f04cc5998a097a61fc5550b4e30fc36f45dd8bba16ea66ec4b91993155466486b68c5b1be43164cdb829e04a403c806119b317a437b85de99af0254107825e8bdb17b403c466f8dd219ba66ac02f18b519062f086f90c81334e02c836d011d17f637485fc99a317f437485ec8c8b01e42f882610baf175c32246098dae1822036c05300d9181637c8604999f1814666c6f90bd5185e30b817e9987330c30b4ccb80fa09ca2fac6f90be9332638586de8c4b175c3124cc78e1a1b2e37f86ca83af189403c85d70be107460e8800b03ad331603c863f19871bdc2f44cc184a232fe0d581e6997b15cc2dc8c399872163a65dc2e3062d0cce01883328bbb1c242ee86fb8df6169a32dc5230b8d176e2ed865a9973161c65bc3e50ada0a2c2cc4cb58aea163a659c573194532c637686498dfe19222ecc6ef0bb219941604caf8b020c341ee4cad8afe16ea330c6610ca71c2c3294cab8a1216ba654c68d0dfe1aba653c179058532960c780df028d328e2cd85ba8c97192c16185d90cc93286384870b0c8d327e13d8c6b8b4e31ac3254c9d83ba0a12371c6e30aa91a3e378868e8d3b1a74385860a9937161c2e34c9988aa321264bc68b192b1c2c34e4c93815a09ca648c5d90cae0a1a647c5550d421bc43714c8d87ba1a2c34bc70b0d2d322e14c829b04ea0812644c6f10c95321e1698c8584e209a40474c83802a005c2564c818376093c1024c7f8496081263ec58f08de31ee37786f10d6131e62bf82a505092fae1cd83bc8603002400b830096332c641078bea98ef06bc0d6829c98eb0ac414c4c4f85d6313a639c05906ea0bac1aa462384be188c37b863e8cbb01f4040845e855708dc13082ab0c7e1bdc32e45ff8dae17fa638c087003531be25f8c6d8b4e1aec635c6f10e0131a60d781b10ad5319e1ba831298cb161c22e4c6386fe023a630c37118bf059422f4c5d86b20e2262dc33d008d31662b685870b31315e04481a298ab02a40234c538672011a628c6f70cfd313e02c83750699313624285ae989311e42d7446180b20b94624445d88c2022c22e433381560ccc0234c4b86de0ca418a4c4986da0d32623c5a705821bf437f8662988b1c042ec864b04f1310e1fe8c418b4e1a7461fc70b0df530f62c884b918771bb435cc6ff0d7130e63758c378e161c22063c0c70245164e2bc8592875f0eb41d7801a83db06cc12581ec986b10842cf843d07420ff2619c1dd03e1) (q (ReplayFast.packedGroup 6 0x192413c4ec98396141c25f45f780c217dc06a4ec78d1a3b163578ec3884e11c2760c26d05ad3afe68d82789d7b399413c4ebb854a1b5c75cc2c11d6f19a438a4eb58862046c0a34eb38c9209ea758c29f19353abe15882d29d5b10c42d74eab861a0bec5fb47058b021c146574ea9881a0d320ebc23503ad3a9e1be83149d4b020403f85c30a6119f61a285170d5619f22f8c03f02ba17c2751c2f30ad53a8604f80469b6f36dc2c94e9f8ad613ce1bc84f305e60d3a74ec6e50d9e13a274dc6ed0d7212da74cc69d02693a5e2998c9a9d2b148c749c58b0b890eb61d683029d23399413d4e8f85f63a3624b84b69d17153472c4e89886a1232743c2fb1bc1381e2138e069ac316b40a48d61028d3a16210843f07f93a0e15282c29d030f8c6f24473887611ca73fc4290b2139f602c80570abe351a73dc583093a30fa32dc58b0cb539e624a8c3e9cef016402a84310831388671084709abb14246ae4e758d1239ce34983bc9ce3117c2e54e6f8a1e16e272fc42d1cbd39b6658827a9cd7014c003805700223942734c05300ae392c1134e678972399635e864c9c9f014c02b826d1c9d397602980551cb9398e064814a9beb37d42d34e61892e12e272fc05900aa114420c4e5d886a06640a44dbf884e1bf436f86931b7d396e1ce83be9ca7016402a842f1ca539661df8e5784f6395632886949ca70eac20d44cd899a15aa728c1d30459393e286822a9c9b1b9435e84b69c97001c00881d29b5f36bc2754d5d80b2015c6ae4e498af23922648cc910e1d391e72382869c930a1c2c78e478bb61bd2722c43f07fd390e0c882d09c83014c02a84351c7f064c0a44af1825a049c5784e3d8d8a1c3a6e1cdc30dbd37b66f683bc997f14742a34afd82562bf20ddc245197d06e60dc81bb0ad538ee2b581bb053938e661a843d0d3e1abc2384c2d8082069c2e64c21815a0b341394b8f984211b45c74b95985a11b45ca4e378146088c0374e358af616e2719c0ad1c63058c0474e2f815a05940474e2d86fa0c62715c50909f11c2638486ea9c53125c61e4c3b9876163a713c4970979389670f808f00aa0a7267cccf90b2533c667883fe9c470fe41a14e218d661bf270fc057049a023a70ec50d00dd334623d81430345333601f8cd082af055c0878ccd01d5386e01e81d28183059c06080ec9bef0dd46fb4e198a9616da70bcc890cc9384e70982d69c2b0a7c6c44e139a3e1242708c4950971383e1cd83be9c0f0e6c7034cdd892a3372706c4430b76382e2388e098d661c4a703c5bb077e1a3c3874e0587d610d42454e03886616ba700c433079937fe12682ba9bfb113c1a74dfb87560f326fcc3e11bc937de17583149beb185409b4df38ada0c1e28685ae85ff0bfc00683069be300f41834def8ca209e26f6c6930df937ae0b9848a9bd310fc6f3c42108e1379621783ab079d378e2818d989bc31a3435c84b70aa60ef2202c4490809377e1d583d29bbb046c0a54ddb854a0a1a6ecc6e50d9e13ba319c6c90c65375e0ff829c9bab37141df4dd38aba16ba6e8c19905a1373e14f82989b9b10c46e44dcb8d1a110c357846e9b93046c20b4dc7887e10026e2c6930de6163a6e1c68f077d3706376858e9b7f1bbc1df854d0b1d36462148d909b7b0eac20a4d1784ce345a6c0c4231b0136ee2938525011e061c1ca848c9b73149c0474db799fa0b0a0c3c197030e023a6dac3e3091136ce06f83ce9b63034409b4daf8d9e1b926d6c29f058536ae0ff84fa9b5304040a34da78b4e15242c74da583fe0a5a6d1c2b11b39368613685469b3f0a7c6cec51d0b8d366e0d682049b3301440278d829b2f1bbc3664d9582e60b4a6c9c5c105313646026804b1b1f05e409a4d8d9a0a362e6c386a09b1305cc1684d878dde163a6c2c371072a023a6c1c49709dd36061ce84029aff014c050808e9afb0b8c19183129af700dc0364d79825a017a6bbc4a709f135d621a814c9ae7015422a808e882310440634d7187d2123a6a6c05f1a9a05fa6b7c0a918a700c46294d6d806e01ba698c5370b5d333e2558d3085df10dc2d742ed85de0bb42b5423b809e08ec6674d6b8a4a17126b4cc7703a5359e1ae85e89acb31ac13e4d638cc20b026b0c03300dd14ae29585c49abf14246aec51d09f9150e2a185ae9ab702341cb4d598a1a08b26abc2af011d347e12381711a3d35560b88d4a9aa70b641874d518a3e023a6a7c17f00c235362f086189a9709546314d4986f60c622fbc5f70bc5351e28484fe9a8b0dec1894d43988230d262dc0ab18b535061cd8d1a86df0dbc1894d3f84f2192433182c08bff03ac2ff85d29a7b0dbc1cb453f8a7e16ba69dc019060534e62b685ae8c2f17a430b45f981aa17e42e94d37806a01b268dc5d50c8d342e015806c997b142c1144cad8cd2169a385c5c304aa0aea383c0a100dd1c1634d86888e0702e40a785df0c06043a380c0a500dd1bfe285822a8def169c33482c28de3050c2d742e785d20b9c2b546e9850a1b9e32986468dc702bc1cb46dd8096346a0ebc04103ad17762cd85dc8db70d746854263846e098a36cc59b19791b5e2cd8cac89e3167427844ed8b3a13b2277c59d09dd13ae2ce84ea89d3167427444058b3e1012200c59f08010ff62cf83fc821f013408740638096018a088c04d0221044e02681128623010c188405f8096) (ReplayFast.packedGroup 6 0x125c2ce8815102e15cc362839b10113f0e2058ec51f823f0c5068a75106603442bf8fc514e634e42168a5d04f6193c3498c8114613f0e4d7840b1d8a3f041a08fd309b2203c4f189dd01a23f0a7e9c40b1d8a3f044f0880f13c63f362b98fc581a239b27e1c1f709e23d1c3664ec585623d842e4840d1d3f158c63a440b83ee3f041a08ec508163a7c79d8fd313653bce32786510d26169c2a883c09d8f3bcc4af4e9f9f9226ba205c56d0b0e3cfc69c85c5051e102c74f4ec583ee0d0476289af1e7626ca762cfc106823f3469c842d03ee3b1c79d881312723cec4e089d71d8a27b2763c1f71d8e25645188a7514ba20cc762c39b02f2110c7e28ec49d8f24d40fb8ec710563f0c410883508861c347074ec781a2274c4de89e302f2110c7638c809f9b07dc7e083411f9a3f4e79d8fd1902603444f58fcf9d1639b27e6c1f71f820d047e4cfc901a2203a7e4cfc913c13f2e5398a311e9e20ca7e4ce8b0b1e1bb44de839b1f893f1e2218e2086eb0bac1ba834e9f8b1a341df80d110263f0e3658d83101d3f062188f5182363d4278ccf190b913efe28186769f7b0e8461f4fbb854a280a7dcc29702d2048a7dbc59d092e140c7dacc6d09713a762ce84970a063a727bccf790b1d3dfe2888f7e9f6715f422485dc9f1720e44b081791f1534a604582ba92931bb434f894898f711c463d858e929f01641e683cf05ca34a24a4c94f186a25227d8c443143d38e651a8e3914a13eb61728fac9f5f1b3435a8e8c9f5b0f941e64fab854a36da7d4c5770b213e9e05580469f4b032413d4fa387361b127d0c1f71e753e7e2bb8a349b07140c6c145b98afe0a942dc41838306023a7cec2f71d193e6e05781489f331a9438985b69f2f345c2a34f958b3a12742ba8ed49f271a4c35f4f91988236026c5cd8b1eed1b7668d827a854f0a9c36e4f8f873a167424e857b09e23e3636286cc99fb0a7c67e858e992f30d464b8c809f170a7c7c4c64b04f53e1e53d8a550b363e027c2c5731e093e0e08682989f0331047bb4f7f88920c346144be78c8e09e25bfcbe316fe11b45f34f7d887e110c4f84f7b9e7625727bccaf70dd93dde1ce8e849eeb0e7474285731b153dce1de83dd063a11ba7b8c4491d753dbe2c38d6a9edb30dc2dd4f6b9ebe35aa7b4c27b1c2e0b1a7b3c2b91ec13d964a58e39128d361e6c382c69e9f0e6c7a74f63801a074a7b0c5c91ebf155c2d74f5d86f2151a7adc26b045d32b665682c49eb30c3426344f1893a14442784ec38b7638247614f5781a232027aac2fb17d53d4e1f384889e9f03447a74cfd99fa329a7a8c4170ab616ba7a7c5771ba9361e6c386649e9b05e46db4ed79dae164a7a5c6cf0e2216e27a4c65104f53d1e644827a9bb316746ec4d979b2e164a7a2c57318793d0e0688e558786395413f4f4182f204ca79fc5870b913cf605e80e49e77167428184971bb137d60688df49e73166c79bc5730b213cd61468ac68cfb0d9433e4d4d812635320b7c16f01d908ee0ac823a9dd302647744d4f8126353a6b9c16b1ae5352e0298d4a9deb142c77a4edf80423b7a770c0411dc13a3e2818e8e9c3b029470e4e0583263812795c09700c133460b28cd09c67091c71941578172055a6bcc01f1af110161d084049b8f10846e346db81361b6a131c09904c53c4e2188f2a9df310bc78941b5836a07a2772c3591df13a8600f8ee49c4f140c7134e0f854a1b5a385c1710e1532062138e0e89eb00ac750441182d61042039c4f5190101c628685091e6601cc040807100de3ca4006835280e714342848f3319c60d3c794800d00e53cce7918f2f00dd3cc6671834f07560b941e94dc999c60d3c1788dc89e5f002c0068205011a0d3a796c5ad0b8a172c2b08293082d3cae08d84189e5316b4793c11b1e4b105c2b4829c87bf16b41ef4f2380fe02041028019069d3c861bf8f1f849e023a6bec37b1af93c7606f83d29e37166c3724f198ac60a5a78bc1cb04390f7e1ef84889e2b06647444f1382363bea6ccc78b0a1a1404025804f0e9a14240e58791043a18cc6cc4f118b5a0f342b085989e1f1ad425c4f0d9b1630d2785c1c50a0e3842122c24503d53c2600a800903a53c1e0d581e89e0b365c2c74b6986fe05c42e1846295fb108c215880a8c43188457e8b689e0710cc1e740b1816202b42474f0192f603444014eff81a2381a77ec2fb10bd352e04f8d4a9a17027c6854efb8756105a61cc57318713be616d83429d4f13447534c7f836631fa3e3c7c70386071c3f147c78f8e072c3eb4ef7886a0c1a77ac1ff04513bce2ba84951d36163a774c12d1dd13bc6211839d077930e661c85b69a9f007c6a741d7834e075a777c5d90b25189631281e29ddb12042d74af382a202646664621825a049c57941cf8c42073a775c15d07b603aa774c20f00bd3b9e13c8e5517d53b96096809300c1353e0968d4e8bef007c04985f69dc714142c84ee1809608d404a85f29dbf083c03146ad889a1ab43004edd8ca209fa76dc30d17b13b662bb858e8e13141c0e5827f1cca12fa33ac70919e5075e0f781d6864319d4190467f8bd219fa76bceb30dd93b562c785d50dd53b4e24b85030971336e0268cda96c7125425b4af78c9209fa2fbc12d0bed2bb65768b6302562bda576c12d024e2bb2768c5730b6d3b3e16f83429d9b15bc2d74ecb8dda))) (q (ReplayFast.packedGroup 6 0x16b47878f28a03715045d14f538b5a3d4a80cc11f0572105c2b085c89ee712548024f6d8b0617525e1c1dd061a2f0a7acc2990b1e0a7c7b686ea8c7b12742888f58843f19a431e8651058e3dcc10f44ed8a0a15cc2c786ed0dea1b2c33482c704ae151c28784ed041233927b9c12d04fd1a6e359869b0d2615f47b95017888617727b9c39b08863dca80ace571901404e1cd8e589d87110c76150119fd2242a807c4970b3a15fc13c864d0c8e1af42ea83b91c4d40360e58ce4a017072c6704f458b1e1bb435c86490777389c1dd827e98d7141c6354d95990a3652543c173058d1f962c385c4826704cc3f28a87136638fc1a0900b135e125c4668f451369402e71f90099d2a26bc24b88cd1362401e0e590058b0630f2762c5830b212a1e09987e51d8a2a1c40983411d8a3fee74a8ffb1c7e203c24b87e1102a3d160e585871e8a09e27fdc80f200a3fec2ba8810a00b38fc2ce86df19123fce7f987e09d8b10c47b58dc8950f1f947628133200a034421589df1f0a049446c827b0396102c328834f0b4e006400b800d03aa039454350058266400a7a2cf450c99400e71f90018b3a10ac6df4fff81a209ea7ecc0d108563f3a7a2c6cf0b8a143c27447e59fb204cc3f28fff136e23344d9841f1e8a34e44da4f45935e072c24b85a51e893ffe793842b102e204c20f8fff1a7220527ffc42b101e15cc7fdc42b0fc2072c24b85a518793f667ec89b31fb204cc7fd4ffd8702143c2a34ffb9ff626dc1a08e3f0b3a1b943678833136213644da4ffb9ec226da7fccfe9135d3fde0e58fb69fbf167479b4fd98fca3c9c7ef8fd910253fd640b883310213f663f28f271fbe3f642ce8fdb0dca1b3c1a08815102e20cc26c88109fb33c9c7ec4ff3901e3fa60e582789fb316747ec4f2788623c9a7efc1331fbe3fa2751c2f11d453f8e46c8f851fc6277a7f8c59d11b627bc4f385051fdf1b9436788329fbf04cc7ef4f5387223d4a7efcdf51fa203442ce8e3f0dca1b3c2d3865106823f144198fdf1fd7278426c89dc9f8b167471f85a70ca23f127e8c59d1c7e1b94367834111ba236c41984d911ad3f167ef89e29ec3167479b8e3f8a063d82205c08d0102102a419c49d0a2213a23f2c133068207dc3f288331c7d3c3e79980591b92046c0a4808d0116322c0c882ba9c7f16944d988cd135e125c6c181cb1e1e1b32419c7e5083e34e42158e3f10663d444094e3f9ea22052419c34103ee04cc79987e5083e109c21588331b061b342c68fc11f8920ee15d8c8a9067203c71f89d28fcb1f944d981f706823cec4d747e5826607dc1a08fd11f823fac7c2883b0fca20cc2cd8fed839631127f5cfc11e993f460998fd11fd33e147f2c0d11fca277a7f3cfdf12353f9646c8fe393da3f860e5859b1ac93f460fb83411fa13f7e0e5827e9fa316740688f3b1ec2327a7c2c9df0a0e23627b3c19f09153d8628288d49c7f046c71f4f4d9e76203a2adc42d1a71102e1398e54826704cc20f8fc108163d847b385af056e156c20b82931fa2394672888071e4b10a44d64e51884e10ac406440b9f8204cc20f8d390682102c7ef8f25136626d449688070b4a10a44d689b71eba157414b89af053e125c7288cf29e4b107c69c85a5084e10ac4068813102e20543f58f5d0ae6157414b880f053e125c2c78e518dda1bd4365866909d20b0428782570a8e08a411583951a6d102e7e08133068207dc20f8d39081626cc4da89b7135e3e146c1440b883e34e42158813102e20542b9880f1e0a360a099c0591f82102c0998d39081a0a6c14e82751ca23c947b7834f001a345c0e982289e4b3f847ef82ba9ca301f4045834f001a01b4728413382663f042058fe11e4a3c64762829f05723f444da892d100e3d344d64f8b82f21bda792c133136604cc4da859d136e26bc2818f369dbb05e47d548399dba1b02099cfc108163f840998f191d8a0a7c15c8fd11e4a3e2c06888390fee164c37686f50c9219a47f14f8b9f9e3e2c5344f259f8204cc7628e950b3a3c947f287f90fea12742ba858f0dda1b841cd87ec9fcb102c7e081331e323c9414f859d1fb6169c33486511fc70b0412b8fc304513f4602c842d1ed6023c68b8395045635fc2464f258b3a03446fa8fdd193d04ce7e081331fa137d60688fce82673f04099859d1fb633e440a41398a0624d2099c59d0816016409c842d1e4a043408f80d11f9e3f742d38df50c2a016c099822b02e612341b68d16827304e44ec80d11fa6276a09cc40b1fbe04e27f0c07f011a099c1a7822b001a01b27efc26d1caa08a4115834f006a00640e94f49854a3e22745c59d19f136fe2d380d11e910b1628189d28273102c7e0813913d6204c74589388273102c7e08dbf102a24ec7ee859d02f2169c06886690c2a3d0409c810d00b60a6c115829f05893f7628189e09b7f16742058fc11b7e3f667ed8cf89b7f3a2c0688dbe9d173a2c12b8fd91f990b1612b82c49fb7140c4074dbf8b3a24d42818dbe9fb306fc1144fd78a223a727eac2c30a1e0a7c2e54e8b81a23a2c6c34fcd81a23a2c7bc4fc3837e09e27aec42d0b5d361e0bc8d869cab0db47ae440b88163f0c4d981f706823cea205cfc303ee3f041a0840b1e76137c40980d110ee25c40e382fb1ca9102e7e1840b1d8a07dc7e083411e7627b44098fcd13d53f4e2b98e6c9f8b) (q (ReplayFast.packedGroup 6 0x7dc79d8fc89f033dbc6714d0f80e20ac468785ca9ecb072c0e3883e9dc70ac42e58f1906f2149c7f18354900f04cc038834119c60d4c0468d6b1ede00642b18571100e14042868205053a04343698ee30b3a1642771c6d30b3a3e444e74c978b3a3fdc33b86ed0b1e236a57ec6fd0cee1a943768d810b1e293a403c0710266338c1bc85cb05620d4c00c800d0682395457e880698db05041164afd9ad6155c2b18081011a09cc36985af0872074c57e88bf9f4208b2403cd6b0562155c2b18f6f0102023474a827304ae16742d7843903a62bf440388be95fb0504111829c917f1b4c14f88bf02e608b414981450192311c4a88947192e252a45fccad1eca2542403cfdd139227741ce8f94835331b4746413380e204cc2868ce306a6023400c820506da16b40d4848d0116067c00b8193043d06a609980710a020d040d489ed0b361b4c4eb8f81139906a603881330352136428083411dc6201c36988bf15fa16743698f8113a93b8e2808ee29eeb06440a64ee38b3a136436989d1073a39ec4f441a980e204cc369850d0a020d040d489ed1eea3b8c4eb4f77852e158c506c1e509ad04ce038813319c60d4c040800d09be011a276c2fb12e104ce506813309da01c41a8900910253dd62cd8d6511fe293452a85071e6d3d866b28a571236167c7a6c5071fd93b8e7ba8f8689db01c4099834113da273427689d69acb108c2138a4489db3dd44f5413382662834038834109da35941a88f8f1e2a38fc26c87c71dc6125c25c86b70d923fd2771c835104a2bf44184d65868238fc36984d91aca3fdc46e88d115fa235a6b2c80713c52bf61ce859d093a15ec7c6883289db04cc2b68a0d00e20d042d7841f19c60d4c046808b06da0de400b8da109da10d410f81f71e9913b62b685af083e0d04671808d01160db41bc8da109b213b440388bf1fce3ddc7eb89d4917f3f5c4e548079392274c4ee843f0af63594386862c89db201c4e8413380e206a41a88a0d02660d046718353011a395400c82051dc622fc20f842315fa123446889cf02e606642768930917f095c7718f61117e3c5440a48bf9c7e167440a84351d1216bc0b9855d052e0a7c656895b1fee22fa099c1a9141a01c40999004a03b125c0e384b882670d04671808d01160db41bc81330b4a108c4e7886f139215cc0e38e288267368480e89cf1fba167437e81331425407679c8fdb2013064c744500580e23b8e771900188462742771c9ef1dc63a2a403cee30b3a201c37e813383ee1a946c0810d02653b8e28189e29acb12741ce859d0dc118b6288857b0b6d16ce1ce8dec835316740388341035218b47718d650a06125c4e78423073a3f9c1fe8e9d0df616cc2ea4fe78a0616746204d65949e108c6b24ee3868215cc7718fe7073a125c2ce8ed49fcf15cc7f3900b11f13f9e2138ff711a13b8e2ce8ee308460e747ba89050a0a1bec64a83fd1fcb11245134ee38ae6167452088fb084e3b8a316c9ef0c5a3f462ce8e3f19f1362e7fb88dc835301c40d483410da6362c4ec8fdd0b3a3e044e74d8b8da6362c7b8c2c51e71362e2b98d8b139229262818f388da7108c21389c6835301c40d4462d8846109c52441a98682338c1ab89ef13b6278c1038503084e167479d86df1d3a3224377823d196a1464369862d03f206a413c4a0d9ee228347e84fe380320812635ca5714ea246c7f3859f18d53f46068842b1fc53e3e2058ce29e9305e47a44f7180e2338c1b683791b422834796c9ed1caa095c49c89cd1ee227026fac10d053536fe7db81c7109e13644254d658b3a297c4888a4f0a0a3e02506c0d10b3a10ac0388a0d1c7e1b7c64486ef0d1e09f41df854d073a163c7e881cb03862262506c07106a6005c671837906da022c046842b024a0d046d0821f03ee3cec5068a1309b2201c4e48f8f13b9284e79d89e0941b0d040928ce306da0de46d08353002e022c046821f03ee16342158f3b024a3f22403cf3b13c5087e091813385760a6a038c1330a0216a42d6850d00e2087c74a8fe5100e23a45068a13142e072c7b94807a01226d210fc071136604cc286901d00e2201c6df813300e226bc6b281cb0a0226d410f892d1e5a37d47924f2d8b3a311210fc49710d6072c280825b043e1b0425c4f298386220a6dfc071026614046b289af136e15cc6df4ec58d9a1ad47084dbf839638a26b2c50d119901c609985ad0b5235947f28dc900e2204c7ec89ea80e304cc6b28dc90b5a16a47f28dbf1d8a205474a80710a02400424b81cb200937262d68f291b920de47965005a00a2042800c5ad204a203a762c50d11b6167402c8e950a1a14043f088d720023b1421388d2a04b046c0a5902381923b5a800c5ad20323ca46dd8f2c9fd7143402c85cb1e320de42938f23011d3f962c38f3f1ede17141a784f305e2105c148856a9b7f10ac2ce81330a0236fa7e2c3911ae13596099850d203a3594409850d0a0210ac7f243c39cae0f0a6fac5ad07d63d9a6b2d0010266143480e8d6506823f146fa880f0396205c2b9880f092e140461e4fc5901e14044088ff50d9a1ad478587cc9beb136440a4d65a00204cc2808fc51bea072c068842b0b3a35926fac42b0b3a0d0437286cf106637d47f54fc58a1a03442158fc4a00304cc286901d0a0240043f05021838e214267dc00b19f5407e22185b6a03b) (ReplayFast.packedGroup 6 0x3f546c38d6b06f2172c14f85711f1e0d047e587f10fde3c343f64fcb8b3a3e34280850d1f9616427eac3df19c601c46c383df06a60b941788ce30116023403883411fc63f542bc8f8e9ef3072c7bc4fd5892e140c00b8fdf1fa93f8e1ef844700e23f8c1a982e505e210dc1e980c91cda15cc4f14f8f886e3e3a7f3c42113913f8e1a982e505e2005c671808b011a16740388341043e07dc7ef8fdb1bb2152c2c84fdf883e24f42b98f8e9fa3072c4234a258aee28927ddc4210fa53e867dd829a888f0f7c0388341024a111c281849719c60d4c046808b1fa2005c0918fd51ad6158c7d0829c9fab087c7ddc1f71bb13e56212842911f2401c5214f7b853e0a6a7b8c6df191217667d283d2888f0f7c0388ce306a60de47ca850d1b0e111c6b585cb1caa15c414f82570bb224d26c3c4331f75111e092808b011a005c10f81f71fa214341a08e5504ae111c2b98f711b0e24d2223c4471ef53f4620f842508523eec4e34f9586a6005c0928ce30116048c00c808d040a38e671c8d6b0ac60a7271cc3530032338c0468205002e022c10f44bd8ace0a5a223ca6102f238e21efc44700e20eac217856f0b5e1434280859d07be278424b84bd0dbe213c0e38474897b01c4223842f0ade16bc28089e107be072c24b842f0756167436f847599121ad413e8f9509790f7e2b7842f0b5e3be47ba83df07c63b12223c44708ea01c47e8856f085e16bc2808fde9fa30eac2178417023e15bc2d78d0f0a1a362c4f14fc9819204da23ac071075610bc20b811f0ade16bc687850d1df211d440b85730b1e1bb43248ff29d8b10bc1d583cd1bca0b9401d8302906720443f081cb106511d603883ab085e105c08f856f0b5e343c2868ef908ea0f7c7628573085e0eac7c782e5060600ec7404f8f87a603247364ec593c63a7680688dc87bf0e441ef4475885211d44ed4d0f85623faa23acc190852234c0e5857308ea3702419cec51065111e03883ab085e105c77c84471a1e3ef47ba4d0f80e23be42238815088e24ec03883ab085e105c7de8f8f088e0d044ec85030b3a343c0bc86771d3a198c7ea4f8f93c2111e7c780711df2111c7e44475885e0eac23a4fcd83862282223c3ab085e105c7de84471f97306480687e088eb1ae43248e271f2a09fa223cc1908520a9e80688d2819f05e42b9858f0dda1bcc37a860d0d6619a47a08d8f08e211d465380cf06ba111c04b82a69f933e3c7e84fbd9f760d3c00c800d07c6253a7ddc36d1b693e5617b80c907a53e3e28680711d9b10bc7664f75902a3d4e21489d89a1f3f742ce86770cc61bf4359817908e227bc2218a331d3a16d41614cc78132075a60cc9d30852203a4b0c93308521faa49ec9db0852205a403c1791d0500f621783ab007a00e41e946cd996604ce0868dce80e304cc03889b284130a94623407192c204cc038820919c60de426c836d146e36847b7859d068226dc49e89b1093a15ec41988070d9a1b141f989aa927b167449e8fef14163fdc47349f18a2220cc6638e34927b28447fb88ec841301c4671808d12c23dbc04582bb06f231cc26c813306823e5420582091ea626dc687893d13fa3eec4f889770a220c3460c4d0f936225947bf89a8841308244aac955135508266d0859d1f1e1b7c7ba8c890d6a09e41048d0e9f2b3dbc2b6850d0b5e395420f82571f1f36842ce892d0dbe311c64482a504f228440e388889eeb3cec6ec849d1415368628189ae9a1f23944218503203925864b08d0f026601c46398ce306a602341b683790032005c00682f3146e08144da857906da0de451b808100de022c04683411f1e16b46d08a0d0ac60a740918dc10c9209ec0648f749f230e8446f4da1946e36827c7c36d06f228dc71f808d0b3a0d046d08a0d0aae16bc20f85909b43163c37686491ff223944768f0511cd28de2868da092c32584099892c92c32584099807119c60de46b585cb0ae20a7c51b89b506da3e342d6848d02e636da51bc59d146e3e3428089ab12aa16427c6ce551eef095c2ec4a378b3a28047ee8a0f141227dc24b84211f7917662ec858e92c304cc4968133136a3e340388a3702660d44639834119c60d4c046837900320bcc4db85731e0a26c44b0841f091a05cc2c786ed0dea1b2c3348d83058607dc14f8f769e0b15cc2818f0510653e3609989ae9f0f0a9469f4f818a0630ec7464a3780e204cc51b89ae9ce70e844fb4a37935625544b0cfb7038e21aa4aac4211359201e4198cc70c5904ce09980711f02201a4a4c1cb04b634fa459c5750aee28da403c1331a1e201c0388ce31ad6158c2ab857106f2172c14f88b306a60064046820506820a7408689eb0b1e1bb434f8d81139922ce67183410a1a16bc72a841f04ae252421a8fcb1166258442d87f7038e3f32459c2c10cca1bbc2c788b3038e34fa4a4c2571ce625844aa89490b1d39ce16086630cca1a7c377858f14d228ec61a8a54900f04cc687880700e23e0257ec2fb1d1a39cc35f480780e2201c1a8813319c60d4c04680191f0e081457e4f6b886a3e3264bc39b14452bf61bc85cb053e35ac2b8856306823dac2d6848d053a05cc0868afd084624c46db89ce95fb38fc2ce8c9715f93dae7b590031ff53dae21a8f6a9f1b048c14e4f87826601c467183531ad6155c2b18807002e022c1a0850d0b5e107c21a8123053a)))) (q (q (ReplayFast.packedGroup 6 0x372e6e58bea829700dc0a54f69919e22f44364f47877e26847104f419bfe01f40b18d609bff0a746ff82989e67005400c83b49b53041c6d4425984ba096403c4f2f81021192639c2b118e529ee2cd859d14f539b61bb834e9b8b03240a34c8b9d1624e2543c58f1cda1bd40648669150e051a4aac11b08620d4c64580c90cd21c1c0a3800b02e61fb41618569053e106c797829a8da71b4c4aa46099b8a3bc2087c10f0c12174a383c1470e0e052a796c59f0b3a2912786c52508bd29762ce8a5c9e0b37bc6454e45873a3912771c275052d3b2e2bc82849d8f109c2118a469d73096c1604e9f948e0e745044637810618da742c0551b7d398e6c582969adb015400887ec994b10dc06f8ca51ada052a71ccce31c030ddc1bc87e49beb0ddc2324dd98fda051c0a5800b032a01ba6dfc2990536015c6c54da780aa015c14d4b8d971a306c2368c1c9b1709d413b801a9b0f063c04f814c98e70a6c14c80570ac631ca6a1ce9f1861343e15882d099fb167c2ce8a5499171bd46d34c738562322c14d8c6b849e171a039c29700e615aa618c2b10b9130a6172834e94d710dc5354c238b3a3ea25dcc1f71be929d60ca82d28bb30e642ec4637811205c4645454d8b720a9475c44ef8842167437d8c950dca1b3c21f8dc71d0a04342a9854d09de17740fb8f7a843718dc33282c1058e0a7c0b98297029a07dc02d821a94d70f943c74a5d8b36167c52b4a3d88623ccc0a549ff9bda12cc61f421d8dbe1b94644863904fa087402d8e62934303240b98146917b070c13c45b38b3e16ca459c6770cc60b1a414c427084227fa205c3e513d50d4e64f83518a9239b20eacecb19e5033e03880cf1052033c671837906da0d440ea850d146e0d4c4f58f6f1e590d4e0678ce306f20db40ea8a370a1a0d444eb83531ad6172c2b8829f1f1a24e21a9c351019e27341a889ed019e338c1bc836d06a228dc49c843f054a19d20eac0cf06a6003400c8c7306a201c41a081d51f0a22cc2058ee3134222f44e6859f1a8627024d0ca4514d2242452e8a6b09b2137c0e58a2914c6265c224830d1771102e7c28ce313ae22f42058f6f14aa2464539859f1fd9102e671835305e2275c45e8f85011a0b9404580590682102c2d682bb07a6322c064810d18d627346e3859b188122ce1a880cf06a63e1400c8ce3011a0bcc00b8379011631cc03880590682268477189d7117a29d40918c8b0fde0a7c4e6859f0df6325461a8a3d116610fc2ee4a75917a0d4c7c282e505e210dc1e980c918d6166c64f49a186a2033c1a9801919c602341028017011601c44d081231c7126867c2835305ca0bc421b83d30192275c45e8f710b3e152447f8f79149922f621089cc8f1f037c1ea40cf80e210bc06783ab1f7a105a067c0711b0e033a382c91b0a0e29d2109c3e51bc9033e0388351019e275c4f58ef9102610bc1d58417023e15bc2d78d0f085215bc21785af0a023ce44f640cf80e23be41a8842f0ade033c18389eb13ae204c74a842f0756105c086870501923cc41e983791ad60bdc2e5857119fa22f2067c35100e2084c4f5842f0756105c77c881313ae081c49c8429021a27b43c780ce84270d4410989ea8e0b1fdc38289388fef3d1c307421380e20d441d5842f1df2105c08689d7042626843fb4213885e0eac20b810d042624e24d0c813042710a410989ec917f399470848bd92b222f42838ec68e0b10a47a043df82f2096c7b442138ae605e479c858f0dda1bd430686691b1e0b1c1098751019d0d4603883df0e0a10cc1f0848906da0d441a783ab05ca3802382c3df00e2362c6398ce306a6020400c800d05ca13646ec85ad083e10dc03681d306da0de426f8f6f06821c144d08341117e3fdc2c683411fae36fa4d0cff7117e2372382c705134236d44ee8511184630a4618831d12d937666c5807107be0d4c1788fac934326545138a5b1efe2902382c59d14a228d453889a114c210f41d0849d0e0936d621f8fb09b1701c41ef8d8789be24f61f28ec490670a942dd44478396071c42443df80e20f7c223882988660d446da444787be0d4c67188291ad6158c74a844714260bc4038856f068220cc21b85af0a0214342ce86df0df6322464a893d092e404463f8c351b0e23da63fcfe9120124f6527893d14bd20ce1a98ce31426005c045834102460a740fb8fdd18fd20a61ef835305ca0bc40388833105131fe79d8dd9093a29ba509c9cf08422762414c3df19c60de41b68c7f146e0d4c00b808b011a111c1a08829043e07dc5094c7f87be01c463f835305e20b944194d87839611d263fc3df088e0d4c00b8ce30116048c414801905e60de463983410fde3fc2427c1cb038e213a417c449087e28aa414c829148e10944174829884210a4414493d986a28ca419c4371e391fbe3f6856309ae283463f825105351fb614e8299049a0812223c3df00e2111c671836d06f228dc3f78ee30fd91fbe219819f09191fb61a98ce306da0de417282f10fda10dc1e980c9146e38fc3f7859d193d1fbe7e989db084227423f6cce306da0de451b83530032023410282f3002e022c639834102460a742b18a0d0fda0db41bc8a371c7e16741a087ef1fee362c7db8f050fe3071c42547ef8dbe1bbc679858f0aea29c23f6ce3f183224f424b8f951065111e1ef8071088e338c1a982f105ca) (q (ReplayFast.packedGroup 6 0x139e48d870520410fde1dd89b7084e046c14e81f70862167428186df1e761a3c1a0841b1e260e6421d8f4686eb0eec2058a7b12aa29dc52f8911141e29cc213850507ee15a42b382750afe19dc3868375149e0e742778d1309d50dd62bf8a73023610c46e6841b087618b42db8a6f0a1e0dd43f743f792aa102c1dd8a7b14ee297c5078a731222141421386770e1a2a1c52784ef09d6139c1fb8a32950f046c14c829f0b7628ca518d00f18892556205895513b1256e2bf86c492ab102c2518fa2928f0eec252c5691ff1128e2838503123111060e58fe90afe401c32385d508760e646e643bb8776274c22083bb094631cc08d8a4d1f1e12923dfc525203912967f98cf8894711041dd89af084e128c487859d11e63e3c7d444a388820eec4d784270946129452684271f1e33e2252c11b0862129451885770b261bb4543864904f208444aa44a58b3a141467c44a3884e25642ce85051f52251a220c3bb0816297c4888a0f14e6109c2ce8505088231cc086811b149e31046828a328883102c52f891114e6109c2208a4f073a128c2ce85051cf6196c53744a392b614142ce8ce88883167421385050cee198c37e86b30d261b7c4ad87c10f7e046c2188a330736320480480c901a6033425184a5028e17440b982c308e20b1c15082a3088209742f64ce9853e311c12d88ac991733fc1c24a29884e33e2510c09d070d28262839020940f19ac2ef49099f5e400a1ddca07077631cc08d8a211e5a28242bc8909145228742818497084633a2484c3bb144231cc08d8a0714120e6c7968ed5092e24246b28a2b8a0e33e2504cf2d081629a45158e9f1d8e3e3c24b8d10940f0eec639811b14423cb42058a071412238c4f989f9092e15e41d08cf094430eec639811b1bde109c6458d8d204a23d451085072053167c67c50258b3a140c67c4ed58af23b526c6c42718e6046c08685771b1a4094283850311fd409661188ff2043072c7824fd786ca0d0a645cdef084e0eec639811b021a102c67e8f8f19163fb447b4c8b884e0e6c485ccfd1a22125c7eb8a548777322c20590210776409c2ce8503204a242a813d00d121140962d18579092e3d140e588f107363b52485c6df1f5232247f488f08777102c534890b1456072c1cd84970a0616742c283bb187d40865038a0911c627cc8108497039615dc61e4c8b9f1e322c6f78427204a409c7f7cf0503963fbc67c5027884e2552812c40b1f4727ac2058def084e167424b86df191209e40e58fa311ed322e7c78def204a109c6455025881624ea6f7c40b136a15e42c786f5119a072c6f750218a0e140c474421983ee086280ec527190a29d40474f9d85f625aa6a0c4971a8130ce360862b18653e4e7c98e268a6731cc7fc440b8816274c205853313ad3c8e14f89489d7f01e4354844c99e3072c75f43bb892e16741cd85d50d6e191c1dd49498afa0e842248cf1194514ce299840b12923e7424b859d039609e432389c71e4626ea7cec4970a06167447c88f1074216142ea86b71f393fee2c28ebe9f7b3cfc7b4845e9293102c2ce84970a662524281901d1ff6137c7de86e505f61af40e58e26a03b23e44788423073a34427fdc423039628746a0c2790b0a35024a4c9f913e625241d08d1b8b0a346a791c3a10b0a17524a4cfe911c514ce08d853318e63c8a299cffb081610c42b685af0a66326c14f887111a6252449950178396408223ad009073211d27e8c1c71fa108760e5821c977310dc5dc5011887a2712804c5850d89280e213842114053e8e2c28fa29e4715b408d84311ff216bc2b48299053a3c8c0c8854105ad390e08681469c33382c6514bb9996e158480245bd8516390a1fbc4210df632542be83f71a0913ae21f867709d61c3470c44eb887e108433b86fb0e1a325436485bd1c8a13ac14f8bb89a5710fc69550079c1e32866508278a00b037c1f283ce9e973d2c801c49709d539860e38e609ff7046c7fc85691e1f0a7478786371bfd38ee71d87ec80e301c420c4f0f8862046c78784189ff310c408d8dcd083618dc6fa4ff5942227d42be9016835316740d44ff3884e10844fd4ff185f63bc27f7c59f0b3a23fa7efc1cb1cc33af47304a4d8b3e16745264fd7988234127d6c1dd09913da664d837f1e7d37b61bb845e927b13b46f6440b881624f44ef4ee7838622aa49ec40b1dce137c49e841f1fce3f7c4d7493d8b3a3e3c7b4440b9dce137c2c68fad0842102c7d6841f1dce137c7c784971fae046c49e8f8f119a3fae0e58fe39cce09e27ebc4210da623440e58fd704f13f7e08d893d875624f420d4fd78c9a1af47ce4fad9dce137c7c7858d1f5a3f5c205c9b3139a10dc08d83ab0836102c7624fd78b3e1b7c6448fe911b13f5622c8fd38836037c7984fad9dce3e3c2ce86df19121ad47ce8fe911993e767ce8a6a9b5b10ec6d68f3e9dcf137c77389df1dce3e3c7d64fcb8386219a7d6c59d084e3da646a8fad0dbd3b9e2138f8f1ed213b446c81cb1dce27027b4c4271f7a0bec2ce86df1bda32241cd8f689f7b16747d8c6df19123fa44604fad90e6322445e4f95874234427c7ce3f1f0906e63f6829d002a00641da81b89e4710c408d82af059616bc6b080811e4611947894f8d8aee36327bfc08b072d3dee046824f1ce13de62c585c69d63143c7584f7186ee338a7b7cc9507fd) (ReplayFast.packedGroup 6 0xbec4b983e919dd114e72e8199086a046c6e68453089e358448083951279128e15882d30a6e171a205c071086a15742d784a30ad2102c53d883b11ee1efc4f58497139e0e742aa8d231239155624b89ef0aaa24ea3dfcfed11d5102e03888ff19fa1efc4f584970816236c1ce849708ea270a205ca230736102a3dfccfd13ee23ac50b8a0107421efa29fc071086a064c1f5855d0a7e124241dc56900e210d408d8dcd0836114c02c883b00fe064c6b048ff88a23732344c70f0b7116ce7c98ef08aab072c2bf8c451fd2401c32883f30aa906e658c8bb4821f06e47c785b3021e246447f89eb00e2066453d8435092e27bc47b89cf13860bf4224857d0d1124f66d4849091ff01c40dc8f8f0b66043c0cc8435023623fa48cc1b90b6626d2485c071033210d447fc7ed053a37640a4800b1c6e1c0416b81010921043e0878441139e29ec4f788ff1385110608d8f0e821f29ec4fb8a1b088223dc0878a008883285c24b8a1b128623ac53d84408b6701c42d981991216045408d84351c0a0fac676490b80e2066421a8d391ada0a646b082af01020a2c48045b39f1e242c08d8a5d0b6627344d989ed11fe27022d9c90b02363e3c48c893d1352108c2d982fb09be259a49ec90b0236297449e88ff0742125c23a88cc927b0e84485811b136e400426f8afd12e9246603884351a7226ac0e884df05fe0fdc468893110de3f4412d901a921701c421a8d391e820a6231bc1150c6d1bee7b786fa8d134024350868907fe1a4c0868dc5077d23fe211810e8fdf295c2118a188373086c0dc87ef11ef273c21189b48fdf1d4c6b680710b0e10d425283bb08aa36140c383eb09211efe24b84748ea70ae408a82988a670bec4b944a5856e149c2e3440b9a3631fa1bac4550b9506e67c781b90b0e236c10d858719fa162c4f386e50d7a3c2c43c41b983720dd446d840b03710dd62cf8f8f09be102c1ba84a5127a23a2252c3750b3e125c25288cf0b0a27fc6a044a59a22237a205c59f1f1e3fb20dcc21b139e086c2b681b9022a01c421a8d391ada0eec22a840b1d2e14fc15b849b830e1242205c3eb00e10fde17d8968877710d46dd85c486eb0e747c842fd873a39ca10ec2b718d60a5a10dc071086a11447898dc91ea1043e224890a80e301c44e9840b00e2043c539890f1dce3392087c21d043615a408780710a663f9a10ece3f05f9086e10e807104361fbc7f3421b80e20eec0acc427135d043e087807102b2086c2528e3f06e9086e0ac810f00e208742d2841f08420fdc3f7894b14a223ec2b9858f0dde037c10d825b11310fde21380711fe628444fa811b0ae63d6210ec159021e01c41dd87ef05fa141448988f311f634ac2b9821c87770564087859d00e20eec1fb850511ca244c47988fb073615cc69588ee87ef164479c8f9e877701c40ac811b08620a6414f83bb0a0a239448988f31c0e268476143bb82360a6414f81591ff20e6414e843100e2167437e8ff50d260efc0648147147a05cc47b8f1286eb3f9c74541599c7e01c40ac8fe705fb043c038859d1f5226f20acc3bb086e0eac0ac410f80e2102c4f04071881601c4087902714d10a9e1588c730b8e04543df410f94060a9c038c10f07ee01c417e8375093610843a8d00d11fd126e03883f7021e0bf41ba8f851fdd0dd621b85690236373420d8377204628aa17ec3f70816128c48c82fd14f60dd4252807085fb0fdc205891909460bf467e837594aa10847f642fd821e10dc038856902b3046c7ea8dcc821f0dd41fb83bb0af204940ac894714ba29dc47f891b0ea61d44474839d087e3b542c7849909361bb4375868d0d3e30dc77883bf1c8a32cc17e80cd021d29de52e8f4c928f251c0384159884e402c474410f82b2043a537c5731493349c4214901990a0b5a277c4ef11d90fde5248a030a060fdc4804a5f853e3922524c071128e15a408d8ff91b9a11642188fd28a67046c2994a039406102c46d4a0380e215a41ba81cb140528ae21b8f30940710dc13c864d0d7a389c17b8f1c80e301c44eb8a0300e2140c24b8a2b11e215dc693884894574034501c07108162762485c3a10dfa3ecc352829f1f060ffa47ac1cb1e8920a6211839d08921b3210ec3a111dd01c64148071043a10842cf8a0911ea3e147d4461f8d0e187a477c58f0d9b1bb4375869f186e1b341ff482980e2087428183f7884240a2038c21d121608741fb80710b36280c4148a2b11fd238647088ef14770e6c76a4a038a0615cc24b8d271492109c43f4071843a0fdc08d829907763fe414f839900e2280c2cd8a3280e30a7c1dd8ff90732166c0388427136628ce24b8ed4940723d44aac4430ce901c62838431023615cc2ee843b00e1242e3f78901a01a234247bc43b1c4111d60e58ffa843b11d420588f7021a087247bc4210b3e0fc4251890b11ee2402485c4a30aa6125c4858a3a920310842cf8900843b102c23a84210b3e0dd421b84a3053a07dc10e849712aa23de0e58f9511ed0876251821d12312556210859f081624062518c4488eb0dd420584a30fde33f44808a551446072c24b843708ea284c36f47ef82360a642b783ab1df23fe42e08e3a8e0b14042d745b78a0638a2277c903073a3b52275c5030e090fde1ba83bb07ee29742758f610a0628a2275ca0311da3fdc50c43f786ea0eec4db842707ee))) (q (q (ReplayFast.packedGroup 6 0x48a5b0c5ad045528f60158a3c966f30ec7474a0397d60e6c6464643894e280a311c20f012a188a12fc64304bd2cce21b83d29663146c6bb4b1380ae093c5894af594d21722575ceb71d052b8e571812b024e2bd2571caeb025a2d823e1c7c315c52cbe006804696572b945978129166d2ca6594812916611f0e599812916551d5e3e181cb0ead37661f8812285d30ba41814c2986da30a23f7c4330fdd372e0048dca95d3013c0268ae89b97005c181424b866612420f2c7d503ba20b20d9c1b304960792144c03f00820a226e4c50d045137162fe85d1074603aa670c42d08a2105a129c25303d5152e670854b1fc536ee21e8de685e7159420b841b05e639b26dcce3d194536ce1bb834c9b57395428f84f89b271b1c3884ce985360b4c0b08b128973125c35e86cf19d212e2373c57f0dcd32462bf8c910dad363610081fb00e1361e0558d1d82e234726bcc0a7092135b619d80ab08fb11f43a84d618a3a13ea6abc42f1df5352e1f28c589a8310c469c4d2b894e337a691ceb30e19346e2b185610236364c6e64d1382360a625eec4371b652d7e5ee828116bd344627b834e9a0b0c1c0384cf187360f72677c5b90aaa31e2676c5030d721b2c7088ce9996606fc0fb822899cf337c0ff84bc99bf142c6d54cd1803e3ba2501c5091405086e281821a88a710c42294ccb886e4012659c503200532962158f249943140c7464c9982e2352a64bc0951dbd31fe0508cd098e3024c6bc411988620462635c42f1bf531060a880ea974f139c038426b88de3824651426584d60994047448d885a123258cc5870b8a095479f4b13815e339a10ec5c7049e087414d80c502452a1e1f18f0294ef14946dc4a6f88aa35aa124c2cf049238ba534c2b50566023a532c1a105a529761f18f66891b11442464a5782f210a42384a5580d23d6a524c4271b95291e041808505763a1251ec09f00dd28ae0cc8d74944b10ec2454a2392ca109c4b54a178036045c6df4a118a4213ea504c43b1bd60b0a501c51b09f528062da8ba693ff015402b829c93f326d421389d893ef05c414c49f382e605124d0c427125913a603d808504e5046608c84e8928f119420c490b811a242a49ec07d1efd247614f86d892372ebc589820f17c924660448cca92170204139490380463caa31bc07f011a18da075c0b301d52406136822e91ff0bc41a648f7905e288c2218a468c97192c13c42f98ad2159c17c453184aa14c247ac57f1bb520ee051883a8a6f10c41d981190a6e39b420d4537886214dc20b834f023231c2477c2fd192e2802373c2790dce376a470c5731c8e33ca468c1c303e120ee3c785468fdf0f8c2484701806e1c023c7c07f010214c23a8c371072d1c1612981e68c133df43044637872e151a304c9f3089227e22d9c443087e222a2aac6570e1d14fe21a8d388307063c0c145378862105229acca10b7113be0ee8c7889d722940ee8a6489d30ecc20b44e7886a16ba251c2a50db1126e1568d56888301a4135822a83ab0e7421186fa8277072c0ea410f821e01c421a8441027615a46d944538236106a09dc13b021e01c42298441032601c421a848b092218dc1c7846688a701c41d5811b0fda006421a8ef91bfa106a1e3c07f00fa0aea09dc10f0ade01c421a85af088204ec1e385690ac609d41e784a50b8e081429a845305350f1e03884350ade16bc09d83c70ac236ca1e3cd6d00e210d425285c90b8e115429a849a827701c421a813b0ad20a4465283cc82770ae415b8071086a15bc6b683c7079e128c09d848b1b0a1242251c2b9056e01c421a8e3b0b820a9c24443c7894601c421a83c70326361c66f814c894701c421a878e88a704ec24841878912124422a8186888301c41f1810e85f30bd46c542a7871e0e54712421b892e13a2087c21b054e114c52e844100e2043c21a85790b661d4421184e71e2a10ec251855d0e0a14dc1ce84230b1e30e437686eb0d3e37843708c3707fa0be424a8cb3048219f2273c39109da1822251c5790ea2108c1ce88ef09cd114e038843509d615a42ae84530b5d0a9e0388199086a0a9c2ae8563094616ba220c4970b3a01c410d8199021e10d427785690aba158c2d784a308a61102277c4970b3a086c08784eb054e110680684ef088214fc1ce84970b3a3b5229fc4970b3a2382220c573092e140c52442a780e239742208557054d13ae08d890a888301c472e8199086a1d4c15882d30a86326478a421b89d6086c08784411f0a1d447f78423136513ae2aa85030b3a086c087844119ca072c47b88d0888301c421a855d0b5e15a447f883a8437043c10d853f1366110427587ef084627323f7cf8f1e7113ae27587ef0a6d14fe10d810f0a0614fc22088f51202108c79c88dc9203140c48185731e723f447a248f5821e14fc47a8423141123d6087821b0a7e1104281859d120215cc47a8f369203140c0e58f05144a3d1229fc4970a06086c087853f14de23b2474c2470575086e087821b0aaa23a43a8859f08460e746728ed5096233e2474c21b0b3a140c47488f7884633e2474c4970b3a403447047bf8c923fa22d9d00d11d11556466853fa01a043a29bd0211235102e15282c0821f01c421a810f0ad215742b1853f0b5e102c0cc84a314f626d422988f713d606644e7839d092e14dc2d98e75039615fc48e4537886a) (ReplayFast.packedGroup 6 0xde466f4fe5806a074a7efc3950a8d1bfe0ff86fe9a230de46884f2180ae3c827eac96f13620bec4ee4fd3892a071c25d4fcd9fca29824c3c43f087a261a7d9c4a9095603627d7c2b1052d3eb60678dbc9f47166c62240d781ae05127cfc9b5085620527c9c9e10a0e236a7c8c51d0b89335e2bd843f1945198633082c297df011c05480ab17dd190664b864119ad3e2e05383fa9f132ebc5f281ef17a13e16146810a9a47348c7074f8380a6089a512c173144927b628189ec9eff05e47bdc0d11f1117de05985f69edf372c1e940c381862cba7b5c7131c1d3d9e47b8a5881b30364070801a9d0b053c7424c29885e30a2798c0af1e613d862be901e94430d7c5104dab8a1236aa29bc0150a6d256e2cd895a9e8f02247a34db1885636c26c7c4291b1d3b3e1b08ece9e6f156479b4c5186b63142570c0a915c11e2672e87889eb709b46e44d618a123582523c013148d240628689009b7b10bc6de4b318a122cc2574c04b15d13d660528d7a9463166c518421d856e08727a5c5031e952bf62138afc9453167c5144537801214da7a8c5051fbd3c5e2838f169e8f0acc7bd4f1f885a3daa523c007148d242628189089327116c80c46ad9302264c221898889ff1ab4075437d89f213fc1be8f1e9e8b07440e981ad16c13d0e0508d7a8c13104c3044e8581263a127a0c03705ca0c0a79bc55f0ace28ca128c25103d53c4e789822e84d7110c1354d058862341272dc50d05dd390e2218e1299eb33d476c4d6b88b235aa34dc4270d35384e0bc8aea9ba310d47098dd097bb0f8c5ee43ff873a396c1ff80c91c85382621a8e08985331ac6148dbc9e6b12544684f3186e60952796c5cb0a7a0b4a52ec43314b93cae2b78e028c4707bc3114f25890e1b8a0dec2030379198633082849e3b071c6224f1383a2074c2868d08999f333c6a34efd866e0bfa711c1710b86388c0a4837f0236119a711c431086a2da26fac4d304a514be2c584550a5e17126f6cded10e50bb617683129bdb3bf44354dc188563d0a6b2c3631c4535460a48033028d34be36f854f096d30e66908531052d29162858d38817b02f40914a3385da0c5a49fc8f714d924760e386cd04fd23e622e88f182e2196a471c50b03fe08b2446c503139920a628d8d2a8a4314846a846cd9cca12ea33ec433092118260b58dec88a709b416742e98a120ba427c43dd94de35e40474217842e34bc13c42a9898215842b185711e261b3430482a90b16114c4e342a9840e01c427183a1089233cc33a8c390dda1bac14f82a90d3e1a5c14c83dd021a101416f867c8c13234c30484370aae0c1a366c6090ae2155c2c786ed0c921b3447888bd11191b3621b83068c133c4c67985630ac226ec304858b08a628144148a408c1315c46e0858b1e261efc30489bb11c63c4c2b1839b19e6247447c844908461b3248ec39b1e26166c2b1891d127e11245198a44927f33cc1cd859b0ae2158c37084971aca1b3452248e38b1637d2304c8e31bea182433a829f054a24fc0c88d0c9beb158c2b08452923b34ac0ff850f123a0a5a229cdcd1bea114a789c58b13b53c3e2868ecc9beb27dc6fa446582e21192718c50b03fe13fa0eac59f03a9095612a8e309d4f02647534d678136359a194c0ab06513a9e11c85ec85c70b8c7534ee98b863492773c5c50abe13e2572c15515c90c46262831099f70cb46334c51863a354a625c4d905190c9e1938c66965f05b4076432986522cbc6254181857e0602572c35d18a10d3e0a982370bd1093e127837909ee0d3c6718019081a0c1c1024ae199f6011a178c37705e1133e572810915c1133626784cc9d4f0c947534eb980d20532548ceb91c2e22f22f7c08f14ee17bc6b549438a0e23723fcc94301a21fe21c3c3871522040c0848a9c95230e1c54d8105158d0e1e136838701fe3b9a1c3c54504da15b41468a8b040e3ba45408ac5070e2a4407b8ee6870f31c42f38687025a007c049856d051a15bc0a88d4d08d23b9c1f7832d06362b0c1ad83869dd309b4137802b1dd13c0e19f8ac69df700cc0724ef980760392774c047067e3b9e2b68f349dbf33fc1c34ed18ade0bfa763c29d02d20a5a761c18b091d3ade0c5848a928f118c4a3808e9d673d9442b4e9f81523a2e0188046965710ac4d846218c422caa3c4ce4f13fe01c42b38e8a8f0b1e2421087849ab3014c02b8d5895d72bac7074947810e020c02c8055128d3a5e2148f8a95db0e841ff47c395da1f0a746cb4905022e6a745c05900ae351a742c12902fd39ee0098007060539862818e609ce7088c123829d02d2023a736c5a50a9539562148427103139360ff8ef51c9308b4051806c8197032c13d4e47885219da722c25509f538fe2ae89fe9c7b20d40e387de920b111c7e689049c77071c3ee4e29825a1f1a713c02f03a606b40e885a909ea34d41154e21946e01c2704c1990915332666484b683c708d40f14e078bc23a826fec97901a220026fdc4951c9928462ac85a9142106a628181a89af30e546bc4def81a21f5267bc679068523462c18fac86ab33dc468416182ca05846a1424985623da479f8c9b0492343a177c56f05dd0bc6178840f06a937ae0fe829c9a77002c69d454b838e152a6f3c37f06ee35da4fbc16b13ed37862d681489a3f1f9468f8c9a9bb710fc7684c8d87c60f5261dc42d086a)) (q (ReplayFast.packedGroup 6 0x29bc0478fcf01923ae42958fa90a65154621a8ef71956043a1ddc43508a2346c4c983ba8847108c4b4454f89b214ac46086df0d6a25bc7858ded16c514ce81088c289af319c26b452b8a0e2302294c50312e112f621587fa881f3ea44c243bd838e12547b68be686cb12d467243538a0e140c465435194de36147cb434781460522139cd5f0dc635820bac509094e2cc46f38c4f069a0064506415b8ac223fc207852a807b00f42cd8974822f07fc25e8e30807b16742df8175007a056c2b68347125625f408b8f3f087611444cb8d0504e6201208bc59d0b7e0d1c495829f022e265c0ba815b0ada3414402803d1efe25f208bc15b0b0e05d422883f70b3a0d1c3bc815b0b0e05d42168116868f056c2c3803d02ea16fc28e85091a8236741fb87e5053e10ec1a3835112421ff44bd886102f2071c32543518ff609cc48f4347868e25e2139c5a30aa2034413943478b4616844ca88011f3a37f47798ffe82b716740ad89a5007a25f42d185510b261bb434683bd133a1674276415b807a0d4c1f7815b01920bfc5688351062325fc299899e82b70d4c01e81750b3a167c29482ff02b6101c1f78ad715a20b6c28e8b311abe2b7c6a481ed06ca2b5455a83470df20c420adc5291d2600f40ba82ff0b5a0d4c2cf851d0b8a3b9c1f7855f1bee10345478ad115ba2b7c6b08ad5152e0dac0f682d9016a056c55a83110cda044a294c353007a0fbc53e8caa87a7155c655435382ea0ba6216851d0a123d7c1fb403d82ea0eac217835307a600f41818175075610bc1a983d30a5200f4172851d05d100f60ba83531bca0f944b98175075610bc1a983d3006e14a401e88e30b4616842a78771918e3f2c782454f82ea0d4c1d5842f07a60bdc2d0854f1d36164a3b7cca714ae19fe14f843b1a5914a61a981751bca0f942ce899d134a05d4217856f0b461684183902111950d4e0ba842f075603241a983e5079a0bdc29485a30b3a168413d864d19121af4697899c8a53161c1f2842f0756394c2b78fb31d8a15ac3b7841a87c3161c21783e10a51152621783ab08a20f8c67085291b7a12244a7855f0a9230a21a9c0c90cfe0d4a3b7c2911b3919fe0ba842f0ade32aa2a4c2031ac10d4e2d1859d0b420d4c4d2452988a2397c79883f688e714a469543f788a21712139c3bf1952295a0bac59f0b3a263c284827302ea26242df89250b461dbc33286b10cfe095c2a3838107ee0a7c15f84731a590fde3b786650b3e16744c7850904e605d44c485bf124a0b0c0bc87ff05de0fdc64d83ef15990fde2cf859d131e1424177897704e61dbc332867f04ae151c1c08175131216fc49285a30a920adc15c83f71322375463e80c908761714773855f19a613ec05289f287ef167c15b859d131e1424177897709b2262c43181eb131a0bfc1fb81dd15591dbe2cf82730a921bbc32b858f1322326c26c829f10c632744c6467f8b3e16744c7850904e605d42df892505820a7c1b4cd9d1a5a158c2af82990c1213e2139c59f0b3a14744c741758b3e16744c7851d18f6158c2cf859d131e05d415b8201052d05d6139859f0ee6321c2e58457011e024463d858b063216744c7855f131a155c23485bf124a1dc43b7850909ce35846c28fdf0ffe07b4717886303ba2adc5578a9915562ac41b48175048219fa643c2730b3e16744c78c7b0b7e24942c389910ee6152414f82b9011e0e542848f770a8d09ce2cf859d131e31ec2af8cdf0b7e02041398daa98f7167c2ce898f0a5a31ec22a852a8a5b0adc29685c698f7167c63d89910b7e24942ce898f0ee6152428e85091b3a1364431829f0572263404781dd1fbe0a1412b8d6298f7167c2df89250b3a263c3b985490a3a14246ce829f0572023c7bb8fde8dc712a46d945bf8b3a167c1588f190b7e11444c78d9d1e3216fc228859f0b3a263c22a84570562369c2b18faf0402023c0d08c868b7f167c371859d131e3c6463d85630abe16fc63a86091c5531ee2cf86e30b3a368c4c746e39e320ac46d3845908b631ec642851d0a120b4c371854698f73c6422d845908760ac46d385a30b3a15244cb9019134a365463d50198562369c807c28b04913c661588f191a86047c15885cb1b4e29dc138819b05a53c662ce859f1a5a263a127cc310aae158415885cb1e32350c216824f08293c9e28585ae822f0fac79840d7822e035a6e6cf271b9a07f41d949f3853e0a4c4f982c29d2714a47494c438b3e310a6eac5490aa23752805c19f05a1401621d8e08a0070e6c0688e58a003034480a4ffb96f22ec42368bac9ff332ac0384ff7856234326efc42d195504462178dde817302e4088430f86b60c3a7fac3f1069904461f881109fe707745ce43ff88460ffa2c4c5890b31374e5d58b9b098a2eca60ec43309112d6660e8b588297080c14e403b8076052a67fc50b1ba6375a60fc3ab018d2e9614a856a966b2e842cb8ba4960f10dc1ea4afb814e041474583d4813b0274095812916690276267812715f5025604a8b11013a2c1a04ac095012e2f8a5c7cb8f183d2bbe025805115dd103e207837711fd14661af82390a31018e1ac838519fe018a60ecc1d07b6305a06cc0d907a13fb62b583b387663fb27f7c193086a051a7f6c3b10035119e2e384668c8b0afc3224b4f807e010c5a74fe7805e074a798c5c909163cc424443799c62) (ReplayFast.packedGroup 6 0x24d4747891e875314dc2bc90230b1a03042e9858f0dda1ae432483a88ba724b41d6c193086a05340358bdd07c60eb458340c1886a064c1f48f850182051a29bc9330a6e15e449a859d0a0626144964537926a10dc40043f5838e09e21dcc24503d6094c31b43a98752215c45e88ba87533d9476942dd8a06164c375859d0af20ee42c8423d9fd2086e0148de3092e16742bc827b03823b5414482dd016e00142e9863107520fd410d8d83047a07e2282c5051c8d12ce67c841f19ca0bdc25985d8823b003c08e4017802e14da4cac04d15dd264605d8dc48c4708d4311498f8b3a36ba4c6c59b1b71262e6d38ce89313140c5184985884e16424c1c0531ce50876044821c869f02641a7498182aa359a4bfc50b1c9925f62818afc92f7369c73148018b261bb432486b90b3a125c4008ca092f3143479543b9892e3e041dc85d492ef1fcc212894a92eb0ae415b8e2492d710c475a8ddd02e601ac238843b1b991dc63b8886a916b22d440749658f9a1094437494f96562042434c59b10d120161cd880485570afc15547fb9b6a1fea495c039028924a62b489f68443345c1108ec6823b005c0048e631b7e07ec08e808e924f033c20c4921924226ba3b9c5c30ee505660ac89d2924b24b421587ea924721c421487cc924310ac40745499caa152450248ff84da1b8a432c8650451232621580d10785231e5348530918b0284115407382d601ca45ac425139122ce0e18ce49157191c3298c789103143476382290456157477b8d3690d3167445a4867884a272a432cd370455218e21e8a6690a7020404581a2900b03446e148038a0627923feca2f14b6320450547fb9f9a29023e5c10b005a3e9a33ec3e3033e19f23bccdef11011dde2b284148ee3109c438473780fa3cba384c7c708522412380c38d0726023a377c2291fca08aa336c387123114a6294896c8bbb16b424842558ae6108421f8c7c833b067412a454f88563d3a06dc0db0035152672a842b105514ce2ce88aa89af1bdc51285dc8973140c25c440f8d5a10fc224898287c303844ba43df887e2baa1eec1991cba374470443bba00a19d21a9c4d71aed03861dd80e119720d4a1bac22b18d23f921a9c0e107760d4c2b7842f060e0f842ba83ab07ca379406488c10e12249c433880307be26521a9c0e107760dd41ee85750a66103c1a9866d0a9e10a401e8fb0881f0dd41dd83dd0aea0384299803d124e231c4338549100626544ce825b02f2141445943dd81c20eec1f2858708660f746ae87770ef2398439b437581c20eec26c856f007a143472d83071e56107c207853312da0dd4491892510a60da449443758a1a136401e854f0cda3a5c372829f1936143c29d84b906ea268a336c8651cc2265a2a7c7cb1cc22012299c5090a9d0dd629484950a663f8a1b4c3a10779093e28e850906d103864b980e10776103c158865b0cda093c1ba85750ff600f436f86ef196a1c021bac0e1077619b412785750ff6103c3b8424f8562369c2b78433049e32ac63987fd06ea33ac0638123017a3dba3fec2b108ae05842e58d3105a519b61dd856f060e107c207866c8e0300f47a688c881c325cc070891e8aeb396c38043dd929e0f72070c40f01c114ae295896c881f14041dd8f2b12da14ac2df852881c3038420783bb10c623fc2ba854b0ffa10a443247fd8a9600f43fe8e97053e196c43447fd807a3d344624575807a15d473f87fc91ff0eec43187011255218e2b78307083e19b2207c0e1077600f44ca840f0e02248440147018ade10dc7fc440f877615bc01e8307083e103a070c3bb11fe15bc21983070e0203842a587cb10c619b247fc3bb0ade10cc18380e113161c04401842511fd0f7625283dc929f115c75b492b8a961f2a490c429081d1b2674c84028d6f1adc3648cb28a930eec4018429084a26541f0898a81c33a04070854891ff00f420743af875e0f3a461cf310b89218e21289688ff71fec214896a90c301fc62b470181be10dc0c983e3029a12443808b0690030bdc2ecc5d91da91c261e783cd0192230417b87088fff161c79887e48ffb4034462477388ae0dd45328a768edb11642e5437584e20dd23a9c65b09c11b8e1588da705a629d437181851a361be653b85c68dc70ac46d382d314ea061453b84bd1ce2172c2af83711b5638821bacc8514ee0dd225ec2b1097a30c2039c411024609dc039424f88a2093a0c3c435030d0eee1dd89648d6b0714785825b1865153e2c384a50a3a35742df8d9d0fca0ae435a447389b225ba1ddc3bb08e625b4511803d0a9e00f42df85291e3a217a35ac45f0102242c2f745a38a3a07fc2d1466d807a33e22dfc51d19be07fc2b3855f1abe0a7430485c488e70eec4b68967144600f41cd89731f523b64294852b0dd614742398cdf12de124c7b644bd9e1a171a1ddc3bb09b212f42df84510cda0e6c1ce89808cdb00f442f83bd12dd16fe1f587e51e7e14e415c848f033a1db453b4533838e217a25ec3bb097a161c01e88031e021364433898513363ffc2c2839b03ba191c36e8653093a0a146cf899c897b15b42a884350b0e12943bb83eb1c0a115c1ee43bb877625b401e84bd0a661b7c6448fff0ff5168e13985c48a6714a429584238a3a0ba40ff8cdf04e6157c2e243bb92da25cc72083bb084610d40c9803d0aa215742ab8753094a))))) (q (q (q (ReplayFast.packedGroup 6 0x8040d081108403044407d8e5d055239743b9820085530ac415442019cba066478a8395075903ee08880fb120208047ad438f9c9e0e3c2918773031a3f14270438f9c9e09b42868a371fbe0e3c1c88a690ea5080615881fb1a1a05846bf852506e228da07dc20101f60444158824f1f1e152c491900d108a308c42642a98b96115422b8c85055103ee1008111056230641278f8f18e615e425b80fb077614cc2ec44b78af229342c840fb8ade0ac46d3811f085e1adc16782d301f6041c6f243bb8b1e1bb432488bd0fc508060888201056231cc1dd826904e235cc249c53b0b950eee15882a9833e0b4a100c1110b1a142428e8d5d05620ba46968f7904e6115422b8201190a174a11ec23d10f504464a0811110f6278c11ec9ed0a9504ee2b789388223044409d8f5b12ee143452a83bb04da3bd40fe81fb0aea143436d86d31c9e09b467986ed0c921ae42b9858d032234344b5829f055e19d436c850f0a8e1c0469e84e1096e124c50682a91efa3a1c11e44b79a4e37b425b411192ee04ec1dd850d0db60644686829f0ff619d2019c1ff12fe00dc0198009001a04444c285671f72375a4c2ce3106f20d324bbc13b1a1624024b0c9611a1925ae28183f510ed24fe2b7893e9283250409d42559bb63ff412a496183121c024a0c26d1de924fe2858e02877710d40cc8f5b1a1a3b0414f82931b520eea49cc4371955214632483f48277214409d48b39cca3b22428c9391d3a24e445989128fc723947ff87e2827704ec428900d115d04ee439813b108124e667986ed0c920fd467986ed0c9222f446a492581fa0f5247dce151bd123de0c882d28db7046c7e08ead087615746e786748c3f187c36d48018b1a13823c9c015024502c669280b080c7025c031415b82b613e2272c0ff09c91e160ee8a14875b0e3c1d641a18562093a0c6c18d034100de4bf803711c513fe74580a70215092e0ae84fe8317062c125476d80d23e6a384c10304951b2e0a282930b8d0dc61b983710b951ade6428d310ed91ab628e858b09b60d4e25383528ba714742a3870109c1170635b8ed286a314342e085c306a1168e0ff85d30b45109e21388cc8cf7142465f46378a1a01fc133824d10c918c640a8425139d18be2b284f88bf30acc15a8701146d176660c8cf8836f07a40d981b71ac114de0ff8536862312cc18844cf95c62ca426745d38abe358227dc4fb09fa12a41a6403392fe00cc47144c9892a13222dbc50711a5154e316851119da1c322a4cfdd13d5150e21f8e128a0b166c2cf8a5889db141c45c4089811208147634417852e3b1c15d43b39cee0ecc20b408d811a34a217ac5610abe0bd2272ca3d020a053226ace49045112ce2598a0f05f62782259c2fb136912be4e282a5125d103e6818a5087ff23dc49f8f67087a28fa1f4c54309210f0617d8a48875b29a479643a9998206ec16743a597b22f5c18e8bda85e709a41648205052d06860d08a7685bb024c66142c5856617ba151c4d505d908f620786ad130e266210dcd491c5a1f920fac62703e9037e3ea8425112d00a6014857901be163c376864911b222f4014887681bf00a406f821b0af2163c37686490479086e4bc80df005215e42c786ed0c9208f410d80290af2163c37986b301be204c4eb89c102f2295c6dd843b1f5a273211ec8131ffe26ca0c9c5530781037e014823d0af2163c37686491f4a3fbc08d89cd0d3e1a344ef84350326163406f89b31de20ffc276843b07d2122a150c43102360bca11ec23d0af2163c376868d0052275c4ef89c1084e2fac15085a1095e28ea150c5790b1e1bb434689d7190203244eb84270f2615e42c786f30d6628a44b589cc847b00a472d89b2843700a449c41f980ae014c11641398a1a39aa065ce530f09030627a8d6f045d00a61d4813901820b1401485790b3a24842c840298af2163c376864904f6339401286eb0ca60a24365859d0a06125c7c08de300523d440e082dd0b223b540658425025e086c1d18db70ba20a84317867b03f232cc7eb8d828183163411e85790b1e1bb4324827b019203040c984f51ae908f611e83a9054616742bc85490b220b166d08fd91fb50a8e2bc858f0dda00a465285d8847b08f41d485790b1e1bcc35986ed0d3e19243758ce5037e0a8c03885a504f603242ce85791ab2368416289bd073625ac2ea89c909ca30d2151c23d075215e42ce81590b2108f609280298af216dc7c080290b1e1bb43658de3092e140c37586530c92167413d81c10b223b5416e8289047a0e8c1d285f881bf037c06083ac81d30a8c0748286875315e42c786ed0c9212cc7d2843307c60ea2259c4b30af204e42c786f30d661bb403885d319ca24143e3850514ae23cc21d843d1f5a23ea2e9c59d0af2140c2db870919f10ea61ea8339075112ce2b784b308660c1a259c1391cb612cc60c85790b3a16444de85790b1e1bcc3598fdb058a295c21d843d1f5a2722259c5790b1e1bb4324859d0a0612cc7c043a988660f8c1ea8afb049504e609c83a90af2163c37686490ba61fcc7ff89408ba7140c2ce892519f104e62e983a90af2163c376843307c63b5c0648e8107aa0bdc7c08977027114162ce85048273167409c86768bb316747df45d3875225842ce8579126a140c2c84537853a3b1c05e43a9875214dc811858d018215e42c786ed0d72) (q (ReplayFast.packedGroup 6 0x15a4554820b174a2efa000c00117a1019605e8b6c800300040328bcb013e2c0419f82f101c2029c5bd80ab179e0d6c17880910e6e11a41c286810bc20862107c29f057e0d3c16a875880cb00040408aa906560a8c6a4400180022f4c0558bcf08da000a000cbd300022f2c04f8b010006012c02180ab179e0bc413582e301562f3c1ae80a9178208dc1198bc7177e083c34086790bc201945e682df1aca0d12032c09100fe13dc64b8b9b1b36081c149842700c90b8e5ea838b0096010c0558bcf05e208e4135800280032f4c00082e3179a0bac0548bc1047208cc5ea8d11177d109e0948b6c85c702ac5e7835d041e1a0433c82e3071702a45e042e381562f3c11b823904662f1c5ea8bbf07160b8c5e4438b9dca0fe41a2c29316d9083e17880ab179e02441c240018002018e04f8b0080030004001c0a716f5000602580ab179e2f4c1ae82f100fe0e2c33589810002000c0548bc1084e2f340318345040e083c10584e31736366c5df4427808a319a1c5c2f101562f3c048838a85e32f44178831b0fda2f540558bcf06be0bc418d809118ce2f3402881050152027c07b8b7b17822c045a58219047200fc0a88cd885e302ac5e78091179602a404f80a700860d6c5e08b0116f6012c10c85e105e22f5411c86d285e302a45e0804301562f3c1ad80a716f6027c580804b0432177c1a78bc70bce1a1c33585e10122109c5e982f1179a3b3c1f88b6908d23172178c0a91782029c5bd809f1602012c1a78bc701222aa41788bbf04661b4e2f58151099b03dc5a54427813e2c040558bcf014e2dec10c85e70d0e0d6c0488d1885e313dc14782f1099a3a9210ccea101fe2cf20acc4270ee2070c213815913061dc412d86d31ca2169445e8d3f0c9a0a7c31c811b04320a6a0acc159083e25fc69c89f892ff1424213820700e23942213c97f084e107c6f989f902b307640ac497f8da625fc4fc84271ca2107c0148985823633fa4c1c9a1126525fe213897b883e37ca233ce1f1e42119a4bbc39d01a21b724b5c433191925062b3824f051e3582104c1fb0455047608e808f024607ec14d41938d26064a0d6c59b041102260d6848f091210d40448f8b095502260d6848f1f1602244f08c1d035a022418882ff10f2071c5da4089891e12240d6853b085a10d42d680a71a16011c1178ec30206002c00380090a4216642b18088835b123c2448435035a12ac2d684df1a16040c29d822f109e2eba0d6c53b091210d42d6848f03a218f40d68fe69273326471140539aaa014c711491187e21172456cbb317d2083c58a484f909e22b40e189108aab05c470f4379847a0d321aac57f050a155436b41b183ba22f412d8354806b14240ff826d1eb61bfc3778f09047a00d40d88c77199e0de47544923847a2612490c0a718a5087e0ff821e922b335469a85468c4718f46864361808601441b085ec83c7069c31181ef03c523ae7b28eb3038622ea472cf2911c923160ec80288ff7294c0ee889c881f103c3fd8a34916b375c2b38e30913f046c75688818aba0a7243bcd3b1c351fb62688e2c8fcf3ccc634440f8ff6103a3f1c16302ca3cfa3e1cbd903de2eda29ec53d1a3d1dde32e87508ee73a8c1a640898112048c3f6475380fe356a129c25104a6326a382cd491c5a1712267c3171809027626787c3063a02745b3809d15e22cb2371cd7f045d153e21f854e8c7b2314432462d888615f43168d930c791b6e2bd8e188db31a6c38941bb915e1f5c450888f1dfe220a0d5c1ab03751b5647580d10fcd1b262838fe08d73071c7db40e38b363f1a01dc43701c600ec59946b78a0e072c7da46ad8736160473a467f8af60c342218a028bf30e6c2218cae884f109c46945d9835231bc6fd81cb122917460fe8ee283771c140dd85468ae7015402b80531bc208b228dc2fb1259110602b8f82860b00c4182438f81ba006a143c46d120908f600c8f628407080c50b41d98a6616340ec85d304da0e3c37141d98a66174c136844101f623dc0df829f047a15cc67986d90cea1bb4375836b0d7219243298ed310ee25ac765827f1ee630f425f8289050e076c0ec80270166126428b86d50f221742220c5330ba604e4136858d01f623dc28d844109c2176428f849a8bb304e451b838d0935110628681ff0881174e0e880fa8b2307fc20b4203840625ea06fc0df08523eea2a7c443103d152e2cd859f113d14ce25581bf19c9146e41481d0895712ac07d8935101e146c4e98edd13c600a40bc8c19137a33d433f8db68a37146c255853313c603ec014854b05d240a44e4454b895603ec40789e3005226f42a789af0a023b5c0648a871d0214740ad45338956203c79c8501137a153c79589ae837b09d40de451b895622d449090231d01056e2b2815a81473bd405183871bbd028e051897f0ace00344c2444f885a0c1a051c8e312fe375c6d28ef5014600240b4812318760de422783490eed135e12b8ef4895712ac2bc8cb107e912de284864303661ab2255c57901f61f34014858f0dda19248068fff108200cc43541bd895606f21d9c43107650eee2cd84d682eb146c0ba43ad807e2642159c07d11010aa621286c884d7026c572420181f22bea088c57d04d5028e051898281f7044407d858d040214341368e4f14aa23dc15a82b314ee17bc2fc858b09c1080610080fb00e2) (ReplayFast.packedGroup 6 0x23ca123ca77011e171c123854686b313446a287e486430c8434843518a1a01fc58c82670a4e151c23c84df0ea10d3e80382a51d7607bc1aa43458a1a07421a1c5ad18d90cee374827a866f125435b433582b21b92198c49507ea071c7334089890602220c9c1c704fe24740c9864e86570684038432798a624a41e843258fc6068a05ec15301790c8e2bb8b368197032c0ac42dd80960b72187c45706a1030619c80c081d31614074416f87d61244245833d18b61f2c004816e85e30a2c1f583dc85d714e43bb85c485d309d437742e383fe1574508859085bf13d448042db88a60944000420984ce0822151c0d1135909ae5a08597168507d60e3825b0f7e07d2120ccb707ca0a2c27f856107a10676216899304d606742468e5f0481067613582a31cbe14940ce426b85d21144216826b07ed0a8e1748451085a1724135c561019e1052131c52514ee116c57a42618b0a25da120c39514ed08ee0ee8878846328045d84089890a11ec04485468433120c23d8088841f236428888d68417405c45781c3122506064278aa082ff1f1c482817911d505f64b18a6d02f220f20b3c50d023610c41838d1b0aba0e1c6b58fc11a2625d4385876d0a8d053e11582930291051e36c8832825313ec0468ce6824f143c2e040b583ba000204dc0d11055024626f8047001200b4037cb2f02150196035822a80c710c44c2405f864a32ea015c4350955007e3c28888800300040938b7a80070dfc2e185308003007c0008002803f083c18d801f179a0b7c0158001179e11b404d8363070a1a0c05a866f061d00065e8833b17a200ac0aa805f167a02440008b011d42353c2f1843d0bfa3104266400197a2018c0158155003e2f3402f8b3d00022f2c03783610bfa0192048c01f179a0ccc5e482db00be2cf40158363028e2c040008bcb19ee0242000c001155204a20a3c2db1d42281c1a1412986de003470e8d3d09ce01b2048c063003e2f34015836302aa0144021806f0bd5019607b8065012102d6032802a80c7151429c806280572f4419f80b50007000c01540c384c60d3c31f40b597a60cfc000847c8007017c59e812d000501be049802b89ea2c0200fc05f167a2f440938b7b003e2c040968003064e007c580812716f6017c59e812d000601bc5e8401f824e2dec0948bcf013600ac1bb801e80572f440618167024e2f4402f8aa91a1628f40158477028e3c9c2098f70805728f41038d0b024a00ac0948bcf06b6010c0b3812716f6026c02f8b3d0c122db40a3804d016a053c218845f19c605c45e3823b177e13dc71b8bd5178209043224167824e2dec0948bcf0136007e5e9815508da007c0bf81251a15007e5e880c3003e2f2430d866f17a60194628415f9a163bdc51e4129824e2dec5e8832700dd049e0828bd0818733ec5e540bf863a0d6c77583db0c0219c46a9401f97a2017c59e801f160202fc001812d025102fe5e880c306da0cc405f401f97a20cd47a0400397a22f3c04b805f167a007c0018bcb065a319c5e6835900c2177c2f3866b0d0e0e2409381051afa2dec2368bd2824f11a41968c67179a2f3c5e48ee507e2049c5e9846d025304145bd41279a920dec47c845e80072f3c02f8b3d003e0d6c0938bc9063a000a093c001066e3a2a061c32318cd02fe0378f2516f502e66208e070bf502466208b4a80df2f2c1b680011552024419d8d6d072e2f4c05c8b01005601bc77b8d0a812305cc5b6836d00be000419d839709020244580802b028e01b205ec09902f902e623480b916f6121c5e840b980960d9c021805f167a00040aa8093025a185c0bf82310c36334c2fe816716960f6c075409180be2cf42348bd1090e2dec74286190c0a34ca032c3db099a2f42031cbd504722f0202fc0ff17a1008e455827a8007025c76f80608003018c0118bd3014e2dec0aa80ab179e11b41ae82f101220e14342861d02fe000c59e80a716f6000403e812502520192001c0ab179e008c5e980a716f611b41ae82f10122007c0968c8b00c1000605c805f16da0004580812900050006011800100be355c5b680b9024a02845bd8127167a02fc77d405f871600041488bc700462f4c0af80ab179e02440538b7b08da017c0c040b98006008c5e9815501562f3c236809102fe017e0118bd301562f3c178861e8047008c02f80a716f6000403e809f160202e4094812d16da2cf40628123005a039407f8c6a8173017c5e480ab179e027c58080a9178200040538b7b04160bc448185df0bce180c3438a2117aa02f406182911dd22d2c05c8b6c817b02a401180a705e20114151402380be2f240538b7b05e202ac5e78125017a2db4054809f17822c0401189030bce1a1c5108bd512722f1c16a82bf046e1d6c48f8cdb06b6083e5e8832d179502f6092805f1792029c5bd82f101562f3c04880a9013e2f045808903017a17942f385d70d0e28845ea8939178e0afc130405f8002029c5bd820b05e202ac5e780910152027c0188bc11602012c5e88d7d066e2f2c021835b04d6086407f8b3d028a007c05e805f0bbe083c2f48bc70472388c5ea4219814e2dec018809f16022f4413583370152000417882a301860a445a58b6d0e060862151cbc116f62f1c16a87e884d70494094812d16da2cf41e48f3c8417054c0a88bc701862d2a0d7c1af03a502f600085670ac6))) (q (q (ReplayFast.packedGroup 6 0x13643c6404980ea012c0288141009e2c144ca8293022a0f240248fbd08b901266f9814100a2012c03a8b1f009e2c144ca82931e7e2c5c09f879b009201dc57c4141879205040ff824882830f2403a8ae9022a085c0a082499ee2033a10bc291042e380404642178ada338c3b986ff0b0e23a20a0c8e319ce13cc491407780a2012c2da8b2106e62c742368786809301d40258051132a013c5828293162e04541e4804908c62c7c6f98d170f3604fc5848af9057e1d8c21f876480eb050410b85870b6201a4103856d00ea01dc024804d00a2013c0b3850d1be60d442d18e390de22dbc5b2822316e217bc15c82ab16e9085e02680510a1a35043cd87870eba1e0c6e3843f0d4a3daa0a0c1411be5053e6cc853e80a70924029812187d601ba029c7c11b32014c3e282491bc61b440a78f2b0f45014e6cc81210eaa085c029872d04920134028804b0b5e3d7421987b303321e8a10bc04b009e15bc3d187c1029e18ec78b412180a61cb4124804b009e24fc28587a303fe085c7ae888114fe048477d80d11511085e396804d00a2012c3d981999b021a9c30a8db0829f014c396804d0096184c6d840538826085c124843503320abc15683070a1a09b42ae814f054e01a474480530a8d104e3aa84130f8a1f04025804f1bc618cc78b44138e921d5412487c1042e10d40e2804d009e32ac0e88a9f05262a5210bc249033234341248ceb04ae012c02787550e92070e0e182168493104c20a87970f061dfc024828b00de0f9421382490d3e1abc0ac804d08521e9447d8948885310f41d08049051601bc1f683e5084e1a9c12486150d421a640ac804d009636c426c878d195e1c743bd8f230b79109e02680511b0230d43ce441588261eec3d684151b3234e220ac049201e1ef43d3841f00de013402884050d421a3c1f683e50eea26b47aa87b688271e5c3c3856d08263664756871e88273664766877d009a012c0688db10c1e1a3c640877e87ef10a438f43dd8ada366475643c9886237ca1b2c1d906ca0f2480685930dda0f7445c869f118a14cc0ec8063076e24c21eec36503b224ca1dbcf8d076e30d21e4c1d9125e0d961b28533086e15bc65588c486cb0d942c986ed0c9240341e483f510810f262df88c486cb164c3758c370dda1a340ac88c50a6640341e4806307ba276c4db89c513a22fac1b28a2887bb164c80686eb186e0f242c986f50cd2339446281bf1dea095c20543c991ba234c41988ce876f04341a088b4875f049425542c5856a09b428682c4872f205449d817913b10dd61ba8228872b3424117438b854a2e321c2c50d04da188a1b7c01b1b1637aa1b6c85d0fba22dc452859b1d2d0d762e8807085b7061416942cf951616ba13fc3d500620eba0b2c16518c509f62bf8585147d09462cf8368848b0eac68a424191663fa2118cbb7176a0c745dd41bb838e070c46a41b583da06d412840f9838e0d72037c28b00dd0246117802f1e8901be0378873048208c2037c5990ac20e14048838b046201bc2b8858918b203e473e824506da06ec223884904fa141c45f41bb90f6138c364839510f609fc42040f998b20b3c43d82cf18b216242cc806f0462137c0488561070a0e2c0dd80f90ae221c436482db04da09fc44985030a2212e478d42db908a18b442642cf8b12091411841bb90be06ec4d381dd0d920b6c46541bb838e20e476940f98b3215841c2809107160dbc26f823100de162462c85011e2214342a0850905ae0b3c078829f0376074407c8ded10d2176207cc1c701f22cea0ddc0b503750e56422836d112508c62cc856101220e141c5806f0b123164118820703a20e54538820b0a0e2a8c64f43958d9227721c5c41f079a0562118c0910b3215c42c48c590462228c458884b112209fe2218df31d82114c20f8173053e3862118c09100de16241c581c704fe193435e8ed304621ee44838a6306db00d452242318716071c037827f0c9a1af4769864f0d260e142cc85630ac2162462c8395190208c448b8a79142a332c1e88c6b0a6d08c61c581c700de2bdc386827f0c9e1a4c1ca8c81070a02442c485990b763d8414f845303a2239c1b68230872b16244df438b870a024403785990b12316452d8a2f14e2110c6088c6518d6395c3fe436d98d63192058ca39142a20dc1cd842b1cb101be037836d0b1202c44d8436d81621624068836f10210b4641b80d114290a8e151882c816316642b1858901620b44037836d10f901be064806e870b35bc49082d685a3032403780b10b32158c2c48c5905a222241b6c1dd070a0002168c0b10b32158c2af8589070a00040ee82d10a1e1444262888709be142427c8c6718090b46058836d20160b440ac89ad02e6110c7058f6086db02c414f836d02e6067c0ac89ad08861b6a1c2c1ed04a3094414b40b181a202c462c824106de1f7a120c58902df077400080f184a203c2058c241012331640cf816f085a0b4416b80b1012109060688241070a0dbc41043858b1209141b787d0848b07740e380011e0e2eba120c4df0736166c120885f077a25b2120c0d107360edc0ac8241048a0dbe0c885bd06db0b5c0548090848b166c41583bd0fa90906221869b0bf21c4c34c85bb0d620a7c6c4847081e30914167406f8b32158426f83d11b960904078806f05a10d9e35e8fd286c33554169435d8386) (ReplayFast.packedGroup 6 0xdac15286690ca2176c16082c304f231e404c815503ad054e45e8e171a0102c616880b0817b12542c188510caa1b0c64e8eb111a10136146804c80f3054c11b80bd0c3a01e21d6c1d10955030e1a786e707ae0ef2024c04901850e5602485fe86e7012430b43518092331a193c0491d4d0c960248ebe85df01241d642c58092173a12cc04904b1075e02481d6855b012457942ab809217c2154c04918590a9e0248ccc849301242e6423b809217ca03cc04900f1085e02485ec800b01240024213809233120e1c45508cd013602689e6836f392c2b94199811a119205ac3e500dd027605a9019013a13a429e89191216161c2a080a9048d02d62d8811d0636136404e8fd1033202d410d81d120322cd40e181b7176d070e04e85b103a23f4459a811d063613640cc80b5043640642cb8bab036f0c34445825b128902d604e88471fa207440cc84d904a602d40ee85971739066626c9019013a253447e81cb03a2226c12d8b34829f141c7f5414191e23a5209fc7e3056a343204ec14f0b6202740a081350b0e29bc286811d063615b418381391a2e062209ac7e308ae165c247409d813a04d443785a3038e3af409f409d813a357439f8e610f6102762d8811d0636143426c821b1f7a053c2c3856d0332020429282c502820c1c2cb81b71cb60c9440580fd09ea0c6c04e88770181027604e80c707a106de286843909ea03f408189150d9608b20ccc5b1023a345c286831b0ada0c1c0c4c4f50121053e2d8850d023a0c6c2b685390fca31243bb41419a9616c408e831b05fe136410d89b913563aac4e5413f911a38444e5413783de2f8208ec9d1023a038426f89ce826b23e474a413182c23aba08ec11d025307644e4411d823a25a4014858d0a12136c0e8828d036e12ac0948fd106ca2a842734129949602d444c411d8b4600a2083c3951fcd03ee09180779b4e01dc169849301e3116422d8c8480ef158c14c858700a6066c0c4858b1b4e29dc2e581070aae102418381d101f6279c42781b51fe621e2029c58b01e200042c3845303a203ec11d89e680a3296c0ee88a0809f279c3fd84eb087a013605a88948097369c08e404980961bb42c980488097013c029804b0a163b34029804b0092142c34f877f0f060edc795878680971df40278051009a1a7c6c0860d00a6012c3c18db100c61c7a027c78b0c6a012c0278f170e99014e3c8878b0092365c6f14049827e012402987970e9e1364398878d07ea071c03ac1dd0c9a18a40f94049842e012c0278075025205cc0bc87410092184431c8f170e89012610b804d009601246d8873a80931e5c1f58217009201340258433091610ec098873d00ee10947e441319bf206740648d230e9504a603a82170f2e013402581291b2204d40988741084a10ac064873d1bf21cea094c60f191201d47f4874480eb012c027825b0385014e024871f00ea1e5c09b81290282014c0a787ad0ec636440bc860f0c263224333827b0586032414f83e51e7e3ef432e8326829f014c0948051029e1d943b08c350d42322439983f50ecd053e03a842502521e5c0268051029e1e9c1d084030d4232243a083f50f6d053e212804d00a236440bc860b0c2632543338dad080104de09b81290282014c0a7879f135a1d7c213869d1b21053e026804b042504de09481590282012402680510e4e1c8c2cf8d810d421a94644814f0df904a63cb897b0f2e15b46cc8e03009a0144094860f0c16322464a8137028201243938fff0f3d04a60a08049009a012c09487271b621e7a094c049009a014409487230e3236043508c8907ea1ca2094c04d00a204a409bcd8108060e843ce41298d423224094873b07ea1e82094c04d009636c203ac14100920134028804b00ea1ed4397812903321e92094c2a700ea1ef4024872f02821ed4212804d00a2012c3d583a108060aa435381730c2a04dc064807680eb0a9c3c3824900ea04a415686a70c2a01340258db105550ab60268051080a1dfa155c7970ada3c9c219877c80eb04a40a08051009e01d436886a5055609242128f3b0f150aae02680510f5e10143d440758f2e014402780750f2104a602482ab0d461b3c094872b1bc61ca2094c2ab0d4a04a2155c14100920aac39341298092142c029871b02821c4c2dc81ff0a1e04a2155c04d00a2101439242a7842e014c0a0804d00a2012c15387b50ed605e415483a10f550a9e0268051027e36443058c951b8e09263c1814180a601340258217028209243af82139b6203443fb4141842e084c6cc8797028215b4029804d00a236440bc860f0c2632243338279058e0b0c0df8257053e3cfc2d7822f0812101c63f8b64842705040ce87868283085c0a0879700a61dac10982a70f79084e6c8860f191209ec7ff80c904261e92153c7971b32156a124cd991d99053e13c8725073640242588728828304fc0a781410f2e085c6c8860b186e142c2b681ff060e20a43c6857b0492159c6eb8da5081a0a7c73784fc8493337c28785b8842f012438f414f8282142c3cb855b0f0d01d62788074828304fc3c887970ada05042278786828301241fb859b02821c7c6c886150b4d0506281878a827f014c3ae407788661fbc1f1896b150e3d64230848b08222652024c79700a6053c1ee878300923664177877d009a01446c086a119121d3445e873880eb)) (q (ReplayFast.packedGroup 6 0x25e05f8533035a293c1f584d91496160c44c81dd104a025c0c0820d054a008c2198661025e0eea0d6c097030214cc0e7889d013a13644e8854b113625940d641cf830214cc0e782370662279a11bc1cf038e0fd46448533030208547d186df13a212dc67e42158a6618c20e7c0970302027426c89d10b3608544138867039d085619881818a66273c02280bf012e14042d784330b42060443784d9041a1e0413189ca841b20944fd8a4b01a208160ee802283c713644e5418193a202744e440df85f600f2061c045060d02fe4e480bf013a27442cd80970302191c3288649186e194c33181e30b4e037c7078c79046e077406184d91485078e0c086490cc6191c3298c37017e02744e8859b012e140c28382a50afe383c2dc88f518f20b0c160828906d6057411f809900c2084c1318516830302fc04e89d1012e0fd43e988970b66384a084c1ad039d030e04e880713a1025e04b8930817f14cc4e740978a66273c03783eb012e02fc0618a1f20022092061c0b513f502fe05a828b017e13644fe80c310fd02fe04b809d13a202d40ac84df007a0bec464881f0cfe13644134097816a056441189ad20062872030c65f0d5608ec15580410505016e04c81550425011602280ab067a335402d85ab0b5213d4023822f005a02fc0848103012e2a9c5428061153902fe2d4805b045e16ac5638aa1059e2a040828a9b00c305347144045808a016c2d48546808b01840c080f50212011419e832f06722b4c04b8a9315b22b3c56d80b3017d011603080fd02060604022806101ea042402d856d1f0a38fc1b0418180c2016c2b68109157a138427a8e270982134c5428aa703c62aca080c2350c81025e08480fd15190186781853900c21fb45614061958a00f4768831d1581016e29d82050ada138410285570b520e1c030835300b501861028ae080b7016c102803d0ada15bc46688db11aa236419188ce80b7081c0e8805b040e08142d5856d0ade35bc27a8a83062212ac2728a8480b71514106805b040e025c08080611589025e103820d048616ac2b6856f158e3084248815914fa2a9c10a8cf9109d018604b82050ada14ec103820d00b615bc1f78469020206045508ac900420d7c1c486810bc20ebc0304101840a15b42b782430b563084080814d05fe12ac427831115490836102856f05fe09a410282070b5615b42b78311095609d410684e5154d09d62d584e5157509a6552820d15710816102826909b607aa102c33f158e081416480f5067e2a4c5598281159509a6134820484cb0ffc1b2840e830315b40e88180840b0e1c336856d051a15bc0e88aa1109e23ac0c288e904160a9455f40ad815a068a074c43f04c9038615286550cc61c3463c80e90582383c2dc823f0132112c1b9403d807a136407041cf8cee169c38681d6807b00f44b7416f83223b02061c4c102dd00f61f0803d040a247c07081cf1a7209b40c4403d90be259c4b6803d038e030a132c39d13190816102896d007a217c2958f1c84c7071c2bd807703ba0a9413186e71f0e030c33085150a2602ec1564263854a15ec24a8e350a6a1c343878715039a070432486e10cae1aec33484c704f602dc47a82c305c20f640a88394835b169c32886770e1a19542bd8495187e16e413d82a511ea383c37b81ad016e145428983d70559081620f81cf1a7203820e7c96d07c2081448f80e10a1225c40e7851108e5073e0e788c1039614d2102c0e100de0a2c2a0810505ad073e07085ad1be503864b980e1039e00f42c986ed0a5219da0e7c973039e25b20c6cc6706fa129c79b40e192da03844b9850903b20634171900d1181073e736885e836f3bdc2ac83871dea018c491418d92da0d942738532829709d40a54185809606141b2818d01f614742e2843b1b3a0a7c0ac85790b1e1bcc35989d308de0e0433d82571dde24d20cbc0630b4506160c280fb14de10d40ce818d0a3a367428485c509f6115c1498467032e0d1c7ef41958942127c0e78004830b12ac0e8819d01f606346ce8a6f1aba14742e28457061e09cc03f8e1e81f7061407d418d809600a20c2c157009600a4299843507a5055e07d804b02ae15c42c786ed0c920d9413c81bf13ea1a7c4d680290abe12ac28e850909f20d0461a8d1b13f5055e0ac80fb06ca055c2b8858f0dda19244e48d1b1f8612aa0abc39d009600a42b8858f0dda1a3434f83bf13a614241ce80d10abe147427c834108060ff461a843b02ae297c696416580a6343a0b0c495093a29ca07dc0fb0b0e278207dc58710f2161c2c589e700ee03ec1cd89b481f7161c4e14077877a16841984053856205846d3819b0df20ac403b82b11b4e066c0c8819f02c2014c0b285631f5e31d47a38123011e00541b880fb040905961588da71862171c10e81648263167c37d405382620ac40298d9c82630b2c1668d9d0cf634b403b847e8097012c0988185056a34342e941318ba604c402582b103220dc40db82d282630ac40258ff7032a369c07dca77146d012e2e9826504c612ac02582b11b4e09b451b8d0d026214940c680fa80970ac41b8826d072604c402540fb98be12f478480fb1a850b46158898b1d5e04c4589426590020ac432d41b7836e0992131c5d30562369c03b8c3108b611642e3826505a6066c1314237901a153c40b4037806e20ea0ebc5b91c1e) (ReplayFast.packedGroup 6 0x78c04582b9056607dc0ff828f01460e441888237042a06a2051c23707ba151c2878c391212136c18840138a1a0a2404b897900ca000c056808b02da05a40b8828d015e123c05181631dfa004a0b1cd710621028e286828903c6338c1a6823d014502be1c881d90f9502b6056850d03c618dc2868289012e078c10a83dd000602bc050c59f014102b615c819b0272345a032c29f000614340b1806511d2030c05681cf12f2086423d80fb0b8902b6061841f04ae05cc00180ad02ce065c1ba8247195a0c6a0cdca6f12f203ea093cc470635028605081c7059102be286828903c6087c78480a28143091c622408983f610ec1d9826480cb02bc044816300061434734806510c2068c42980a1043a08ac37f81bf03ee08dc28683dd024e151a032c50d00ca066a0fdc50d09b60f242a986b905d9066e0b18089014e050c00182ba827b143478940af82c6000c04480af034614340cd8065849a08246e48065027a35a20cdc163011202bc00181a30576050e734850d056e396c0ab85ee8113143404480c28007000c048c26d0a1a00d60c480c28007000c01a82368053027c0484003800609b451b838d0726393c24d802911ee0e12014c393071a393c24d81fb12c1000e136819b09c6136c0018eaf0f1d000e27184db0286066c16880031ae209b414f83dd0a1e14341e48ced0d8612e43888e4f118e14942c184c907b200a4052809719ae0b8a014c3dd04da143443281f7005217020cdc3dd0a1e143426d83c904da33b43618191033e066c43281f70b06170426483d900530d4c01442d188a6040c68641439c9e09b4286838d0726231c68681430c7a07ec1688d20828706b416d814316262d821acc6b905910d4e1ee849708d20d4c2ce83e9012e3c3c1ac8323100a0cfa1f4c46906b20d4c2ce8f9506450f9e15e823707ba140c2ba80e386c20b8c1cb830f01c60c8a1f0c1c705d900a60148e3a87bb00a44f0416180520582026c0290099013e014804e84fb00a413e436d80520db21cbc029072d0f6601484ea87a700a436a417d805205f21e4c02913cd0efe014884e862300a418843bb805223ba1dbc0290a090ebe01484b2875b00a47cf43ab80523e4a1c4c0290ff10e1e014875685fb00a417e437d805229ea1bac02919f90dc6014882e86cb00a4509436180523dd21acc0291ea50d4e0148fdc868f00a43cc433f805226d2197c02911b50c8e01489c2863700a449d430f80522762183c0290f290bc6014881485db00a445b42e78052258a171c02913dd0b860148a3e859f00a453642cd8052286a165c02910790b260148878848f00a42a44237805227aa08cc119012d085e1d580968317026411c818a80f3026403c40359c9e00d2083c4f51a6a041a0dbc82101a227d2015c8e501a21f1a014c029005623141b281b70a65043e141809680570eb40e8810f00560d92087c217021d08760b18e330dc507d611582930289070e5ca8c2a830f0f9c03741358b3e0e845768581191d0296286828280e714240f1824e80272ffc5fc83f916e5003e1f584df001e0bfc0078c5908661c22007cc5900de02942c3800f065e13d407e81030fda1c1464d852f06b208dc009800d056e0a4462d81870c4207d2007cc590206161c0078c5b0156001c29c8c9b0fca129468e400f892210d4247821d033a070c0078455014a28f42ee8c59026a161c12380fd015218847ef85c300e5070e05287c7038608c4164421d89be08720fac7e1101e1f340fa87ea843b124462c8135187610d40528a3d038600f407e86210f8e08c2052c0a503870fac62c819d0b0e040c0178cd5092210cc15681d2814b029413780a50b0e0fac62c8545026a137c5378d17000e011a052c5870882029411382b5043a070c1f588c28387067422b81c2843b029415a83eb1af1029605284351a1502961f58255088206742c387ff08ae115410e8d7f011e029424842c989be00f215ac5ad045d0116022837482bf01140af42ad808a1f9a155c04514650a260228f5c850701147564275808a0fa2039c04500e509a60228d0484ab011477b4243808a3fb211bc04505d9085e0228caa84270114698420d808a2e9a0f1c04509cd07660228eec83af011417341cf808a31320d6c0450b5d0616022856a8277002c00684ac80973ad404b40058c4a0012014c04b030a00a409d8532830b012c49a85930dd61bd461b8653030a278c76b8ce5004a15e414486690b363eac25182a50cea23840eb840b18f20dac11c81550986077c04c821705de3b520c5c36b06e504a604c8212813b0f8c0c5896a8097174c29981d9009604a467986eb186e076404e89d28253011477b85328097012c4f1409d808a09b428682551d5a025e04b81ad1261025e094809705e208340ac8129039e00f44e389ab1392027417d89d1137219fc0f1420d82522ee404b41cf89be04a20d6c9c9025202744e881ad0b361e04131886e835b078c09441098b3604220c0c2a50c9504a60228097030227444e78185086e04a46558028830301140948181012e273c014894b054a14242738a4112aa287a0c0c045139e04a40148509012e139c1b241298252273a01ac045006a0c1a08ec0450aa102fe15286470c9230dc3318a091c1d025e05f8533035a293c44c83eb09b2292c0ee809713a204742c3825314de0c6c18c8edb143d)))) (q (q (ReplayFast.packedGroup 6 0xa62a2833d19aa13d415a80c2801300a400b85750072137c0268035057a059c2c385bf02721434252803300a6013c0c781831ed2011c004800d02760ed40c2828f020e08b2029c029009a00e426f806b00d2011a027c029002e15d401c804d006a0af40b385bf0b0e00cc06b804f001a037409d8145022a0ed47de82910309013e01c804d09be04f41378046809b00e42c384a5005200cc1298035057a005c0e880710a1214746ae80731f2225040de8d4102b6061413984a90526013433d8d071926035c1c78144809b00e42c384df002e0baa01cc029002e15d407d80390a1a0294009819707ba0dd42e38237048e143c29d84b9066900e601983c907ba12540274035806a0c6c014801700060caa01ac029002e00d447f80350a1a00a414180971cb6137c01e8033002e24b449a851b0b4624cc1ce8ff112fa1a444af836710b500d60e884df007a161c0148033002e06d419580710aea1294127894113fe23ac28e8f9105fe086c01c89368053014c0268035005200cc49a89dd03622352029c053009a00d4014803309c2023c03180bd126d023e05e88d680c7013401981c7002e1efc12d86270cc61abc0f881dd1cc22754408876f13c9014e01480350066005c26f83ab03a20f241b083dd077e0a3424a8aa31f69013e0a7832e809b01340148873092a053c420404d806621d201ccdd30b2e361c11840358052005c0d082b118e605940298eaf0a7615040d685c70b9610242b1816b0f260bca014c029002e16fa014c50d0066005c014856302ae161c00983c9000605840618299052e3b3420f810d03da025c026828d0002013c09a4029894a04e4061850d002e00d421c8d6b0072171c2e4853b08b600a404740398186005c01a84391ad6129409c850d0572023c68b8028806b143400b8ecd00c600d409f84bc806b005c2868ecd00c6137c175803d0066086c04b859f094a07ac061841f006a095c29d826f0b8e0a7c15c81a300723a2c685804707ca00b41d286210142028c3e681dd1005028e3eb81dd1061028662387ea806b143403184df0069018e2868ecd0186107c0198017002613842e385c90a76018c32e81f710c9022e5c28597172102261968d4880cb137c69d40638a1e00cc26f83c9046e0584123898e8073048c06380c519060612019c65b056200cc26c80130cb500ce00b803901963574019403989b6312c26c81d100c60efc5d0852317660f741d5865b053e3a5426080170b6200f427a8aff00ca19ec2a38bad046e16b41af82c90a323b4c32f86c10c5607cc7708039124208041d78ba880732a8c5bc8151169200e427a80ef029901963a98d8680c7136c0a08e9500c6019407884591a2e136425b83ab0cb60a7c00b82370b3a09a401c40658a82025c74a803d09b20f740328de7046e091c0458ca10d7e1a4c7f880970b3e196c14f858b0282005c044833e8117025c2cf865b053e162c0a08017062202262ba84bd0071019603184d9002e0d9432d80970b3e095c14f81411a2e32141d5812680c713641a3403389b208dc1ee83871f6d005e0ce8097001e0c8c1d08033065e0f7400b8237092e167c23a4057823a0f72019c00f07ba005c11b8497033a025c2cf825505e20c8c4bc8261067d005e21185091e5603ec7c8819d001e0eec04b859f07ba0eac191832f039614b42c2817519ba0f22009c29f0006004c02b8017046e16741ee85030186396c20f8088802f004c02b85bf00060f1c0cc80170aea34dc01940178026015c2df8003011a005c286820911c6105c2b382911a8e355c1bc4057802e004c00180630c860f241ee85bf00ae168418d830705c6098c164405780c60f74009829f0006015c2cd83e100c9015e0098003002e015c286822904ae056414f812680c7018c001850d002e015c11482670026022c20b81990ad20a44067841c8117018c11b83dd092e167412380130776056413e8c3e80c7143400b8057045209bc11681f90026030c15c815714ee345c2e28d6b1ee20dec21c834300d60a746b782f880af005c009829f0006015c0ab85bf046e091c2ce808b0a1a227c1568fe680af005c009829f00ae000c32183c907ba125418782e3067e15ec050806301d2025a050c31b072e3dec17840658b360edc173864b00c605f202bc003053e004c1be82470116005c286889f00ca0a4402b406580060a7c009837d048e022c00b8065053a06bc035892a811705640444057812e091c1be801302b2005c14e810d04ca0bf437d401780ca005c111829300ae07fc0a48003053e08dc20f824704ae1674093405783fe091c11b859d00260a7c0018038802f07fc11b859d00260a7c0018247002e00e61b08088802f015c04b80390526019421880170291015e0ff801307e20d941ee8359046d005e0ff828f03fa0a4c12680570026000c15081670862005c034806b0aea249c1b7824305fe05c44a3837706f60bd2044c31b072e1bda01cc1fd00ca14340458089044a074c01c81f48113022c0ff81fd0526004c286822f00d202842ba81590a1a08bc03583dd011208da050c2b90285022e0ff83dd049a015c009829f000614341b0808b01860ae43808547005229da045c2370a06167478e836c802714340f1828907ba085404b801303fe0282009c01301161434061822905d23c2478f408b8026143414483dd12f2) (q (ReplayFast.packedGroup 6 0xa402f804109ea03dc11f802d161e2d540458c03180e054423682dc80bf07445d48b8317f60a1c5ff4059887a11244ed40539d82114c0b9829f1c1900ee10788dc806f02d4001402d922202b42628067181900a66008c0f015a302200dc00309be000c2d6803b003616642b0802d010a0c0c11e80c08037000c02984330012244426c85ad077201b401d843700de1654034802d010a0c0c1e5805f10ee075c26a8037051e0a547a180f3003600a4047805916be2d62034c00309b215a41558003078a014c2198009122210dc20f85ad00de001c08181070312095c0498069125d024e21e8b8f184e02b4617406980060024488806f011e2ef45c7809300d205e45cc80ad1725024e25a85690732167c6238133026101b62198053000601bc00484d900d6024c03688a11f9a0d3c530406d8b3e01b41d089ba8127019c533834f114501b61de887080d7167c497895110aa0da44a9403b80d6000c036805308660024488843700de0744047803b1779023e21f901080db000c0298433001224442d684d9077201440e889051f9a2e7a035c0090006014c21b843300de01ac28385b7128613b42a187e080d7000c21b806f00a6167c219841f0076311202bc4d9000500de00184d9001216b404280571af63d6401b4057800600b404285ad09aa014c219800912220f2c20f82f700de08bc2ca84df0a8a0c0c17281d7051e0a54310806b00ae01b441540878fae215c4508f49115d021603983cd0b5a00b462a818880e7137c001402d806200b41e8406d83862ef41fc8b6a80b3384c49740298052299c51688a704a22982014c91120222d145bb812b1649006e001806f122200a400d8816805324bc3e487f304a21fd200dc809054a2d62009c05500b1000e00d8003001200a405e83dc80070024001801280cf26fc22488628027019c03683dd002608dc28180dd01c501b602780c280cf0f7400982370a060df406e802900da019c2818c9e80db0f740098237092e140c4bc80e707ce24ba033c029071204240424013802603740ff811719ce0a6c28f806d00ce0364049406799ce147c6d385211a2e019c37f406d8a3e07fc65e88e304de084c039806d001a3fd2033c1ff052e09dc14d811700fa019c6ec808f1b15021606b82cc810715fc330406b801238f4035882b07161fca035c1c70f9901a641a8ebb0fe5015e0d488b5102500ee4758905041605fc1ef401b80ae00ec1ee806901ba01c400485750a1209f400d82fd018e167c2838c4306822cc473c83c8807700ec0ac405980b2028201dc0dd00e20314065803a80d30374197403b80d6085c01d843700d601a40a580db0e0d006e035801a80f71e24523401b8012018c00d805900f6020c0428087012e078c4a3401b83c6018c00480dd00e203a400d809d012e02841bf862e81d3363414e829b0ace391200dc06301ba01c4034814b0306354450b8d8b00360a7408c87370aa901a6034808f0141039e062859d1f290376004825507ba039c11b849701ba018c035824700260a6472d856902b202841a08fa081cf037403580e881bb037407380e983fe004c14d40e7818a0b8c1ee82470006042418d40dd821a0b8c187843f01ba091c2ba81d5067d037621f80131052045c67383c90682143c2c18f991b8d025e0358063012d035e06882ca809b03740c3804d067e034406b80dd030e0bc2070c2490bbd037602680d70242000c1ee83bf07a6141c1888ebd097d036611e8ff481af03240af8a2a809b03240048a5d0cfa2a1c0268244819f085c02983ce818f0dc4167843d05c10316210830e817b0cbc171859b1e9900f618f803c815f0c2c01e40ad863a00f2052c3830079028e186803c812f106404b40a18836025a04ec349012d024e08f8096811f0d2c04b4073881a025a035c11b012d01a61d8809680c710c404b4053885e025a027c42d012d0136219809c807300fc1ca40358512025a014c029042a0eb41b0841f07c63a04064827b0c8e30dc01a80bf063500d61f1819f14ba10ec36b829f04ea0b4a019c2a50cc60384161402986c208540ce82e2800f0e0400483330052136419485390a8a0cf462d8cd50016001c006802d006601bc01a896b14d6036449e8569183e37fa01ac381066600a426c83290a72151419e8cd518b6002c01981e9003a13d401e8039006a01347c480f50206013c59a8b4f17022fb45e28b0b16a2069c049830b0612076c0a880e70589013e037804f00a6096c0dc82fb12ad014e48687f105f62ed2027c92d04b6239a026c30d0f862f0a01ac03d006a0c345db8bd917da040458d40359152212c01a8884807321b401484d90a7215141c0833306520cf466a8c5b001600cc037804d125a00e44738a0b038a096c7ea8ba2809b00a426c85390a8a0e041998329067a335462d800b005a00cc0f484f5007a3e2407a8103009a07744ee803511ad01365818b7d167e02e45a6403993ea1ad446f403585f606e2019c1e909ea00f42cb810501ee0f941f58033000200d40ee89be806b000401a8dd3061a04da01ac159001200d452d8a0b14e204440a3829f05aa255a01ac159006a239c50a89ad038a3a3408840359eaa0bec190403383d200f40048001006600d445888a9110a0f044514035807a374c1868be1161e302411c8640806726fc422887d111e22b417d84c517ed) (ReplayFast.packedGroup 6 0xb040218128805b12540a7400181fa0002010c06f0001007624a82a50afe07340e581c1037e1f1c00e8ebb1c1e0d54648898d15d61c340f081510132192413d82ef04bd007638b8495054a15fc01082c1058600740aa80990a0614444f881091e960d8c235823306e500862bf859b0cc61994370865711ea0f5c3e8401d89ae1f6a00bc08b0f9a005c0c0900704f21b9c29a8f8702ee05ec23584450c8e00fc11c823b1f46194c32f8fdb09de145a00cc7cd038e203a00bc181200e1b9c29a8f8702aa00fc0c54015800200a400d83391249004600f80be801b037c4f14001800203dc00a400b81a2003a003c0630185000602b80150052006400b804d01fe041417f8009001a26b4005807f015202840f5800100a2012c7ce8011000d002e00a80290032005c02680ff020a13d417f800d135a04941fd8047001600740f4800100a23e745a98b83161a2ea40a881cb1a9900360338009005a011c006831700ce008400484f5028a01540258115029a244401880c1005e02f402c8c07015a2ffa018c5ad00ce06242a38521041900b601080a5024a01fc04080a901421cdc0f5831916fe00bc00080bd0082012c02c80791715005e00a80290032056402b803b002e00b400480310122003c01b8721103620742cd8262806300d480a805f006100d601a807b146900d60138205137d00b60ac80350012017c04340178076015c00c8159002e000401e803501a21f440f287d90fae161405180df005a280a01ec001001207744df82a30162110c1a78096802f07ac0f4807f002d00ee02680148063404c513402f97e202b45f94019803e005200bc00b008d005602b80b300e6005c5f280150a721fb46fa8021180a0d6c02180ad17fa314c0188921000602840e98b8917ea3e24024401780e6151401080a91d3e011c5fe800d015a133a00acc1300e602cc27a80670a8e14341a2891b0a1200ea008cbf117be0afc5c14003803201fc04080a7015602a404f800900ae0c5405081eb002203f407a8003060a031c01e80b9015d000e00880fd0036000c1ea401180da1584008801b1a760f32008c0a7002a01f4076810b002a01f405380ab0032002c0088d8b002e039406280a1005d005e00b849118760272017c0190022002c01740b981722c9c5738b5b01ae2d4205cc03f05022f1459f8b0301962f62057cb4705022df201ec0ab014e2e5c04f80ab164602ac01e800b025a02e46128bef015e010c03c40b9815602e45ae40d78086032e1ad812d00f1031e60b8c1b015a305204bc09101a2025a062c0fd016501ae007881a800f001c0354087800e021a032c0071269000e03280028183001c47440bd800e12ba046c007011902d600388ea8167316400140a1800e0f1a04ec0071bfd026e0038958812f001c3fa4095800e215a049c0070e690246003892c811f001c3b4408b800e1faa044c007126d0216003885a80e3001c42c406f8b2e000a036c599000501a600388ba80a7001c41f404f800e2572026c3ed000500f61358002806f003c40c4035801e1f3a017c20306b9009e003892e8043000c26f8021004e02041fd4027800600d400080410042302c1f28df1047a07445fd8313040e300c16c80f701fe13d4082802f16ae2d045888b8703a602cc0138c71034a038201ac003004213641a281aa805b110c015c00910f500865d680210006302c1f281bb005900865d68c0b040e00845f184f51622025411380ff020a2d045c38cd10bca06cc2eb8001046a3182010c02109ea2c42010c003040e2eb4605802109b209bc13380f701fe041474f804716ae2d045c38bfb001600340598c7103ce0c5c2ef800118060b64154402987ca000a00fc3eb0005003e4d4800f003e001c4d68e431259007e0048007125a003c4d681791112054c476850d135e0fd40e386490c963984331829f14320b1c6d281ff04ae0ba2007c003001e007c4448003001e007c4d484d9135e285419880770a020e8401a401f9352007c4418007000624b41a78449009e10ec152857d07d61224245838102e63a0c330866503ba195c3398a0b11ea13741ed803c803f26a44358007000624b41a783f50892013c1f580be800f000c145800710da000c00380370242056402b8009003e00a444288890b3600aa014c003003e001c01b812102b2137c01480690006007c2c2800709be015c00480290d161a5434b86511ffe1f7c3ec8443014633c200fc003000e00dc090815900da007a015c88300a60cdc421401fa02626b2003c003003e137c02b8029006e021416f802b000e0bdc65d830117563be459c8071014620c46e08a0a800f000c042805709be00a40378ba9020a001c07f8bad167202b40268bab01123fea015c003024200dc48280f911ca405401b802a810b000c26f8084803f000c26f801f010b02440e8401f8006071c26f801f006e0bfc5d4401f8006137c03780df003e041407f84f501ee2de459c8aff0bee2d2200fc003024200dc4d6805702b200240e883a90002007c02989a880f7037c0c9404d809a00dc04d89ac80e300dc0db406d809a00a401b877880d32fac7ab80df0fad019e003800280bf037c1e1402d85fe37b45fd402982de000c01b807305fe136400481210b7a064416b82710a82151429d807b00e20abc24d81b5021e06341ab80030242244403782bd0002))) (q (q (ReplayFast.packedGroup 5 0x8e0008883003b000400e80910046006c000801d10d5008e00e8001001226da00ec073092a037c12080230052002c0168027108a008429a839d000a001c068801c805b21443618f348053037c24a800910f6071c01840238b060e6c01c80770b3600aa010c00b12b61a2200dc00b03ba33ba00ac001001e2072002c2a504f6008c3238649186e194c33185b91c1e23d416082c300160dac11c815d01320d4403089890a2d000e0d380048003008400d80150002000c73d83d4800700a400d800104fe0f540018e8a8027071c0098534803f015c00f800b13b9007e005887500160224009c2a500160fd40e3834f0c8e06047c3836b0ca6055411c809900c2398428b401180e2212c28381cb1fd204240c09007083e11ac00888a28017144c28a857b0b36002c24a802d00260a94017804103ba007a009c00b002601dc01685110b62143c0428053012600ca009c021001614442878399006a024400d8027079e0f341d080c905ee004c74884950b623f4c25d80b500660212018c6cd04f1007e01888f5007a007c33186e107ae00ea01cc0df092a0e6c35685a5199100d61cd8026805b00b4005c00b006a081c05a809500ea09e201ac2a50016144c28a857b0b3600d402084c303be00fc47a804319121b1413c827b0392011475d82c10cc618341eb815d01760bbc07582a70072181c2fd839f074e044c2fa80d5049601746c74045801615ec28a8513006a010c64482790392010426181df007e23d42cd86c5017609ec12e804515d605741eb82a6808b05441778326808715ec28a85130016010426181df007e23d4152859b0cca1c3c16182c11c1e055412e80430dbe084413c86470baa0f5c05d82a680870554235804304f6191c2ea83d707e60c92021c12f06e500fe152859b0caa176c32b86490dc21c54332827904f602dc70782c3058207240aa825d0422096416286770d520e8c1d3846b089900d61528a910b360cec63c808306aa195432b81550c92199413c82c104ba084433b812f08d61d0c1b9400b8a22143c0058035054a13bc32b86650582095c021850f0a1a00fa021c257121e142401fc0670a8d00d62d8808f013601a4019c50919ce337c0ff8033011a15942b3855f04420112019cef519ce337c0ff80c10ace3b1a005c0950016223a00fc2c3006a0b02005c2a50a2614542bd859b0e8600c463c88f5098600f4221844907ae2284370801f00661b7406480cf001500f657580351d7500ee2898027005a145401781dd10d900d60a881288063176c32b87150cca328c161805b058100be24a82a50af6020c142835502aa195432c86570c921b1c33283f50996) (ReplayFast.packedGroup 3 0x16e429a8cef0022034c06682350e1a001c001839d09321b82000c01d00160034004800f00ae000400d80d100f6008200dc00b0fb2004c41b40018002253a00cc0011415005e0008884802b000450a400f8002003c00b8014801b000401b801d003200247ff88c90c8e003461b801f0b71006600d80178032005a010c001001601ac43d87d901a2001200ec00b00ae0222005c00b003a019200dc0091069002e005801b003a00244f1400b804e0074011802b0e86025400582070b7214d438686491ffe09ec3eb8025019a001c0ca839d0041009e013802b003a002448981b1009d009e00e8873001600740ee8cef00c9)) (q (ReplayFast.packedGroup 1 0x7400580010032002400a8013002d0006004800b13d20074005801f000222a42a6853503de33ba000c01f00020074009859b00161d1c002857f0a9a) (ReplayFast.packedGroup 0 0x7300ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24101 : (runProg 6 (evenMask 217) (s24101,get4 s24101 0) p24101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h26 h27 h28 h30 h38 h44 h64 h68 h76 h84 h90 h91 h93 h94 h102 h107 h114 h116 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s24101 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4995,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1064 93),Z5766,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2319,(R Z7747 u28 28),Z2319,Z2319⟩,Z3430⟩,⟨⟨(R u71 Z322 71),(R Z5150 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u27 Z1358 27),(R Z6062 u28 28),(R u27 Z1358 27),(R u27 Z1358 27)⟩,Z2491,Z3690⟩,⟨⟨(R u76 Z588 76),Z5290,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1760 u102 102),(R Z6961 u28 28),(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2772,Z3876⟩,⟨⟨(R Z783 u12 12),(R Z5672 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z2030,(R Z7440 u44 44),Z2030,Z2030⟩,(R u57 Z3032 57),(R (R Z4521 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5023 u107 107) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,(R Z5792 u107 107),Z1103,Z1103⟩,⟨(R u62 Z2351 62),(R Z7812 u44 44),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3495⟩,⟨⟨(R u71 Z362 71),(R (R Z5172 u84 84) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u27 Z1558 27),(R Z6362 u28 28),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u57 Z2522 57),Z3737⟩,⟨⟨(R u93 Z644 93),Z5588,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),Z7026,(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,(R u120 Z2855 120),Z4081⟩,⟨⟨Z804,(R Z5697 u114 114),Z804,Z804⟩,⟨(R u57 Z2095 57),(R Z7512 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 Z3181 62),(R Z4567 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5062 u38 38) u84 84) u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5817 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2406,Z3546⟩,⟨⟨(R u65 Z424 65),(R (R Z5247 u38 38) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6538 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2613,Z3783⟩,⟨⟨Z687,(R Z5611 u114 114),Z687,Z687⟩,⟨Z1871,(R Z7132 u28 28),Z1871,Z1871⟩,(R u120 (R u116 Z2917 116) 120),(R Z4163 u84 84)⟩,⟨⟨(R u26 Z873 26),(R (R (R Z5721 u38 38) u102 102) u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z2161 u58 58),(R Z7578 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3256,(R Z4687 u114 114)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z5128 u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1206 u56 56),(R Z5842 u114 114),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R Z2450 u107 107),Z3614⟩,⟨⟨(R u76 Z481 76),Z5269,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u1 Z1674 1),(R Z6891 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u116 (R (R Z2716 u84 84) u114 114) 116),Z3835⟩,⟨⟨(R u71 Z733 71),Z5648,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u7 Z1990 7),Z7299,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2956 121),(R Z4435 u107 107)⟩,⟨⟨(R u27 Z935 27),(R (R (R Z5741 u38 38) u102 102) u114 114),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z2280,(R Z7690 u28 28),Z2280,Z2280⟩,Z3373,(R (R Z4926 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5003 u38 38) u102 102) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,Z5772,Z1077,Z1077⟩,⟨Z2325,(R Z7753 u28 28),Z2325,Z2325⟩,Z3446⟩,⟨⟨(R u71 Z330 71),(R Z5156 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),Z6122,(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,(R Z2501 u128 128),Z3703⟩,⟨⟨(R u76 (R u68 Z592 68) 76),Z5294,(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨Z1767,Z6986,Z1767,Z1767⟩,(R u126 (R u120 Z2800 120) 126),Z3880⟩,⟨⟨(R u76 Z790 76),Z5680,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R Z7449 u28 28) u44 44),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,(R u121 Z3046 121),(R (R Z4528 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5034,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1124 u94 94),(R Z5798 u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u62 Z2364 62),Z7831,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3512⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z5178 u84 84) u114 114),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u27 Z1571 27),(R Z6410 u28 28),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u121 Z2550 121),Z3754⟩,⟨⟨Z654,Z5593,Z654,Z654⟩,⟨(R u68 Z1851 68),Z7060,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2862,(R Z4099 u114 114)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5708 u38 38) u102 102) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2105,(R Z7523 u28 28),Z2105,Z2105⟩,(R u126 Z3204 126),(R Z4607 u107 107)⟩⟩,⟨⟨⟨Z194,(R Z5066 u84 84),Z194,Z194⟩,⟨(R u71 Z1165 71),Z5822,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2413,Z3564⟩,⟨⟨Z440,Z5253,Z440,Z440⟩,⟨Z1637,(R Z6566 u28 28),Z1637,Z1637⟩,(R Z2635 u52 52),Z3801⟩,⟨⟨(R Z702 u94 94),(R Z5621 u107 107),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1911,(R Z7205 u28 28),Z1911,Z1911⟩,(R u57 Z2938 57),(R Z4183 u84 84)⟩,⟨⟨(R u26 Z881 26),(R (R (R Z5726 u38 38) u102 102) u114 114),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z2177,(R Z7589 u28 28),Z2177,Z2177⟩,(R (R Z3260 u125 125) u128 128),(R Z4908 u84 84)⟩⟩,⟨⟨⟨Z287,(R Z5133 u84 84),Z287,Z287⟩,⟨(R u120 Z1217 120),Z5848,(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2454,Z3619⟩,⟨⟨(R u27 Z512 27),Z5273,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R u65 Z1695 65),Z6920,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2740,Z3854⟩,⟨⟨(R u71 Z745 71),(R (R Z5655 u38 38) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1996 7),(R Z7303 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2963 121),(R Z4448 u114 114)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z5746 u38 38) u102 102),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u76 Z2286 76),(R Z7696 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3382,Z4979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5007 u38 38) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1089,(R Z5778 u114 114),Z1089,Z1089⟩,⟨Z2334,(R (R Z7763 u28 28) u44 44),Z2334,Z2334⟩,Z3455⟩,⟨⟨Z334,(R (R Z5160 u84 84) u107 107),Z334,Z334⟩,⟨(R u93 Z1485 93),(R Z6194 u28 28),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R Z2506 u128 128),Z3712⟩,⟨⟨Z621,(R Z5301 u114 114),Z621,Z621⟩,⟨Z1788,(R Z6996 u28 28),Z1788,Z1788⟩,Z2836,Z3884⟩,⟨⟨(R u76 Z796 76),Z5685,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u120 Z2073 120),(R Z7470 u44 44),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4539 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5042 u114 114),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1129,(R (R Z5803 u107 107) u114 114),Z1129,Z1129⟩,⟨(R u126 Z2384 126),Z7847,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3524⟩,⟨⟨(R u71 Z370 71),(R Z5186 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u93 Z1583 93),Z6431,(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2567,Z3760⟩,⟨⟨(R Z673 u30 30),(R (R Z5600 u38 38) u102 102),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1855,Z7074,Z1855,Z1855⟩,Z2877,(R Z4123 u84 84)⟩,⟨⟨(R u65 Z847 65),(R (R Z5712 u38 38) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2126 121),(R Z7528 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3211,Z4636⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5072 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5827 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2430,Z3570⟩,⟨⟨(R u26 Z459 26),(R (R Z5260 u38 38) u102 102),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6615 u44 44),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u116 Z2645 116),Z3808⟩,⟨⟨(R u7 Z710 7),(R Z5632 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1921 u102 102),(R Z7244 u44 44),(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u57 Z2943 57),Z4237⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5731 u38 38) u102 102),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z2186,(R (R Z7593 u28 28) u44 44),Z2186,Z2186⟩,Z3321,(R (R Z4912 u84 84) u107 107)⟩⟩,⟨⟨⟨(R Z297 u102 102),(R (R (R Z5141 u38 38) u84 84) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u120 Z1228 120),(R Z5856 u114 114),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R (R Z2477 u44 44) u64 64),Z3651⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R Z5278 u107 107),(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨(R u65 Z1703 65),Z6927,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2745,Z3861⟩,⟨⟨(R u71 Z751 71),(R (R Z5659 u38 38) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u71 Z2012 71),Z7347,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3018,Z4483⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5753 u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2295,(R Z7733 u28 28),Z2295,Z2295⟩,Z3388,Z4984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5015 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1098 u30 30),Z5785,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2345 u125 125),Z7781,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3470⟩,⟨⟨(R u7 Z342 7),(R (R Z5166 u84 84) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6299,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,(R u57 Z2515 57),Z3719⟩,⟨⟨Z632,Z5308,Z632,Z632⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z7012 u44 44),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R Z2850 u56 56),(R Z4051 u84 84)⟩,⟨⟨Z800,Z5692,Z800,Z800⟩,⟨Z2083,Z7480,Z2083,Z2083⟩,(R Z3120 u128 128),(R (R Z4548 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5052,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1139 7),(R Z5810 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2396 u102 102),Z3531⟩,⟨⟨(R u1 Z398 1),(R (R Z5236 u38 38) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1595 93),Z6462,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R (R Z2582 u52 52) u58 58),Z3776⟩,⟨⟨(R Z678 u30 30),(R (R Z5604 u38 38) u102 102),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u116 (R u68 Z1860 68) 116),(R Z7085 u28 28),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,(R u120 (R u116 Z2910 116) 120),(R (R (R Z4147 u38 38) u84 84) u102 102)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5717 u38 38) u102 102) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2141,Z7549,Z2141,Z2141⟩,(R Z3233 u64 64),Z4656⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5122 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1184,Z5837,Z1184,Z1184⟩,Z2441,Z3577⟩,⟨⟨(R u76 Z470 76),(R (R Z5264 u38 38) u102 102),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u1 Z1663 1),(R Z6674 u44 44),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u120 (R u116 Z2697 116) 120),Z3824⟩,⟨⟨(R u7 Z719 7),(R Z5639 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1981 7),(R Z7261 u44 44),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2951 121),Z4423⟩,⟨⟨(R u27 Z919 27),(R (R Z5736 u38 38) u102 102),(R u27 Z919 27),(R u27 Z919 27)⟩,⟨Z2204,(R Z7614 u44 44),Z2204,Z2204⟩,Z3333,(R Z4916 u84 84)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R (R Z5146 u38 38) u84 84) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5865,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,Z2482,Z3663⟩,⟨⟨(R u76 (R u68 Z583 68) 76),Z5285,(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨Z1720,Z6940,Z1720,Z1720⟩,(R Z2766 u125 125),Z3868⟩,⟨⟨Z774,Z5665,Z774,Z774⟩,⟨(R u71 Z2019 71),(R Z7401 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 (R u27 Z3022 27) 57),Z4500⟩,⟨⟨(R Z1044 u29 29),Z5761,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2310,(R Z7742 u28 28),Z2310,Z2310⟩,Z3417,Z4989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4996 u114 114),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1067 93),Z5767,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2320,(R Z7749 u28 28),Z2320,Z2320⟩,Z3441⟩,⟨⟨(R u71 Z324 71),(R (R Z5151 u84 84) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R u27 (R Z1362 u25 25) 27) u28 28),Z6070,(R (R u27 (R Z1362 u25 25) 27) u28 28),(R (R u27 (R Z1362 u25 25) 27) u28 28)⟩,Z2493,Z3691⟩,⟨⟨(R u76 (R u68 Z589 68) 76),Z5291,(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z6967 u44 44),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,(R u62 Z2777 62),Z3877⟩,⟨⟨(R u76 Z785 76),(R Z5673 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z2035,(R Z7445 u28 28),Z2035,Z2035⟩,(R u57 (R u27 Z3033 27) 57),(R (R Z4523 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5029,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,(R Z5794 u107 107),Z1105,Z1105⟩,⟨(R u62 Z2354 62),Z7816,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3498⟩,⟨⟨(R u71 Z363 71),(R Z5173 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u27 Z1559 27),(R Z6363 u28 28),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u57 Z2524 57),Z3738⟩,⟨⟨Z647,(R Z5589 u107 107),Z647,Z647⟩,⟨Z1846,(R Z7027 u44 44),Z1846,Z1846⟩,(R u120 Z2856 120),Z4083⟩,⟨⟨Z808,Z5698,Z808,Z808⟩,⟨(R u57 Z2097 57),Z7514,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u62 Z3182 62),Z4583⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5063 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),Z5818,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2407,Z3547⟩,⟨⟨(R u65 Z427 65),(R Z5249 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6542 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2626,Z3786⟩,⟨⟨Z693,Z5615,Z693,Z693⟩,⟨(R Z1893 u38 38),(R Z7163 u44 44),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u120 Z2920 120),(R (R Z4165 u84 84) u114 114)⟩,⟨⟨(R u26 Z875 26),(R (R (R Z5723 u38 38) u102 102) u107 107),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R Z2162 u44 44) u58 58),Z7581,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,Z3257,(R Z4688 u114 114)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5130 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1207 u56 56),Z5843,(R Z1207 u56 56),(R Z1207 u56 56)⟩,Z2451,Z3615⟩,⟨⟨Z484,Z5270,Z484,Z484⟩,⟨(R u65 Z1689 65),Z6894,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2719,Z3837⟩,⟨⟨(R u71 Z739 71),Z5652,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u7 Z1992 7),Z7300,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2957 121),Z4439⟩,⟨⟨Z940,(R (R (R Z5742 u38 38) u102 102) u114 114),Z940,Z940⟩,⟨(R u76 Z2281 76),(R Z7692 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3375,(R Z4931 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5004 u38 38) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R Z5774 u114 114),Z1079,Z1079⟩,⟨Z2326,(R (R Z7759 u28 28) u44 44),Z2326,Z2326⟩,Z3451⟩,⟨⟨(R u71 Z331 71),(R (R Z5157 u84 84) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u76 Z1439 76),(R Z6130 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R Z2503 u128 128),Z3707⟩,⟨⟨(R u76 Z595 76),Z5296,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1770,(R Z6988 u44 44),Z1770,Z1770⟩,(R u126 Z2807 126),Z3881⟩,⟨⟨(R u76 Z791 76),(R Z5681 u114 114),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z2055 u56 56),(R Z7450 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 Z3055 121),(R (R (R Z4531 u38 38) u102 102) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5036 u114 114),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1126 u94 94),(R Z5800 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u62 Z2367 62),(R Z7833 u44 44),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3515⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z5179 u84 84) u114 114),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R Z1577 u29 29),Z6415,(R Z1577 u29 29),(R Z1577 u29 29)⟩,(R u121 Z2551 121),Z3756⟩,⟨⟨Z657,Z5594,Z657,Z657⟩,⟨(R u116 Z1852 116),Z7061,(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2865,Z4107⟩,⟨⟨(R u65 Z840 65),(R (R Z5709 u38 38) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2115 121),(R Z7524 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3205 126),(R Z4619 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5068 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5823 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2418,Z3566⟩,⟨⟨(R u26 Z446 26),Z5254,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1638,(R Z6586 u44 44),Z1638,Z1638⟩,(R Z2637 u52 52),Z3803⟩,⟨⟨(R Z703 u94 94),(R Z5626 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1914,(R Z7217 u28 28),Z1914,Z1914⟩,(R u57 Z2939 57),(R Z4187 u84 84)⟩,⟨⟨(R u26 Z882 26),(R (R Z5727 u38 38) u102 102),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z2180,(R Z7590 u28 28),Z2180,Z2180⟩,(R (R Z3261 u125 125) u128 128),(R Z4909 u84 84)⟩⟩,⟨⟨⟨Z290,(R (R (R Z5138 u38 38) u84 84) u102 102),Z290,Z290⟩,⟨Z1222,Z5849,Z1222,Z1222⟩,Z2458,Z3620⟩,⟨⟨(R Z515 u12 12),Z5275,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1698 65),Z6924,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2741,Z3858⟩,⟨⟨(R u71 Z746 71),(R (R Z5656 u38 38) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1997 7),(R Z7316 u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u121 Z2964 121) u125 125),Z4467⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z5748 u38 38) u102 102),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u76 Z2287 76),(R Z7708 u44 44),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3384,(R (R Z4980 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5008 u38 38) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1092,Z5779,Z1092,Z1092⟩,⟨Z2336,(R (R Z7765 u28 28) u44 44),Z2336,Z2336⟩,Z3456⟩,⟨⟨(R u7 Z336 7),(R (R Z5161 u84 84) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u93 Z1487 93),(R Z6218 u44 44),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2507,Z3713⟩,⟨⟨(R Z625 u29 29),(R Z5302 u114 114),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1813 u67 67) u107 107),(R (R Z6997 u28 28) u44 44),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,Z2842,Z3885⟩,⟨⟨(R u76 Z797 76),Z5686,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u120 Z2075 120),Z7471,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4540 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5043 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),(R (R Z5805 u107 107) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u126 Z2386 126),Z3527⟩,⟨⟨(R u1 Z389 1),(R Z5188 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1588,(R Z6434 u44 44),Z1588,Z1588⟩,Z2570,Z3762⟩,⟨⟨(R Z675 u30 30),(R (R Z5601 u38 38) u102 102),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u68 Z1857 68),Z7075,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u120 (R u116 Z2905 116) 120),(R Z4139 u84 84)⟩,⟨⟨(R u65 Z849 65),(R (R Z5713 u38 38) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2128 121),(R Z7530 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3228,Z4643⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5115 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),Z5830,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2431,Z3572⟩,⟨⟨(R u26 Z460 26),(R (R Z5261 u38 38) u102 102),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z6638 u44 44),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u116 Z2646 116),Z3820⟩,⟨⟨(R u7 Z713 7),Z5633,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1922 u102 102),(R Z7249 u28 28),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u57 Z2945 57),Z4239⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z5732 u38 38) u102 102) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z2187,(R Z7594 u28 28),Z2187,Z2187⟩,Z3323,(R Z4913 u84 84)⟩⟩,⟨⟨⟨(R Z298 u102 102),(R (R (R (R Z5142 u38 38) u84 84) u102 102) u114 114),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1229 u84 84),(R Z5858 u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R Z2478 u64 64),Z3654⟩,⟨⟨(R u76 Z578 76),(R (R Z5279 u107 107) u114 114),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u65 Z1704 65),(R Z6928 u44 44),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2757,Z3863⟩,⟨⟨Z758,(R (R Z5661 u38 38) u102 102),Z758,Z758⟩,⟨(R u71 Z2013 71),(R Z7354 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3019 57),Z4484⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R Z5754 u107 107),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨Z2296,(R Z7734 u28 28),Z2296,Z2296⟩,Z3390,(R Z4985 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z5016,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1100 u30 30),Z5788,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2346 u125 125),(R Z7787 u44 44),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3471⟩,⟨⟨(R u7 Z343 7),(R Z5167 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z6310 u28 28),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R u57 Z2516 57),Z3722⟩,⟨⟨(R u93 Z635 93),Z5309,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1818,(R Z7018 u44 44),Z1818,Z1818⟩,(R u120 Z2852 120),Z4071⟩,⟨⟨(R u76 Z801 76),(R Z5693 u114 114),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u57 Z2086 57),(R Z7491 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4551 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5053,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),(R Z5812 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2401,Z3533⟩,⟨⟨(R u1 Z402 1),(R Z5241 u114 114),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1604 u91 91),(R Z6478 u44 44),(R Z1604 u91 91),(R Z1604 u91 91)⟩,(R (R Z2584 u52 52) u58 58),Z3778⟩,⟨⟨Z679,(R (R Z5606 u38 38) u102 102),Z679,Z679⟩,⟨(R u68 Z1862 68),(R Z7091 u44 44),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u120 (R u116 Z2911 116) 120),(R Z4151 u84 84)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5718 u38 38) u102 102) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2154,(R Z7557 u44 44),Z2154,Z2154⟩,(R Z3234 u64 64),Z4667⟩⟩,⟨⟨⟨Z247,(R Z5123 u84 84),Z247,Z247⟩,⟨Z1193,(R Z5838 u114 114),Z1193,Z1193⟩,Z2443,Z3579⟩,⟨⟨Z473,(R (R Z5266 u38 38) u102 102),Z473,Z473⟩,⟨(R u1 Z1666 1),(R Z6690 u44 44),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u120 (R u116 Z2698 116) 120),Z3825⟩,⟨⟨(R u7 Z720 7),(R Z5641 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1984 7),(R Z7274 u44 44),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2952 121),(R (R Z4425 u38 38) u102 102)⟩,⟨⟨(R u27 Z922 27),(R (R Z5737 u38 38) u102 102),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z2207,(R Z7623 u44 44),Z2207,Z2207⟩,Z3339,(R Z4917 u84 84)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R (R Z5147 u38 38) u84 84) u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5871,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,Z2484,Z3665⟩,⟨⟨(R u76 Z584 76),(R Z5286 u114 114),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1726,Z6941,Z1726,Z1726⟩,(R Z2767 u125 125),Z3873⟩,⟨⟨Z778,(R Z5666 u114 114),Z778,Z778⟩,⟨(R u71 Z2021 71),(R Z7413 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3029 57),Z4511⟩,⟨⟨(R u93 Z1051 93),(R Z5762 u114 114),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2313,(R Z7743 u28 28),Z2313,Z2313⟩,Z3424,(R (R Z4991 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4998,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1072,(R Z5768 u114 114),Z1072,Z1072⟩,⟨Z2321,(R (R Z7750 u28 28) u44 44),Z2321,Z2321⟩,Z3443⟩,⟨⟨(R u71 Z325 71),(R Z5152 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),(R Z6086 u44 44),(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,Z2495,Z3692⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R Z5292 u114 114),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨(R Z1762 u114 114),Z6976,(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u62 Z2781 62),Z3878⟩,⟨⟨Z787,(R (R Z5674 u107 107) u114 114),Z787,Z787⟩,⟨(R Z2052 u38 38),(R Z7446 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u57 (R u27 Z3034 27) 57),(R (R Z4524 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5030 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,(R Z5795 u107 107),Z1108,Z1108⟩,⟨(R u62 Z2358 62),(R Z7823 u44 44),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3505⟩,⟨⟨(R u71 Z364 71),(R Z5176 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u27 Z1560 27),Z6370,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u57 Z2525 57),Z3739⟩,⟨⟨Z652,Z5590,Z652,Z652⟩,⟨(R u116 Z1847 116),(R Z7031 u44 44),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u120 Z2859 120),(R Z4087 u107 107)⟩,⟨⟨Z811,Z5703,Z811,Z811⟩,⟨(R u57 Z2099 57),(R Z7518 u44 44),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u62 Z3191 62),Z4587⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),(R (R Z5064 u84 84) u107 107),(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨(R u71 Z1161 71),Z5819,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2409,Z3550⟩,⟨⟨(R u65 Z430 65),Z5251,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6550 u28 28),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2632,Z3787⟩,⟨⟨(R Z699 u94 94),(R Z5617 u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1894 u38 38),(R Z7167 u44 44),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u120 (R u116 Z2923 116) 120),(R (R Z4167 u84 84) u114 114)⟩,⟨⟨Z877,(R (R (R Z5724 u38 38) u102 102) u107 107),Z877,Z877⟩,⟨Z2167,(R Z7584 u44 44),Z2167,Z2167⟩,(R (R Z3258 u125 125) u128 128),Z4715⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z5131 u84 84),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1210,Z5845,Z1210,Z1210⟩,(R Z2452 u107 107),Z3616⟩,⟨⟨(R Z491 u90 90),(R Z5271 u114 114),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1692 65),(R Z6897 u44 44),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2725,Z3840⟩,⟨⟨(R u71 Z740 71),(R (R Z5653 u38 38) u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u7 Z1993 7),Z7301,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2961 121),Z4443⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z5743 u38 38) u102 102),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u76 Z2284 76),(R (R Z7693 u28 28) u44 44),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3378,Z4933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5005 u38 38) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,(R Z5775 u114 114),Z1082,Z1082⟩,⟨Z2330,(R Z7760 u28 28),Z2330,Z2330⟩,Z3452⟩,⟨⟨(R u71 Z332 71),(R (R Z5158 u84 84) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z6154 u44 44),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,(R Z2504 u128 128),Z3708⟩,⟨⟨Z599,(R Z5298 u114 114),Z599,Z599⟩,⟨Z1773,(R Z6993 u28 28),Z1773,Z1773⟩,(R u126 (R u120 Z2813 120) 126),Z3882⟩,⟨⟨Z794,Z5682,Z794,Z794⟩,⟨(R u120 Z2062 120),(R Z7457 u44 44),(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3071,(R (R Z4535 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5037,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1127 u94 94),(R Z5801 u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u126 Z2377 126),(R Z7837 u44 44),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3519⟩,⟨⟨(R u71 Z368 71),(R (R Z5181 u84 84) u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u93 Z1581 93),Z6419,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2556 u114 114),Z3757⟩,⟨⟨Z663,(R (R Z5598 u38 38) u102 102),Z663,Z663⟩,⟨(R u68 Z1853 68),Z7063,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2866,Z4115⟩,⟨⟨(R u65 Z843 65),(R (R Z5710 u38 38) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2117 121),(R Z7526 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3207 126),Z4623⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5069 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5824 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2423,Z3568⟩,⟨⟨(R u26 Z450 26),(R (R Z5258 u38 38) u102 102),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1649,(R Z6587 u44 44),Z1649,Z1649⟩,(R u116 Z2640 116),Z3805⟩,⟨⟨(R Z704 u94 94),Z5627,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1919 u102 102),(R Z7223 u44 44),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u57 Z2940 57),(R (R Z4211 u38 38) u102 102)⟩,⟨⟨(R u26 Z884 26),(R (R Z5728 u38 38) u102 102),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z2183,(R Z7591 u28 28),Z2183,Z2183⟩,Z3317,(R (R (R Z4910 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u120 Z1223 120),Z5852,(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2463,Z3644⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z5276,(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R u65 Z1700 65),Z6925,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2743,Z3859⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5657 u38 38) u102 102) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z2007 71),(R Z7322 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4472 u38 38) u102 102)⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R (R Z5749 u38 38) u102 102),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u76 Z2288 76),(R Z7714 u44 44),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3385,(R Z4982 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5010 u38 38) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,Z5782,Z1095,Z1095⟩,⟨(R Z2342 u125 125),(R Z7772 u44 44),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3458⟩,⟨⟨(R u7 Z337 7),(R (R Z5163 u84 84) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u93 Z1490 93),Z6238,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u57 Z2509 57),Z3715⟩,⟨⟨(R u93 Z628 93),Z5303,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1814 u67 67),(R Z7000 u28 28),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2843,Z3886⟩,⟨⟨Z798,(R Z5687 u114 114),Z798,Z798⟩,⟨(R u120 Z2076 120),(R Z7475 u44 44),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u116 Z3106 116),(R (R Z4545 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5046 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),(R (R Z5806 u107 107) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2390 126),Z3528⟩,⟨⟨(R u1 Z392 1),(R Z5189 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1589,(R Z6435 u44 44),Z1589,Z1589⟩,Z2579,Z3763⟩,⟨⟨(R Z676 u30 30),(R (R (R Z5602 u38 38) u102 102) u114 114),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u116 Z1858 116),Z7077,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u120 Z2907 120),(R Z4140 u84 84)⟩,⟨⟨(R u65 Z851 65),(R (R Z5715 u38 38) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2131 u107 107),(R Z7542 u44 44),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3231,Z4647⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5120 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),Z5833,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2435,Z3574⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5262 u38 38) u102 102) u114 114),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1657 u128 128),(R Z6639 u44 44),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u116 Z2647 116),Z3821⟩,⟨⟨(R u7 Z714 7),Z5634,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1923,(R Z7250 u28 28),Z1923,Z1923⟩,(R (R u57 (R Z2948 u25 25) 57) u58 58),Z4247⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z5733 u38 38) u102 102),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z2188,(R Z7596 u28 28),Z2188,Z2188⟩,Z3325,(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R (R Z5143 u38 38) u84 84) u102 102),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5859 u114 114),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R (R Z2480 u44 44) u64 64),Z3656⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R Z5281 u107 107),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨Z1706,Z6938,Z1706,Z1706⟩,Z2758,Z3864⟩,⟨⟨Z761,(R (R Z5662 u38 38) u102 102),Z761,Z761⟩,⟨(R u71 Z2016 71),Z7364,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3020 57),Z4487⟩,⟨⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R (R Z5755 u107 107) u114 114),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨Z2300,(R (R Z7737 u28 28) u44 44),Z2300,Z2300⟩,Z3413,Z4986⟩⟩⟩,⟨⟨⟨⟨Z35,Z5020,Z35,Z35⟩,⟨(R Z1101 u30 30),(R Z5789 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2347 u125 125),(R Z7791 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3472⟩,⟨⟨(R u7 Z344 7),(R Z5170 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z6334 u44 44),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R u57 Z2518 57),Z3733⟩,⟨⟨(R u93 Z637 93),Z5312,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1819,Z7022,Z1819,Z1819⟩,(R u120 Z2853 120),Z4075⟩,⟨⟨(R u76 Z802 76),(R Z5694 u114 114),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u57 Z2089 57),(R Z7497 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4555 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5056,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1145 7),(R Z5813 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2402,Z3534⟩,⟨⟨(R u65 Z418 65),Z5243,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1606,(R Z6518 u44 44),Z1606,Z1606⟩,(R Z2585 u58 58),Z3780⟩,⟨⟨Z680,Z5609,Z680,Z680⟩,⟨(R u116 (R u68 Z1863 68) 116),(R Z7097 u28 28),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,(R u120 Z2914 120),(R Z4159 u84 84)⟩,⟨⟨Z859,(R (R (R (R Z5719 u38 38) u102 102) u107 107) u114 114),Z859,Z859⟩,⟨(R (R Z2157 u44 44) u58 58),(R Z7561 u44 44),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,(R Z3235 u64 64),Z4671⟩⟩,⟨⟨⟨Z261,(R Z5125 u84 84),Z261,Z261⟩,⟨Z1196,(R Z5839 u114 114),Z1196,Z1196⟩,(R Z2448 u107 107),Z3606⟩,⟨⟨(R u76 Z477 76),(R (R Z5267 u38 38) u102 102),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u1 Z1668 1),(R Z6691 u44 44),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u116 Z2700 116),Z3830⟩,⟨⟨(R u7 Z723 7),(R Z5642 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1986 7),(R Z7283 u44 44),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2953 121),(R (R Z4427 u38 38) u102 102)⟩,⟨⟨(R u27 Z926 27),(R (R (R Z5738 u38 38) u102 102) u114 114),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R Z2210 u44 44),(R Z7627 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3341,(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5148 u84 84) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5939 u44 44),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,Z2485,Z3668⟩,⟨⟨(R u76 (R u68 Z586 68) 76),Z5287,(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨Z1732,(R Z6942 u44 44),Z1732,Z1732⟩,(R Z2769 u125 125),Z3874⟩,⟨⟨(R Z779 u12 12),Z5668,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u71 Z2022 71),(R Z7419 u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3030 57),(R (R Z4515 u38 38) u102 102)⟩,⟨⟨(R u93 Z1054 93),Z5763,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2316,(R (R Z7744 u28 28) u44 44),Z2316,Z2316⟩,Z3425,Z4992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5002 u38 38) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,Z5770,Z1076,Z1076⟩,⟨Z2323,(R Z7751 u28 28),Z2323,Z2323⟩,Z3445⟩,⟨⟨(R u71 Z326 71),(R Z5153 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),Z6115,(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,Z2498,Z3696⟩,⟨⟨(R u76 Z591 76),Z5293,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1764 u102 102) u114 114),(R Z6982 u28 28),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,(R u62 Z2790 62),Z3879⟩,⟨⟨Z788,(R Z5679 u107 107),Z788,Z788⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z7448 u28 28),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R u121 Z3045 121),(R (R Z4527 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5031,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1123 u94 94),(R (R Z5796 u107 107) u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u62 Z2360 62),(R Z7827 u44 44),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3509⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z5177 u84 84),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1562,(R Z6386 u44 44),Z1562,Z1562⟩,(R u121 Z2544 121),Z3741⟩,⟨⟨Z653,(R Z5592 u114 114),Z653,Z653⟩,⟨Z1849,(R Z7049 u44 44),Z1849,Z1849⟩,(R u120 Z2860 120),Z4091⟩,⟨⟨(R u1 Z814 1),Z5704,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2100 57),(R Z7522 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z5065 u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u71 Z1163 71),Z5821,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2411,Z3563⟩,⟨⟨(R u65 Z431 65),(R Z5252 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z6554 u28 28) u44 44),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2634 u52 52),Z3789⟩,⟨⟨(R Z701 u94 94),(R (R Z5619 u107 107) u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1897,(R Z7198 u44 44),Z1897,Z1897⟩,(R (R u120 Z2928 120) u128 128),(R Z4169 u84 84)⟩,⟨⟨(R u26 Z879 26),(R (R Z5725 u38 38) u102 102),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z2171,(R Z7588 u28 28),Z2171,Z2171⟩,(R (R Z3259 u125 125) u128 128),(R Z4904 u84 84)⟩⟩,⟨⟨⟨Z285,(R (R Z5132 u84 84) u114 114),Z285,Z285⟩,⟨(R u120 Z1212 120),Z5846,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R Z2453 u107 107),Z3618⟩,⟨⟨(R u27 Z509 27),Z5272,(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R u65 Z1694 65),(R Z6913 u44 44),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2731,Z3841⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5654 u38 38) u102 102) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1995 7),Z7302,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2962 121),(R Z4447 u114 114)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5745 u38 38) u102 102),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2285,(R Z7694 u28 28),Z2285,Z2285⟩,Z3380,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5006 u38 38) u102 102) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,(R Z5777 u114 114),Z1088,Z1088⟩,⟨Z2332,(R Z7762 u28 28),Z2332,Z2332⟩,Z3454⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z5159 u84 84) u107 107) u114 114),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u93 Z1484 93),(R Z6155 u44 44),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R Z2505 u128 128),Z3710⟩,⟨⟨(R Z620 u29 29),(R Z5299 u114 114),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1787,(R Z6994 u28 28),Z1787,Z1787⟩,Z2825,Z3883⟩,⟨⟨(R u76 Z795 76),Z5683,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u120 Z2064 120),(R Z7464 u44 44),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z4537 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5040,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1128 u94 94),(R (R Z5802 u107 107) u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u126 Z2380 126),(R Z7843 u44 44),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3521⟩,⟨⟨(R u71 Z369 71),(R (R Z5182 u84 84) u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u93 Z1582 93),Z6423,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2566,Z3759⟩,⟨⟨Z665,(R (R (R Z5599 u38 38) u102 102) u107 107),Z665,Z665⟩,⟨(R u116 (R u68 Z1854 68) 116),(R Z7064 u44 44),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,Z2868,Z4119⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5711 u38 38) u102 102) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2119 121),(R (R Z7527 u28 28) u44 44),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z4635⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5071 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5826 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2429,Z3569⟩,⟨⟨(R u26 Z457 26),(R (R (R Z5259 u38 38) u102 102) u107 107),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6614 u44 44),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u116 Z2644 116),Z3806⟩,⟨⟨(R u7 Z707 7),Z5628,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1920 u102 102),Z7241,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u57 Z2942 57),(R Z4231 u114 114)⟩,⟨⟨Z887,(R (R Z5730 u38 38) u102 102),Z887,Z887⟩,⟨Z2185,(R Z7592 u28 28),Z2185,Z2185⟩,Z3319,(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R (R (R Z5140 u38 38) u84 84) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u120 Z1224 120),(R Z5855 u114 114),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R (R Z2475 u44 44) u64 64),Z3645⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R Z5277 u107 107),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R u65 Z1701 65),Z6926,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2744,Z3860⟩,⟨⟨(R u71 Z749 71),(R (R Z5658 u38 38) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u71 Z2010 71),Z7337,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 (R u121 Z2997 121) 126),Z4481⟩,⟨⟨Z971,(R (R Z5752 u38 38) u102 102),Z971,Z971⟩,⟨(R Z2289 u107 107),(R Z7723 u44 44),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3386,Z4983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5011 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1097 u30 30),Z5784,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2344 u125 125),(R Z7778 u44 44),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3469⟩,⟨⟨(R u7 Z338 7),(R Z5165 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z6279 u44 44),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R u57 Z2512 57),Z3716⟩,⟨⟨(R u93 Z631 93),Z5306,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R Z1815 u67 67) u107 107),Z7003,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R Z2848 u56 56),(R Z4049 u84 84)⟩,⟨⟨Z799,Z5689,Z799,Z799⟩,⟨(R Z2078 u102 102),(R Z7479 u44 44),(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R u116 Z3117 116),(R (R Z4547 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5050,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),(R Z5807 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u126 Z2393 126),Z3530⟩,⟨⟨(R u1 Z396 1),(R Z5192 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u93 Z1594 93),Z6447,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R (R Z2581 u52 52) u58 58),Z3775⟩,⟨⟨(R Z677 u30 30),(R (R Z5603 u38 38) u102 102),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u68 Z1859 68),(R Z7078 u44 44),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u120 Z2908 120),(R Z4144 u84 84)⟩,⟨⟨(R u65 Z853 65),(R (R Z5716 u38 38) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2136,(R Z7548 u44 44),Z2136,Z2136⟩,(R Z3232 u64 64),(R Z4651 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5121 u84 84) u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,Z5834,Z1182,Z1182⟩,Z2437,Z3575⟩,⟨⟨(R u76 Z467 76),(R (R Z5263 u38 38) u102 102),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6659 u44 44),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2665,Z3823⟩,⟨⟨(R u7 Z716 7),(R Z5638 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1977,(R Z7252 u28 28),Z1977,Z1977⟩,(R u121 Z2949 121),Z4248⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5734 u38 38) u102 102),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z2202,(R Z7608 u44 44),Z2202,Z2202⟩,Z3326,(R (R Z4915 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R (R Z5144 u38 38) u84 84) u102 102),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5862 u114 114),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2481,Z3661⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R Z5283 u107 107),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨Z1712,Z6939,Z1712,Z1712⟩,Z2761,Z3866⟩,⟨⟨Z768,Z5664,Z768,Z768⟩,⟨(R u71 Z2018 71),(R Z7392 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3021 57),(R Z4492 u114 114)⟩,⟨⟨Z1023,(R Z5759 u107 107),Z1023,Z1023⟩,⟨Z2304,(R Z7741 u28 28),Z2304,Z2304⟩,Z3415,Z4987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5021 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1102 u30 30),(R (R Z5790 u107 107) u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2348,Z7809,Z2348,Z2348⟩,Z3475⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z5171 u84 84),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1553,Z6354,Z1553,Z1553⟩,(R u57 Z2521 57),Z3735⟩,⟨⟨(R u93 Z641 93),(R (R Z5587 u38 38) u102 102),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R (R Z1843 u4 4) u44 44) u52 52),Z7024,(R (R (R Z1843 u4 4) u44 44) u52 52),(R (R (R Z1843 u4 4) u44 44) u52 52)⟩,(R u120 Z2854 120),(R (R Z4079 u38 38) u102 102)⟩,⟨⟨(R u76 Z803 76),(R Z5696 u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u57 Z2091 57),Z7498,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u62 (R u57 Z3130 57) 62),Z4559⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5060 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5816 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2404,Z3545⟩,⟨⟨(R u65 Z421 65),Z5245,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1614,(R Z6534 u28 28),Z1614,Z1614⟩,(R (R Z2586 u52 52) u58 58),Z3782⟩,⟨⟨Z682,Z5610,Z682,Z682⟩,⟨(R u116 (R u68 Z1864 68) 116),(R Z7103 u44 44),(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,(R u120 (R u116 Z2916 116) 120),(R Z4160 u84 84)⟩,⟨⟨Z864,(R (R (R Z5720 u38 38) u102 102) u107 107),Z864,Z864⟩,⟨(R (R Z2159 u44 44) u58 58),(R Z7568 u28 28),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,Z3254,(R Z4685 u114 114)⟩⟩,⟨⟨⟨Z268,(R (R (R Z5127 u38 38) u84 84) u102 102),Z268,Z268⟩,⟨(R Z1205 u56 56),(R Z5841 u114 114),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R Z2449 u107 107),Z3613⟩,⟨⟨(R u76 Z479 76),(R Z5268 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u1 Z1672 1),(R Z6699 u44 44),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u120 (R u116 Z2709 116) 120),Z3833⟩,⟨⟨(R u7 Z725 7),Z5643,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1987 7),(R Z7287 u44 44),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2955 121),Z4431⟩,⟨⟨(R u27 Z932 27),(R (R (R Z5739 u38 38) u102 102) u114 114),(R u27 Z932 27),(R u27 Z932 27)⟩,⟨Z2279,(R Z7689 u28 28),Z2279,Z2279⟩,Z3372,(R Z4920 u84 84)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5149 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6054,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,Z2489,Z3689⟩,⟨⟨(R u76 (R u68 Z587 68) 76),Z5288,(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z6949 u28 28),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,(R Z2770 u125 125),Z3875⟩,⟨⟨(R Z780 u12 12),Z5670,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u71 Z2023 71),(R Z7434 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 (R u27 Z3031 27) 57),(R (R (R Z4519 u38 38) u102 102) u107 107)⟩,⟨⟨(R u93 Z1058 93),Z5764,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2318,(R Z7745 u28 28),Z2318,Z2318⟩,Z3427,Z4994⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24101 ok24101)
