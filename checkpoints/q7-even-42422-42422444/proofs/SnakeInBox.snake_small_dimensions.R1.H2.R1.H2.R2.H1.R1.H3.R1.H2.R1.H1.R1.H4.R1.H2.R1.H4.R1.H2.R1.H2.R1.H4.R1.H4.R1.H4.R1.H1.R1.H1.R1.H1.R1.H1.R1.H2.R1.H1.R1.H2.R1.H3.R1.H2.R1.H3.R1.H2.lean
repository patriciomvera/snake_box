import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s35567 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440987) (lf 828759099465662500) (lf 90117)) (node (lf 2885984291) (lf 1035947770123173978) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 8486511200076538052698) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960227) (lf 15570763784) (lf 16040960227) (lf 16040960227))) (node (node (lf 95117487743109) (lf 9060384779) (lf 7305703380186586021930) (lf 95117487743109)) (node (lf 11068262641749675245580) (lf 1008900880973856812) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465223) (lf 134702523695130) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 1044925282898968588) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 9060139060) (lf 1044943978355015748) (lf 12013756563)) (node (lf 34638307680279) (lf 119852807913524) (lf 34638307680279) (lf 34638307680279)) (node (lf 16711950553) (lf 118760007491646) (lf 16711950553) (lf 16711950553)) (node (lf 3227907) (lf 1044942875622146068) (lf 3227907) (lf 3227907))) (node (node (lf 88521223397517) (lf 1116994971229945914) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416589985) (lf 8486511182484352008250) (lf 12416589985) (lf 12416589985)) (node (lf 123710025212121) (lf 882787994900283400) (lf 123710025212121) (lf 123710025212121)) (node (lf 3457325) (lf 7305649328194964455450) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3424613) (lf 972886382169604132) (lf 1204363)) (node (lf 3557072931) (lf 1117019160485757030) (lf 3557072931) (lf 3557072931)) (node (lf 1044953874766045382) (lf 82471626653704) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1957999) (lf 999907975236206600) (lf 1957999) (lf 1957999))) (node (node (lf 647199) (lf 900805696441352220) (lf 127555698294832) (lf 647199)) (node (lf 103915460010125) (lf 900814489246040108) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 1103473179177041956) (lf 14966972615) (lf 14966972615)) (node (lf 136905775456473) (lf 127555697999884) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 47832447049751) (lf 119855827861556) (lf 47832447049751) (lf 47832447049751)) (node (lf 11585104751532957909018) (lf 1117019159478976564) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610245066907) (lf 134705745313866) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 8191075027137100775446) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615890572) (lf 1008916274136809483) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13624713411) (lf 1117002666804412488) (lf 13624713411) (lf 13624713411)) (node (lf 9445746397716005126304) (lf 101165807435784) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3440955) (lf 7453340374375221149722) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630814725) (lf 3359091) (lf 882806693175001126) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 1116978477548355612) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 134705073340424) (lf 1679437) (lf 1679437)) (node (lf 7449747505) (lf 6124985642184786214924) (lf 7449747505) (lf 7449747505))) (node (node (lf 1695919) (lf 1035913683047514123) (lf 972891880533131312) (lf 1695919)) (node (lf 4228243495) (lf 102258474139700) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556937) (lf 1103490771497566246) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007277) (lf 7010456383720266088468) (lf 2007277) (lf 2007277))) (node (node (lf 101165808402580) (lf 112159514787894) (lf 101165808402580) (lf 101165808402580)) (node (lf 12685107373) (lf 123151745450038) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034775) (lf 693631310173929480) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277079) (lf 828759098526138390) (lf 3277079) (lf 3277079))) (node (node (lf 10671579287) (lf 9060401236) (lf 10671579287) (lf 10671579287)) (node (lf 97926090784102505085681668) (lf 981896874993287244) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 936838887815544840) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 828753601639006240) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740205138888510980100) (lf 3391869) (lf 7674737338654227218470) (lf 9740205138888510980100)) (node (lf 10994466657705893576714) (lf 1116978477548601372) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130305886871693) (lf 1103475377126588436) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023669) (lf 7453160222693544607756) (lf 2023669) (lf 2023669))) (node (node (lf 11879587985) (lf 900814492534374444) (lf 127556906319946) (lf 11879587985)) (node (lf 401453) (lf 1144016568389681204) (lf 401453) (lf 401453)) (node (lf 14698569875) (lf 1103490772168654896) (lf 14698569875) (lf 14698569875)) (node (lf 140204310388927) (lf 7674593213570546450452) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 102815008776339) (lf 139647305891894) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325151) (lf 8043681238323460374586) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862815) (lf 747678904554258440) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326241) (lf 972886381230080022) (lf 3326241) (lf 3326241))) (node (node (lf 123705863954589) (lf 119855827861590) (lf 123705863954589) (lf 123705863954589)) (node (lf 98530627489893313900199942) (lf 1035947767908483156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941383) (lf 909820588183601160) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211601) (lf 7453340377673756033056) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286731) (lf 3162463) (lf 972874287541518372) (lf 286731)) (node (lf 6644129827) (lf 1117012563684425818) (lf 6644129827) (lf 6644129827)) (node (lf 119310502125765) (lf 9372063002007264231514) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040878283) (lf 909831583300042760) (lf 16040878283) (lf 16040878283))) (node (node (lf 95118293049477) (lf 136348502523915) (lf 936849888971980842) (lf 95118293049477)) (node (lf 1351106279510409228) (lf 837764092583657516) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989323) (lf 134705744920602) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 7453232280287582666764) (lf 7986798679) (lf 7986798679))) (node (node (lf 46731190509587) (lf 102258474123275) (lf 999917877686157380) (lf 46731190509587)) (node (lf 65424633159703) (lf 139646433132596) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909905995) (lf 936856482887630916) (lf 52232909905995) (lf 52232909905995)) (node (lf 3350935) (lf 7674755343157132083220) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186381) (lf 1144016568389681163) (lf 103914386186381) (lf 103914386186381)) (node (lf 1153025970829459632) (lf 9372062984415078187066) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 123710025179297) (lf 118757322309640) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391797) (lf 828753601236353050) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 3359079) (lf 999917875538673700) (lf 1597587)) (node (lf 3557138469) (lf 1144040757645852683) (lf 3557138469) (lf 3557138469)) (node (lf 99739700883462732043010058) (lf 91267719806984) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523735119) (lf 999910174259494920) (lf 8523735119) (lf 8523735119))) (node (node (lf 1187975) (lf 918820090991050763) (lf 7453367408067613327408) (lf 1187975)) (node (lf 8707655931444491223180) (lf 9150485875051465343020) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523156041) (lf 1103489671851704356) (lf 44535523156041) (lf 44535523156041)) (node (lf 9445854497302812360888) (lf 7674737324360576057356) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 84023517546408279781031942) (lf 126452897726516) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105016045559963) (lf 1008908577555300406) (lf 105016045559963) (lf 105016045559963)) (node (lf 999920078253867162) (lf 1103512764549021776) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162383) (lf 7453223278585886048278) (lf 3162383) (lf 3162383))) (node (node (lf 4228128799) (lf 112159246417996) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 1117002666804428872) (lf 14161600707) (lf 14161600707)) (node (lf 843875) (lf 909815090625380360) (lf 843875) (lf 843875)) (node (lf 3162431) (lf 7453376403172240179226) (lf 3162431) (lf 3162431)))) (node (node (node (lf 11074183301) (lf 3506547) (lf 118759605190694) (lf 11074183301)) (node (lf 126455045701766) (lf 9150422815860589019164) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535388872717) (lf 1103473177566429196) (lf 44535388872717) (lf 44535388872717)) (node (lf 24696717360) (lf 7010429357724455305228) (lf 24696717360) (lf 24696717360))) (node (node (lf 2214731789) (lf 1116978478823964700) (lf 127556101013566) (lf 2214731789)) (node (lf 11879702695) (lf 5771804724) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322191048) (lf 134704671277094) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1941693) (lf 7010483405318030360596) (lf 1941693) (lf 1941693))) (node (node (lf 118759605141652) (lf 9060401206) (lf 118759605141652) (lf 118759605141652)) (node (lf 12684992669) (lf 126450683002934) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701911) (lf 765688905285599240) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195163) (lf 891813891356016662) (lf 3195163) (lf 3195163))) (node (node (lf 14966579351) (lf 119852807913483) (lf 14966579351) (lf 14966579351)) (node (lf 918844288368394372) (lf 981896874993303628) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 61029808136231) (lf 101166210138120) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490121) (lf 972868789714862112) (lf 3490121) (lf 3490121)))) (node (node (node (lf 352267) (lf 3506557) (lf 7674755353052736733222) (lf 352267)) (node (lf 11745468587) (lf 9150566931048665137180) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301325) (lf 1103492969312894996) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023651) (lf 828747003226963980) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 94563637493771) (lf 127557308973136) (lf 1204243)) (node (lf 1466419) (lf 981894675969933364) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 134703329247300) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1153061708850118846) (lf 8191120062033862934548) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 6862900449933387776138) (lf 918836587625283642) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819341497) (lf 9371846811632964010042) (lf 12819341497) (lf 12819341497)) (node (lf 1008928926708908190) (lf 882786895388639240) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309863) (lf 972891878788300822) (lf 3309863) (lf 3309863))) (node (node (lf 10805813393) (lf 123151745466379) (lf 10805813393) (lf 10805813393)) (node (lf 113812943986883) (lf 1144037459110920276) (lf 113812943986883) (lf 113812943986883)) (node (lf 9076870068535266394278) (lf 891809487940616200) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375445) (lf 972891879459389472) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1106053) (lf 3342687) (lf 891813892295540772) (lf 1106053)) (node (lf 15235063971) (lf 1035951068658057312) (lf 15235063971) (lf 15235063971)) (node (lf 128107668906183) (lf 9372063008604333998182) (lf 128107668906183) (lf 128107668906183)) (node (lf 130857723248842) (lf 891820483057057800) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 6346382602072256233604) (lf 85770967089180) (lf 7674755355251759988778) (lf 6346382602072256233604)) (node (lf 103915460059301) (lf 837764094328520748) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 1103489671583268896) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 7453277316283856453644) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182836931262867980292) (lf 109960491499572) (lf 972891882009526342) (lf 10182836931262867980292)) (node (lf 11437512780695877238806) (lf 136347495612468) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765696389844703002650) (lf 1103512763743715396) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3383707) (lf 5903651740395191353366) (lf 3383707) (lf 3383707))) (node (node (lf 121506840682637) (lf 109960223162440) (lf 121506840682637) (lf 121506840682637)) (node (lf 1153024871049330848) (lf 8265060189303468556360) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 123709890896033) (lf 101165404733448) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522869) (lf 828755800259641370) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 7453250308979743342630) (lf 1409359877)) (node (lf 11074289796) (lf 7379472334386467536924) (lf 11074289796) (lf 11074289796)) (node (lf 120410416455883) (lf 134702925594632) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114718439) (lf 127557308121096) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302667) (lf 85771235786780) (lf 7674737344151785357360) (lf 1302667)) (node (lf 1433647) (lf 1116987273641623596) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 134705745002532) (lf 53331750395977) (lf 53331750395977)) (node (lf 1040507) (lf 127557845483532) (lf 1040507) (lf 1040507))) (node (node (lf 14563860629) (lf 136347495333899) (lf 14563860629) (lf 14563860629)) (node (lf 105015911276699) (lf 109956934729782) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305051) (lf 15571026043) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 7305658333195195957270) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 981896874993221643) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 9150566955237920948296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 127554086502408) (lf 15504007331) (lf 15504007331)) (node (lf 3309887) (lf 1044946174559731738) (lf 3309887) (lf 3309887)))) (node (node (node (lf 73735) (lf 3424633) (lf 7453340380972290916390) (lf 73735)) (node (lf 2617548809) (lf 8043681221830785957916) (lf 2617548809) (lf 2617548809)) (node (lf 1495239061920055308) (lf 891789700288266252) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 974899) (lf 7674512144379207122956) (lf 974899) (lf 974899))) (node (node (lf 3288473609) (lf 94567060111404) (lf 118760410644548) (lf 3288473609)) (node (lf 12819226795) (lf 139646432886836) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322158224) (lf 134705745018918) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 69826438225983) (lf 6493992585651732906004) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590831888008332066826) (lf 123154362794038) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732412989545260630046) (lf 1117012562409111606) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 69825364418591) (lf 891789696731021320) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326235) (lf 127555698081814) (lf 3326235) (lf 3326235))) (node (node (lf 53328528793629) (lf 123154631229524) (lf 53328528793629) (lf 53328528793629)) (node (lf 112163609419908) (lf 9150566957436944203852) (lf 112163609419908) (lf 112163609419908)) (node (lf 128108608643271) (lf 909818389160312840) (lf 128108608643271) (lf 128108608643271)) (node (lf 3293515) (lf 7305703374689027883040) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1400971) (lf 3408255) (lf 972891879862042662) (lf 1400971)) (node (lf 12550791339) (lf 9371981903129110954012) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898132676) (lf 101165137092630) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859763) (lf 972862191302819852) (lf 1859763) (lf 1859763))) (node (node (lf 5570256915) (lf 981879286095626284) (lf 7305793463174249873470) (lf 5570256915)) (node (lf 3691405347) (lf 1144024264971190324) (lf 3691405347) (lf 3691405347)) (node (lf 47834326425623) (lf 114361558327376) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249067257) (lf 891813891221798932) (lf 17249067257) (lf 17249067257))) (node (node (lf 8043618172539877081226) (lf 102260353220619) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819308705) (lf 1008908577555513402) (lf 12819308705) (lf 12819308705)) (node (lf 1144036915530023070) (lf 118757188075528) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3522857) (lf 6051252716781923729434) (lf 3522857) (lf 3522857))) (node (node (lf 123705863938193) (lf 126453166162006) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486430125394151096454) (lf 1008926169741606998) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870067985174806694) (lf 127555160375304) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490133) (lf 828753601907441700) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 7453340379872779288612) (lf 1597573)) (node (lf 12013887651) (lf 1117015862219309152) (lf 12013887651) (lf 12013887651)) (node (lf 128107668971721) (lf 16443572347) (lf 128107668971721) (lf 128107668971721)) (node (lf 130857051963562) (lf 127556502716424) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 7527046286980775231620) (lf 85771235541020) (lf 909828291610361904) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 9150422824656682041388) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 936836691678330912) (lf 16040730831) (lf 16040730831)) (node (lf 25233924214) (lf 909828289194442764) (lf 25233924214) (lf 25233924214))) (node (node (lf 85771907383428) (lf 9060384820) (lf 999917878491463760) (lf 85771907383428)) (node (lf 1531963) (lf 1144034160575987764) (lf 1531963) (lf 1531963)) (node (lf 122610379350219) (lf 134705745281094) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260681) (lf 7010483406417541988374) (lf 3260681) (lf 3260681))) (node (node (lf 8117288054694580748428) (lf 109960491614280) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5033746499) (lf 109956934828104) (lf 5033746499) (lf 5033746499)) (node (lf 141302345375905) (lf 738678302235164680) (lf 141302345375905) (lf 141302345375905)) (node (lf 3473719) (lf 891813891624452122) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2483134469) (lf 3408241) (lf 7674638259462424887334) (lf 2483134469)) (node (lf 3691307043) (lf 1008892084880834588) (lf 3691307043) (lf 3691307043)) (node (lf 13893198019) (lf 134703730999304) (lf 13893198019) (lf 13893198019)) (node (lf 17114718383) (lf 5534689831825006821388) (lf 17114718383) (lf 17114718383))) (node (node (lf 1433735) (lf 981870486713761803) (lf 7674755358550294872112) (lf 1433735)) (node (lf 7449485359) (lf 9150566939844758159404) (lf 7449485359) (lf 7449485359)) (node (lf 101553310987325458780586000) (lf 792724802137096230) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105589) (lf 7453160227091591118868) (lf 2105589) (lf 2105589))) (node (node (lf 12416458901) (lf 102263641554998) (lf 12416458901) (lf 12416458901)) (node (lf 855787295844221082) (lf 1117002666804314166) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101304989) (lf 134706148212846) (lf 15101304989) (lf 15101304989)) (node (lf 3227925) (lf 8191102048734865047574) (lf 3227925) (lf 3227925))) (node (node (lf 10805829787) (lf 1035940071326973963) (lf 10805829787) (lf 10805829787)) (node (lf 5167980613) (lf 9371954905720602493000) (lf 5167980613) (lf 5167980613)) (node (lf 23891558468) (lf 855774093314916360) (lf 23891558468) (lf 23891558468)) (node (lf 3227973) (lf 7305649331493499338784) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1237127) (lf 3539321) (lf 972885282792177702) (lf 1237127)) (node (lf 162730271342600) (lf 9371846795140289593372) (lf 162730271342600) (lf 162730271342600)) (node (lf 114912724082829) (lf 134705744805900) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 8781316788803793485836) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 94567328563244) (lf 118760544862278) (lf 5436219409)) (node (lf 16040583343) (lf 981886979388424244) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 1103492970789290026) (lf 6107603027) (lf 6107603027)) (node (lf 141304358887647) (lf 6494001592850987663380) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 120407194837147) (lf 136348502523958) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325103) (lf 1144050653250650166) (lf 12819325103) (lf 12819325103)) (node (lf 123710025195727) (lf 675621309442588680) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178785) (lf 972885281718435862) (lf 3178785) (lf 3178785))) (node (node (lf 1297089471455674384) (lf 136347495596043) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 56630687899719) (lf 119852807929940) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777063) (lf 127554489204744) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457357) (lf 891813892027105312) (lf 3457357) (lf 3457357)))) (node (node (node (lf 80999653353768227677749252) (lf 85770966892555) (lf 127557845696550) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 900814488306352172) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854107422429315212) (lf 134704671146006) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 7305631306099873546252) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 1035922479140667403) (lf 972891881472655422) (lf 14161191059)) (node (lf 169328347856932) (lf 1035940071326974004) (lf 169328347856932) (lf 169328347856932)) (node (lf 12618104422856248672278) (lf 1103489673596534846) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105593) (lf 7305793440084505690132) (lf 2105593) (lf 2105593))) (node (node (lf 15944730714125) (lf 1008908580441292858) (lf 15944730714125) (lf 15944730714125)) (node (lf 17248542881) (lf 1035930175722405946) (lf 17248542881) (lf 17248542881)) (node (lf 193520556818464) (lf 738672804676943880) (lf 193520556818464) (lf 193520556818464)) (node (lf 3260715) (lf 7305631313796454940698) (lf 3260715) (lf 3260715))) (node (node (lf 1843361) (lf 139647037456470) (lf 1843361) (lf 1843361)) (node (lf 1646665) (lf 1117015860944044118) (lf 1646665) (lf 1646665)) (node (lf 15638249672) (lf 111063023042568) (lf 15638249672) (lf 15638249672)) (node (lf 3424599) (lf 972868789983297572) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 7305703376888051138596) (lf 155653)) (node (lf 2886000675) (lf 1035947767908483083) (lf 2886000675) (lf 2886000675)) (node (lf 1477224663142154308) (lf 9150593986731289870426) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16040960203) (lf 130854232637448) (lf 16040960203) (lf 16040960203))) (node (node (lf 95118293082253) (lf 9060401163) (lf 7453277332776530870314) (lf 95118293082253)) (node (lf 1351106279510458404) (lf 1035922479140732972) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6376005711) (lf 101165405528090) (lf 6376005711) (lf 6376005711)) (node (lf 8523800679) (lf 828753600296828940) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 9328574516) (lf 1044946177378304068) (lf 14161240211)) (node (lf 30239992635415) (lf 123151745450036) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885001) (lf 134705745215550) (lf 16711885001) (lf 16711885001)) (node (lf 3260675) (lf 7674737328758622568468) (lf 3260675) (lf 3260675))) (node (node (lf 86322065875085) (lf 1116994970222805003) (lf 86322065875085) (lf 86322065875085)) (node (lf 17248493745) (lf 9150593969139103825978) (lf 17248493745) (lf 17248493745)) (node (lf 123710025212113) (lf 891795194289242120) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506477) (lf 7453223280784909303834) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335435) (lf 3457381) (lf 1044943976207532068) (lf 1335435)) (node (lf 3557138469) (lf 1117019159478976523) (lf 3557138469) (lf 3557138469)) (node (lf 1044953874766045380) (lf 134700912082952) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 8523735143) (lf 127556636950536) (lf 8523735143) (lf 8523735143))) (node (node (lf 647215) (lf 900805692213133323) (lf 7305766433879904206896) (lf 647215)) (node (lf 130303739076749) (lf 8043681230626878980140) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 1103478676735262756) (lf 16040714439) (lf 16040714439)) (node (lf 136905775456441) (lf 7231979437793722482700) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10256632915856606773254) (lf 119852807651339) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11585104751532957843482) (lf 1144040757645852724) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122610245001371) (lf 134704671621200) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 1044923084546768918) (lf 3260685) (lf 3260685))) (node (node (lf 1302559) (lf 1008916277022687304) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 1144024264971288648) (lf 14161584323) (lf 14161584323)) (node (lf 9445746397715736690848) (lf 855771894291628040) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3473723) (lf 8191210137324945391642) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000375941) (lf 3391859) (lf 891813892429758502) (lf 10000375941)) (node (lf 127005338427555) (lf 1144000075715231772) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388921925) (lf 16443572232) (lf 44535388921925) (lf 44535388921925)) (node (lf 24696963152) (lf 6272559594774731063308) (lf 24696963152) (lf 24696963152))) (node (node (lf 7600842271574581133446) (lf 1116978477548142599) (lf 999917876343980080) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 109955995058228) (lf 7449468967) (lf 7449468967)) (node (lf 114912724066449) (lf 1103492970520854566) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007261) (lf 7453178241490100633620) (lf 2007261) (lf 2007261))) (node (node (lf 118757994446996) (lf 9060384822) (lf 118757994446996) (lf 118757994446996)) (node (lf 12685107357) (lf 126450682986550) (lf 12685107357) (lf 12685107357)) (node (lf 53332690034767) (lf 720652908340805640) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293463) (lf 7453277321781414592534) (lf 3293463) (lf 3293463))) (node (node (lf 12819095707) (lf 5772050443) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342723) (lf 1008918473160163404) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029808365639) (lf 118758261948424) (lf 61029808365639) (lf 61029808365639)) (node (lf 3293511) (lf 7305658338692754096160) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1138699) (lf 3416479) (lf 972886382303821862) (lf 1138699)) (node (lf 10994520702001000833034) (lf 1035913683047989276) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 121510062301381) (lf 134702523645972) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007267) (lf 1044917586317459468) (lf 2007267) (lf 2007267))) (node (node (lf 14027071633) (lf 918828887084204043) (lf 1071967774337515594) (lf 14027071633)) (node (lf 11879702701) (lf 918844280247222324) (lf 11879702701) (lf 11879702701)) (node (lf 119860928987282) (lf 1103496269726875696) (lf 119860928987282) (lf 119860928987282)) (node (lf 140204310257855) (lf 8191102047635353419796) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 120407194820755) (lf 900822189115768890) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200551866543) (lf 8265042167208377647162) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202699612367) (lf 792714901499052040) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211559) (lf 8191246163922941165590) (lf 3211559) (lf 3211559))) (node (node (lf 1319071) (lf 119852807929867) (lf 1319071) (lf 1319071)) (node (lf 98531217785703672605851654) (lf 1117012562409111636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941351) (lf 101166881308680) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244369) (lf 8191237162221244547104) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286739) (lf 3244383) (lf 8191147092427720228900) (lf 286739)) (node (lf 11208532131) (lf 1144034161180262490) (lf 11208532131) (lf 11208532131)) (node (lf 128106595147973) (lf 9150621011627589025888) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040878251) (lf 936853181466918920) (lf 16040878251) (lf 16040878251))) (node (node (lf 112710479093893) (lf 774704906874748956) (lf 999900283755282474) (lf 112710479093893)) (node (lf 97318390292645) (lf 1116987273641377836) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 747685507328426016) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 7453250294686092181516) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801122323) (lf 102263909990452) (lf 127557845942340) (lf 46732801122323)) (node (lf 11437260579116744491030) (lf 119852807929908) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232909905947) (lf 134704671522884) (lf 52232909905947) (lf 52232909905947)) (node (lf 3482023) (lf 8781559987581718446100) (lf 3482023) (lf 3482023))) (node (node (lf 121506572230797) (lf 918844284206678088) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153025970829459616) (lf 918844280784126024) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 141302345490641) (lf 999881586956746760) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424565) (lf 7305658335394219212826) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597603) (lf 3424615) (lf 127557845680164) (lf 1597603)) (node (lf 94569074278532) (lf 1144050653854679160) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175202411205714526218) (lf 134701583253512) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8523735087) (lf 127556905418760) (lf 8523735087) (lf 8523735087))) (node (node (lf 1302673) (lf 918820095219302428) (lf 972885283463266352) (lf 1302673)) (node (lf 8707709976289488486540) (lf 9371846803936382615596) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412365) (lf 1103490771363348516) (lf 53331750412365) (lf 53331750412365)) (node (lf 9445854497302812229816) (lf 972886380558991372) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86871553228934) (lf 126450682724363) (lf 86871553228934) (lf 86871553228934)) (node (lf 103916399648923) (lf 1116994970222805046) (lf 103916399648923) (lf 103916399648923)) (node (lf 999920078253801626) (lf 134705074339934) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211535) (lf 1044925283570057238) (lf 3211535) (lf 3211535))) (node (node (lf 6375612447) (lf 112159514853452) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 1144024264971305032) (lf 15235342531) (lf 15235342531)) (node (lf 811075) (lf 936836688792256520) (lf 811075) (lf 811075)) (node (lf 3211583) (lf 972886381498515482) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 999900283486847014) (lf 13221666949)) (node (lf 126455515504774) (lf 7527172387765978988572) (lf 126455515504774) (lf 126455515504774)) (node (lf 1495239061920104516) (lf 1103475376589717516) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1007735) (lf 7231790286609372577804) (lf 1007735) (lf 1007735))) (node (node (lf 3288473613) (lf 1144000076319801372) (lf 891820490707484740) (lf 3288473613)) (node (lf 12819243183) (lf 123151745204276) (lf 12819243183) (lf 12819243183)) (node (lf 8265082710607389065360) (lf 118758396878886) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1810621) (lf 7453205263087864905748) (lf 1810621) (lf 1810621))) (node (node (lf 1269787) (lf 9328836662) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 136347495612470) (lf 1564735) (lf 1564735)) (node (lf 53332690001951) (lf 792710503452475400) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244315) (lf 909828289865531414) (lf 3244315) (lf 3244315))) (node (node (lf 14966841503) (lf 119856096297044) (lf 14966841503) (lf 14966841503)) (node (lf 918844288368394372) (lf 1035940071327055948) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13208400242012121219110) (lf 855775192826560520) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162443) (lf 8191102054232423186464) (lf 3162443) (lf 3162443)))) (node (node (node (lf 614411) (lf 3539325) (lf 972888581327110182) (lf 614411)) (node (lf 11611234467) (lf 8486511165991677591580) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323533) (lf 1103496267847827476) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023635) (lf 7010456379322219577356) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 94567328809004) (lf 122060287705182) (lf 1543675923)) (node (lf 3691421747) (lf 1008916274136809524) (lf 3691421747) (lf 3691421747)) (node (lf 186922681532436) (lf 107764488560708) (lf 186922681532436) (lf 186922681532436)) (node (lf 1153061708849987774) (lf 7305703368091958116372) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 8043492070650799079562) (lf 102263641767994) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819341489) (lf 8043699252721969889338) (lf 12819341489) (lf 12819341489)) (node (lf 1144037465621479582) (lf 891794094777597960) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3408169) (lf 1044949472826228758) (lf 3408169) (lf 3408169))) (node (node (lf 1319069) (lf 123154631229526) (lf 1319069) (lf 1319069)) (node (lf 127007083520195) (lf 1117019159478976596) (lf 127007083520195) (lf 127007083520195)) (node (lf 8781695141208057757862) (lf 909823886718533640) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391829) (lf 1044949473497317408) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 909828290805055524) (lf 1138821)) (node (lf 11476983971) (lf 1035951066443415563) (lf 11476983971) (lf 11476983971)) (node (lf 119311039013061) (lf 134701181263908) (lf 119311039013061) (lf 119311039013061)) (node (lf 130857723248810) (lf 909834881834975240) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 7526974222789667537028) (lf 85765396856843) (lf 972888581595545642) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 8043618180232095678508) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 1103490771094913056) (lf 14027448523) (lf 14027448523)) (node (lf 17114783975) (lf 1044931879968833548) (lf 17114783975) (lf 17114783975))) (node (node (lf 10182981046450943836164) (lf 112159246352436) (lf 1044949476047454278) (lf 10182981046450943836164)) (node (lf 11437512784544503480342) (lf 139646433148980) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12765696389844702937114) (lf 1103496271203270726) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3178761) (lf 7010456384819777716246) (lf 3178761) (lf 3178761))) (node (node (lf 103914386137229) (lf 109956800512011) (lf 103914386137229) (lf 103914386137229)) (node (lf 1597507) (lf 8486421118188385828936) (lf 1597507) (lf 1597507)) (node (lf 141302345441489) (lf 891797393312530440) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359031) (lf 7453250302382673575962) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3309935) (lf 828759099599880230) (lf 2483101701)) (node (lf 94569074278532) (lf 9150359765465805717532) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893214411) (lf 134703328296968) (lf 13893214411) (lf 13893214411)) (node (lf 16040911055) (lf 122060286967816) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433739) (lf 85770967367708) (lf 972886382974910512) (lf 1433739)) (node (lf 3288719403) (lf 1144008871808499756) (lf 3288719403) (lf 3288719403)) (node (lf 5436448841) (lf 127554355683364) (lf 5436448841) (lf 5436448841)) (node (lf 1007707) (lf 5682272796012252938260) (lf 1007707) (lf 1007707))) (node (node (lf 12416458903) (lf 136348770959412) (lf 12416458903) (lf 12416458903)) (node (lf 105015911211163) (lf 981894675969933366) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853197) (lf 134706148081774) (lf 14832853197) (lf 14832853197)) (node (lf 3326223) (lf 7453232285785140805654) (lf 3326223) (lf 3326223))) (node (node (lf 4228112407) (lf 981896878281670732) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 9371927884122838220872) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 765702099425329160) (lf 1859779) (lf 1859779)) (node (lf 3350935) (lf 8781559990880253329434) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3449251) (lf 1044939578295173158) (lf 188423)) (node (lf 3288653833) (lf 8265042150715703230492) (lf 3288653833) (lf 3288653833)) (node (lf 114912724082885) (lf 909804098797781004) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007715) (lf 972858892767887372) (lf 1007715) (lf 1007715))) (node (node (lf 5435957257) (lf 94561490010123) (lf 999906881764573252) (lf 5435957257)) (node (lf 16040452267) (lf 900822184887795764) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229187940496) (lf 127554489901094) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 14093884496544902529118) (lf 7453223277486374420500) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 85232590957989897477251082) (lf 123154631229494) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11732696719070832476190) (lf 1117015860944044086) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 105784551419033653416149022) (lf 909804095508938760) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440925) (lf 7453340372176197894166) (lf 3440925) (lf 3440925))) (node (node (lf 1297054836638056464) (lf 126452897726548) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1630279) (lf 9150593979034708475980) (lf 1630279) (lf 1630279)) (node (lf 128108608643239) (lf 936839987327189000) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342667) (lf 7453277327278972731424) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1663115) (lf 3441023) (lf 8191291208715307974694) (lf 1663115)) (node (lf 12550758563) (lf 9372062967922403770396) (lf 12550758563) (lf 12550758563)) (node (lf 8117504253868195217548) (lf 1103489670912180246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1728691) (lf 6051252709085342334988) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 1008900883591462956) (lf 8191237178713918963774) (lf 10134659219)) (node (lf 12550824099) (lf 112155823800372) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 16443441336) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249067233) (lf 909828289731313684) (lf 17249067233) (lf 17249067233))) (node (node (lf 1286173) (lf 981886982408585274) (lf 1286173) (lf 1286173)) (node (lf 17248542905) (lf 1035930175722389562) (lf 17248542905) (lf 17248542905)) (node (lf 1843297) (lf 999880487445102600) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 6125039693076896153626) (lf 3162411) (lf 3162411))) (node (node (lf 15100813469) (lf 136348502523990) (lf 15100813469) (lf 15100813469)) (node (lf 1035937878814244998) (lf 1035947767908483158) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835915977) (lf 104465953177608) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539285) (lf 7305658340891777351716) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 972881984123027492) (lf 1204359)) (node (lf 15235113123) (lf 1144037459715145824) (lf 15235113123) (lf 15235113123)) (node (lf 972891882211819716) (lf 134699569741832) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1941709) (lf 909835981346619400) (lf 1941709) (lf 1941709))) (node (node (lf 253969) (lf 837755301658050588) (lf 936849889374634032) (lf 253969)) (node (lf 130304007577765) (lf 9371783753541599313964) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 134704671227936) (lf 13893198023) (lf 13893198023)) (node (lf 25233924214) (lf 936849886958714892) (lf 25233924214) (lf 25233924214))) (node (node (lf 1237015) (lf 5637570571) (lf 127557846040656) (lf 1237015)) (node (lf 34638576050203) (lf 1035951066443415604) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350171) (lf 127556637384774) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326217) (lf 7231844335302459260950) (lf 3326217) (lf 3326217))) (node (node (lf 8117414157133615939732) (lf 981894675969933323) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5570617411) (lf 981894675970031688) (lf 5570617411) (lf 5570617411)) (node (lf 9445746397716005191888) (lf 747685501624123400) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522871) (lf 909828290133966874) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3441009) (lf 972874287675736102) (lf 4630618117)) (node (lf 3691372583) (lf 1116978477548339228) (lf 3691372583) (lf 3691372583)) (node (lf 14698537163) (lf 111058929401864) (lf 14698537163) (lf 14698537163)) (node (lf 140203773452495) (lf 5682263784414951669772) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1695879) (lf 1008892084880637963) (lf 972888581998198832) (lf 1695879)) (node (lf 3154468903) (lf 9150593961442522431532) (lf 3154468903) (lf 3154468903)) (node (lf 114912858317001) (lf 134702523793446) (lf 114912858317001) (lf 114912858317001)) (node (lf 2105581) (lf 6051225691885624573972) (lf 2105581) (lf 2105581))) (node (node (lf 14563942549) (lf 102263909990454) (lf 14563942549) (lf 14563942549)) (node (lf 855787295844155546) (lf 1035940071326974006) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832738461) (lf 130857453969518) (lf 14832738461) (lf 14832738461)) (node (lf 3162391) (lf 1044926383081701398) (lf 3162391) (lf 3162391))) (node (node (lf 10805829783) (lf 1117004866834595916) (lf 10805829783) (lf 10805829783)) (node (lf 5704851525) (lf 9150620998433449492552) (lf 5704851525) (lf 5704851525)) (node (lf 23891558436) (lf 882795691481792520) (lf 23891558436) (lf 23891558436)) (node (lf 3162439) (lf 7453223284083444187168) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1368199) (lf 3187075) (lf 8191237165519779430438) (lf 1368199)) (node (lf 162730942431240) (lf 8486421093999130017820) (lf 162730942431240) (lf 162730942431240)) (node (lf 121509793849541) (lf 1103512759985618956) (lf 121509793849541) (lf 121509793849541)) (node (lf 811059) (lf 5682272791614206427148) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 837764097751072812) (lf 999907981276201030) (lf 10805715085)) (node (lf 1450033) (lf 1008908577555300404) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 909820591472197674) (lf 6107619411) (lf 6107619411)) (node (lf 141304358887615) (lf 828753600833699860) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 102814874558611) (lf 136347495350283) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325087) (lf 7527172404258653405242) (lf 12819325087) (lf 12819325087)) (node (lf 140202833862875) (lf 693635708220506120) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211553) (lf 8191237156723686408214) (lf 3211553) (lf 3211553))) (node (node (lf 1297089471455658000) (lf 136348770959444) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 47834057990211) (lf 126450683002964) (lf 47834057990211) (lf 47834057990211)) (node (lf 135805324288199) (lf 1071947978161569800) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490125) (lf 909828290536620064) (lf 3490125) (lf 3490125)))) (node (node (node (lf 81000833945388945089052676) (lf 9060122635) (lf 1071975469710950438) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 918828887084269612) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898083468) (lf 118757323137046) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523817079) (lf 7453205258689818394636) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403111059) (lf 1116987273641295883) (lf 999917877283504190) (lf 10403111059)) (node (lf 169328347856916) (lf 1117004865827602484) (lf 169328347856916) (lf 169328347856916)) (node (lf 12618104419007622332438) (lf 1103490773108179006) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2105569) (lf 7674728321559367811092) (lf 2105569) (lf 2105569))) (node (node (lf 18143888187405) (lf 1035930177937129530) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685090993) (lf 1116994970223034426) (lf 12685090993) (lf 12685090993)) (node (lf 1585320401457250336) (lf 792716001010696200) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309867) (lf 7453205266386399789082) (lf 3309867) (lf 3309867))) (node (node (lf 15100813457) (lf 139647305891926) (lf 15100813457) (lf 15100813457)) (node (lf 44535120453701) (lf 1117019159478976598) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355080093896) (lf 114361557975048) (lf 136355080093896) (lf 136355080093896)) (node (lf 3490135) (lf 1044926384021225508) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 7453277329477995986980) (lf 548869)) (node (lf 3422871587) (lf 1117012563415990362) (lf 3422871587) (lf 3422871587)) (node (lf 1477224663142154248) (lf 9150621008329054142554) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16040960171) (lf 882809985133166600) (lf 16040960171) (lf 16040960171))) (node (node (lf 112710479126669) (lf 123154362793995) (lf 1044931881982099498) (lf 112710479126669)) (node (lf 11068262641749675245580) (lf 1116987273641361452) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449747535) (lf 1103490770692259866) (lf 7449747535) (lf 7449747535)) (node (lf 8523800663) (lf 7231871351402665394188) (lf 8523800663) (lf 8523800663))) (node (node (lf 7748434236364146507923) (lf 102258474123271) (lf 972891881875308612) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 126450682986548) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354476007624) (lf 1103490773510832196) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293443) (lf 972886381095862292) (lf 3293443) (lf 3293443))) (node (node (lf 103914386186389) (lf 1116994971498381370) (lf 103914386186389) (lf 103914386186389)) (node (lf 17248428193) (lf 9371954898024021098554) (lf 17248428193) (lf 17248428193)) (node (lf 123710025179345) (lf 909809593067159560) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522861) (lf 7674584209669826576410) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597579) (lf 3506533) (lf 972891879727824932) (lf 1597579)) (node (lf 368677) (lf 1117019160754192486) (lf 368677) (lf 368677)) (node (lf 1663051) (lf 134701180551176) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 936859778536783880) (lf 7449927759) (lf 7449927759))) (node (node (lf 81605370723245044590002182) (lf 900805696709787676) (lf 7453340386469849055280) (lf 81605370723245044590002182)) (node (lf 6936768500368374268044) (lf 8265042159511796252716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845519) (lf 134702523777060) (lf 16040845519) (lf 16040845519)) (node (lf 141303956185305) (lf 7453340366678639755276) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10256777031044682629126) (lf 123154362794036) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11585104749883086422042) (lf 1144050653250650164) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 120410684874907) (lf 118761215451216) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 828752501456273430) (lf 3293453) (lf 3293453))) (node (node (lf 2214846491) (lf 1117002667811340360) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 981894675970048072) (lf 15235326147) (lf 15235326147)) (node (lf 9445746396616225063072) (lf 882793492458504200) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3506491) (lf 7305793443383040573466) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074117765) (lf 3424627) (lf 909828290939273254) (lf 11074117765)) (node (lf 95668720124038) (lf 7379535384781250838556) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535388921869) (lf 134706147213320) (lf 44535388921869) (lf 44535388921869)) (node (lf 24696963120) (lf 6493920523659648335884) (lf 24696963120) (lf 24696963120))) (node (node (lf 1187857) (lf 1116978478555529244) (lf 909831590682116158) (lf 1187857)) (node (lf 7449600047) (lf 112155286749236) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 909818392448942118) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007229) (lf 6051252713483388846100) (lf 2007229) (lf 2007229))) (node (node (lf 118759605059732) (lf 5637586955) (lf 118759605059732) (lf 118759605059732)) (node (lf 1548461) (lf 136347495596086) (lf 1548461) (lf 1548461)) (node (lf 69825498701915) (lf 738667307118723080) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326231) (lf 8191147084731138834454) (lf 3326231) (lf 3326231))) (node (node (lf 14966579355) (lf 9328836692) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342661) (lf 1035940071327039564) (lf 112713432342661) (lf 112713432342661)) (node (lf 56631493189671) (lf 127554354970632) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342663) (lf 7453232291282698944544) (lf 3342663) (lf 3342663)))) (node (node (node (lf 106507) (lf 3441021) (lf 8191246172719034187814) (lf 106507)) (node (lf 10994520702000933650442) (lf 1116978477548617756) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130306155323589) (lf 1103489670777962516) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007251) (lf 6051225687487578062860) (lf 2007251) (lf 2007251))) (node (node (lf 14027202705) (lf 918828891312324652) (lf 118761215950928) (lf 14027202705)) (node (lf 11879686289) (lf 109956800512052) (lf 11879686289) (lf 11879686289)) (node (lf 186922681647172) (lf 134704671359024) (lf 186922681647172) (lf 186922681647172)) (node (lf 140203773386943) (lf 8781397857995132813332) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 120409073901723) (lf 900822184887795723) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551866527) (lf 8486403096093294919738) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202699612319) (lf 101165002031112) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227943) (lf 1044943975268007958) (lf 3227943) (lf 3227943))) (node (node (lf 15100813471) (lf 119856096297046) (lf 15100813471) (lf 15100813471)) (node (lf 98531217821735768226848774) (lf 1035951066443415636) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143297191) (lf 855780690384781320) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260753) (lf 1044942876427452448) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548883) (lf 3277151) (lf 1044931881579446308) (lf 548883)) (node (lf 11476967587) (lf 1144034160575987723) (lf 11476967587) (lf 11476967587)) (node (lf 119311039013063) (lf 9371981940512506298464) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040681643) (lf 118760006991880) (lf 16040681643) (lf 16040681643))) (node (node (lf 112711552835717) (lf 774704900767711243) (lf 7453340383171314171946) (lf 112711552835717)) (node (lf 97318390292621) (lf 1144008871808253996) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 792721503602212896) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 1044928581433901068) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801187861) (lf 109960223064116) (lf 1044957172494745668) (lf 46732801187861)) (node (lf 11437512784544503578662) (lf 123151745466420) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 118760410144836) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 972891878654083092) (lf 3514795) (lf 3514795))) (node (node (lf 88521223348365) (lf 918844280247222283) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153025970829394080) (lf 918844280918343752) (lf 1153025970829394080) (lf 1153025970829394080)) (node (lf 123710025113761) (lf 127553415331848) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473717) (lf 7453232287984164061210) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 1071984265669754916) (lf 7158066364012550996100)) (node (lf 11544076450) (lf 1144050653250650123) (lf 11544076450) (lf 11544076450)) (node (lf 12175256455500821782538) (lf 134701985955848) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 69826438291535) (lf 1071967769371164680) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433745) (lf 85770967351324) (lf 8191237171017337569328) (lf 1433745)) (node (lf 8707709974640019669132) (lf 9150503889449974857772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412361) (lf 1103496268921569316) (lf 53331750412361) (lf 53331750412361)) (node (lf 9187586568371679461560) (lf 1044943974596919308) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805764245) (lf 126453166161972) (lf 10805764245) (lf 10805764245)) (node (lf 103916399583387) (lf 918844280247222326) (lf 103916399583387) (lf 103916399583387)) (node (lf 990912328639266970) (lf 122060287205470) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244303) (lf 6494001593950499291158) (lf 3244303) (lf 3244303))) (node (node (lf 2080595991) (lf 112155958018059) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 8265123239698251857992) (lf 14161633475) (lf 14161633475)) (node (lf 6913024035) (lf 118757993480200) (lf 6913024035) (lf 6913024035)) (node (lf 3244351) (lf 7674755346455666966554) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221798021) (lf 3375481) (lf 127555698212902) (lf 13221798021)) (node (lf 1035923583015338118) (lf 900805693018800156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495239061920104460) (lf 1103478675124649996) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974947) (lf 7305577262904345001996) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 1144000075715018763) (lf 909834889216999492) (lf 5435957261)) (node (lf 16040468655) (lf 126450682740788) (lf 16040468655) (lf 16040468655)) (node (lf 941365585509941392) (lf 1103503965637296166) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1153055660864929980) (lf 8191075026037589147668) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 50031738724379) (lf 119855827861558) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576148527) (lf 139646433148982) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909938767) (lf 101164465094664) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277083) (lf 936849887629803542) (lf 3277083) (lf 3277083))) (node (node (lf 8191210140627843104918) (lf 123154362794068) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 109964384813188) (lf 1117004865827684428) (lf 109964384813188) (lf 109964384813188)) (node (lf 13208400242012120989734) (lf 882796790993436680) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3195211) (lf 1044926383752790048) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1155211) (lf 3359103) (lf 8191264187117543702566) (lf 1155211)) (node (lf 12550774955) (lf 9150593952646429409308) (lf 12550774955) (lf 12550774955)) (node (lf 121509793800333) (lf 134705744871444) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023603) (lf 7305604284502109274124) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 94567328825388) (lf 127558248497246) (lf 1812111379)) (node (lf 3959857203) (lf 1035937872303685684) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470535) (lf 134703463465030) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153061708313116862) (lf 7453277320681902964756) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 8043618172539944263818) (lf 102260219002891) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819341473) (lf 9150503897146556252218) (lf 12819341473) (lf 12819341473)) (node (lf 9371954918371161129118) (lf 909808493555515400) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3424553) (lf 999917874599149590) (lf 3424553) (lf 3424553))) (node (node (lf 15100813469) (lf 126452897726550) (lf 15100813469) (lf 15100813469)) (node (lf 127007486189767) (lf 1144040757645852756) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076843046387410583718) (lf 936845484885409800) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424597) (lf 127557845647392) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 936849888569327652) (lf 1204357)) (node (lf 12013854883) (lf 1117015861950873696) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035269) (lf 134701583917098) (lf 128107132035269) (lf 128107132035269)) (node (lf 130857723052202) (lf 118760409694216) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 7527046280383705464964) (lf 85770967105564) (lf 855785096081817648) (lf 7527046280383705464964)) (node (lf 130303739125925) (lf 8264979109117012951084) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448519) (lf 891800695404544032) (lf 14027448519) (lf 14027448519)) (node (lf 139654621749478) (lf 882806691430170636) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 10537312403) (lf 112155286732811) (lf 999917877820375110) (lf 10537312403)) (node (lf 93696104730988573316399126) (lf 1008926169741606964) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765696388194831515674) (lf 134704671539270) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211529) (lf 7453178242589612261398) (lf 3211529) (lf 3211529))) (node (node (lf 121506572181645) (lf 109960491597896) (lf 121506572181645) (lf 121506572181645)) (node (lf 4765294659) (lf 9150503904843137646664) (lf 4765294659) (lf 4765294659)) (node (lf 123709622460577) (lf 909811792090447880) (lf 123709622460577) (lf 123709622460577)) (node (lf 3408183) (lf 7305703371390492999706) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 3342703) (lf 7305703377987562766374) (lf 4630585349)) (node (lf 11544076420) (lf 9371720694350722990108) (lf 11544076420) (lf 11544076420)) (node (lf 13758980291) (lf 134703462531080) (lf 13758980291) (lf 13758980291)) (node (lf 16040911023) (lf 15571025928) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695883) (lf 85767678558219) (lf 1044943977012838448) (lf 1695883)) (node (lf 3288719399) (lf 1035922479141011500) (lf 3288719399) (lf 3288719399)) (node (lf 6510223437) (lf 1103512761596231716) (lf 6510223437) (lf 6510223437)) (node (lf 1007675) (lf 5903633724897170210836) (lf 1007675) (lf 1007675))) (node (node (lf 14563942551) (lf 139647037456436) (lf 14563942551) (lf 14563942551)) (node (lf 102816351084699) (lf 1008916274136809526) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853149) (lf 134705745477726) (lf 14832853149) (lf 14832853149)) (node (lf 3178773) (lf 7674593214670058078230) (lf 3178773) (lf 3178773))) (node (node (lf 6375596055) (lf 1008918473160097803) (lf 6375596055) (lf 6375596055)) (node (lf 46734143692867) (lf 8486511190180933402696) (lf 46734143692867) (lf 46734143692867)) (node (lf 1859747) (lf 792723697592205320) (lf 1859747) (lf 1859747)) (node (lf 3547567) (lf 6125057710773940551712) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3473785) (lf 7305793449980110340134) (lf 319495)) (node (lf 3288637449) (lf 8486403079600620503068) (lf 3288637449) (lf 3288637449)) (node (lf 121510062301387) (lf 936825696562053132) (lf 121510062301387) (lf 121510062301387)) (node (lf 1007699) (lf 8191020978444014092300) (lf 1007699) (lf 1007699))) (node (node (lf 3288604689) (lf 94567328546860) (lf 909835988728627270) (lf 3288604689)) (node (lf 12819226791) (lf 918836583665713204) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 1103512761730449446) (lf 1728595) (lf 1728595)) (node (lf 14093884496544902529086) (lf 7674584206371291693076) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85232590957989897410068490) (lf 126452897726518) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732696719070564040734) (lf 1117019159478976566) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 105785658228184424664121374) (lf 118756651139080) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3490077) (lf 8191210135125922136086) (lf 3490077) (lf 3490077))) (node (node (lf 10625756950164884652048) (lf 126450682986507) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 43435608825923) (lf 9150621000632472748108) (lf 43435608825923) (lf 43435608825923)) (node (lf 135805726957799) (lf 118758396182536) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391821) (lf 1044931881311010848) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1155085) (lf 3473791) (lf 1044949473899970598) (lf 1155085)) (node (lf 6862972516324592599178) (lf 94561624293420) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707800064226900869260) (lf 1103490770423824406) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1108019663920054450) (lf 6125039685380314759180) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10403094675) (lf 1008900880973791243) (lf 1044942878440718398) (lf 10403094675)) (node (lf 12550824083) (lf 981896874993221684) (lf 12550824083) (lf 12550824083)) (node (lf 65426780905495) (lf 134705074077790) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105599) (lf 999900282278887444) (lf 2105599) (lf 2105599))) (node (node (lf 18143888236565) (lf 981886979388424203) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819243169) (lf 1116994970223018042) (lf 12819243169) (lf 12819243169)) (node (lf 53332689952801) (lf 127553281097736) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 828750302701420570) (lf 3195179) (lf 3195179))) (node (node (lf 1319057) (lf 136347495612427) (lf 1319057) (lf 1319057)) (node (lf 1035941177416278150) (lf 1117012562409111638) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136355080093896) (lf 107764488110088) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359063) (lf 7453232293481722200100) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335431) (lf 3375461) (lf 1044942876695887908) (lf 1335431)) (node (lf 8338730055520019054755) (lf 1144037459110920203) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044949476249747652) (lf 134700106678280) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941677) (lf 936857579513495560) (lf 1941677) (lf 1941677))) (node (node (lf 385041) (lf 837755296490422283) (lf 118759605272624) (lf 385041)) (node (lf 103915728511117) (lf 7527172396562072010796) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972619) (lf 134705744969760) (lf 14966972619) (lf 14966972619)) (node (lf 25233924214) (lf 118759604977676) (lf 25233924214) (lf 25233924214))) (node (node (lf 47830836371475) (lf 9060401204) (lf 127558248759390) (lf 47830836371475)) (node (lf 32439015923739) (lf 1117015860944044084) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733373595) (lf 1103512763877933126) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178765) (lf 7305631311597431685142) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615939724) (lf 981894679258415176) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 6644359235) (lf 1008916274136907848) (lf 6644359235) (lf 6644359235)) (node (lf 8302034753247350751392) (lf 765699900402040840) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3359035) (lf 936849887898239002) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3457393) (lf 1044931881713664038) (lf 2483200005)) (node (lf 6912663591) (lf 900805692213346332) (lf 6912663591) (lf 6912663591)) (node (lf 14698504387) (lf 134704133701640) (lf 14698504387) (lf 14698504387)) (node (lf 140203773452463) (lf 5903624713299868942348) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1433759) (lf 1008892087766876188) (lf 1044946176036126768) (lf 1433759)) (node (lf 4228243499) (lf 9150620983040286703660) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573325) (lf 101166210834470) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105565) (lf 6125012668180596998164) (lf 2105565) (lf 2105565))) (node (node (lf 14564139157) (lf 109960223064118) (lf 14564139157) (lf 14564139157)) (node (lf 846779546229620890) (lf 1117004865827602486) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1008927827197264028) (lf 666609712007053320) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3211543) (lf 7453250300183650320406) (lf 3211543) (lf 3211543))) (node (node (lf 12819112095) (lf 1117004865827602443) (lf 12819112095) (lf 12819112095)) (node (lf 5704884293) (lf 9371981927318366765128) (lf 5704884293) (lf 5704884293)) (node (lf 195719646969892) (lf 891802890870751240) (lf 195719646969892) (lf 195719646969892)) (node (lf 3211591) (lf 1044925284241145888) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1630343) (lf 3219847) (lf 1044942876830105638) (lf 1630343)) (node (lf 1400875) (lf 9150503880653881835548) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1103473178103300116) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 5903633720499123699724) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 837764092583575563) (lf 127556637884486) (lf 11879456909)) (node (lf 3288719405) (lf 1035930175722176564) (lf 3288719405) (lf 3288719405)) (node (lf 5839151123) (lf 134705745051690) (lf 5839151123) (lf 5839151123)) (node (lf 141304358756543) (lf 7305658332095684329492) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 120407060603027) (lf 136348770959414) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325179) (lf 900822185693216826) (lf 17114325179) (lf 17114325179)) (node (lf 123710025195679) (lf 720657306387382280) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244321) (lf 1044942875756363798) (lf 3244321) (lf 3244321))) (node (node (lf 10805829789) (lf 139647037456468) (lf 10805829789) (lf 10805829789)) (node (lf 56630151012419) (lf 136347495612500) (lf 56630151012419) (lf 56630151012419)) (node (lf 135805324288167) (lf 792726996127137800) (lf 135805324288167) (lf 135805324288167)) (node (lf 3539277) (lf 127555698163744) (lf 3539277) (lf 3539277)))) (node (node (node (lf 81000834017446539126980612) (lf 9060139019) (lf 1044957170481479718) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 94563637559340) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 134705744887830) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 972865489837752332) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 1116987274916986924) (lf 127557845893182) (lf 12013723795)) (node (lf 1387137825643986964) (lf 1144026463994478644) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136904298930377) (lf 1103496270666399806) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162371) (lf 972885281584218132) (lf 3162371) (lf 3162371))) (node (node (lf 1279039888305635340) (lf 1035930175722176523) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12685090977) (lf 9150566947541339553850) (lf 12685090977) (lf 12685090977)) (node (lf 1585320401457250336) (lf 101165136265224) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375405) (lf 972865490777276442) (lf 3375405) (lf 3375405))) (node (node (lf 1335331) (lf 1008926169741606923) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 1144040757645852758) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355080093896) (lf 14497021960) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359067) (lf 7453250307880231714852) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155659) (lf 3539291) (lf 7674638258362913259556) (lf 155659)) (node (lf 6644097059) (lf 1117012562409111563) (lf 6644097059) (lf 6644097059)) (node (lf 114912455614661) (lf 9371981937213971415130) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906463915) (lf 891817184522125320) (lf 15906463915) (lf 15906463915))) (node (node (lf 112711552868493) (lf 126452897726475) (lf 909828291207708714) (lf 112711552868493)) (node (lf 1351104630041640972) (lf 1144008871808237612) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 909811795379175450) (lf 5302214727) (lf 5302214727)) (node (lf 8523800631) (lf 7305658327697637818380) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220629) (lf 102263641554996) (lf 1044949475913236548) (lf 1220629)) (node (lf 65425170161687) (lf 136347495596084) (lf 65425170161687) (lf 65425170161687)) (node (lf 1794139) (lf 1103496271069052996) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 8191246162823429537812) (lf 3318163) (lf 3318163))) (node (node (lf 121506572230805) (lf 1144016568994218042) (lf 121506572230805) (lf 121506572230805)) (node (lf 855787295642878112) (lf 9150620990736868098106) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 141302345490649) (lf 936831191234035720) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375413) (lf 1044925283838492698) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335443) (lf 3539301) (lf 1044949473765752868) (lf 1335443)) (node (lf 434213) (lf 1144040758250029158) (lf 434213) (lf 434213)) (node (lf 50033081294923) (lf 134701314785288) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449927727) (lf 118760812396552) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187979) (lf 918820094950866972) (lf 7305793455477668479024) (lf 1187979)) (node (lf 8707709976289488486564) (lf 8486403088396713525292) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 101166076616740) (lf 1712209) (lf 1712209)) (node (lf 136904835801273) (lf 7674728317161321299980) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10256777044239291965446) (lf 123154631229492) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105016045559979) (lf 900822184887795766) (lf 105016045559979) (lf 105016045559979)) (node (lf 999920078253867210) (lf 134705745363024) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326221) (lf 7231862349700968775702) (lf 3326221) (lf 3326221))) (node (node (lf 2214846487) (lf 1144024265575612488) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 1008916274136924232) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 891800691847462920) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 1044942876024799258) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3473779) (lf 936849888703545382) (lf 13221601413)) (node (lf 1035923583015338118) (lf 8264979100320919928860) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 1103463281961631756) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317522141232) (lf 828743704692031500) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1140957193) (lf 1116978477548142603) (lf 999903583229689918) (lf 1140957193)) (node (lf 11879702699) (lf 5637586996) (lf 11879702699) (lf 11879702699)) (node (lf 123709085524113) (lf 1103496269055787046) (lf 123709085524113) (lf 123709085524113)) (node (lf 1941725) (lf 6125039689778361270292) (lf 1941725) (lf 1941725))) (node (node (lf 118759605141654) (lf 9328820278) (lf 118759605141654) (lf 118759605141654)) (node (lf 1548445) (lf 139646433132598) (lf 1548445) (lf 1548445)) (node (lf 53332690001999) (lf 747674506507681800) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162395) (lf 882806692101259286) (lf 3162395) (lf 3162395))) (node (node (lf 12819095703) (lf 119855827861588) (lf 12819095703) (lf 12819095703)) (node (lf 112163609419970) (lf 1117004865827668044) (lf 112163609419970) (lf 112163609419970)) (node (lf 65428391780423) (lf 792724797103849480) (lf 65428391780423) (lf 65428391780423)) (node (lf 3457353) (lf 7674593220167616217120) (lf 3457353) (lf 3457353)))) (node (node (node (lf 221195) (lf 3473789) (lf 1044943976341749798) (lf 221195)) (node (lf 102816082665643) (lf 8265123215508996046876) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724033677) (lf 1103490770289606676) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007219) (lf 6125012663782550487052) (lf 2007219) (lf 2007219))) (node (node (lf 936845490254913676) (lf 94567060373548) (lf 999913478834339920) (lf 936845490254913676)) (node (lf 97318457409680) (lf 109956934729780) (lf 97318457409680) (lf 97318457409680)) (node (lf 186922681647124) (lf 134705745100848) (lf 186922681647124) (lf 186922681647124)) (node (lf 1153061708850118878) (lf 7453250299084138692628) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 120409073868947) (lf 900822189384204346) (lf 120409073868947) (lf 120409073868947)) (node (lf 1144019321196232862) (lf 9150485882748046737466) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1144037465621479630) (lf 855765297221763080) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3260711) (lf 7674755344256643710998) (lf 3260711) (lf 3260711))) (node (node (lf 15100813471) (lf 123154362794070) (lf 15100813471) (lf 15100813471)) (node (lf 98531217821735768159698950) (lf 1117015860944044116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266394310) (lf 882802288551657480) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342673) (lf 8191246169420499304480) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 882806693040783396) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 1144034161448697946) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035271) (lf 9372063005305799114848) (lf 128107132035271) (lf 128107132035271)) (node (lf 15235375275) (lf 999903577189629960) (lf 15235375275) (lf 15235375275))) (node (node (lf 112711552966797) (lf 774704907143184412) (lf 1044942877098541098) (lf 112711552966797)) (node (lf 130304007577771) (lf 7379535393577343860780) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731143) (lf 134702523744288) (lf 7449731143) (lf 7449731143)) (node (lf 17114800375) (lf 7305703363693911605260) (lf 17114800375) (lf 17114800375))) (node (node (lf 46732801122309) (lf 109955995041803) (lf 1071984267817238596) (lf 46732801122309)) (node (lf 11437512784544503578646) (lf 126450683002932) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765696389844703002698) (lf 134705745264708) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3547567) (lf 999917874464931860) (lf 3547567) (lf 3547567))) (node (node (lf 103914654638221) (lf 918844284475113544) (lf 103914654638221) (lf 103914654638221)) (node (lf 1153025970560958624) (lf 8043699260418551283784) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 123709890961617) (lf 720660604922314760) (lf 123709890961617) (lf 123709890961617)) (node (lf 3506485) (lf 8191102050933888303130) (lf 3506485) (lf 3506485)))) (node (node (node (lf 872488965) (lf 3211631) (lf 828755801064947750) (lf 872488965)) (node (lf 94569074278532) (lf 1144050654123114616) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175256455500754599946) (lf 16443179016) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13503584176538181550126) (lf 118761215098888) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695889) (lf 85767544340491) (lf 7453376415266868084784) (lf 1695889)) (node (lf 8707709976289488437388) (lf 1008900880974118956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465225) (lf 134704671260708) (lf 5436465225) (lf 5436465225)) (node (lf 9445854496202495295672) (lf 999917873928060940) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12416376981) (lf 136348502523956) (lf 12416376981) (lf 12416376981)) (node (lf 105015911276715) (lf 109956800512054) (lf 105015911276715) (lf 105015911276715)) (node (lf 999919527894007962) (lf 16443572440) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260687) (lf 828753600967917590) (lf 3260687) (lf 3260687))) (node (node (lf 4228112411) (lf 112159514869836) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 8486484168583169130568) (lf 15235375299) (lf 15235375299)) (node (lf 1892579) (lf 999887084514967560) (lf 1892579) (lf 1892579)) (node (lf 3277119) (lf 972888580521803802) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1105927) (lf 3408249) (lf 1071957877524906022) (lf 1105927)) (node (lf 3288653861) (lf 900805693153017884) (lf 3288653861) (lf 3288653861)) (node (lf 1495237412451287052) (lf 134702523580428) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974931) (lf 7453151215494289850380) (lf 974931) (lf 974931))) (node (node (lf 2214731785) (lf 1144000076588236828) (lf 936856486981271620) (lf 2214731785)) (node (lf 11745452199) (lf 136347495350324) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322190992) (lf 999890384996515878) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2089087) (lf 6125057704176870785044) (lf 2089087) (lf 2089087))) (node (node (lf 85231410240267290920763402) (lf 119856096297014) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705591) (lf 1008926169741606966) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 855760899175186440) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293467) (lf 999900282413105174) (lf 3293467) (lf 3293467))) (node (node (lf 1318945) (lf 123151745449995) (lf 1318945) (lf 1318945)) (node (lf 112163408068740) (lf 8265123241897275113548) (lf 112163408068740) (lf 112163408068740)) (node (lf 131407277777123) (lf 891803990382395400) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244363) (lf 7453250305681208459296) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1269899) (lf 3383707) (lf 1044946175365038118) (lf 1269899)) (node (lf 11745452195) (lf 9150620974244193681436) (lf 11745452195) (lf 11745452195)) (node (lf 130305886822541) (lf 134702523662358) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859795) (lf 7453178237092054122508) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 981879282806915083) (lf 130857454469230) (lf 1812127763)) (node (lf 3959873587) (lf 1117002666804314164) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470487) (lf 134704134553680) (lf 52232641470487) (lf 52232641470487)) (node (lf 1148553160883421374) (lf 855785094202769428) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8043618171440365453450) (lf 102263641784378) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819308721) (lf 981886979388637242) (lf 12819308721) (lf 12819308721)) (node (lf 1144037465621381278) (lf 936830091722391560) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3457321) (lf 127557845565462) (lf 3457321) (lf 3457321))) (node (node (lf 10805813393) (lf 126450683002891) (lf 10805813393) (lf 10805813393)) (node (lf 927851487757353094) (lf 1144050653250650196) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076870068535266164902) (lf 118759067353096) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473749) (lf 6494001601647080685604) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 127555698196516) (lf 1335429)) (node (lf 15235080355) (lf 1117015860944044043) (lf 15235080355) (lf 15235080355)) (node (lf 128107668906181) (lf 134703731400778) (lf 128107668906181) (lf 128107668906181)) (node (lf 129757540335786) (lf 999906875724562440) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 7527046286980976582794) (lf 85765531074571) (lf 882806693846089776) (lf 7527046286980976582794)) (node (lf 103915728511141) (lf 8486340038001930223660) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966989007) (lf 1103496268653133856) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 891813890684928012) (lf 2039929) (lf 2039929))) (node (node (lf 10537312389) (lf 112159514787892) (lf 127557845958726) (lf 10537312389)) (node (lf 2039993) (lf 1117012562409111604) (lf 2039993) (lf 2039993)) (node (lf 104576584825607806998102042) (lf 118760544362566) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227913) (lf 8191048005539336503318) (lf 3227913) (lf 3227913))) (node (node (lf 6936696433977169445004) (lf 109960223178824) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5033730115) (lf 9371864833728054919240) (lf 5033730115) (lf 5033730115)) (node (lf 141302345441441) (lf 118757590777864) (lf 141302345441441) (lf 141302345441441)) (node (lf 3424567) (lf 7453277323980437848090) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3375473) (lf 7453277330577507614758) (lf 1409392645)) (node (lf 1368103) (lf 900805692213329948) (lf 1368103) (lf 1368103)) (node (lf 14698520779) (lf 108859906113544) (lf 14698520779) (lf 14698520779)) (node (lf 17114718415) (lf 1071978764487606280) (lf 17114718415) (lf 17114718415))) (node (node (lf 1302663) (lf 85771235803164) (lf 8781541988576371720240) (lf 1302663)) (node (lf 4228259887) (lf 1116987273641639980) (lf 4228259887) (lf 4228259887)) (node (lf 6510223433) (lf 1103478676869480486) (lf 6510223433) (lf 6510223433)) (node (lf 3113082) (lf 7231799298206673846292) (lf 3113082) (lf 3113082))) (node (node (lf 14564139159) (lf 139646432870411) (lf 14564139159) (lf 14564139159)) (node (lf 855787295844221098) (lf 1035937872303685686) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101305037) (lf 127558247997534) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 972868789043773462) (lf 3195157) (lf 3195157))) (node (node (lf 6375858207) (lf 1008918476045942860) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 9150593976835685220424) (lf 46734412161093) (lf 46734412161093)) (node (lf 6644342821) (lf 101166075904008) (lf 6644342821) (lf 6644342821)) (node (lf 3195205) (lf 6493992592248802672672) (lf 3195205) (lf 3195205)))) (node (node (node (lf 581639) (lf 3506553) (lf 7453367402570055188518) (lf 581639)) (node (lf 162730942447652) (lf 9150485866255372320796) (lf 162730942447652) (lf 162730942447652)) (node (lf 130306155323595) (lf 134704671064076) (lf 130306155323595) (lf 130306155323595)) (node (lf 1007667) (lf 1044916486805815308) (lf 1007667) (lf 1007667))) (node (node (lf 5436088337) (lf 94567060127788) (lf 936857586492899398) (lf 5436088337)) (node (lf 16040452263) (lf 102260219002932) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 101166479269930) (lf 5839167571) (lf 5839167571)) (node (lf 14093884496544902398014) (lf 1044925283435839508) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 102815008792731) (lf 126450682740747) (lf 102815008792731) (lf 102815008792731)) (node (lf 96114251522628260181950494) (lf 1144040757645852726) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 105785658228184424395685918) (lf 999876089398525960) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522845) (lf 7674728322658879438870) (lf 3522845) (lf 3522845))) (node (node (lf 1297089471455674396) (lf 136348502523988) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 47834058006599) (lf 9372062994310682837068) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407277777095) (lf 999890383049900040) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440973) (lf 882806692772347936) (lf 3440973) (lf 3440973)))) (node (node (node (lf 42334217805837) (lf 3506559) (lf 999917875672891430) (lf 42334217805837)) (node (lf 1417261) (lf 837764092583641132) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 1103496267982045206) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2040053) (lf 7010483400919983849484) (lf 2040053) (lf 2040053))) (node (node (lf 12013707411) (lf 1008900883859898412) (lf 7674737351848366751806) (lf 12013707411)) (node (lf 102266595197074) (lf 1008918473160097844) (lf 102266595197074) (lf 102266595197074)) (node (lf 12618104422856248672326) (lf 16443572408) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249018081) (lf 1071957876316946452) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143888236557) (lf 1008908580172857402) (lf 18143888236557) (lf 18143888236557)) (node (lf 17248542897) (lf 1008908577555529786) (lf 17248542897) (lf 17248542897)) (node (lf 193520556818512) (lf 720658405899026440) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244331) (lf 7010483408616565243930) (lf 3244331) (lf 3244331))) (node (node (lf 15100813457) (lf 136348770959446) (lf 15100813457) (lf 15100813457)) (node (lf 1035941177349128326) (lf 1035951066443415638) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16644907238) (lf 108863999754248) (lf 16644907238) (lf 16644907238)) (node (lf 3408215) (lf 7674593222366639472676) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597575) (lf 3391845) (lf 7674737337554715590692) (lf 1597575)) (node (lf 1351717) (lf 1144037459983581280) (lf 1351717) (lf 1351717)) (node (lf 1044953874296258756) (lf 134700240912392) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906480301) (lf 118760543928328) (lf 15906480301) (lf 15906480301))) (node (node (lf 647185) (lf 837755301926486044) (lf 999900284157935664) (lf 647185)) (node (lf 130304007577741) (lf 900814489111822380) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 1071944680499691552) (lf 16040714443) (lf 16040714443)) (node (lf 3080313) (lf 999900281742016524) (lf 3080313) (lf 3080313))) (node (node (lf 47832446984211) (lf 5771788299) (lf 1071978771601277022) (lf 47832446984211)) (node (lf 11585104751532957909034) (lf 1144037459110920244) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610245066955) (lf 134704671572042) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 7453205264187376533526) (lf 3195149) (lf 3195149))) (node (node (lf 8117414155484147122316) (lf 1008916276754251848) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13356277955) (lf 1035937872303784008) (lf 13356277955) (lf 13356277955)) (node (lf 9445746397716005191840) (lf 792721498568917000) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3391803) (lf 999900282681540634) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 855785095410728998) (lf 4630683653)) (node (lf 30239724199971) (lf 1035913683047727132) (lf 30239724199971) (lf 30239724199971)) (node (lf 8043708269824413548682) (lf 16443441160) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1144045712428351662) (lf 6051198665889813790732) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1695903) (lf 1035913685262712860) (lf 8781560002974881234992) (lf 1695903)) (node (lf 7449468971) (lf 9372062976718496792620) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573321) (lf 1103489671985922086) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105533) (lf 828747003763834900) (lf 2105533) (lf 2105533))) (node (node (lf 14564139169) (lf 112159246352438) (lf 14564139169) (lf 14564139169)) (node (lf 1548475) (lf 119852807913526) (lf 1548475) (lf 1548475)) (node (lf 1826911) (lf 675616911396012040) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 8191120063133374562326) (lf 3227927) (lf 3227927))) (node (node (lf 14966595743) (lf 1117004867103031372) (lf 14966595743) (lf 14966595743)) (node (lf 5704818693) (lf 9372062992111659581512) (lf 5704818693) (lf 5704818693)) (node (lf 23891312676) (lf 909817289648668680) (lf 23891312676) (lf 23891312676)) (node (lf 3227975) (lf 6494001599448057430048) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4899086345) (lf 3375485) (lf 7453376409769309945894) (lf 4899086345)) (node (lf 90067113590792198824411146) (lf 1035913683047972892) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849485) (lf 747678910258659348) (lf 121509793849485) (lf 121509793849485)) (node (lf 13651140118577370775602) (lf 7231799293808627335180) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 14026940557) (lf 837764098019508268) (lf 936859785516154954) (lf 14026940557)) (node (lf 401455) (lf 1116994970222805044) (lf 401455) (lf 401455)) (node (lf 14698569923) (lf 1103489672657010736) (lf 14698569923) (lf 14698569923)) (node (lf 140204310388959) (lf 7453232284685629177876) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 120409073885339) (lf 139647037456438) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325167) (lf 900822185827434554) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862863) (lf 738671705165299720) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277089) (lf 7674737329858134196246) (lf 3277089) (lf 3277089))) (node (node (lf 10805829789) (lf 139646433132555) (lf 10805829789) (lf 10805829789)) (node (lf 56630687883331) (lf 1008926169741606996) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108608413863) (lf 101166478606344) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178833) (lf 7305766425083811184672) (lf 3178833) (lf 3178833)))) (node (node (node (lf 86321394720901) (lf 112159246352395) (lf 1071984265803972646) (lf 86321394720901)) (node (lf 26941055082509) (lf 981879282806980652) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 765696607303057434) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 8191075021639542636556) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 1144008871808172043) (lf 972886384317087812) (lf 14161207443)) (node (lf 169328347742228) (lf 5772050484) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101272265) (lf 134704671473726) (lf 15101272265) (lf 15101272265)) (node (lf 3195139) (lf 8191237155624174780436) (lf 3195139) (lf 3195139))) (node (node (lf 1279038238836817932) (lf 1035930178205564986) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685025441) (lf 9371927876426256826426) (lf 12685025441) (lf 12685025441)) (node (lf 193520556703776) (lf 855766396733407240) (lf 193520556703776) (lf 193520556703776)) (node (lf 3440941) (lf 828752501724708890) (lf 3440941) (lf 3440941))) (node (node (lf 2617548835) (lf 1008926172627337306) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453641) (lf 1144050653250650198) (lf 44535120453641) (lf 44535120453641)) (node (lf 16644907208) (lf 122058139484168) (lf 16644907208) (lf 16644907208)) (node (lf 3391835) (lf 1044928583044513828) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p35567 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9fc01c8078848b016c0138244a56b03ac09152b380520f3a958c06f038a4a82957c227227920f602d883ca55b06ec06152ab841608c2954c0ab015e15c2911d22304c94a9e25085f08e5f1cbc052526b80aa49aa952c4ff0b494a8e072849501854a86072929f892e030a903d20700f94a761658366a53701a490c52998f761c4a384c05100d61c2493d529780b6103c2ef83f4a52b11042665293873210ba948c0e525194a3e3de87cd90ba1f32946c071058e030a8fdc0a523f60492945c05b0592030a944c40109714a0e0d7806725054a1e057928581820b9a941c0ef060a4862940c2650016053a125c05b049549fe017807ca4f711fc028839924f549f6028927b87fe0f8a93cc59509a11c16028803304021c1413247338e66029293bc27705cd49d60288124a4e702ac05e82e6a4e31c5c3f147298e520292421c8631086197a937c40d09a149b618d83508f5f20c43d751df814a477c0ec526b81de06b4034831b060a053c92c91fd0e95479600780a523ca1bfa934c80f0ef51ee642587b8a4cf083415547c58f661f12903d20701494996022926385264986106822aa4bf1cac05251e7863602948f3814e8e6f00c402880cf02ea018439b8110a437486c0e9525d80a2031c03c806124b71c5c390525981de048a12fc31b04bd495e26d85410a2148f602d923ca4ab01a412f479f90c61e7a929c051019e069c0e9812323fa1d72928c8310ef1493e3f387b30e4d0fbe02e8495073e0fba926c77b101e1c92925c06d01ba0a64907524983d6066a923c1f90b491c163bd800f101e1c12922c29905cd490e16482448d371a6c920c6b7109e218c430523f8f1a1dbe41f876ea3b302948ec80608e1b1c343f8523d859220f291dc67b0d3548e643887ff90c61ffa91bc40f099948d68fe877690a3214c42847318e620292919c7fb103621da3f5c8630fd548c617682faa45f07cc1c646d78d0a152436b522d85da0be2915c2ef069e0c828ebc0db23ad21b6437886d238d1cde39b885d0e2948a624c80c2a44f12942b6521783860d9a3b3c2ed242d18b602a872f0ece02943168240a44b0984911c0a523ca1dd23b9c85b0ee5488605f80c106cd487e10185c9048148764258764a4371d7438bc84b0e2d486602980a523f604a290bc2f923620c823cec86f0f391c7e42e871ea283197c35b91411081485638886d6a42744b440e52118b761c1e32f87071039483e0228090a41b21743ba520b83e60e42904c1a502ee029403d92078e52216c38e47098f8a029438487328e5b1cb405247bf90961efa902c39909e60f9a901c0732403124c06151ffa3f602928fcd1f9014947f6425873ea3f71cfc425872ca3f31cbc8bc8122a3af01b40c691d68e77216c39d51f7814a47668ec8712a3eb0b548f9c05b048947c6418874ca3df1eec3ac51ed835a048a8f5c85d0e9147a624e85708f77216c3dd51e78e92479642e872aa3c71d640ea51e181aa074c05291dfa3b21d620b6c06f02d91d063a088310ecd477639d885b0e25476e3ad876990ba1cda383c86f108108d63838768845b08b400b823482e301bc07d8170a3b3216c39451d7808602428eac05b05aa20f610582448e171c2c41e512fa25e1a628e9c05d073e0fca8e8c019005608aa8e7c6d50e2321b4388885f90be1ada898c06f02e11e6e33d91308e1f1c3c3cd51b1a3621e728e6c215042e19d28cdc3470a76466a8e5c23d1e6d1c363868856a393021423d51c78cf646ca8e2c84f0f13218c3c451c389ae139a8dac68907b213da2bdc6b70af646d443051c1a2de00b28dfc57909ae205c8dec7ed09cd46ee022822ea3731a1c36b479390de1e4a8dbc5770fd646d64318814a3671ac436b51b190de1e1a8b8c2fb0f171adc8b8878aa35f12dc2bb51ad85d608f41864845908a197a8d5c7530fdb214c3f651a98d1e1ba28d3c80510361e928d2c7e90ffb21bc3fe51a383e616928d0c511233f197c400885310891fd643787f4a33b214c3c5519b83de02140ce51498cc645228ccc3470d99465e1688274a32b186c299843708e1464e35886d30c8621b44378836a3231a642bb84d390a2214c40b44c9899202bc269518f8de21aa28c6c4d709c9462e00a8029079146261ae83388b330e9c2cc518786820cf28c2c0ab015e15a28c1c4a1039215a23d4c85b0f51460637a917f868a1b328bec05d07dd45ee3e0917990621d022e8c5d10bb619d28bbc0b5017600b28bac5bf22e71adc410917190a621928b7c20f042219d28b6c05d09360fba8b5c4a5018545a629b8476a2cf125c8b2c1bf0ad11abe37c86ae8d5b1a44356516380520462404c85b1011458630f86cca2bf19dc357515d8cee1a3c355515b8b1a456624b84d0a2af12e43dd885b0fbd455634786930be9454e166863e8b3301cc24d843e8b2316642c886cca2a3162c2c186cc8ad701cc1d091508acf15ac05f8566a2a3114c249843ea29f187c332914d8a760d24366514b8cca45261a391478a761b328a2c50f22871adc3fe914190de217a89fc21304e944f634d85bb2277213c40fc863103d44e614191378d6e1e0441f8866a26b199430f85370d9944ce25f84c7018544c634d86d5225f2134896c86f10d944ae33f869ca253040c0b551278d021a72126c213059e0932892c6b30a82136c2875123847a095a890c3d90805) (ReplayFast.packedGroup 6 0x1d1c3b9872923da214c940815104c21a341eb854d09b60c7410484f70ff6197a972d2e107f206943ac81d525c715cc28252e18062069496fd21b00c14b76822817525b73b7c09e906aa5b3009c08c52d78ffa150c28752d581be119c04a52d387f20ffc82f92cf873e0f32965c4ad03a94b2630e82aaa56b00e4100924d80f2493413052a3a08a04fc8355293874a0e8c33a5289808a0a8c2378094a50706c4394515d8de2457293fc7110da549f60bc9208a4eb219492ec8190aed48ae07184caa43f1f6c43252158d4e17f23d5c4d10f561332904c0ed0e91458e00c9162a40f019490352058d624852316c2c30c5946e606492088e0b01a43824709890e1c223a4c2bd0e91097e034825e90df034c944486b80d64a4a434c2c12505219e02b921e90c71224902473781da1cda430c06524b921760d392b490b701749514853834e49d2425c48124f92116032927e8ecf1ad43b3483f8d6a48aa41ac04904551e6e358879a90671ac48dc406180a2018228bc6b30a2d144e35985128a1f1acc287414f80ce053a03ec06500f90986034826082a3019c0a8415580ce05521f1c05707c501e60328078885701ac21543e180ae0f821f3c05707cd0f9602b83e482a7019c0a9424180aa0902094c053025104960298124824f014c093412380a6048a214c06b085110b6035842c80f7019403d4831896a112a132c06904c910be035842e8da71ac4369431f8d6a0c7a28ac6b30a2914463598510864b1ad419243238d6a0c8a190c6b506411b5635886d49057214c422482190a620aa3fcc8530ff11e5e42987968edb214c3b6481b90a620823eac86310c11f2e43187d48e03212c380473990961ce2394c85b0e511bf642d86fc8f6b216c3e547a78f6a1e9a3c8c7b50f211e163da87848ee31ed43b847578f6a1d5a40cc81b1031201640d88048ff7206c3fd47f190361fc23edc81b0fb51f2640d87c88eab206c3aa482d907e20b23ecc83f0fb11f1e41f87c6904720fc411470390de1c0a414c86f10511ece3d9883490231ecc40847e78f661f9a407c80f10652036418880c8ebf20c43af46ff90ba1bfa3dbc85d0f6d1ade43586b690cb21a435b486190c21ada424c8670d6d211e43286b68cbf212432f4841908e197a381c8410cbd003e381800e8e031c0400746ff8dfe003a37ec6fd001d4b1e18d81af057a0d428f6c0ef00a647b2940c1a525014a5e24a9296a487016c92152578d66495a36bc6b10dad465e0389196a31f19dc8c746ad8cee1ab2357c6770d5d456e071915a887f01cc21f409980da026204ac06d0129092602d8248848f016c123427580e209d289fc071227d0fc602e83f082570164095409380da024a048c06d0121025e03680968d5319dc35446ab8cee1aaa894c06f225105ae037816a82d301bc0b4416f80de05ba1f9c05d07e50fd602e83f4a2db0e9c8b6424d80b6093295fc6f30d99429616c9228814b0294852477b8eba074a3a7c133218906666b681791aa5029605281991f2e40dc8418067035e0c6c160820304ca1dec407874f213204cc7e99281025e3bb2940c06701da05d40a74199833249b69699030a41f16cc01651bb88ce13328b3c78d0f0320fc3c04199814a06648b39259241e46ec09792bca2cf0adc6e88f8d1f8a03440d7831b22ce3b7c0979044a4b3094c6ca520f856e080c076874902ea094c6d451bb84a635b28b3c17520db1cfc0e94199814a0664099838e8f5711ac2c847758d9a1d963318616833302940999044832f066436581968e9b1d340bb81751c9d1d3673d81791d951d2603481af06364b1c0a7473f80d21d7c3ad883110ba1de43a492808e57187c23843dd835e01541829258860f16348b340a5814a4292131c067259102961ee92bf206e40c46e88f8d1e660adc034831b00a203440d780ef24da0c1c180874d02aa053c28380a51f8a05d476f872b20da098c3ba885d0eb61eac0ec83530ae61b3c2b34263808601a415b826504c607f4100827704563fd2395c0ef00d23314285873f04ca08248a040a582e6141c068805100d20adc06d91bb0eea2174395920f014a41b423e876522c9483e0688051056e1cfa8ddc06900da0994131820104ee483c7fa473f8eee1dd4425885d0e7e1cac96781248e9b0c6c03482b70e9a20c43bc826504c607f4100827723763fd2936c1af00a20adc92c873f10961eb493652bfa57e4b2a966c06702e606340a780ed1d714b2e96582c100ce06bc96a92d321050f7685283dd25764afc81b90311ba23e3474482b700d20c6c068802f04f6098c3bd880f0e4a01e40bb81791f8a04e476f47658b1241aa1eed2cd214a019c0d783dd206e40c46e88f331d120adc18d805104f6098c3bb884b0e7e49621eec1af00ce015416092d71bd6420c7a18e910636080c07780c7005e09943bb87751096217438087650e56003c12080a507260f742e0847d215e0fde02e83f6a5af0b040d7806725a64b5618d820304ca1dd442e87ab24d94b4e1298de0a5a347f43d652cf8a9a0292852d051214a094c70452cd9f1a4b2e6ca82531f2d4b260aa92c7a4a20992962c589258706fc2b752c186820cea928d2510e994afe1828f4304a636123d8c80f0f614af684c838f84a637e21c3c38f0d7e0e1a95dd045060a3d2a3e9c7b30fa54ae638e874790b61d1a95bc0650196)) (q (ReplayFast.packedGroup 6 0x5cc96681d31e3d38a630d86169c4b49f477940f1814a1cfc0784c3b8c6e1b9a39fc36f1bf1150e39d91e2895705dc7ed40f187aa0aec101806900aa029407880dd01c203946ca8e091b52354c7fa8e25063605dc39f925104ca4ad40ea8003241a1c7492f84ab00f503c60788d9483333e0c0a9c299045903c61ea82bb040601a402a854303323fd47148c3b1c1236a418d87490e7e099407881d50ef248348f8925f10be4b5c0a94e2982ee36a20ccc2030332382493e926b1f891c1616682e6833301d415d82031c12066418d82650eee47f41ee812d1b09150e1ea82bb040601a402a80a50e0a40c47fa8e091aa636a418d926b00da1cfc1328d8503aa1de490680590ae647c492f815308fa141c2a18e290392460c0618e1b059a123c71650318e0a0f541018e090e9249ac0768fc59b0a04b46b6470587aa0aec10187051c1236a418d817504ca35b43bb91fd07ba36140978df88e0b1c141ea82bb040601a402a8e091aa60c6c0d7806d04ca1ddc90691fd24be0f7423e8d851f1b01649564f53835e06b47a94705814a0b343828d531f1a3f127fac1af034a3f827e2c173012236a402181751ad91c1638280a49f1b0a7c30a4705870237e21eac0a50e0a0f5276fc0e509993a2615f872c87ab37441ea8e89018e40c47c69051057a0c6c82f8edf20da3f12799c0c109953b7e6e8903120a20af41ea8e89018e417c85c8ff5005e3e3495a871300c21c7403d807904ee4a8c76f905720d20fe422081af00a2019c05292bb08fa1cbc3d78f32a57703842665057809210049699056a5474ad439a80ed24fa044c0fe83b70456013482b505f9f1a0f54744817702f23f1476f813920893cce1c092c7025a4aea1eac0a507aa1c161b7904487ab3e3481892a31f8a414415e83d51ba2033c18d906c87ab0294822836f014a03740b98f8d25463f140ba8edf0086024413b8dd1019e06949258ff5208a00cc818820100a2019c82882bd0636097c3bb920d0e2e497c03083d501de04bc79943d587f211f4818870507260f548be905ea56b0c6c15e87470ee649640058264a4b30c6c0d7814ea49b0d6c061516b8596072c9504f4383963d0a007c75f001d42fe31f90bd8b5e185a836c1a520d942661ca83e08413187415640a5814a082484c50bb81e604aa852c1c700b24292841c1d500f640de38f875a9fa74a4c1e64373894a0dca7cbc4a107ed3d0e16c916a9ddb12841fa4e918e721c821c7c5af0bd9082610480a5071d0dce37292f8814b0dcc05290371f2e420c7488f431fa637ac85e8eed027a42ea85ec2bb040605dc01780c9034a019c02a80ed26121bf4394839308fa42f403083f907aa4c4285ec0c9243542e613e92b49e8704fc85d43db805e031c92640a586e6029410483db24b2094c7a150a985da0c7a7a1cf431bc14016224807a9e87080c15a8f432152015415a820320093d0e7a18d52a153354c6c28037025e35b2802c0ef00ce03546a9827b02ee4bcc1304f4381aa05dc13d924c87b74af4104cf8d041240c21b9c0a500da0dcc81b8f97210637ac02a82030576019c1b88fd3034a033c97f90b901be094480290bd21520f6c7a18059038e04bc77680ed02ea4c2439486fd08fa0e4c06182d9217e123c857840f22f942a602280352152119c20a83cb005608c21edc0ef019e069403392e7261e0184389873b0e521bf4092847d07260f6c988d17d215d4c3e03381a501de4b9c06790bb027a3bb40ba93090e521bf41c9930d07aa42ba986c49522f94c263ac81d2a5ff033c0d292ff1e8604dc85d52ff80ce0aec101805501de094480290bd008a4bfc9848035215208b4118827700560984906925f08fa1204857930b881645f2984c0610e261ca437e847d090212141c990af217e4c0e2eb83f6a5ff10041ff90a925b642ba977c74104814b9e20c90baa4db45e400747ab81b61eaa662c6a70bfd0dce93680a500d20acc97f80550406331406f824f04a636fc6ca804525de0354973930305c209846ca812f1b0a03bc0228c3906e64c1c048817325e54c1e15182a10d994c0e06f819508d2024a973c2b31b2a35b40ba80ed01aa01a497992e69c5717042fe4cc5a5fe080c02a80a5198a02b405780c501b6093c1298dbf1b2a38946d48e2b034a4c1c9818d6ca60b0dcc3665303808a0acc034930304c209dc41a9305004e4bd2981d20d2606497a983c1a502ea4c16159806903a61d643949303890212142418e1b1c5a38a42eb86e50c7d4c06177832125d71e7442f4cc5a5fe080c02a82b300d201b405282531b2a389497781a501b2331497542118c36084297fc2091f194bf62798128a5f71ca48f152f985b218fa97bc58509a14bd60b98118998b11f42418481090a38a470d8e2d0396017466252f3834a1de490691f10ebe497c0a881d508fa141c2a185731c524bc60e58568a5df082495ed2bd01494bb61cf83f6a57b094c6d4837125794bae398926925cd4ba600e822aa5cf0b841305251829e494413252e58632053a8b7d16f04654b861ca83e2a5bb11ac04a42a98c3a0a9a152c2a90d920a92108c22b0422185a96dc39f08160f32837c61b0d9941ae8b985bc998b0b640614209a5463f146e8906f04aa3fd406a82b30412153613b822c8413411496d92dd208a01440d28cc500d203b483581370d4e3ccc97092e50e76) (ReplayFast.packedGroup 6 0x19c03591431f633ca44ea4faf84da0cda7d4c06700d20d0c191897c8a27255c033806b1f5225f41ae86eb0a7e144c50185330a3614644dc8c871f5b487c7cd451380ce01ac35991430a253ea635a895700ce01ac03492eb06460d2c375884910be14fc3ec87fd0a26280c7cd853313713e8e17683249f4323e47cd861b13713e6e03580651f0523e63ee878500ca01a430e88f9044a0a1a7c9c6b50d353e0e25a844c9ef71b8c19c495793de1a3c51186790cda019c4ab8a031e97495c79e880092af255c4f78f4b12fa0cfc8c4815f1182275426b869d109e1fac273810d12553d9e1de84e49e97019c03482ef1e960c927a9c1cf07153d2e3d08f3d90a21a72794c4d90a293c7e1688333242d3c5e03680db01853c5600a822a9e2714cc2964f0b873e10248be48418b9620b44204ef383a640dc03c4ee7808e024a1abc31b06ad3b7e02482309da73b7c0d68ed29dbf3b7c78981b51f453b7e0d981af036e3c5a769c1b1035e3d52765c1bf01c64a7a431c05309e6218c8bd81289d8705ec03c4eb98b5e1842752c0cb088e00ec03e4e998196111c01d92069cf714e40d04e6f806a0ff41f18e61a5320182712c3fd21553826298853702d600540494df980de157c2ad80c3003605aa6c2c61f08f135b629091288b4713fc2cec5a30d7a167266cc2cb05cd31a60d9830502451eae066803b089201f23a6c16902da040c293474985ce0304266473f81ca0b9a254c5b5241d0f5628385688757125c2b743858a7602520ccc3ab075219d2096c069057a479a078c069057a0c6c91140a5814a0f5407880c5025a378406780d3018e3f3c8488e8b19b209447fe924b008a0f6c1c2412d81e20f54052812d018e12a40cc8e6e8a9b165426444a981e204b406380cf013a0f5405284a91cf6153409c8e988a9b15341ba8ea48a9b080c18d82650eee47f41ee8e24895303c409680cf07aa029425482510e7e475c14c8381202512a6078812d014a1534254473f82a63eea2a6c0cf0e9912a6078812d019e0f54101809b013a02942548fe11d960c6c076925102e6492c1288fba895304b41ea820301e2026c04e80a504a212a48628ef320260c6c076924b02e64942254c4a901da31a4101831b04ca1ddc8fe83dd0e9205cc92581331e5112a60a98ed2870b06441bfc38506fe1b32096cd95014a1cfc09643db853e4b72096c3d501e204b46fc809d025e0f6a096c3d5040603c404e812d1c1248246b6412d825a37e409983db840638246c2831b07ba48d4132412d9ada05d46d440f1814a03c4096836f210d04b6078908701e23e4c84681af07aa0b04096806700aa02941288ffd02a63a2c1ed854d09520f740978f3c895300bc39e91790e3e1c64397807b00c211f422083f909523b7c848454d82ee04e47e743db9ffa054c7458f931dce05e41ed83dd1e7a04dc84943db805e1cf438f854d00f104b66f080f187aa0294078812d07b60dbc7cd43db87b606943a6c36f06ea3f6a1edc2bb040601a402a874d04a20dbc74c901321c200bc3d580af01c203947ed90df02ee1c941ed90cd04ee0134117802b1cc21cb48dc8717088201841fc83ca9cc3121424090e321aa175c716c40b07e120d60bb81d28f570b2c1ba8fdb02ee49dc1ed47a989061ca23bcc78b05f91d3e02c81c701851d3606e82cb04a20dbc9229012825b04b47d0874d035206cc7bd8f1502663e6a3a6c0f1025a02941ea81991cde00bc7d082bb00d201547d88f9b0e9a3dec3a780ad015e03947d6877900c21c4c38c87a90e521d7c24284811f663ea42eb863f0d9e074c1aa817b060a3b0c0978f148ef30fe46628fae8e9f3dec1288f831cde00bc15d82030e9e018438987190ee61d7c130827703a605cc0bd8ec300924b6441a474f9f361d3c09e8fae8e9f3dec737802f057601a402a8ec302f6074c1fc875b0eb21c7c394807b08fa110425484cd1f591d361c08f9a833309440cc44ab86f61b32096c0f107aa029409680dd01c203942558ea51fc205dc10182bb07b609dc85c822d20311c96017840108920184256d25b00f512ae7fa82bb040601a402a831b04ca1ddc3bc920d0e2e47f48f8875f24be0f742559259000603b403084ad0e4a04bc7ed92cb21bd1c9678f92cb1ecd12b676592cb1e1112ae3a684ab1cc205dc78f412d825a06bc7fa874f1ea504b607883d504a20aec10180a50f5604b480c90c51d4a0e047f081770a9a0f6a096c0a507aa03c412887ab0576080c0348055063609943bb8779241a49a438b91fd23e21d7c92f872507ba11f40968e2d095a12ac92c800300c20fe40978e991fb601ec0ea8441096215cc26590de895704bc2558e98895b11f47308f1f005e05dc0ea806100f615cc25683f90882132c7b34e2d8e9a496400180ed00c2393c76583f900f6075422084b10ae6132c784412d87aa0aec101831b04ca1ddc8fe83dd014a03c412887ab1c4a04b409c8f4a9c4b38b40998e251d3138b6730927d1d711eae3d58c6982a640623d5c2bb040601a402a831b04ca1ddc3bc920d0e2e47f48f8875f24be0f7471687ab18d249640768f0b063641b40978fda9e17074c7654c6982e6492c8098fbb02ea04bc76947ab80b211f403681bb01860b347e28173031e496400180ed00c20fe40c6847d18d23c2c24287ab1e113f169258133202538b618d8f292496))) (q (q (ReplayFast.packedGroup 6 0x258615282db07060dbc9ac86b50d361f5433c867b1072258432286210dd10a9603680711eee0a9272ec5bb1217208c3c6489fa6be237c99b9345062e27dc49d890b113e0d1434080b300da01c4011806f23e61a7442a876f26ca087c30e82ab05b60dbc1c082571cee3c441828eb302ea05e472e5365868a01b40388208a66f0c5c4fb893b26be237c4859336a6870bac17d490ba686087c9b2810712160bac17e879110b2449a9b2c34500da01c40378197033e0e0436382aaa6bf0c5c4fb935f26ca24ea9aac34700da01bc9aa53658d02242c111936385d63dd417c5361901e1cc2735cec502ee38fa72dce5b1cce0c14735505fa0be1ada788c06d00de3c4473b535f862e27dc35a87d5109e449c35a890326bb088c3c5c78b24594d6e427878924594d663408f92a6af01cc037855b0a554d5629c81f303394d4e91887910d6a1ada75ac4d909cd3ace7598e3902ee3ad29a4c78f0fe2139a4fbc985269223244ae82ef13ee276c499810d05f64d3e3c787f123854d26036806f269214ec29a89db137e28249a79353020e07ac0cb535389b24d461de84e8a69f1ad480c534d89ce0bec9a5c7910fe54d261a3806d00de4d1e0f5819ca6870d1c036807100de0a9415683810d8e0672788d343060a3acc788817b1cb54d1605880210255173e2e78674a68701b40378f731d7a05ec733534190921c2c321533f868a01b4009807100464cf611882aca677212441185b8a647283c1a7894e9eef004c01182309d831ad43ea4e7780da01bc73b8ec09d931a0499d4e77a6463b240bc8e769d833b047bb532585360b9a7bac79126493afe036806f1eea39a40bd8ebea6770c3c387c69d0e1e216299cc2ed22e14cde010801302314cd62a28510a4b700bc030925b10894cce0f5838a8e1b1c3427353318166029c173532f8e1621228ded1bd108d4cb680c84e4a6571b2c1c853298d32213c993c81f0faa194c2dd532590b21a62760cec102f639aa991c17502ee392273ec1791cf94c860238094a63f193432c84f6a63b086410d8674a63701a41598730a633082c1235317a0a20d2404953158b1215ba989c0e5099d38b61cf8e2ca623122c1cc85c907cd4c3e03584890e514bfe16081b70e594bce06580d51a854b9e02192dd81ba0a3404a52d983860ccc0b452d78d061b52969c0e1037a030a966c0e1259706fc06152c789460fd295ec2c705cd4aee24a84cca55b083413a486d90da2132951c4d90a2144ee2df913b0d314a7e90880c300de0cf294cc3bd0776262a93ec4450886392a93bc64524d71c2c42a4e619cc20f8292cd2390a210c4e30c861b087d0c2e185865106254946017844500f549162868428a46b1794123414f835a03bc0a752239032219290bc0d308fe478a908c07105a2030a907c61b0c25482607580ef1c7547fe23584cea3f7040489851e7873e011c23783cea3c7014c8fd51d7809a08c28dcc6f30dcd460e17283450c3e021c15551298566080413c8260a1c7070407d812aa0d3126c83450e1834e47fc09350d58666465a866c29f218b037404a50b98a76023c0d050ab8b3e168427f84cc9407280c1c850938c461912848d125088615da514c34b1ea5280e8b585a4905316a42dd481d8b9620a440e492b8b521c0a289c4d70a2523e62d492109183206443b45138dae139c3f6887286530ca43aa80650a262304033892a8a27144c194c32914521ac4432451391f2144c5014a238d62217a4f7c34b071523e64f78a230a6a0d1c33b88f913731be436643238d6e1e9c19148f991f201ac032861b1371423606f84cea10f1be4836c3170d5541a61d383f0a0bf1d5c0bf43d18c3a1b321e3c3c700320f4282bc8490e161922828c0df012940de1d083c8a0630bac3c882f8a0331fc443250138a8a15e24f7c9ef065228a47f0c6b10fa927563f5881f0b72196427249b993723f844ea4ffd8a9e145a7fac4d71fb71fac2724fcf8a66023c0af819e9f771fb42724fb184da461a7d4c1f307153a2e2998fda92fb14d44be4c158fd61524509c8150aed25f60af8528910f46f44004513900a3ec2194c6f50a26284c4438a030a620ca2443c6b32286221a0f8c3410d9907860f881e10185221e2898a131f763ec450183298ab63f3c4dc83290a56149c332866b0cde1bac37381c305b2144c509888700c601ac03280690c6e030c4be86051d16037c78b85a092fb0d2c2898a130c2e1b34193897d0d6a3052194cfcf137227542898a130ab63fd437586e70696180c3068329144619dc3668fa918293f16086817e9f53019c03486b51f8a31fa60ac06700d6019443286b70eaa1f6c3d3844d1f52129c46085a1039e05f2194c32913df213c34c867f13dd0ca61a5806700d21e7c3ea8323182a31fc4be83290d993fd603580650cf21a3c511869d109e1f2c7f0c3bd089d3f3e2898a130ab63f3c7edc4370a4d3f3e21b85131426156c44380630a5619ac37581c30dce0b64332861b0c6e1b340618329098a1d340f885a09f8b0ca44be4fb180ce01ac7d84fbb80ce01ac2988fb1140524ae0bf892b021a27527d9c26d0c253e8609e819a982f1adc325869c92af088c143451380ce01a4289897d0d6a24ac192c85f05da1e7419245139f42144c7d98a0312ae01ac19f835d0d9a1bac33b8667144646244f785230cfe305c34d4fb38d66) (ReplayFast.packedGroup 6 0x30a4dbc84f103e16e24d7c6b305de05348d049ab867e1b324d1c6930dcd267633e869893331bec8bf49958c9e19449a649858a7216824bfc97f104616ec326865b0d32471417e497f8f1a215417e86510d3125e636486bb245d25860de921092a7089c17e878d0f1e208c3f885bb0cb2139a4a5c3bb13a924ee0ce819b0086025247bc43708f123c603b88ed90921f6422848df8d7a1aec219847691b3151428748cfa43e20c245ec3490c3e023c15548b7802a4aca458c0470131226603980712179223e1c482db0c891aa66e4904107fa410a284c81b107511d634884738df21aa2131c0a5068a01b40388f77041102960528473130a227c49d8681268a11d41a5869d0d0201c4037884f109a1e4c3ea86b30cae335c6388c83061a0aec10181ad01de098a23ac0a5113e24ec46f93450166029c01182e123e60b9c7a09033060a4252239c0a51276227c37c88f10a1211cc354847512fe237c05980a70026008c173822f05c2089411e8fee88eb25e446f80b50166029c00980230be6259c17384d1045e0b8411284b7200d08463fa84f8814b227c05286fb08ea0842284c89f0df611d623985010d5511ce05a80b300e601c433486910d1e4d7a108c0a526aa08444b0889f11fa2324475806d00de26fc03b847508e6282223ac9bf016602c40368025002614c49ab89db079e0d9c51783bd069e3a8a239c14d1cd102964b080a504220bbc35a89db08e611d403980710c36185c2d385af22821a2c512447580e601bc26a84d91e262822239c0b5014e133c44f8961014a28644df89db004a004c25a83cf077a433a052c88f014a11cc1a386b513d62714036806f08ea250426c81cf13ca14d40ce447580da01bc4a08865039e1fc40cb810709cd11ce44788b7014a223c44f8473016a02c403789e50ad222f2239c89f0df201b4012801311b223b44e286a90d56252c4cc8473135e01dc1db83c91d2911ce2998472814b223c44f80b5014e01cc0368025002601bc29f80a511b214ac44c88ed13d622dc4e2853312960f2426589af133201dc1db84b11d4d0296447889f11ee14244f288f100e601bc03880a50a1a01b47348025002623b445b894b00ee26bc1e6861b12a611d2284c3470df2223c47b853f042222c446786e70c62142248bc4b30c85142617786b513ca27c4284868b122316a48a048cf8df2227c05980b1014e233a47bc68f13ca27ac2a289fa919f0d9c1738388916323c4039807100de029244cc07300de14d4295488f911e0d1c44f86f9016a02c405388990d1e22c42b486e703d61c141c848b1868e01b40378535268d22661a3889f0df202cc05883672665223e108889f016a02cc058806f113215a4447868f06ce22c47cf90c7069e4c8c0a688ce916322c44ff8549141d22c62a0854f143d22ae1cc91e4911f227c05a80b1113215a4037888f1162274445589ca917b05347cf488f913e084444c888f12961be447880b5016215a4177807300da135c47b8995117a27fc0a6854f143e244437589170696254c363832108ea1e841d98fba932b02d405885690d6a15042a4899d141e1b9c31084b72681254e05a80a709a123de34682ef268a01b474f895311ee412a4a9c4d70d6a029c039807109f23cfc3fb827b10863d142d387050c3123de05980b1014e01c4182908b218e09ec1b3909f0e0a1b9a478c0b311cb008c8f9488f816a02c42b4806f11ee223c47888ab829a15047cf48998df21ad444f807300de236435486ab115614ac29f8473113223dc472894f896a49d244cc6f90d521aac23980b5014e01b401280131296132c1e48899116227444d5899500ee12c41dc8ea6913311cc35a889892971be44a3c5030d5511ce039806d122e106420b8472922f02d4053807300da009400984d1079a11ca488c9a30d6a26dc481c3b7265922ae108868d05de1ad43638533115627444db84d726d522ae10886c711b21a34177807300e222ac481866f0c2d226680c8898915714cc35a89ab10ca1fc445591c2920701bc039852f0a7e227c37c86ab0d6a240c43288190aee12c42818994920719dc010802309ae45042d382f70ce9236605a80b100e601bc335868f0ade14ba455c5331156043448b489989ae470c27285031132043445583b71149226648b83b71221084635a889f00e601bc108895311b2253c4a388650fe2252c75f91c30a7e14ac29a8899021a240a75fc6b510ca1fc4036806f09ae25040e784e7020e065c44c81751d7d2506911857891b3254c4a585410a0e02d4058856911b202cc053801300460b9c117822505c2402a108c96112ba227c4a093551132053410888d892831be444f80b5016602c4039807100de253c29893570a5614b41b3866b0cde1aac98a838b0d92185a475c53711d50846039806d002601c40378f911cd201dc13e894104223dfa9b7c1f9072123ae039806d004a004c30d88eaa6db14fc31086eca6d701cc03886170b4e4da61de865f8cbe4d9e3f884e4a6cb14ec23b535f8c7e186299bc5690dd9258635a89611cef1a0434d49f78c421b524b0c7d5109e1a7433f894a91ab14c49ab489f862e27dc9af889f12c2236473b88d491d711e423b84c107992356177868111d6223c46a8f11821a3ace7ba82fa9cef2364340834711d61a7442787eb03d601b4037819d032e14d40838eb511e1)) (q (ReplayFast.packedGroup 6 0x43ce76a90d321e64a6409e83fb262a37d29abc0b901520b9a94cd0d326ae3b524d4d299077226a29abc13d1bf543ce8698ed500ba04f46fb50d3939a3b5487990d2a56702ec0548457099943ce1fe840107660174959858521e54ace02e813d1ef1434e4e68ed507f201748698585027a4ae495990ce9eeb3dd491850f3827a436a869c3f921a542b6879836f2159434e95c813d21a527369ab89cca6f7089c492537787f214124e6d37b07f202ec0549389139a38541fd937c939b4ddc1c78a15139a4e2402c8d8926f60ecc34f884f0fd613a427889e6a7134dec1fc92b907fa0ffc1fc80bb01521344882537b87f202ec054805d262a4d5c70f90ff08024dea9c3c3f90bfd43de18290f6a0433b7c12890209df7017402d90629dab3b5402e8efb1e0635a498ac3f925713bee02e8ed51e0e3b842c28f049dc30fe48034ed5a62a0fe477d900707fe3b8485e8ed49dc3016c1288ee09df70fe498a83fd07fe4e1c77d858525723bf29c3d2b91dfd4e1605d80a90999081610382050e050e6e2e482c30e5a1efc1f3800d073a0e6c90c830906064e0e34c870310994c566b293151aba04fc6b853159ae601641fc801f0022073c0a193570b0a4c546b7537787f202ec0548573096e4ddc9c184d11add4e0e2b984b726ee0fe405d80a9270613446fd5383827a4ddc05d80a907f212dc9bec4d11c5d4de600d80110a7604626f8cdf11bb14dde9bc937d027a4dda9c0c7cd0ec54dfe2d485b8a6fb4de425b83f9017602a402d801d09a240968388edf04a240929bdc4d1222117be3c482fe8bd717bc33485eaa6f312dc1fc80bb015201749bc84d11e054de625b83f907fa401c77dd2b91df5319600f8011079a31929bbc4b707f202ec054935709a243927bcd0d707fa433a748c17b1d2139b67368f7902f239e2736c17b02ea39b29bac65d0ca213da9b9c67b0da54dc621b8610a1c30c1416090e0a6d7187c047847aa6af0fe41c78504a69b0e642145347823205029a2c84f267b1e2417c5323844e48b26c7c30523f1356e6a18d5d1a7a05dc6ad4d43a646350c0bc8d8ea64705ec0ba8d40a63308a42df4e9180f63a44089518f8d1e463a95cc01f00220f328dfc569144f0d0c84d438f862e007c008838f144e46fc28183cd020e4ae44cf89cd0776279c26b84e90fde1fa441187f50b724c7c1ff8df4a573140c08384b71322265c8e187ef0fda208c95c85bb0ca6211a95cc227121946fe513850325720e3c00f8011237e4c561e68d68a37f4ae402c899f132205044cb81cf237d4ae695c8059028207ac5138503071e017400f8011079a4acc911d22313214ae6513850300b24ae44c8814103d6488a95cc01f00224ae41e68df4a5730e3c02e83fb1bed35a602e8d6907fe100477c4d6980ba35ac1fd8d68a5670ffc20090caa117093c6e14a27a1160c5c5134e6f872a39ba81cc05d00b6373c7f9cff304aa40d27fbc05b1ba63fdc12a9038a4bb08f4494522f849e09446f751cd9052242c17c51c59baa47147fc50c1a0e2094c860438f862e0e3a8e2c255207546d64e9823d1285431e1289008a117016c008801d1c6641dc128823120513e764a8823d14213a6e12990c2871f0e3c51390ea9c1f27b411e8948944f02ec05b8a270de215ba513c0bb016e1aac347856e92c709043a0812888e701646c583051c1d0e3e1c786a71d3602ec05b85030ade422a1c7c3170a060e3c2398f9d12a90e3e02e805b0d220e3a239c0b71d3602ec2b791c50a061be423986790d2246d486391cd12c60f645138a1113a60d3c4bd8577067e20541c587eb03d6470c45f810d1251258e05b8e9b017615bc86386f90a06269c4c8899f069e258c2bb833f102a0e2c3f581eb2386488e450810d1219473605b80bb0ade016c4fc89e713da15dc409912d0da6172483e51b58696473491183d913f246d44f35223944e46d450851cd934e46d44cf51c580ba436a8dac6792343437c8d951478c461b4a86fd25d10ed37c61278df0a1730d2485c509b8a6a057c0cd509586ba422619f838c91a3089411388d0a0eb14d43665001a69648c27a6c25304a2400274dc5031e9a3a6c8454f4d8a0602ec054805b0d4e3d342689074a04f0bac11382f89f3b24f44a88949212a250a7a6c0bb0152004400e823109a2409c1288e309d3702ec05b85690de219dc054914709a237ec02e90d700b23d3405c80a9009e007c008825304a2426c80a82e705160a6413b83450536422474d86cd057600bc06385330a32146c1e490df1f3a433c2438447035a481a8bfc05d1bee09448085147817602a402d84d1208d42f6008801d0461427e4a58a12a12b135c8da85770fea204a845d0e7200f02ec05484d09fdf02ec00f84550a3a10fa7eac6c526793f3638c87c107fe0f847ddc00500c13e7e306860f0bcd3a7e06681b102f2143480292b91d3d3e4629a81a09eff45dc1f84f4589460fc27a0c5af0c313cfe2ef93189d7f3f541298fcc9d4f1174751c3a1087d3a7e076817902a13a5615c80cb0e5939a6290913099af47348f94c838686451a638c50d02a9287e0d680ef0251286602981b50e61283e1d7867493ff02a405383a1009600b24fdc5230b3127c615d824081ff03fc09549eb83f613142d049e58692067473d80f5226127460f08984939701644e2c1f9028526fe02d82470046) (q (ReplayFast.packedGroup 6 0x7546a6817b1de235426b4c57300ba01646c181a701d604948fe875d0e8a204461a80b70152006c00880d703aa35340b9817b02ea35446c98093012205ac704861f0a0e1b342c38e210906154a61bc17b186d35960548011052602426aec06904061bfa61bc0c900f5101602e813f1c3d0c0e02e83031c3d0c2639c874a860701742028e1d0aae37dc1cd83f9017602dc054801f00360044280813f06120c0c2c085310a6e14e4710816b079210fc0498d931c22386c6a8803f1d3d0c2637d855686070e6c02e8df70aae15cc6d384051c3a035c6a68c3507f202a400885a10d9a14fc95c8e11060605cc0bd8d510126187c0484303873600fc02e84051c3a035c02c8d83034e155c2b980eb00b6373c61b804f03aa1d7439c91fd0226217426b83b506060c2427b87f70ff6210c42b82070d3e22243804d4d80ba01646c181a701d6016c6e78d4d03aa1d748fe8c6906d2381a6a6c05d02f6354405b80a900ba006c008817302ea4e24048488382f6420a202c40500ba388a202c05d0aae101470f458b806e0324748440580ba129c6fb83f9080a1f1c42a869f00ba1a9c2c980a90176133429b80591b06016c6e78c3512b20c1470383691d6e1b322abc3f9017602a4268805d1bee387c1fc801f0022155c35383cd0b21155e02e93771c3d0e6e1fc80bb0152155c268839b262a01742c58df71bea0fec6fd458ba62a0e6c2c5459180ba388c70c83fb1c61162e6b88d688aaf0e6c98a85910aae162c7758595027a35722c5c55707364c542c8805d1bee37d46d083fb0b2a37ea2abc8830ae60e6c98a85910b160fe402e81ab1ad630bc6b28df71bea12341fd83951bf6163c2ab8d751a9a3bc40c9938e9aeb1c9c05d80a9009e006c03280c900761ccc16082bb099a37cc6ef844100f605cc0bb92d91b21155e02e8df700b235f4279848d017602e43e2881107ce155c2e085c90d9e18fc7014d6b8736164402e8d75027a35aa778c5931daa1b3275bc0bb01523ada76ac0bb015211ac2664d758b16164498a839b07f201646b88d5909e635d476a85fe9bab0ad46ea4eeb827a35a26c0c0591b020fec6c349a987f226a26b4cd691add3b563538e19077627026eac2bb1bb936361fc8059198a3632441c39b0b22016c6e4813d1ac10e6e2c8805d00b60e6c4419043027a3b72441c39b0b2201746ea88831daa163c2c98eeb1de233b4366938f002200741a4822b22fd3bae2c7805d027a319c25582531dd53b567708883910610041cd859100ba435c09e8f029bab37544418401262a0fe405d80a900ba3de475bc61b099937561cd8dd5017202a402e825304a242d4992902299d709fc03e4883a62a0e6c02e8591219604f477c439b87fe0ff42c593150b220fe405d80a900ba3adc76a8f7909a2016c8208ceb09e606d4246804f0b2a3f5c28080cf1106094c4f9839b0d3e49ac3234ed587f2164498a83fd027a33147804eb780b23d1c09e8eb69c4b1f342154dff84a63912255c383095537562c88dad8d4e4e1a6b8c13d0b2131963c882fe8b2316441fc801f0036004463285370a720f2408c8d7098cb31942c883f9017602a426584631b5a35c602e8d711e0a0ff477e4dad8b220fe463280bb01524de42654c658b16017400e903b1daa31946ff90211df5319629f8c650272016c00e8dad07fe4092632c1390b39164602d801d0b22319476a8e251bde375476f908a9c4b4304712505984a642c2712c05d1df6094c8594c65a0e20fe42c88c6507fa41641fc92b91c49416602d92b920b141c602e805b20c6164402e90b304a63192786c253213931966fe8ee10b1614fc1fc80bb0152133430d8c3f0df61b341be859e8b2316446b885911daa0fe405c80a91e1a0ff46328efd200e434c4cc82e69e1b01747824ed580ba35c478283ff1e1916462c585911daa0dec81d4ed58d8a1afc364853f07f202ec05484d106fe167a2c8ced51bfa40ec1fc80bb0152017426890d920760fe402c83fd272643448698591028d40ee02e8dfd21b20ffc8724ed58b160e0c76a4f6987fa442a682cd130802341276ac53f0272167c1fc900706de3b547b48dad80b236b47178d890aea3fa627989e69ed3123402d8059009e0ffc7f490711ed243e406784f31106438276ac3f900ba445c18b85fe9bff017470f49cd87fe446a2c5c3f91daa27346ff858b0df64e441ff83fd218e40ec88490e507021692884c3f907fe0ff486393930df6016488490d30d9a4e6c1bd8146a2134e4c05d80b9015243448b084cca18f4e2c8848583220938961298e24a0773b546ff858b00b600749cc903b1dbe431a9ccced51bfe162c02d801d27323b7c12a8ff8a737163409c90eaa733094c2c5539785fe4e5648585bea70b0fe49c25393a572342a860c3ff00b6430280fc251203d4e466ff805d1daa162c02d9063003a4082869c0bb0152434a8b0c37b22c20b9a9c7c01b0022046294cc2db04a640e2801c2512005162e6ff89cd1daa01742c58e1f1bfa0fe402d801d1baa38bc1fd8e1527163b7c6e186fb0b4a0e0494c538d849e37b2436c86d24754e2e00f80110a6e0f222c5cdff1bfa0fe405d80a90b1613329c4cd9326fb0d040b4458b939a37fc7198c3f217a162c2c1906f1b86016c6ea837b2533093c6f750f3849e3752869c465099937fe4e68ed521a643cc2c2813d1bfd) (ReplayFast.packedGroup 6 0x30e613b82931d86354a440c4af06d222024d4c1a701aa478a440c303095e1c042a18da710f2355409f839b07f22204803858f0b2626a4366861b270926a63608c3308f226a2440c48701d60fe402d8ee10b0a1f1c6208c23184e30b443fc1b509e6035415a91e290f3350443c806b07f202ec054887f08b230e43e384d090ff21e41fc80bb0152132c43f87c711020edc6194d4190f2019c035806507f202ec0548c1b1a82354c7f792b309a236b62c986cc90f3019c0328069017202dc00d801d10f235046a4832d04ea0d240b4487980ce01ac054801110f24c5c22c8d9487af1cf41eb925e9b4f150c38084af1b5a16426cbc75d0eb247f439483d787ae04926aac5430e0212bc1fc8d55198a16426c9c0371b2305ec6b8c0c91de535561fc8cc518860fe405d80a9099a13449ab858f0c3e12aa2a1c54306060ff438084af027e0fe498a8cc51fc9150e6aa830307fa0e6c38084af07f202ec054854304a6134406785730b0a4ae40d380eb1ae247f46bac75d03b135c61a88c692159150e0d380cf1aaa0c0c1fe839b0e0203ac1fc805b200e161428085431ae20d442ab905a9ae315cc06780a900b600448fe875d03aa05cc04984670bfe41722a1c7010b0a15cc0d3839b01d60c0c02d93151d0a416c0bd854306a1355618187011aaa0fe495c8701095e0c0c1fe83ff220e1a9c9bb4d558a020fe41fe83ff1aa935ae48e83d9125135562ff92b9220d35360bd81751ce11c061cd810713960fe405d80a909a20c0c38083ff07fa4c548824cab821a2702380c39b020e01640a183030e0238bc1fd93151c291c06181839b07f202ec05484d101d602dc054801b002215cc2c68e33036a123427983510e8a07b440888b30aa6141c0b58d9702f214346aa8e2708b2024a257c4af07f21c046fd830307f64ae46fa4c858b5e17c2380c3f9017602a464284d0847f00dc03280eb034e30dc06487210e3a47f43808729047e048a642ccab095e16546fe4557817602a48dd44af86060ffc02d84af208e094485e9014895f0c0c1fe83f9017602e4054805b262a4344674904104a2094c807909705ce0a6c268858f1331101622984cc86a306d42798124860701741a8830300b6410c008801d04a208c4808435186060d441c090bd0809100e880840122250a5e14b8d70831f063c366435186060e6c02e805b08063f647e184af1fa20d449ab829919090d4602e805b1f8600c473c80c706a2155c390807904ee35c4642c2511f71155e02e80591e3a03ac02d8fc323fa31a41b78fde86a3017402c8f1d01d6016c7e180b7003605cc736816906320dbc7ef81b305820c1463487430f620d42257c3030806016c02e82531f85100e20184af0606017402d8d4d06060fe402e805b0802155c12992b920a9155e02e92b9214d12be655836f07f20e6c18184af1ad610042ab8c8501d635d22abc05d07f2016c2ab8efa990b017402c8c849aeb01749298305257243c26b5c4af08060c0c1cd805d00b6016486b90611ebe03ac1b790f724a535a63a393089acb135c33f86991fb6213a257c40306060e6c02e805b02e605ec25790611d523594925901e9acb017402d8d4da0b24182257c05d07f201642578f49190b3d846628f64895f01741fc805b095e3bec8218557998a419a257c39b02e60c0c2008c8502f601741fc84af0aae3a5a682c53308ed12be05b801b02d6100c181839b020e02a402c80110126024430f84af028214cc1fc92b900ba341425544af895e02a400880930802017422e8253214d12be6b280b7003605a418c805d1ad212bc6a64d6980d6094c8574d6580ba006c15a82c10576428c96c90809a9b02a4008809104ee069c07580cf00ba013c92f91f9241a094c20282391aca49548404c8582ea05cc02e80a900b600446428e6d1f163e647d2809308da11bc25582531f2932ae1cd810700b20502628c71f00f121e605b80a9003600440c4937d0121100e20181a700b201740d58f630736041c77085850285100e1fc80bb0152100c2684405a53201746ba440386060e6c08383f9015201740088d4d0806101498b887918a20244280829d054217fc94c90b498a302e4054805d0022007485c82e70456364243cc0590285101602e83f900b6101466087c720c5101608383f900b2094420281430f8f163c778440580ba004400e82311955100e181839b00621d6c38f84a7020e017402d8059009e35a473d840510f2050c28088ad1166231426b867f0d32215442687c70fea100c27d83b7076a03ac61b86ff1d0e31441024d6986060e6c06780310eb61c7c1fc80bb015235a46b5929500f5364694c8d75a00640e26b8c01125d135ae36586c50d92017402d8e971d0e094c2558e8e9ad302dc02e801b02e639b46a8c33f02d135362b98303019e0754202c05d07360c0c202817b1d2e0fe42abceab198a3ab2202c17502e602dc054801b0022024c29b84050aae05ac05480110126116429b805d1a9a199468a85850a4d35360548011012614dc08383f900b23bc40a1455780ba0fe46428ef11f5510160548173002202440ba80b700ba016c00d82a1068205a47c082511f150c0e02e839b07f2016461a8df71b0603ac1818e1f080a369c0d3812523fa1d742ab8d691c3a163c6a680c901aa35446f48ed5095535362c7857300ba01646c181a7186a))))) (q (q (q (ReplayFast.packedGroup 6 0x470a756c3bb23193aae2f885e90be645f2495c68912553aa6026847a9d3f0f1423d4e978f224d0a74aceef1dee1b4477a4e918c464b5a747c1b901853a1e35887d5109e48ea486c09f1219228604f88a09d0b4d2c17f4991813e264273ec60d0dd939e620785f10bed39c634786ea9cdb03d408c4e6989ce197417d43258d6a0c92731c10d20bd397e920869e9c4f19fc34d4e1d8cf61a0456849e58a72279270dc04d079d04b60d7812c81e306bc07843d581920f5270bc6c11fa9384e0698fcc9c23019474a4e0980aa4bfa431c1b510c50d5e15e83569bf307146fc470981a61c226c7c4a71b1d26a630e89a899d700e46754e039ed2445a638c1b118e123de29988f69bef037c8ff4df5819a40126f5c0e52575379e16592d29bcb136c7fe4de186863f3a392c0cd0e49097e15e825e90d7121c4354867857e219a430c02f10c123be29a88ee9abb01346ae4d5588fe35526efc2c918e530e60e28c389b0307140a7487f81ba21fa61bc037186d35b629d936a99b70b5c91a4c8781be4c5a1edc0df07b52176029885c908b031c4224c7f867e4622629c1c51b01273e0e28d6c91ff1bc48d448f5859e44fa477c15f0a55238e0af85290ce60cf246ec06700d23e8a3eec4a505a6030a3edc4a11e151e0e25a8576889b0a14471806b00ca01a430e89cf0d66113447789c904520ef414387dd089d11361428783139e237435a86b10c3a238c22086c90d7601ac03280690a4623d466d8c53089a025c3ed80db01ba0ccc1c647dd8f0a1f7247ac8e302be23fc3ed8f9b11e9273e90f844d8d761b1c14288e300ca01ac2278f9b11ea113425384b303f216941de84ff132523fe2ad815f13112376033806b00d2321c3038c7e8fb71f743ec87850fb51e0e14288e30f0623d47cd87dd0fb21e1446e47db8c3a212435a87da91bb1b2435d88490d621ad430e87db11ba0d7437686eb0c0a23a6336833691bb0194034895711fd1f6e032806912ae23723ebc2db07191e0e142878311c601ac03283bd089e1f5c3ec87ed09ca1954424478391c61b1c35d806700d60194034861d11d208a414387830eaa1f6c22684a70b42073c0f9817d115d23d6471806b00ca01a430e88f504520a1c3c187db089e0ef44e74dd983e62612471cdd90c3a238a6ecc06900ca08a4143877f233a1e1417c86570d6d238e30d88e291a7089c2dd4285850a187417088d2850b187430d828511a624543bf8225103637642df428580ca01a41424dd9877a246a142c61d11a608941424dd186ba1ba26e6c2251051371e164824a9b5b009c00a82309b53082c12443138626184a2bec1cf0af9369e8ee80609b4b42ec0a44d9d81be025a4f8c20313e1365e37986ea9b2b012408c4d4d9a9a39f47be459d81ca03842ce4d8f87fe100a4e6ce35139a445a6c6c10d0a2536265f583bd17a936060818e689abb0a2c9304d57819a121490344738cf611ca6aac397088610a26a9c367067e0cf214ac5d71e890a46026822f0bfe0a4414a86a503fe1b3423184c89a833fcc129900298e717641254c39893a148c2b649b78c3616cc21a8610935309b415348838c461b54439879710420c3432d85ca903b16a44148623103922060f583470dea0e2a43fc28d095f011c048439b80ce03bc0d691e4870b19f42d489b70d310c0e0548011070a024204fc0590736027c18184af07f20ff495c8f58895f01646c4439b8736016404f84af06060fe444083ff200e33147b547c78a7606822abc7b508550e6e04f84af06060e6c1fc887f11020ff42ab89a90062163c2c285930b2a15cc02c80bb01521b343e390d31e363d6c72f80cf03564a5444149a980b24ae463945578b0a165402c8557135206a40d583691ea926a602c8f21036e0da478c45578b2a01641fc8557198a3c8a2abc3fd07f201644d48557198a3d722abc0590aae331473149a9819e00c42b9888308824e12440c09f1b1a12ba43fc3f90606027c95c80591b020ff41ff8f5690f3060404947018126350a2a1c4d909c911ce89786d287ab00dc441423f8b0a0f5204fd315013d053e291816a813f150c38084af07360c0c6aa8da7029e3b8409f887908e603ac2b9858511020e5401f9385034e110422c823f013e12344418d56847f016c027887f1b8e08fc6a5487f834e03ac02d80d51106351c43f8d569103069c02d8dcd1bce385c15a80d509e612348f1447381d60fe4054805b0022308c6cd8d9f056a11cc80385851b5e06d424684f323c64bcc22c931688e74acc05d80a907af13440ffc58f1b59053e18187010a86369c43c8d55095e04fc1cd80eb00b6013c0a783d7090e0e640ff8dcd1b4a379c70282b5034e03546c741ff81d6016c027803f08e6366c6cf8da3056a06cc634830523f21cf497986ff1aba07fc6ce92651b3111ce01f80eb00b6013c0d384731bca371c634830505821cf48fc86ff1aba03240ff8ddd1a9649946da4473834e03ac1fc805b009e03542398dd91b961a9c15b8d9725c60762239c0d5034e03ac05d80a9009e0ad48fc89a909e64bdc23943d787f2016c0278da91ba237ac0d380d5056a365c0ec8573200d053e18187010a86369c43c8d55095e04fc1cd80eb0172016c027801d110236a46e88e131bd6069c1ca803f01aa0ad41eb91eb0e3e1bfc6ae81ff1bc236fc61c90d504ea365418c8175029d) (ReplayFast.packedGroup 6 0x502e2a4927496ff1acc35a8b7ea81301bc038833c9ecb3d9413a53fd80e64ff2a03c1cb067150161d5852aa7a705749e954038ade14aaa00c2c7059a184a9a4c0ab269137d601d8df4a7ff070c8984f15804e3c5274dce331d3641da9fec3a100594fee11e8be4a7f303ac09243ad875a10fa601d0b517ea1524601450b8f3e210c2858320a7ef0b5412353f589420fc284ed0af213a2f8a9f9c1590a513d365c1854916f5378e01880609b6f378c6db8f4d1fe14fc61118256a7df088c91653eda1661a6a96ac04725a94f9e0e481469bc74f9c6f153eb892e132a9f4d03509e63cb26bdcde909e635ea9f3c255049e37229f2ca1b141615044fc50a19c0242849f1c253209907760ee81cca7c3023c9b246a38d461a8409581449bc740cc7a68de2a7730bdc9494f5b8cf64ee20f4c1e91eb54f7e29d8d84a7bb14d429353db92ee15244b753d98d4e433a9ebc08303394f560f080c3010627929e9c4e10a514f4625b84b5171d49361ac924ca79f187429c8998a79b0d2404182e505554f2e008801f00ba0f3c20d53c98022007c02e83cf083d4f1e2508420a78b4e5417c53c382be14b29e0cabd04522c822cdc59b0b4a157c0f053bf8a7e26129d8c3bd27614ef6353901ca7774c9442f52338d0a48cc36953b98d0a1a1c5a552598d0a153c26d92590da54ede37b850120d94ed634291cea7670d0c1b2815706714ec61dd8b94a75f0ef41dd8b8ea54b130495250af89b242ba8c4c36323120cda9d6c4c5097a030a9d5c53f0dd948ce91984f88423084442652e38a7e4b8a91cc54524aa48e441953a9a49e12e29d3c2290ca14e963da871ca0e31a0483853a3a1f2030a228d29508a1417e26d905f0a21448e413877122454e8634284db0a9e49648d9539f81161f1a9cec81b105120ae175868d10554e6e0a5819aa733089c54353938c9e144284fc68724091e161149319050e1e144134f19896e427a4a5c94b1e314e4611e85caa7171bc447f84a51ce14e2609781330335417e82f84f8a70f12742b453859cba0be29c1ca9d165a4054571537d844e0bac8e653798a8215e29bbcf490b7d191e1708646a6d712cc2255367809a08aa7a5c67f1e954d2605f84caa68b188429f901ea66f1bd499b533d8d261ba279ecf3d1076190a935d26b0c914cd61708644a64b1ff42884c15982a4632357c503062e1aba98bc53f06963de298ac5410f053e8609f8fa0a61302bc2b752ff896a464297bc3b723194bce25392e98a7e15da971c6210dcd4b4e1759170a56746748785299858e0e3294ac7d90fdd450e8a192a28ca321643c882f90cae194434d525589b24cd2929c65705f14906170828291071a1c4415235892e10c423850eb8ace43aa90fd1b1066d485e07190969e1b41247868dfca16719ec859520d896a12dc57151ff893a127c80f4b138d0219fc5644b0b96162c642a08b12961715242a28b0aa3bb017405480bb099e10728edc1bd0335472619c833b00e246c28ddc06f00e20cea8d8c2f305ea00b28d4c06b242d3f567ea912e982f0d741c5485990b2305a8d2c47901be13428c4c2d30dd145fe35d86e8a2c30cdc8a3c60b0ce944fe08991db03a944be37a835d0dd544262a08a13224943e60f7838ca1ef49dc91d50f184460be2872c4a322f93e2e26d8f8aa1c31e3486cc82311a51ab628186aca1af1acc84050d58a9215da869c67b21a5417e3fc8800a03f1bc480f4ee1867e3b8437a905e92ff041c4bf50d3a47644f4427865b267943460218090a197242c41450c789b6143a860c2291fdd42ee2d88674a16b153c2a28bf8a16719f433f8bfca16319c419b50af89b62f72856c8231b99429e9b38824a147136484ec4d717e9425e29d91c88f87203c3e1508b877a4cb2841c3bb09c9420626c932ca0e30bac9c15067877a2752830c3bd1e35417e1ae88e89fb33f64412505d8a921b4a82cc16506ca14a433586eaa0ab0bac3458702a077242c17f4efb90321fec3f8868509ae152477d503189ae40969a493428a4b149433a502184523eae7d591269ffb0d0c0af8ffca03f1a3c37350158452401617582f891c714d41a188e2941f0eb45074c6598ca1ada801c33f1371113e03b844e9ffb14a47f9c6650d993fbe81886b69fcb04344ca4e69808a024a4cac9951cd13f6e1de810d10ca3f4417d87f10cba13a27ecc7f109d53f5e28290489fab19b463f4fd18f1e1e443f886b70caa13a274bc10d1d2d3f3e2a4894091d323a43754fcd89b645027dcd1730b753eae17593449f4b02341554f99a356470a7cac6910be13e2e2a7850e9f031a142a7920489a715e426986989efb0d144dc4f798de239c27b5c09f134d3da604f89a494271ffc5094f65804e44c27b0c2eb05f93d7e33b86f70d993d7608390b89eb707740614f5982ae06727abc6f313453d5637a86e69e931fc44124f478d2617c27a2c1c101f605aa734c69d109e1e243f58e689dc30d747704f23909e1a7a78ec5a926753a1674284e69e3740642744f199072190a782c683228d3c0e4148645049e172a780c78705f13bf626c88d89df7139427b83fb0aed3be626c8f29234a13925fbc54f17ed3bde4ea884e9deb46744004ef3803208c2778c6610d993bbe0dc838c9b4b36940a34eeb85ca0aba770c6f51cf926e633b89b89dab3e8c8d8922c9d871a243814eb7821a)) (q (ReplayFast.packedGroup 6 0x197c83b907d08e6123c02d8dd7121a106420b907320b61a5406985c11cdd197e33c89010422135c48c45eb8c4211ca2bec5c908e508464368305042244aa201c059060a3d3a007c22f001e24bc48e838f0d1e152449a400f845e02ec05b840313e617ac703800f0a7e15a436f86e319721a4c51083d9134a256417586f513ae135c33c805d00b6016476e8c5f199641ec2e1882b0e06197c40b87e90766470c20d8107094e15f40a14c5f8cf2198405c80a900b604f409f8c5f021a23141a38535071a0684366829f05cd317e26b8c5f23853b764eb84d700b6006c0088dcf1102470c08c8c5f8fd23b9462f85c30e05381e20185eb12b21a4c51089f313ae017402d8059047a418c798850502420fe46bd90429b9f0164083810d028207ac4624d7b80ba016c6e7813d027e3b747e18a11821a043c46cc0cf25bd003e20189f3045e003c2a08a050bd625643498a2100b6016427983d9134a236465c8f3b0832105c8ca8a111e6932e63498a21047a256246cca2100b601648e5400f880617ac4ac8693144227cc4eb84d70cf2016c00787f709f213dc46c9077060a172487d86e1223d236620189f3045e17ac28283f912b2275c26b86790d26288400787f709f2048440a82eb0aee15e406b88d90fe61e4417d805b021a043c0e9875d0e2e08f40308dd691b3035c26b805b09ca470c08681d30eba1c5c11e86a39c26375a007c2eb09ae222402e805b00b2013c3f591c3021a043c08588c503d608f48328dd71e72333c7e583df0242210c06781d30b5a003a2f5c40313e6275c26b822f111219e405d80b700b6013c00d80110ade28ac4f386a3140a381c28283f90bd6106420b8eff23661b4c1628cb9102a205c3f587ff0ff2470c92a88d909f213dc08781ad090e35ec6eb907301a6476277fc4d700b221c443b87eb0ffe206427291c324aa23642bb8579020e04340a58443039e23144dd8141068e14ec7d04e0789ae017402d805920ee3db46bd887110ee1fac40c8efb09ca15dc4d28d738766129c20d46a3845e100c51589e7017602dc2b789d713e619ac02d80591ae641dc7b686a31af719e48d9830512b135ce11784031456279c05d80b70ade27cc4eb84d7111219e4335804f0036004428285eb082e1a8c8d986d3197220543f591c3021a23144be8981069e256265cc2c50aee15e424280d703521cbc394875f0e26074c0b9810d023235cc7098efe8d4721c443b879f0fd620648e18579020e04340e788c5068e14d44be819b12b226040a5883e8bd701742f5887110ee1fac40c84e5286215da2f5c67900ba016c36986210bd61a52201c22f071e1a3c35186a10a06100a2c8c05d083a115c8ee4403845e017450a9007257216442018d8f14370ff48834925845e4f942a4854513c11a8e34786a30d5f027c50a46a3816e006c00886af062e369449286a2942b265c2a489a6942312d44dd49e7945615244f9499f816e006c4d586cd068e05a24bbc9490a92257a4a8c1cf09a524960f5811891e7017402d904309e6412a439c4d70e1b1c3434c4551843e0974153422f924a15441138873142a08bc31890d3143522161a08fae90e7027c4cf89250aa2017402c8011003a0e3c2f98231044e3cac7f490228aa3284449285a9044e234c4138791200a2542117c22f142a0e3c29f901f1436027c4cf855114223e749bd881c8c5316a4438887310ea207c410870b1e05154602e805b0be617aa117c05b0d2e08bc508867d0d3a213c42687930aa2286c4a88f9d0c52221418682ef12ee0d742fb9052910b254437a80bb016e0d2c37493370dda198433489e7110a18748c085190c21221605c80a900ba016c02c82e711e60b8481a8f2d1972170c2788301108518a67ce805b0bee41fa2a8c67d0d3a213489686231d220d2c2a88629069e2542314c8f312ee16ae19f8fb304da42c22a8c2e121ed08be05d80b9016e02a4008801d285e286c91d867b109a44b43c985af13ce15bc4a8943321ee1544368834f12ee3ecc173822f11e608948054551a85e286c02d805d0cf648ec426912d0f2616bc4f3804f12a250cc87b86290c5621543858649109e1e2444280b9015201648d985511c0e25dc7d982e71af616ac9f44fb38c3a3eca2d5c23904a2034c89e913b24be196c2d58035061e047c37f4e0792a202e405b805d06320bbc1b3830d061e13cc7038251245a2492a19c951143602e405b805d05c223cc30e861304da0d9c4bb82ef069e0c348d9830f04a613cc703542f80b601747a385a712a21a04a1754318766129c20e542fa55e249240ec68310390d5e0d78356982f1bd460b53df811e4f7a9e1c535278550b637d8dd893530d044d44ceb819633aa47bc61b11ed37ae2078dea9ce31bc473853d38a6a4f4a5bfc6b116fd0a4620a8290a3f3014c8fc4e61834e4fe2709c401006a0182429ce1307fe45e4429800d00063982a15c2e505c6030aa0dc6f30a62506a738c68f0dce0b6473854298d2618f4374526ba4d61a72a13c04b079150960719228a84707eca0e54218712507e16692cca83b0d841af80c292f31bcc1af86e9059a25e2a0dc55b0b41305e19f8c169dd7020c7755419a8020b9aa0bc06d00e611e2a0ac06f00e614b2701ce031c69504e244850d269950468f58714a81f0d1c0f98e7aa81b00b40ad91c8a0f340ac71a825120f1) (q (ReplayFast.packedGroup 6 0x27c1298251218640a41158277053221847574547845e041c007891d1382151c4ca908713cd151e1c7899513e5100e201904a8a5f19b4335815f12fa0d0c7bd44fba31a35cc2bf44dd81d6137427c44ef82be0e6e1a18338861f109430842078d3a215c40c884d0fea213c3ff87eb009e27e44ee8a0b2386135c26986b3224a495c2bb810f20e213e427b80d7034e0e64243814b09f6081c11d839a8617027c4cb430180b6016483b83051ed9003e187830b060208bc0078e8709dd0d4e26b884f109a215c3f5912d0fea206477d91c3231a471c9b984f70aee15e408683950352123c1a944ef8d2e19e44fc89dd09ae1a547b5895f0b820fe434e84d3109e213442b87eb0fea20648e1918d09f213dc2bb810d072a0484240835381ae074c8f783e2861f0c2c180800f0cc208bc05d80b70dea0c3c2b486e306a614bc2a386790cd613bc3f4c4371e2513be34e8857103202a400880930aee15e432f82eb1d6613bc25a88a68a8f146c4cf452f8d921bd418786e3045e19e4007869d10ae20641858579039e0e341efc61d26ad0d4e33c86930d3a215c40c884f103e1bd433083470a6a1b341a9895507be235c114882887bf187c3c1893e86a719841a386f50a6a1b3436f86790d3a215c40c884f0f1219a4336866b06a64f0c76083df0c3e1e0c4b443df8172007413a861886a714d41a380a90022148c63f852f2462041c0cf84610c3a0252187c679001e08bc180869d109e1e7c37a830b0cc219ac1a9830f07be14d49ee8529133e052c30186ed0696151c49c852f8c3a408446d43df861e19e434e8857103219ac05b80a9003600440b485290a5e1b1c36585330af2024c0e786790d3a213c3f587e912920f7c44a8f1112851fa6175801b0022046437a80591f563acc10f814104461fa415782ad06de39f23f4c8e7021a222a2e6c14d24ad13be02d805902ea05ec72d430f8cf21a4c34e8857103221343c9884f09de0d2c37085770af2035c2e6830f0ffe1e7c334894912724494854842504ba1862187c6b30fea1e4c3ff879f0f12013c175830d061e08f44f6897b09b6449492b9231245a42a427b82050732121c01e82bb07351c3e02e8e210b9238da2e6c94d235a28022dbd357071913be05b801b2262016476986790d261a7442b8819109e1fac2bb857901ae027c27785b712f624e44b5823d2386043c27d45b78cf23e4a27dc05b1bae3e3c0308175243513be4f084ed8d66397a1a9c6f50616003c33c822f067e0d7447486ed06ba0cfc37a80a90d3a215c40c8579039e0e34136870486170c04117800f061613b42db86790d261a7442787eb0f1213bc2a0853f06a6255450085cd12f61ad491689d309f641c22e6c69312aa19ac4be88bf13a6172e086934286a719e434e8855105a213c27784f30a8206d429f83530b96250c4b582eb0d6a16a442145cb8dea0d7437686210d2619e48da85cc8b8b3b8429343538fd6470c08685c50cd6253444a897d06a624e22e2c09f00ba016c2e2823d1af6418a2e2c23d11e516de37a86930cf22524175869d109e215442687eb105a1e4c4e0809f129227b40da853f1c1e0c341a586ed0c4217342e5848d0cb20e7427383e122f64fe22a3c2ed064113b618581b50602003c49284ed13f2151c9ed82ed0a0e19e434e8eb3109e03ac9fc8cab0f3e1cf48f58151107e25222a3c22f09da249429f8301001e19e4335897d116625dc1758cab1d6513b618584ef045e152400783010cf244ac42787890fd613b44c386b505da48b442189dd09f716dc8c644ed801e08bc895884f0fd61524492853f060219ac4be88cb09da470c4ee44ed821a2772185c301045e003c33c830b12ee089c9b143538d6a389a188c05913ba470c083810d028207ac465430b8602003c33c8693061625241758e0f0e1e0c42185c6930d9e0c04117800f0cf2152c2a3830b12aa0bac8958ec9109e21343c4879306220d4c26b89d286a713b416087f5013e13ec381839d07c61f043d7932306a513b602c84ec861708bc2a0800f0a7e0c0433c830b0d3a21343c985c505d608f418845c58cf21a7442687f509f60f6442787eb0f12016c02c894d127a0f7c2e287e91e6d171633c85c48fd3016c02c8f3b0832105c8ca8f350cbf12d449f45c580b2171438184ed9842094417c43df8cd60bb449c897d112a3adc4a1430b8d26017402d805909ae13b48da8f3086032474180865f001e14fc37a86790d3a2154426882d0f260f7c3f489010d2624a433c83110616196c1a586ed0c42172a1efc6790d2624a4480853f09e608f434e884d0f26215441683df06960d7448389a585de0c321efc6f50dda18842e64301801e247433c83012256213448c87f509ae13da180c00f0cbe1fa448086931252247433c805b0d3a21343c987f5134a13e41ef8c291bae1b7c3718ddb1b96170c1808702934b1974278831087bf19e4007822f123a197c3498929120235ac34e8857103221343fa83df0fd21bd443d86690cda02a402d804f09f2047c48c89a50af21ad466781cf120e1b7c371833f066e3ecc95e838c934b213c42688570fd620648c68579006a033c03087130dfa0bc42d687028fd32404349925c8cbf003c117891d017602dc2b789350a92197c02d805d20ca01647b1886d060a240232fc22f123a24d42a480bb016e15bc007869700b6) (ReplayFast.packedGroup 6 0xb2c19e81c301853f9e1a48fe6a10f187c171942b275a10c48b45077988641dc693507f85b2184a83ec49f25f141ce8398b06a0f710cc308507787fe3462839c3bd15f541960698e6ea0c7148c8b2505b81a603446715053893a1294308503d844a2a1281ac2251501408632d82f8a01719dc2ff5007844e2c0a7f4c5bf104e1e4492991749fcf50ac9d149d388b2037c4e94fcb83e6167a383c7070b710f560d583d49f8711741e74faf88ce3b9a7cec71f00f53e3e0698e1294af043452b4f7b8d861b140f480c301ba06827b6c6c30d723dae2638f6383ee16927a8c743060a1ec41aa4f4f8d0e1ac41a791ce9e77187479cc5af0c253cd634593909e6341347a8830521913cb691f93f09e430d749c58f7911fe0cfc37a8f20939f0cd44e791609e43508460b4f0f86ba0e22783d3d922093c0e66b85f09dff188432145e78c62179a66bc2d519ad3b9611386509dc71acc4234edd894a507a769c631203d3b3621b88ee9d93129424e8eb89d8f0714a034ebd8d2618c42f449a5847a26926f8cebd1be2371275ecebd04a609448064ebd9ff6095481e4d8380a2360a759c0d101aa03646d54d8380a6015c6c14eaf8902121485b4e7d80a20344159872e9ccf1b1c364819c9cb700ac011801d002e0d0c90f4e3784163b7a710c0eb034e44fa707c5310a7205aa703c04520a1376e1a782ef063d1496292833c9baf1874136833b066e19c40808d810c2d373e31186832325372e03882d3284936be0bd81751ccd36360d480d70e65362e24a83f49af7151489687fd27261b4a6b9c6f5283a1baa6b5c3b90b71333e7208ebd02ee3b1a65cc029025532ae113822514e9239647280c2990b00cc0304c5f805e01e2092c0ef024930a6077815098430d1c0ce4a15a63a09d2508c49d0a463a8a505c1c306661d32500c49d1d4527b60d388d893cf4c748cb49d3892613324dcc2b723bd269e1608728880f101c1f7499f8732121c1f14987805e01824bec67f166103fe0e480fe86430bbc190497b805600a49dc49778dee16924afc213059e47ca4aac49b074e0fda4a5c491090a15da49ac4910c5d24a6298855b0a51249616b824a920f4ca4326864b1f7123ce24e843e91cf186c4dc488f869620e444748cb887a149a444ce91242620a242ec04d27f920c622c908c9027469c288470f90624a548c647038a1a3e22357c5c921b91a8e1a183390cce19ee30d8c828bd706e403780e32401170e0dc8168831f06440c7457d806203b40ba80cf02a250440304547890e0e641f044fb81da06940a8421b84ea086c308447381f63602201c37906da1b321a9c1b525f90c4606f849308b2024c00c843e847712dc4a5421183522362103d34f2461081611391cc823f081411780bb016e15bc08f823b126a44ac426912d0dae152423982c510f6215c40c87f5109e1fac33f805b009e246426b91c3231a134c2bb84f909ee13740d380d709021cb48fc871704221a8a102c207001e047c11d822f040a257c895854908e618841a94205840e003c102811f04760c4405d80b70ade08bc09e813f12be15242f5809f00b601642a4847308063ce47e58dd7073a3b8a201c05d00b217243878fe71ec63c1c1cec0cf10ba00c46d34207801e047c11d822f22562134896867f017602dc2b7805d00b20bac10386b10a921b5c239862106a60e7418285c91ec50e7602e805b00b2419479c85c309e21c0a1a9c5490cfe0d4c02e805b190a274a103c00f040a047c11d8311027a04fc895884f0fd627748e1810d1196027c33f8347073a261c84d80bb016e15bc1178925040d0e76895884f0f124c8a188c22f22562134896884f0fd602ec05b856f08060e741884403845e44ac42787eb017602dc2b7831100ba016c2a4847321b6412c310857d190a25521cec05b0a92100c36b43018b5e3eca11dc11f1d0e27e208fc11f09f627ca08fc205017602dc2b7822f023e08ec1c7892f12b204f408389d71456151c289839d060a23ca11dc205045e0c044f3411f840a02ec05b856f045e19ec04f811f071e140c50a411f827e017402d8059009e28ac4f38889125e275c357839d1112027c02e805b009e2564090811f060a375c5088ee2823f047c17584d71b1a144c087823a873b135c342805d00b6016427c92331b163ce47b187f7091e172406787eb1cde463211dc12111b238846eb81210d0a1ac4182823b04721b5c8d0887101ae1204421839d23c91abe6d78ecd1f963f9c79080310216204a33dc22f00b205040e784fb13ce24bc4eb85478af220543f58dcf238513ee102822f071e0c0628186ae840b151c05d80b70ade08bc02e805b00b213ec35888e70cf648ec426912d120e152436b911520ee3db47878301058213c42be80eb0366048c10292ee920f239c2a3891d138201640a18995195607ac45948e789f6151c05d80b70ade003c473908713e5239e117805d00b601640278549071e38cc88a90771eda3c3c444803101d6050c0e789d7102713c434285490d6215e440a88130fd644b4102918d0dae0e549368c6889f7151c00780590286073c473809f134e27e4117805d2256213c42b87eb103213ec4ee45478a8e27e4083800f13ba470c3f8885713f244ac473d0871455236e0af88bf8ce60ce22a3c0bb016e15bc117805b0036004400e811902e6151c2a48e3320ee)))) (q (q (ReplayFast.packedGroup 6 0x15c09385c91cb21294166915306e61b3c7248217251a030c721806f040603c471d42178582016471c81b3060a0d543d687af23fa4ae439741b9846a27c2093cd3d042e049c72881b91c9a02fc20091b31ca5085e0938e5106ae06e472682171c823314242848308fe396472a8e4f0392072c0e283a71c72392471d83051a7a47b48bc8e570e32484c7098e4a998b34f40938e5106ae085c7208cc500ce00040038e3b0382070c71c8e491b4e31a2662ccc51cad471e3f384b8998b06e47268cc51cb2175c784ce471ca6104490a4cc5824e39441ab81b91c9a085c7208055034602fc161872d0e2e384c725839f26150d5e0698d3c838f471c25c41b9824e394410b8e4100aa068c05f80bd090206e471c81c7038207240dd8e491c76395471e82c100ce15d406b872d0e5e1ca43df87af0fbe34f41ff84b9198a394c9048e5926c6170431f8e570d9e105c7258f090c1a08f41ab536387c60e5472b84171c9548260938e511a7a0ffc10b8e4100aa06e471c81bb1c7a035c24081c11c76019c0d181c71c920b0439687170f7e1724002c061000a0f8a662ce531c8e331472b486987f642620dcc1271ca2120410b8e41034606e471e80d710d213cc72a81cb038a392471d920905820c1403391f890d3049c72881b91c7a120406b88531a7906e60938e510902085c72081b9037e06f469e8e3b1caa392406984f310d1049e69e82171c82049c3d8ce491c8e0dbc6ff41279cae085c72081a3017e02ac16081271c7207040e481bb1c76395471e8067019e4d8c3ac87b0a6c7085c720805503464c3c3948e4f0922123472c8e4d081e0e9c14a52f984a639023d8c1d90ae61344316c4191ca5049e10b8e41060a068c05f80ab017a311c31683dd024e38ec0e282531caa094472284f31c8e38fc39f837b1ca6393414d840d07ad18b610b8e41060a0b040d180bf017a1d0c8bc87b1046a09441298e3f1c8a391c39f8381051638f47218355019e01a410189f10d9e18b42e091531cb146ce7858e4a81a3034469e5135891e396210bc0bd23e6082c71f8d3d1c8e0954722838106de085c71e4d53a3e639022d8c40d22d90e0e27983e486af0d5c72142179cae34f40678e49034602fc05580bd00a2311c41e91f312be092c7238e3f002e00ac10b82151c8617042ef85dd0bb2095433a8e4d1cb2391424793291cde1c5c7258c8507f20ffc728837b07920e0c173913509a1084e14582e6823b084c7218069041638fc71c939305aa13cc72a81cb03fa170462391b326c616c4727811d1ca2039497c45b1815e084c10a82d5039616c4015937321364aa42918d52a6e7147c18953639c7e38e42798e5503fa008c00e80c3092e12747288e4f1a7a04761cc8057006649ec38487bd023a1bfa8d9d3730426390c1058e3f0056008c00e91b31c9a13cc72a8e53094a3d0c37281cb26c64b1497e80e6a727084c721820b1c7e00ac011801d057e39649c98f431caa13cc72685e523654e4e15f8e59056639149b99362a723071c095538b8246394c0d3813f1c794dee24e8e549f1b03847c6531b88fe0e5c21552b9800e048a4b1c5c112c639441678e430592391416b8e5900a60ac498d880f0c5e030405e86cf0da239542b792198b0a394a4b1c2c91c8a0b5c95c40098366014c18280090e5a486490e800b04810026003800912c5287e1208741143d4dce2ec8e56a6c7039472893631a7a094472080ad26f639349b98246a6f7038471e8d3d034e01a402880e51ca203141ff885309e6321472a87130e2e1ca499482bf1c920dcc72c5373805602bc1fb536388fe120472789551c994b7e27992dea1bb072c372860d21ba15c29afc1a9056e1ca2994c069057a1cb2948c2b5057639149488e42a5fb126437285850add4be612a8e448413084c105834104114bbe1b78e46a5bf04ac71c52c18702391a95cc6411cb14a563208e50a4db094c69e525da466391a92dc2551c7d48ee09b8e52a46704cc71e81a521c638ea193c3270692465a90dc29925a9173e2ea85cea427102c14a4e2f8692020c0d04e159c5e38541ff91049c5f0fec1fe8e2ea3270d048c952018a6a4fca8f7c53b08e13c268f78f09088e39428f7c4490886393a66dc4a319b6179401583f6a3bf03ac8fc51dd9f76212a8ecc0c724b5472e02181189f87011c7e151c79c4a1f828dac04b02313f0e1d08fc2a367128c1fb51ad808e4b3a006c00d07c1469e80b904d04a238028c9d18703860cda75fc3ad087e42c433a41e583ca167a6d8cebf1b61221e26c88870a1d43ee2b690fb018545ee080816896d31ac435a8b689c330ffc1fd8e18a2c314042b3445b88b61464500514d879a00ac9b3513f802e00ac1e6513d843e31922bfc4b50afd44ee0869170a23f14e495f50fb816a02c4039806f280543de0368021002601bc08c8139033942fe80c91c29ee30cfca044f418c3a2262762c61f22993aee03980711e8139d685f86149cd739ac75d4e739ce63dc40bc8ec49157121c4554d4b89b614426a4c1791ce935166a490f71a8a09e46a550f784f609f46da50dd8ade14c429650db869e4812869c7510fa610ba861c0b5016601cc038935ea17705dc0ea50b780e201bc6d94ddd80e201bc9604db3867e0cea6a4cd491b6609fc6ee45e78d2616bc2f350b1805600a417b509b8d2642ea846c341051a) (ReplayFast.packedGroup 6 0x34f40aa8e451cae4be40568c7286a705547228e570932049c11f82d70bb226fa14bc39f2425091630f82e682ab0b340728e57188e391c1bd82e70c3a055472941b9899a14dc2684155893210641eb412983564c3a090c0e5198903a669e80e90242391402e8e4d090e393c02d8e411c8e02e4054847d188e094471f82e7052e0a6c255915108aa133a074c129024e03a416692a0825300240118013004a01cc7278e57090e39342eb840f1efd048602d92f881d334f472282531c8234f40748103907a496a074c2d725f1002662387b11c9a055471d810102060024247848d090e120472c8e551c9e394430486750dbe486461c4009825239641228e4106a6395400d8021001238f476e87ae801300240948e590ba60d4c72a8763024248ec71c8c7101d2069c8f1412980120d4c72a81291c8a048491d8e39048a39043b18c710f6239342e488668253091411f40098242091472087b11c9a48ec71c8c71025221ac72c85c9001237fc7244129818204841228e4106a639543d88e4d247638e4074809b06ae03447288e4522d60b3416381291cb2390c3a185c9037121ae09082451c8248ec71c8c7101d20b641698e491c8606cc182929a8243091472083531caa1ec472681271ca604841ab80d10ec6394472280c10b0a45ac16682c70ad2396472185c913e24e0443541218f62393491d8e391ca6091472083531caa055471d80e9003600844b181a70366048471e8e490b12287c69e88631cb2393c2e4839920c63b2c728884b0f8245e49c58e46a0c703041af92c49bff0b2c3d74963848a39047239393247638e41228e4118e203a418289631cb2174c8fc496392c648ec71c8c7101d247e43d88e4d048a39042e4862106a639540aa8e3b00360084093806900d60ca47218e4f093a148c06192a90c1e3d1a4b1c2451c820d4c72a81551c761ec472681270182258c034806b1c86393c16985231cb215c430785c91e8e0ca24b1d23b27b638e2122c24527d20b2472280d1247638e416a8e490366258a435c1551c761ec472685070a4621ac7274a1f894a1b949624863893a418a3b1c01b0042049c06283570186125c7284353804e0d4c72091f51c920d4c72093731c8a034491d8e39036a009c124896323e51d0693693b886a749b472287b11c9a1d8c72c85c910c61ec4726923b1c7203a416382cb1c863924182874106a5218e91d8e39143e500c4314a1f8f6239343b18e590b9249b4722923b1c7213cc638886780121eb23b1d26d1c8a48ec71c81b50f6239342798c7101d20b3493e91e30ba701a403588671c8505563b181551cb2174c720923b1c7206b403387b11c9a31c4074801b0042049c166927d143e030c0728e510902391c9fe91f8943f055472c923b1c7206b403387b11c9a014c638847d093e129424c87331c9e395472887c5073213cc86e83e090cf183472747639c8a174c11fd26d1c8105562e98e41247638e4a0381551c8a03449f28d3d060a37fc7244155a80e03043d88e4d0ba6390491d8e39035a03a409382c70596390c724820306360c1450f886727ca3954729876306ae47ac728823f02a9501e3d88e4d0ba639042e4923b1c72501c068886328063912a03c5d31c821ebc91d8e390ba639049f294039c8e4ff6182836f1c914fce93d8e4ea7cb1ec4726848f27c9218e3d88e4d247638e4074801b0042049c06283570186394424b84931caa218c72745d38ba64fa60138248a747125c2c285688ba7009c8fa8e491cae17642e993a2a7cb48ec71c8067035a4f6e0748c7123f14e8e3d88e4d1cb2123c91d8e39035a019c0298c7101d200a401393731c8a03448f9895f24be030472191eb063605542838312a7273924936836f1c8937fe1658dfe8f6334f49c993a3247638e472b85df1c820c143d853d99c924ee69778e44a2d748ec71c801b0042049c8b580e51c924a2c1828e40a72700a49c983f2a7474e8c2508e55247638e423e81b5092a39441ab80e918e2126c727806b23f14e8e014917d27274c2c72b47418e8227c29b9c2c9048949f600d8021024e03141ab80c30932394291dd23b1c8d31c6158802723e631c286ec3ff1a79434e1288e3e98e3390415d8e43058239249b9833321a60b0c72c812718e2395437290dd09c215c2638ce410576390c1618e590c1a393c1608e4926e60ccc71d831921a6006c9488e51014603a42868c710ea21f4c217842d073249f47268f0b1ca54dce72082b51c8a049c01082b121a60b04724801b01860aec721802705ca465a869ce4105823924158812726e60d9c1618e59093e393c2518e4d0732129472a82bb1c860b0472480a301d20c641998e3b0a1a434c6385373858618dc72c52918586396409384992521451e3709146a6c71b9c3348610a617104472952b9881e4c3250fc2c309e6172450f5293890a123c2458e511c9a393c039885aa4530d5c6238e131c964a4c03083f907fe393472b85df07e5485624282c50e59482602a8e4300d21c4c3948e47236739240d98e39035204cc71e4da78bae2552662c2cd24511ebe9368e44842f085c0db87ada5de392210bc48f057e01a43d687af0b92085a3d7c069057e123c02b83570e661f14394871307fe47723d6c05706ae1ccc3e287290e260ffc2e091dc846b0afc13040f18b8203c410bcdc71c8103c62e0848106ae)) (q (ReplayFast.packedGroup 6 0x69c0ea4a1f85da4f124f8c5d9124926fe349855f0c761b9a4b1c6f507160e2476e86e882df05a40b781c50a4d23960cc917c91572b8c1de8ae490e7036c04b486b886e1c148ca8d050ce2219e0238fd290c71bec4d5485d8d261baa42dc493087d20f622192748fa3122492247b3833a010c0cd47b1809201140cf47af80d622aa3d6c8470ca616e23d4c61d1ef91d0e07a816a8e83010c04947339806303a398c55d24011c1630d937084271984109462d805609d416989b68bbb16d412145d38ba617746cf82511f7d177612a824f1b35174e7db8d9904a63ed228dc61d04da0d0415644a3896a190a22bc68d10e511561de85b8880b1af423d41f783ee168a1f8cabb096a2ab213cc073093a4b2a0dcc1b91d263a0413c8e8c86f71aec364838886af2fcc2a48c0085af1b2c1c542cf838a4e1a15dc6fb068e3ea215bce150802387a15ac3471aa10a6e30f84cc851f16a432185090b7109f6140916705f1099626b8f6684bf072c2b742478c3a09b430b4243886e38a2120c0a9242e038c42e8476847f037c04842358d66450a10ac61f27c1082624181b70e5108061a3838c837306e4842827d201906e613f827b1ffd055606b87a8824f18fc24f8616823b040c00140e980da0d0c074410381ba0a3495e40e981165032051c4330017186c75c400988ba4c82001c0030012390415a82c127b1002600180a30012392415b81031c89002600180a30239000e0048e451a7a094c72080091c8a000c69e800b24b5002600180e91c9a002405780ad024e03949498e511cb211fc72783a72606395a074c481091e12347288e5901d23952005c20b001202b41238e571e7e176489a8e4c8007000c0058e41023b48ec71c8009018a02b469e91f30496475471f82551c8a395c07280e10bbe394471e8e4d023a214a005c741000748ec71c8009018a02bc69e80511c9206cc0058e4501ca39440aa8e41060a094472b80031c7d05560058e451c92040e69e923d1c7e00cc0048dc7247638e40728e5103660314028924312be395c10a8e430bba4ca438b9228801734f412a8253001638fc1058e40801700240568d3d04a6354a003c58910c5000e00387290e5a47e4389921d0006002c70980610482392c1ff85c11c5a3932003c00901ca394491d8e39018a34f403480071c86048c6ae91791c961c6470940d18b0a4562004c00901a208fa078c51b02d5034600480f105ae396494a8e5701a24a5c72640d19a7a03440048da924b5034607882d71cb20b3c721806905aa392415880c10012090c0818e4f0412392c1ca80d0820739647218069073203462e0848f01a234f402882551c7e391c8eb8e4b07fa0f8c72987bf026e1cb40d98e3881e300240818d3c8013391472b800901e239042ef8dc681e305547288e4500120174093823501e2121423f8e591c9e0b3403980c281e308d47238e450012017409380f11cb20b34061889f06de42da078ce4501e206e472182bb02aa39441ab8d3d00a2097c034872d243a27c439892690e661ecc1018201059618bc132834f1c91097e7238e4506de46ca11ac1b91c86080c15d8d3d1c8e055472883571c8a002402880c108fa12842518e551cb2080491981b51c710806034873124d208d20dccd3d04a2174a0aace45024e395c00484950372055472041b98592177c4df41559cae002424a840f188e085c0aa8e59024e01749468e43057e06e46f5844101e2080c17382cb0e0a392422b84651c9e392c245839708561f3c3e8921d24d2203c4f88265069e18ba004c0f11cae3934004820102aa396431684cd0372097c220848f1a7a1c1422b84651c9e392c1fe842b251e0f8a12fc399072a393c1048e4a842f13340dc84d10427187c4cc4209882a1012100c0091c9a03c40938e510402393c1048e4300e24a349458e4100b238e469e82130e120b043d64213834e06cc1f842099c9a03c469e8e510402393c1098e4105760824384925d1c71084e004812700b60b2447242019ca2002409380732516390472680f10402396416680c300b238e4104860d1c8508262408d3d06ae0144723836f1c9246cc1829329243a27c2100c4811a7a0ffc1ab80f100a20b0c1288e3f1c8e0e041b78e3d1c9206a41098e4324124ca43df800480133934100928508fa03c469e82091c824b0471e80cf0012394410b8e59094a127c12f8e551c9e1efc0358e090f59085e69e82c304a238fc723828b06de390c8d982170e121152004cd3d258238f4067847d018202ec05a80510012049c0aa92a109264a4472c8e551c9e06ac035872d0f7e4b7c988425f9a7a055424f93f31ca1082694286cb0d8e257c91e82ac84030304173847d1a7a0144004812704ee1c14364828f0536390c71f8069040209447208e4707020dbc71e81a11c92033c0d482bd0e62490c934820904be0dea382cc470956391a1f8c7431c9103c63b18e410b82395c07887051cb217247848e4c81e3395c3d780f126163932078c7631c820b8c1f88e5104ee34f424080f10f62390c14590d28f6339541ab8d3d00a201a415d820325de39240db92248f5f17042fc8e5687e3170472b812702aa39642e48e4d092a216c207802507e11d8e2e08dc68e870dd471e45d39c8a38fc109c2c7042508d61738277046911569bd8e4e86f705a471d435389020fec970415586a6) (q (ReplayFast.packedGroup 6 0x33241288cae87bf076c08f86f5068e016c008801d07be1b341188ca5185e094465d43df868e0f7c1c84d63925e275c4f98207130127762a28e4e93971874309497f80b6272c4bf8d61049e358a4bfc25104aa3b62448c8c51dca22420edc9dd12b224040ed822712fd235e46b93a71201357e6fc8c7e9397016c7678d5f04a63b420edc4ff1395075e6f892e30bed026e0ed809b03ad350602e805b1a8240e46f4824f1b79277637d81f920b213fc4ee92e3271528ae13692cb144319c412349dd89fe277429f8e4d2701277627f89cb03f21bec00d801102320d1c4ee884f10e2449c515868710663c14369834b069e2884310838d13020c049ab49dd89fe272c083878913ba4d0c49749f9844e0bf24eec6fb03f2272c008801b023214e42d281070d02129c1a386fb03f22774436834b071a0b6c93549dd8fd627748e189f8a71717dc9e45387877616a43568eaca5fb140497e53818036004408c89caa6073ad4981537b8a0e10fa879c05b04aa43ca9adc34926b54dce35b86530b794dc626793caa6b7023c30f82aea69b140c4f9534b8136018299ec6f326794c6e08c8142a6232524269530b8356075297ec05925fa051a981d1c313c14bf60f68144a5f31a4435552f380b636da74dc05b1d354bbe2539194a5c7017402d92e18b5e18c47a352df8e0a19bc745511383de4f5a718c2730679388e33a83351429354e19f835d2376354a4a4c67f0d0225226c7d41d12c5286e6c78e311436444a70cc4252249363e6c78e191c454a3e25b84b516b540d622288449cd7089c81a4e659cca39aa747c14d064939ce0378e8e9ccb39cc0bd81751cc92c2e585928f16294b6e7aa8366a22f442c88b83fb2235147e28f849d07594b2e1a08336a49f11fc22284b9249e01f28d7d1af0ad14b163799428a583138426f802ca35f15c437986e8a03f29ac41c915d0a0629548d7853f203e188425b8642a35f29ac8ae850314aa20548d752bf8a7e1e0a95ed1a31c754aae3598f1ca54b091c24f8fb2a537011411852978d621ad45c45295868209b496447dd80e21f72941c067250545ee0e1833122f54a4e05680c121554a4605580bf09a14a3e58f854f16194a2e2a2854117554a168ca92f31d1549f69ad8698a4db0d74934c33f066d49761129398832f04540cb525b816a10ec295852d1e8619bc30c52458a6215642954edd8dd23b74375523ba476065a91fc197034214d49ff523b9f2205c291ac04d255548ce03482b30e5948ae07284d09fa33f4417d52298dea0d741005225a47e096a257c477095e11c2865c22721964c8a90ec3490682292435a8d511475287e1138a1ea43310dc005521791ca17c2909c6b30d6a2b62904c1c502d947ce25a8648a3af10948e0c6311d7146d624f843ea367097479d41458022006c0a251a38c6a3ae2409c14d09b2204c1904a43948604345a351a1809a4b6a0a2c119028945ae8c591b4a003400475a51438d6a397a89bc0c900f944d60869338a2230b0415e902ea1ff4d2c17e50f981fa4e4286ec34f1065436e7ad868d16b130266018c089ecb06947b24e3d8b5e38f22bec1a50af9434e0e592fc870712341c1505d8d0a41726ebc3411bad42ee1a390f89cfb01a473e4eeb868e3baa842c487269941b6221931a9c971be47254e4d8df639320fbc4c703ed084e29b821290d312044344ebd8b5e3af24c3c0c7130d3db627f8f6c9063124c41844fb82ea13ea4f5c53713d526fe37989be82e307040b84faf81be3eba285c6b50a1539e673c85fe85230834148506386865032755c6911d55416629b92a4a07714cc91a4fff8aca41627fec5351ff927ae37d89ea87df45b41f784769fa7036c773487981b621e2167c523059d3f2e02491c09ecb032485d4125835a049262fc27b18bd385619980ab015a4ffc7b280f51c5d061e0e1921081e3071407a818701e10dae1b583770d990ade70a82b721fd0b5616a824a8ef716a43bd4fbf8aee143c7dbc4a7084a47ba77bcef70d3d3ed633e869a9f530b6c25386489f4b16a47bfc2651e9211527b3c54923413cfe3ea84b7102a4d0497185768a4319cc335912f0a4231fa4b1c6f512c5269634589a49e1f187c19a8fa523613c262a490da9d9715148d0477b8d5a463226ec4d70cfe1a74269884f109a215c3f587f51032470c8c684f909ba15dc01f81a70222035c39c877a9d27108c97684209d1b188c3148f0494071bec29c834714060aea72cc537257d395e0a693ba9cab0d8c19d4e53a4ee1a62728c5392345393e26c8eb50a22041c9cd4e4d8a723f2a725c69120d9392630f81f0921716a479a46ad9e9216e215bc2b7222117ce2f986ac8b7716ec4858dea9c8f1594723852b0a4e070c33586ee9c8b3914723c6c70d7a4d8a722c52b0a4e1d34335912e9c87390406185651ae539062b186371ea938fe03b9137051138f63188eb90c32187447a4e3b8c2e1844169863e9c73188c1474e1f8b2a48aa709c04b07993826139821c9bff0d7431888fe9bd70bb417e4da9a07620a26cfc2272076234a6ccd02f063640fa6aec1751281258e4b186ea9aa70d744b1912e9aa3089c6234d3d8dea0cfc7874cc58d6a0bbc4214c4790921adc4118791188d31ce1148c71903e1e24623d0210b7527de2d3864d13ee184a61cc419099130062b8815f06cd214e240885297e7) (ReplayFast.packedGroup 6 0x3da400f8011013e26444cb912b109e1fac3c4809f03f2243449e8fe5202a2284470826508ae3d744c5401f802201640198505013e44ac4c8884f09ae1fac2738107003e050a019c0110615007e0f59222803b14fc3108f548037110c28740118066004429a801d0a66006a00ec959125e275c46281b313e5006e4a485b7028a1a7442787eb09ae139400d8fe5077a229a00dc3bd122500460ed822f002224bc48c89011242449c42788570fd6206475a891d1e9615049bc817509b900460ed8033045e016400889d7140a006c3c3878f0ffa1fc440c801d020e0434462853b03d626ec0a1934d0a861504848401d9d6a275a00dc01103b6047c00780bb016e006c918801f1301006e008895913ae172c462801b102a00cc29d89bb03d628140ed822f00b2041c0a193152699006e00880330a7626ec0f58a050d66275c0ed822f00b21fac3ff801b020e050c9a68543224a150441e401b8fd6470c4f9401180661b0c35e81db00360044020801d224d01064a1893f1fca14ec44a401d83b600cc35e86c30036004408f800f109e1e2402093230039010605d80b7003f15a4897401d92d625a47f2853b1135006e08f800f003e006c00e853f0dd644bc271894906960bdc34e8675109e169c02786b300820bb4285404f929a271c4f0897309ae3312008c1db045e00444a6868125fd004601981db088214f40f5811f0022003c36186cb0d7a1b1c05d80b7003e006c00e86b30ad2138c4a486eb225e1a741a5836f05ee213c74d86750f3e04f42d3923f06060104176831f0aa249f2020c96b127225bc26b9070802300cc0ed811f002227cc4ac892f008201640a08c17020e358a020c1eb118a06cc4eb4011823e003c11789490d3a215c40c8011023e252434e884f0fd601644418141182e14d4083930312323dd44b540118d7a004400e81cf0af214fc375837504624bca01ec4811cdd00ce0ed87af008200f41b88032807b42f402092f306ea00ce0ed80410066073c01e822f07f2003c08f86eb0a7e02a405c804f262227ca020c1db045e00cc01e88d1008204f4007811f217a016c1fc80a90172013c4f985911381013e02789d712b224bc0d9c10d2061013e027814592862464084c2271f55013e34f884d0fea1e4c42a882d109e1fac33f84d303a2034c02784d71fca35948e184f710f6240401a83951f1e042424087130e2e39bc37e823d0b5a0bc418692151e6902e646288ad116619fc34f84d72622213c42687eb0fea470c27c803113d902a605488c5116619fc8c840a98aee205440b87eb10a21a7c4eb89f31d6e24ba02dc6f507f202dc02d801b0a7e44bc375816906de25fc2e98df1006215d40d5841911b23fdc0ba82511f0901060198238807b076c3d790bd07be076c0a28033045e02e4054801f0022235c09e811f06aa096406b81b3008200f4173861f079d06ce02d81b312fe0ad43668c25185a197e1278c26856b02e405b80a90036004400e8345056a0cfc32f41b380ba016c02c84ab06de30c460e8c27183e30d40d982c1060a03ac240887d23f1010636480b9016e02a400d8011003a0e344bf835d02d2010432fc09104ea350c6a2888a808302dc00d81690152004430f8701112100f605c80a900b60dbc17382770c3e0a7c32f803d034e01046b08d931a8d00f602c8d591af235fc69f803d03523642020c1a7060a359c7028db91a9e01046c84355845e02e4054805b00b20d546bb8d9b1846174c255836f1b461dd417348d787be2346019888380b2006c00893468f5f1bd408f43df83b6051401981cf027e0f7c117805b00b235f46e48c2f217a36dc1ba837f1be64d5c3bac3050c3e197a0a2c03300b208e485e81451b860e046f745b7938222cc2c8cfe512390f7e1aa813f00b616446fd841907be42822c8c05b1bf630bc20c837f21410d5602d8dab184608e420c8db107be12ac6d042598066076c05d80b704b215bc0e7801b002208e408c835487bf02ec05c80a90832104c1ef4355839e02ec05c80a900b601640a090bd06aa309c6e98419082637c425583df9bee16441738d85099d0d5636780bb017202a402d8355083237c417384cf0c3e310c8c0435580b235bc6c38dc1034e03ac1278ded06de382c160830518d24b441aa4259839e00cc0ed805b00b208e412c8141001e047c37a86eb217a0dbc6f884191ba64e346e0425980664e3a11cc0590036004498d40a1847a220a019c1eb014224bc019898103af1ad4113878a8067076c08f86f5217a0f7c007912f047200ca050c3df03b6047c37a800f014244bc0eb8239817602dc09e91be83af42f401940a183b6047c37a90bd07be003c1a389490d3a21543b78033027a3e840d080a103ae0dbc37582cf0ee9075e02d81d681430d1c0d086f5217a05cc1fc80b90152016c02c804f0022007413a80950b6e0dbc6f885d31a8225fc20b84191bd21b3423088d70bee23442e080a104b236d46ea8dc11af236fc6dd823901b2069c075803f0f5d028602c80cf006223644f680a11cde3c9a6f4c05b11a230946508253194516de37a85b68eeb0d1c14f828d0ee900ce1a3817307f202ec05c80a91bd200cc1a5838d05ce3b149b8403380b601647068ecf1ff23cdc7e4803313d938367068dc306de37be8798dee9d9f0944129901b06de40226f4c05b002200741188dbd987e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc0a28327077a2a7c8608b2e864f4434881850d1f4d05165728aed11561dec57340a985a20f1c0548275043608643728631228e19dc0a240a986960974019826b015219dc37886cd064e291451b92eb215102a61e380a90cc618443728631028b17d46908c891a6a343c28693af173502a6135834b04ba02a436d8eb90066051442f879d21522d842768b66828b00cc5778fb515d902a601986cd064e48747138a4e80671ac40a28ba30aa2142c01980a906f21acc5d984370b22375c5558a590cae194c578810d0452397417e45918686236c9e140338d6205143598bb3086e14cc0548e8b0a5619bc714832d11ce00ca2a8c6b1028a1acc5d98531174602a42a8861b006619dc43140338d621acc0a28bb301522efc483803315e2041c086822914b237845554551828a1ac45d58ba3172e194c7bf44a98b220ccc3f443798aa2072c25483790cee1ac40a286b3176602a42858533086e186c2c883330a5a15bca02866b094a21aa2c8c61b086e090c30a85af06e5154625480a90d621acc0a28bb30a16143e7458ecd0cde13da254c379028a1ac43598bb30dee19dc0548501047205143588ba3172e0f1c1de8d0c86f305143588bbf0a1e2ee457883790a7e2e8c35886b3028a2ecc054864b132a041c0868a5912a2289a1bcc6b1028a2e8c358814515e22efc3598bb301522654083810d14b212a41bc8a268a7b12942b7450f828a1ac45df8af117461ac43598145176602a44ca8107021a29640f68a268a170d5426483c715d622ac9068d0889ef14cc21b8243141614aa272d3b11741137600792c1119600b2269c5310ab619bc33485270c120c52254c8ef1ffa181c47144578cea0f7e00784a8871f295c5d043558cae194c1139384863f18c418043158ab646e2185c53320dd0c0e993883885ef089448342b58abe30ea117c3630c721ba20a2c00f0152192c35986f5067e0d7485b8145045e156c2b0855f056a2ec417b86e90c4218e40618e5303f61f5a17bc145045e156c15a86b3015219b4349926d16662ebc12685fd047a334a117c6b3045e0ad45d88bad028a14fc054864b05ee19b433486df18fe0b3c30891910c364f4217bc6b3045e0ad45d8814501520d7419f86f50c961ba431084a51ca60b6c8b2838c856b1acc054835d1bfe23fc5d78925166608f42fc8cd2845f05140548563056a0c5c11742b5801e0d7485b8d531a7a305c33692cd04e249b211cc5330c3626aa117c00f01520cfc1ae90b7028a158c2b286f504720e34a1582b510b208bc3c88b35154a405457542b58cae194c5778aa904b343848784239801e1bd40fa813f018634c4a1485fc845f003c0a285650ac614fc054835d216e0cfc37a864b0d32134c42c885510ae073c3c8870b10320e3416d942b028a14fc054835d0dea19143c186210dd219a4382938283a3003c1ae90b7062e3c820a2c0a906ba3de43598145094e074405c942d17362ec45288033021a2ba20e8c0a906ba1bd47bc86ed10ba4b1c7ea90e3067e23a412685051a5a34046658d1718f613cc1828b30828b02a41ae86f50dda18840e88145225e19ac1ae8f791dc2149c2998505099234920a2cf790c961acc0a241d181520d7437a86ed0c423de432586b30172051679e8bb0817344bc33585310b8902a605c814516d21ad437a86b316c202a45b1855b017617f20a2c6b516d202a408f8b6281732da435a80a916c6051405c81cf0d661ad45b08b6901522d8ca0d84a70c961a6442a870b1dfe192c5b486b50dea1acc5b080a916c6156c05c81cf0d3221343c98d3701762d94593941b0cae1bb469d8b5f1b160d2c68d85c909e60c5205dc631134502a635a86b316c2195c054853316be2b4c05d87a911ce2a3c1a38a4516ba065e08691c30fe61e4411182fc81771ad45b486f50152186c3598b610c962d9c05d836103b614fc37186e523221c14253866310d502ee35a8b690dea1acc5b08ad301761ba43348704817702e40e78b690d6a1bd432b86210c622d944ce884f10aa1e24385864505b60e341a290f1151d02a635a80a881732da435a86f50d662d8405c8b6701763de41b0819716c6076c264928f03a20dc467841db8a6610dc30d8e8b0a56452c270816883a31ad4264928f1931065e35a8b69017205165b3811f8d1e4eda05dc00f0d661ad45b08b6901722d9c3478e410dea259c2ad856516c602ec915814511fe3b7431c8c9901864a3c06e811e828b003c35a941d06ea037464c928f023f10dc30d8d0481771ad43598b6116d2156c5b1811f0176186c054c0a916b9047e00786b50d662d845b4856501722d9c3478e4112ce18e437280c303ea1ad45b486f5071a32341a282e1151d02ee00786b30d6a2d845b4855b01722d9c3478e4112ce23fca0e81f5191a327c3208c99099210dc75c86b30d6a2d845b480b916ce1a3c7208b6507ea32542e48c8b049a17749fb40b98d6a2b4c3258653255d02de2ad86f30b3d02a635a857316b64a3c26483c7077a342204fc53507a101760ad819680b716bc31886130d76268a02cc6b32289013e199816c802316bc30e861911ea3e52007c011062e003c97e8010801f004437c8059009e003c4a34059809e00441c790bd00ba016404f890d044e3c9480884f3132d013e18b801080830e541e040338c961954386401f8df60d1c90540118022) (ReplayFast.packedGroup 6 0x211c40d87ed1c82177437883b3231a4c6457346f18c3610dc29991a5232917765188a791d6e2a820a2c7d70f5e02a208fc8d50f0d02a6285811f0fae004401981450ac60c5c2ee8b8d09ae02a452591bd021a2b8a054c00f131e1a3c37880330a6a0d1c0f58d8f0722037405481a08bbb419c40a87f7077a14fc34786770ef6205c5d387ef104611549bf85a7263e2ed431883d311fe3e54781851f1c7905163eb811f0bba00cc41e8b8d028a2cb426b868d12223b4c5c9483d907a1dec5d3483d877a09943f7882326fe1dec7698bb4823f047c3eb474d8e9a14aa40bc2650f062e9a3ebc5dd002200cc3eb83231742205c29f855b176e2ea426b87d5265a20541d9882ba5de15da40bcb3905de1bd45d080331752135c346891101762eea409c61f23011fd6007808f217235b49ef85eb033d1f5e18e87d700662e5442387ed04ca2ea23ebc0331cee211c3f68b2d04ca2cc23e1c00f0d2626fc6b947938c3e3df23c3c00f0a661a3c2ad8e711ef227ac1b08d73275a47fc922942d0e991dee1de89d5102a20e43c1934509451c3625a91048def089c2d482eb20aa3c022a8c50103da25da008c0110066109c347855117362d749db8b99173a136c2a08e570f5e29322a8c427002200cc386877b0aa22ba49ae8aa28aa31a3c9db87af09b20c5c05287870aa20bbc364879309b21bda3d7c3470a76239a2a8c00f0d1e4edc4b1834b09b21e1c177861b0f26204c29f8ed30aa11e4e0198a4f14a61504346805912221f5421291c1203d1e1e37b8a3c8ef71a3c0198b6109b22b4c30d93b716be2d8c2a0885f10ca46f486b87fd103204341d98fbf14891c3621386f10cee00440198ec50ef61c3437886771d8a187c1a28e590d1e136418b86f7001e00cc51b88a514a6293c4b185410696217c4238059147a1e7441584252152169c12e8e288def00cc37b8e57166a1504598477b8cee1bc47628033148a2b4c89d82eb164d1dd61148c468e1b2ba489a8a508def053442f8e570f3a4c5c19045dd8066354456944278646109a2e3c0330cf21a4c47c8bba8b231bd43748229239a18c45dd442795de0eb60198d50864700cc73b897d06450c765d08ee515c9066630f808f055905161768ae28153041c8de40118e1a142c00880a9063a1a3c33b8ed30b5e314c0e291fb0ce902a637b8591063a1772008c0a90cca19ac3378673028a1bc41d684271da618c48e08e3d002206642508eaa884f1c340198427015213541de85c7175e429c9bf4145828a1bde2ff85b68db7419c79145b78bce3af42cc8e3c828b00cc2db81450bb90eb633583ad0a3e30ea0a2c0a909aa0ef4019932c815302a436381450dee16bc8e085990db51bde37b870d80661c066a88ae28def0c74285c033084f3544572431d877a0c745d7937f104a1fc48c68ba4828b02a436186bd0d8e051434985af0c62470437485991e05051601985b7015217742fa83c700660ef47d3850b077a05140a68701084d142e78e8bae884f295429c84c9176a12d488340a98152109c34791ff0a151b6e33b868f0c623e5466b88fe8d3b07cc610450b887e0ebc33b8ebe884f02a42cc8427172a0c8c33e850b1725109e0548599084e142e2ff85e6884f00cc28580330d3a0c761de90d6815302a4193831d0de2109c37b8a9d0db62e4a37bc3270de2109c019850b064e171c54f8b9f0db700cc2e9d0ad1091171e1de80332101154618b85f9231d109e33b80330c3a185c36685a70692109c5c78b5b17162e4c5718b8d09b20bb43448910884f15445cd8ba5275e135c2134551806615445ae8b9f15ca2e6442f82ed09b63b0a2a8c4d9077a109e019870115da29540868f1a863b02a419380330b6e0c9c1e38033063a142a193c5af0c62186218ec0330bea1a74367803309b20ef484783271f4e440c213814506360c7487a86e50c32443c2d385b3057e1c1c9fa91010b8e174c4cf4145877a2d943bd8b5e8153097405486db028a19dc378868f11fe3de498e86390c0a182c29f82750d9a19d41a482e90aa22e3c5ad8ae31d1e292a2a8c0330a161bdc2a884d9077a1c040198e5716c91c060198f1c8def00cc5278a4d14aa217c26b892a828b02a436d8033028a16de5ca8fb51725051605481450b6e1b6e349863122fe47022dbc0330b6e1a765d08fb5173d16de1de85b68ba71f0c31745b780663c748ba8aa704522bb20a2c25d0ba616dc2e9861d238200cc285861d238209740a245d38c3a47042e98591972a16445c945d38c3a4704019850b0c3a470434e85f5078e174a34ec033243a0d247da8a548ba718748e080330ba617765d08591173d174e30e83bd1a1e0c9c36686d90c22169c8b984548b2319f4191c0330d3502a612e834b01520c8c33b868f0b22279a2dbcb8f16b63a3c571455196ba3a3c572432381520b441a5825d00660c8c2db8275043217742e985508bbb426c36091c08ba70b4413a85b504320f1c01985f50ba618443608a150cf21b8c19383bd165e2d745cf8b9905de16a47e645d38dca451c6448d210a1a34d22dbc34b0b230c8c019861d238205142a8cb9b175e0de61de8f1c828b05141bc8e8f16b90de601984d9021a4182191c033171e2d6c0a6832281530b4405486c10c3a285434991550dc600cc1bc8a9d15c64304596437980660de4285cb9b175e4ebc78e4379878e)) (q (ReplayFast.packedGroup 6 0x2ede2d98b6522ee18fa5d9c4351c512eae2d9861897530fb42d7831286af0d5c603854117f92e9e1ab8c0c8e67300c3998c090a822ffa5d2c3b907762f0a1c7c3c7071d2e8e2d2859f01ca2e8624b84cc973301dc1444a27944e356a5cbc02907992e5624a84d09727442c88d84011c69289e7328251144d2da65b48dc8971b1be497c4b69a0860ffc8234b67824e184a169c2d304e92d96309861500e60f7a1c7ca1b071d2d8692191f507192d7e8e2922f1b86094c8044b5d89e6214a472c0f30715176e2ed88e496b703cc1c392731b49000e018802f00052cd606781d89663125c2cf474981ca1d2210bc21705cd2cbe2a48a9e965b1ad48de4b2787764ddc75646599092208c1dd85b90cb24cb211dc23b003a3c624a5cfd926fd21461a78e908f5b1a644278851103e1eb205bc531016d15fe25a84a30afe1e0c324894b057206ac8f042ad80e201b41564aab85d63c42554c02f1ae12a9e2ad8f56954b148c0e291e8954709746ed45c58cd6365a0b0c5c526b50086010816091c30d744704aa1868a444a33fc67f21b52a7e3418e8c953b031c62f4853819e214a4e7c6fb1ca1013e0e1804e8aa314e42a848e38666273a120c08504810cae19588e291af01b446b4a8f81aa4d7a0aac1ab02a91e2e35a878a914b46ec45245918cd616420f0c1e10335296644185a0902f0d941b1881694af07cc29c940f01ea30824cfc0ab133d29460e5929c85330a648624a4f89b6153c72b40f3828e03cc9c84a4d89fe291637d9246947b1bec0fc9058829307e40a447c3897e131c44d87c30ac24b143784a31892e126496d40f3829203cc0a3486b82ca21ac29586731d8d21ae0b2852c82c30d040148015114a21ac13381610185289e6678daf1a923dca502c67d14090d5e1ab854517ed25be19f896e942b0bac0868a0b877a3f42502c67f0d022d224eac9d5054d27be175913a92f725ec1e4492f867e27ba0b1c92f02c63c4a501c465078d27de09d813d071527ce33f867d161d27b602280490341278629c86fb2331254e35d895285930b2439f436986d24c124ebc37f0b41275673482aa93a304348de49c7932e12ba4e0c5310d9926ee00a8094933f077c1a3853502b224ea4cec3471f21265e0559308932b3fd443849918a4e1b0c33a498f873e43924c5c2a725360aaa433c47110ce11da4a9c6c70b49254627f86f312a61bc44a849818a6216942cf855d0de107b6379853909fe07b44a986f092ff156421d85268c7b1294465463b8c7a18ec061497d8d62473a4bbd0ff09cd25ce25a8b9292df222c45247f58a761fd24b5c8710f3e20fa4b3c545240914a60a68962877f1bec0f98200871f00441918bbf16722d9c57782ef0a520e3c4b38f4f0f221e9c310862305fa376c5dd91b3077d14a659c8011177e2e844b58bb10a6a259c3d3852892d700445df834f05de1a1c5d0803309b2435c8a087d510be1394438879d1bb6186c12e89f692d31bec9b7496780661ada294c34f0d0e20fc6ed814b04ba00cc90288650a7e1fc42948ba90cde09941218b9492c7217c3ce883e921b07cc9aa890d1c9925863198635018502a60548eb892b3448c6e649538ac207924a8cf630185253616d89a89293055c450494799b20e2a48ec6f506ea24724a1c5a91b3d2386052889a90fb44c461045c78abe15841af887c8b8b3ea46b643bf877e2bba0ccc3490331166e85888e48b2319bc3399216877f08a4554431d91c2078406180df1cf505160e191da802300441ae8145216e08be18b8912828b0c740088145045e0d7419f86f50cf607ac4408667071a49a408185ff0f8e04f469742bb8a4217120a2c1450b350846336926c828b004405c835d067e1bd4108814503f20e3415d83231672428c5778aa905d6089c2e38590857714dc109881305c60b9489786671abd051629b835d216e0cfc37a867b0d82199c33093b323120512108c011078e17fc108822f86462ce4577838f05d6254a108c35d02e607cc15d9229128608bca07813d221643f47f68e35077e0842117c6f50206037493682e70cda08ba4a1c1f324520d7415d8539216e0cfc37a82e3127e04f47d0940f02ae040c450855f11d124fe72681ed0ac21c3205cc55b017107b629c81ec8fbb037404b400f801e1f7249ec00f1ce524e60078d8e925f003c960492b801e354a490c00f1f9524760078edc9233003c92d4913801e3c820c3c00f030d24360078a029203003c72148ef801e258a471c00f1e1d09e6007827891c3003c4e840e9801e03a246dc00f24050486007812091af003c84648d1801e421a465c00f1fcd231600790fa9167003c7bd48ad801e35ca453c00f1b952296007921e9143003ca15489b801e507244ac00f284517ae00785ea9123003c83141e9801e07a2445c00f2499220e00793ac90fb003c9ea487b801e46c2435c00f23912176007896090b3003c946484d801e4b3241ec00f2421205e007929e8fef003c6f347d7801e3c5a0f0c00f03c11e1e0078f428ef7003c958470d801e4a82061c00f01851bc60079132805b003c01645dd87be3eca2cdc505064613241e38b9509ca1c345db450b8ab63a2a0f6c00f0de6166a0a2c00f275a1bcc0f68dd90abe030c84b80851cf611dc21a8e12823f043410340a9a2da17c2008c50b00221f5c054811f028a14cc3c9868f0066) (q (ReplayFast.packedGroup 6 0x332a0cac35f0421041657e805b0402041437a819506c2268c30e8f411d9222820cacafd0dea128c02d820106ba0874082837506de0d7c1b081730d2e17dc16a8263202e41347ee88a108fa43bc16182770d9e18740ca849d0e1a128430a90e90d5e0a3406b862f1d4220bc01c8c50832b11f487782c300aa1b3c87693630356166424986af21d20ca431780d726c104161008afd0946016c10e8697054a0d740c7889b020a0c4c66985f6831f0d1c0f78eeb01061b1c73381a101ea4ffa082c347054a1bd430e8eeb055e226c0448323093a1284308866f0ce2198c2d983df2302063c1e7818b032a0e440828137083d0c8e044861d0dea4d8c21c83cf06450c4e9e7855f0cc23d5210ecafd04020d7c02d84a3042314d430e8eeb23024cfc33089008403016c34b8afd09461bd410082e305ca3514108863104c6332c5028b6f0aca19ac48042118c3a1bd410082e514f61ba437686610cd21a4c68686110bee1664500849d099e10741c7405b80b62bf431882111dca27cc6ad421195fa128c02d86970c6208442fb8d1706de15fa108c631124a1a5c2fb86390c6e267c1a386f504024cc409082e701ba07bc4ce838b027a3a4c42d41ed868e1bd410086e924e64a1c330911f266d016e34b8afd0946087410883130dc607b41ae83610dea15a4943849d09ee016c19344f78bee0b546f8431395fa128c10e82110dea02ec7aa867905aa1a5c2fb8d5b044e405c1b78df083db0d74052835f06c221f4189942d03da17fc2db8eed071d0c4e06f905112f200549ff4211868e1bd410086e90dda49cc94386610ad2084443e8313223d0c9e8e083270d8213da2bfc5f71a49087657e84a3043a1b6c1ae81731dca2c4c34c884f10aa215c38588191d8224244828adb0afe2b5236dc69715fa128c10e86f504024a1c98986f50dd21a4c2fb86690dda07ac44086db027a13947768d088db714d41a3899d0336040c1678618843b14d44cf83470dea4d542ad831501761bb49e9866b0cda198416a835f12fe087408b831c89473b942518b130d32213c54b884f0db634ea53dc2631929128e251834514f62bf264ac3450dea1bb42af85611142352253dc6f514ef0d7445bc26d1bae23a2251cafd116e3b9453b82f706ba0cfc37a8a75150229ec3409127096a215442b926b0e16206416d84a31a7a0e343108c94916f3b9445b8a7785ee29d49ac8a76916f1a5c57e8d4f06ba351c50282db116e188472948b786ba351c2fb88b69ab7241c34d82250d6629fa6acc2e11c7d354e0fa838c9a9f0d7419f86f51a9307e41c64d478c624cf245bc0b906ba0cfc37a86ed0dd21584336926918fe09c40b581f91bf200a445b838d1f2e039410d4afd9dca2bf26a2c61d1352146c775806d0112252444592a50ce20f7c0ad8fb08e634d5429c897f0e61350e61f8ce504aa32ba6a0c247254a10fa57ece8715fa1b6c584494984da28ac6d985ab093e252269fc61d04da3ecc8c9896116cd34ee7608ad49a6f04349cb4d3185c247ca696c2e10511349616a91a69a2f07ac68b8df09a3728a4809420183d6080268bc95f0492249416a8017004e080435d8b64941f42c45074d0d868e41d22ced2a90b392e8e066924e96632cc42d2430f922e4dac310830e937726ec43e497983e614e41a3893a90fb07cc29c8a5710f908460f989e1174648a4943935503e614e4914895112f20b1c1084ba383e614e437d834706ba48a45d189f7281e040c06e926d05ce19b44bc4aab8d022aaa54bcec115ad286e21b87050a66091c71d84a5017e1d32257c4370e0a38ec3058499095d181620b850484df1bec4e0421b94361074008405b8cde18c42db805b0bfe23d43028a971e8e09bc35d8599043534261e385fb222e004202dc05b0a3e0c9a439c8731b3a1692680c499092e1bb2054c5af015133c621980c290b717ec83c43238b32216c50d841d0645336613880c2999718e431b80c28533011414c4a978d2618c405d86e919964bc2189c55f0cd21b8c1df8103219a00641894a899512242c54b4cd78dea0d7ca14424f849e0c3228cc6930c3a18c428c91c099a71bd4349861d0c62470405d86e9093a0d842b445198a324602667c68d135d332e31885af07da127471e8f4697530fac5d44cc58de2169236cc4370a661fa4295866f0db21c1264fc66f0c21326664c8b4b0d122d5264cc68b0d1a2fea64ac6f5039e0dc49d58578991b1acc35a8a9296df1a6434d884f0d66194c35a881f16de11545b545198a323d52645c36102d131ee5f383bd17a531a6441916898bf130c7094bf7a73a211a272d3c71d2513765fb84e4843b14d433594150cd2447c2ad93dd09ba181c10e46ef91e61b9a302c275232e02f40608639235e1bba27bc60509ed314e30686e8988f4ffc89881c50dd915962b29200987710e460ec6370c21279e7238e44883f107c70180108c5b0f7c316802c8b8b129471d44f793ce1ba2269c55b09a6142c27b85c4982f186c72c47318e62030a606c33703860cf2604c4ff0d961afc7b546018b6a1802603c9970e99300e9f38da4938f0eac4e3460187be18040388b64976f16cc316c62d1765182e05680af0c7d18061ef860b0c0202cc5db4ba78d6249fa1abc357174d0fa61d383e91c750b4e30d8e2905a618425fbc3b907762f1a5dfc5d90c252ee635986b516f9) (ReplayFast.packedGroup 6 0x148c23b405d8dea186c83783df1de2199ca0086eb0dd249cc3bd8477086e18349369130807308e40f5864d0072187c11c808f0a7630840ae866300ba3c7c1b588bc82bb08e43268039011e14ec610806f068e01740e18f1f117a460c0cc82e3253a27b4118820f1a7d017611c864d00721a5c02e40e792924a5202ec08f217209dc0b9805d0bfe0fe4073815d1bfa218474e415d882e10646b640e78c3e023c13b853b02e604f407384ab187e218462b40e7917a4d6c1358ede80bb01747ee90c91d4206a46b8802f1c01017609e8fed21fa3ac471a81a91551013e1c8813d1a8500e611c81eb02ba08b4326861b047214ec34b80390cc616bc30783690afd00e6326861b00722264861403984720d1c326818702ba14f401c83470a760d6c0ab83672712159c0ee403984720d1c3268385030e057429e822d0a7605cc34b856d0c5a142c042919b0f8e01743cf86210d3e0b6c01c83870696013c198879b065a00b492e843913e2405a01cc2db025e04f407384c30bfe3dbc7f6902b223a3ac40da803904fe35c23cfc9b70f3e483a316c2390c9a05741a383850c5a186c05680850c162d9c02e89b70f3f09cc016462d8d2e17dc326815d10da24942e3928722a5171e1168df08a1725844364367a4e60d6c1c3415d847207ac052864d047214ec1a383670b6a16bc1c2862d022a066c0ae8856870b045c9cf4367814a19345db818704720d1c28583850f3e48841b385c6870b0e14052864d176e08b430d8187047214ec1a3850b086e1c1412191a30c66257c3cf82e712c2171c0e283871f422d7a3cfc4370c3602144ce88f718be34121c2c18721661a6442a882d109e1e7c326861b047214ec1a3850b086e1c141218e3b0c42129412e84990a5646540a583b3070a4e9c7d18a888c1f0d1c33894090b6a16cc07488910c1e012c3e3460f8b6a16cc338861b0a7649a4074860f08f121f621b93c28d3f49dc34f486d8c36483c308827119e115b630d856d244e41ea29ec53b086e1c14766886b0a79171e30d84370e0a216c4b08e3a8a1708e429d869f109e1fac3ff85c7274e3b0428545c78d3e213c3ff87eb047214ec7608adb0b8e2b8242dc53b086e0564295485796fe4fb22e3cad713ba2b621c2c3851d822b72285ca93152a2a6c4ee8a90830f08e4326853b03e6061c285808f0426308440b81c50b8e0aec43e450b84724d5437d853b068e186c837914b0cc2142c40b855f0ac207b40568085098a425ca078c69009610d451e83cc83db238466581ec902f4d54a1689eb097a22b20c3c2390c9a08440c345c783e614ec0478c21038a187c9aa88d10a4622f41df82d118d1084629d808f0c3e1bec8a481f31842295c85c914f26aa0aec10881c506ce44c446883be84231bec1a38e8b1c9a4ffc4fb4187830e08e432686970df60d1c29d906f045a28f42ff82271961061e70e869910aa1c2c42787ff0fd608e40f986fb0c9a14ec1a386970c3641bc0c3914b0a7e171c40b834b0421205e33383471d8e0efc27792870ae1171e37d861b22920d1c29d906f26aa0d9c1df8a3d24e64a1ca0085ff116627dc697421190da08445848e4f16310d9e0e5836705a20b64907418784721bec326861b229207cc29d8347285a27ac25384c1097a49ac32182db0c420efc9078611030e274c0ce428d8b8e0b8c14646e380563bca340d3cd1115171e0f993551c9a0efc05b92290b8d192e66585aa85a70b4c44845b792f226ec8984563845a016a17bc70b05ed13b630d8ccb20f50bde21b85330c36465447b9417094e037c321862125be391c30a856319b1023630d834104da146c0468087065a01b443d88a5181a205c66584330c290b4e13988a484733b9411c42bb8c3e14dc47589990cce198c371423984720d1415d86f514ee0aec32685b70766235c37a83450c3e10dc18588f7267e198433180870c2e09a448042bb9d0e193444087ad09da2c6211fc5a70c9508e6772887f1d0e193417b8a8714fa3bdc11f83b3047213b453f4239867e0d748dd86f50a663ffc15d919511ee08e42b180df0cce19848c480c2847f19342db885b07661a0434c869b10ae1ad4909881915b610dc8ca88f7250a08fc337801705a521fe743864d11c60cfc4838919120a0d748dd887e92334e9c483c8e30c9a3a1c475887f05ee2a1a43fc6fb067e14dc83786610cce186c1ae8c7f24da462489786e9038a37e4306888303f631a4238887f0719238e743864d11c64e9c48284d3191a397a482ca8d15662aac51a48e39d0e193444084d311af484c72f48819c3a3e4c570485ba2862b02417c62100151fd631083008f5b10dc1238a2b0cde0842371c26d110a4a948c1888a8db7188412e920e8d5f0eec2a1464d80b6087c48345198a32334a325c42504ba185a317c631154d16de3d6864d0c964cea287c6b1108d13de29f8ba68953158c21d89e689470bac3589170887316d47044163802a058a20fc3490fe90e3e2d98c3a865b16cc5d9432b8df6275a193c6b50a510c8e413937286271a1478442a5865a238a0f0c53903c1090629d824082c702c40b1428da6aa24fa10ec6b51e390846254850e84031a147b34195815e2462027ce15009d063e037832a820b037446b405b95fa016c100835d031e0414172836104c6332a0c7c20115fa0414251805b054a0d740ca818f06c2)))) (q (q (ReplayFast.packedGroup 6 0xd2c12e83bf28022d9a0d0c6fb03e641641a386fb2782041c0d08bb717d614e48378bbb1c260eec1168ca883432c849e08beb10d62d5460282eb09b225da04dcb21077e0b6c0f98539068e068485c8075157a4f04144877f233a401404d486d9b12287a424c3170be520be22983c69057033c97d46838d161a0c5ac48199232290240bc54921be41723f4c52311e51dee01780c70ef51f261cb84470ef71f449d2807a8e6701a4744469d8a0e159a317c77b150917a6116853d196108ae4f6822a8abb49cc777453d844e40f227bc1cb10791356170823d1e5a4052202c0331aa22b9a1f5c22724821dfc8ce881b21e2196c46940a98c3a3cec4af80a887370ffc001c00300c10bf602b806b090e1cb217bc7210f7e0d4c2e085f6854b1aec202428f80721cca143c8291b1216fa10ecc05047a2d420f6c7b124c1076e1a086f506ba039c45b409b868e14ec37d82870136186c7788817043a2d6204dc61b03b60a1c54581f30df615cc1a3853b12ba41bc10e822516b2157c2b0822d03da0b8405689510136328a143c1db03e60d1c29d808f033a0a1c0e282bb13c90a1e1098817042108765a2828f15161ac442488231b9a2d5443288050f0208943338663168a08740ed8b510a760a94005920f084a097477e8f29050e2d4c0a580750d390a964ae8633054a466c445839a854b076c5a8895d0296055c92a823512c221fc5a9428f8c36076c4f08b5116a61514436421d959e1e2c59541db843a2904147886b054a156c0ed42a5843a2904147886b086e186c4ae89e103b6198c2ae85590a7a0faa147c28f043a29040cc8b2b0d6a0a941d984370c36470478e8b54854b087452084370c364f7c5458225054a066459586b5159e0bb417b91c116aa32645a58b4509ae23e217bc2a5051f2d4c1478b58854b10dc10e8a4127be2a2c1129195094e13045a58b4516720eec2df8825103e1f2441c91210c8620bc5aa421d886e186c1528b59238208745678b55169613545a2810d1296470c59683b30fde0bdc59542a589ee2d4c147c93f0bd108760b9862f07663a2c3f484370c3625748e08b5505fa188436f821d1c523c7414786b5094e2cac6828167008e0f7a10ec62f07660a9410e8b2a854b18bc1d98e8b0fd209b41398a8b054a4d9c1128c131e390bf6567861b086e47045aa862f07661fa40a5861504ba4dfc78e8325104e195c595879104da2a2c112891905f918be3f48e8b038a14fc0a584370c36257481d919511ee129c06f80c323462d546e78b590c722b3c30a825d04e20c9459545e9968a2d2c2a4905d0bd221dc1d98819105513de317817309a612bc33784f71d1512be299861b143612ba27bc17309a62d6449f8f5b09ed18be48b862f168a0aec567810d26722caa48bca8b05c218bc2d78acf04461b6e42b86db227118be35886b316b218bc5a8487d94423ec2435c3430a6a186c21b887d1d9a21ac332866f22a20faa284c3b9122e14242df494984461e2a42dc10d029a37ac77a8f288b37166c8be41db8df6216c0ed493f8c42188c90c8b54923304345a242a3808a321c70382a322a1241e224915706a5085e2eb92c6817b02fc05580bd0832085a065c0cb2465241623f844310dd12363da8d54801b1cec3dd84f3091a00341a848f5806a01847c780cf1f8d06f60de81bf1ef123ae00a8b9691c702b479948d785aa249447f463f893218fa468c6bd2655230625292a69167410c246904a8dcf15a437348998d6a3cfa440c6b11c4d1e4e299879290ff14fc4f5486d89b21acc86b927500b20ecc7db4857a65e4cd22bbc5490aee230478248558b5e23d45df479f8bee403204dc1730bfe0b9c7de879f018a021404d84411b8a3a043ad802f1f391e7e26e83c720391e6e5f5810d14dd1dee558810d14651c361138b268db3152434286b11f9e28a490246ad844e089453f469f8d623f3a1d8c6bb0d920e42027c61b009e10d41d846978cb20eec2bf464d87762bca31ec6850a9e2e9a316c4b70401183e358940a8bd3265482e45c5a2da0fbc23c457f8ca6195401986ad210515b62588c1485af2f5c1de8bee84871af416b400f9d161c1412187e9132e071400743858c363a2c21b83848a171ac4285453da57a220a285c22918c912ee30d8437232a12ec71d866f0fd23a2c0e283aa8987258490744ab8c3610d41e191ee88ef14ec0458ea8887314ec0458e9e87d7186c8b486111c52021400743e982b60cf21c2c5c50c21077621a802c833306640ee436782b62d920eec34310fa19bc29e41998c3614ec1a181991fe621f20ccc15f0db1061e2f884110bd10576335897e822b056c08a819a814b186c219849923dd013e1f583e8807308e43268039009e07ac02ec53b0c3e4cfc1a386f51de2204c333805d2292453c04790b9184203d4052815d071902969ff87050dca3a2a02ec6f5068e0d749d99189225e18f4374404f847207ac11c864d007201741b0835d014a08b40ee83470dea14ec0cc86cd2292013c0c387c683bb00e402e86f50472193429d83470d2e0dbc0cc86cd19ee077407285ff212e105c5ad41dd86be0b9a0ccc61b0c99061e04284ed11c1017601c86f5047219341a3838d00ba021437a861b2292506202ec239068e193401c86f507160e141c6853b0f8e308487b811500b9057677886eb0dd20714166870d2262) (ReplayFast.packedGroup 6 0x372241ad03305720acc417c835209d10ae06590470906053c06280af105e1c6c3f3842a905f053c4c347798196411c241814f0ef21f8c3f087170f9a20bc81980dd0ece3a0a417c2b905b6428482780cb208e0a5c83690408ef3053c0659047018a12e422284431d06410406e9033057220ba248c0cb208e412c1048e8301ba036c6e4903309221904239904f209a411414b8905208112466e48fc10196411c0a780c5000301443f187df0e2e0554000806088e7032c8238641209e369c82642098196411c8258483029e0314057806504123cbc02981b50e5211ca104c0650196411c8258483018a02bc05680a709223f047c68dc92066014442d928304123e243bc903e905f413c14b904c8ef303ec6e4802f2066053c0659047018a4f8c4c387150e3e1de4320882e90b7053c0659047018a1f7c25c864127c620be224904f052e4102393cdc9005e014481980650196411c241814f018a02b42228ba3097209dc13d87df1b6e40bc9418209255a3e24199903e8923019406590472096120c24881550d7b01446e44491829e032c82380c5015e11ce3ef842b8972112482083939e1641220a7c14f20910a5676d80f52089053e0a780af052a3c2c82042958196411c148c4011b91099e3209032829f2da4065c0c51976039406f80e320663a0c7e08dc900ca00bc0288473209e032c12a80611fe20fe40a793e31e1a0a5482186a904ce0a4438f902f105e0acc822848724bd0a56239904f01ca40cc6e480df1d06032c9f1802f018a01841fc8216819711cc82780e31f82037c74180e52066031438987150e2e1ed438f849107f2053c3938edb0d7a412c0658407208241342eb829520d20e4c8228447091210aa065c3f91b92014401780650d5222cc0258a8f019640fc817885b1fe233ac95b844102e605dc8c592d91f11216e1e3844124c209dc03e46bd9b92412401785850d7a1aa4025904d18721104675807d1fe209dc13d9261205d1af61fc82172099053e35e904881eb05cc0bb8f8901ea053a41fc27b106b18348174491a09211cc82780e31f82037c74180e5018a1af43938edb0922103410b90a08e4f1c643af817b03a51af60d581a92096434c81f4491a0861c643af8473209e372402880e31f82037c74180e5206603142488487116641142c282cf106a3e22248c71300ca2a3c81f90d32096122e00681311e5d11ce6e480df1d0600bc06286bd09161aa4030848b2086123c248904b01ca40cc15c8dc900a2037c741806501c63f04062871308e61ca40d28f8889174124248904b0d7a4104072903301be3a0c05780ab081a45f49d1916d0726141c822848b088e10a43e9872705c23a92248c0e31f8206ac06f8e831b92124407290330572412435e904100a2384438b904d08321d9c3548db7257245b48228e9904ee47423b3c9871b9111ce38a871f0e261af482080e520660ae46e4805101be3a0c017806501c63f040628767151e1ca481f81a71e5e03ec3bc8447208a148c239817102e62a743cdc333205d1de603e807b04f605cc96c902e8ecf02ac05680a7091e122c821904513f6148c44191848d7b41242039043091e039481982b91b92014406f8e8300ca038c7e080c508261af492f871f1b6e099e026802f04ce474413b807d08820f1a35ec0e31f8206940d385bb9f120f2e8718f2e84cf0f2c7098441186e3b6a002c48101a612e43f187bf0e2e001211fcc6d0d990846170822512b1017630f805d10264cfc0f781df0cc6332c382418185b64a5204dc09b164206045378b5505d61d9a0c7c345110a09b42d58a2b1bae0cb4336833b2306127c4569153031d06861a2861d04da16ac5158dd71dc2127c305915313a9026e0c081a104222e1c04d83450d62304437a88b6830306841088b8701360d1411f826705c60cec2dd8181259116ee0d0809b047e0b8c1088b8704ce0d1472d838d0d761af415389ed046108fe0d08211170e026c11f81570acb09b46d9423f834208445c3809b047e0a1e30e888504da19c45b3423f834208445c3809b144a1bd446580af0c9506861088b8706ba30441ac834b1642026c5aa861d04da089c5b386710cc6461c0a581a113c2057c6058c0524722faa0d0c6b116aa2c8417581a084232c8411f8b550422304414388270f22409a108cb21047e1594602809b16aa1b3c3bc8c0b042221b211fca6f16421e6c2b28c0517d6026c30e814d044e16ec42d823f1da91596590809b0c3a0d145aa8a2511ee14d441f8c110dea460477886651c821594450887f26861e344118287813607ac02e8227050d21fe37a809b068a289408381eb071a38bc44d483f91ee14d435a809b068a2d5435b87a710fe20fc083814b249121fe5aa82ef10fd23de5aa82ef0d6a1e6c8b8487f8f2227e23bcc687069e259a04dcb2117d6026c5378abd16aa0bac0cb8bfa83431e6c3bc4145a02a088c3c687811a59026e590887f0a721bec1a38abd144a23dc47c878d0f02068430d940f229201d40428957013609740a28617241e332c83e48f9a02a2d5247bcbfb17d62f545aa8abd04ca1fcc3c8901490ff2af4590887f16aa4f046c49395202921fe55e8b5516424f0480a878b0f222e1c35b81990d6630123b3d13b17d50aee95987a0834307cc37d85390c36452459081a1011e017415d8c21170e052c11387671daa)) (q (ReplayFast.packedGroup 6 0x3d48258483000202ac080917b02d240fc19a81b7205e071c74180dd01b637248198fc11cfa15d4104c75f1669071e000807902e645ec81f8101015605a419a902f01ea412c0db80cb208e120c0628dc900a21de499440798196411c07a904b090603140e38e8304123f040708dc9206641241c981351e5e01e461483e51f1101e6017805100ca47c4391872f05ba01e21f2c0e1206637240a7842b10c10e4e07a904b036206d42dd4209838e3a0c065904701ea412c2418001029e03142ba81ab041240fc87c8f2f052a41041c9855310221d840ea439381ea412c05784f30726410a14ac449275237d2104c0f5209606ac06590470aea071c74180c503aa03d482581ab0196411c2ba80650906053c06287590ec220243f3855509721b44222904f208a183488882090e52015c82141c78002037406d81c721f20e1a0e3c0cb208e03d482580db1f8215d406e90331b92053c06280af1e5e2fcc3ae87590e2e003447a83e5208619048208e2d0bae413a07ac001029e071c7e0854b052a41046e4803511b203d474181c71f8210fc7c481751db6000407b85cf239510fe14a9041029e032c0e38dc911ea1c4c3da85cf0002411c055810102d6360421f40f5852a41040a780cb038e372447a87130f6a173c7e08001208e02ac0bb80f51f124114080816b0a0e35522e7c173052a410400081c71f82152c0a785919b9200d446c454b8352069c81f90f91e5d0a5614a904881eb05ec07a451f8afa3e2214ac1c71f821f6c821829501ba011c0008db704ff083c11841c78a3e410405380af015a213481980ab0fae3a0c6e480010cda19cc0a780cb208e32ec4c387130ee6071c2208445208a0e843f48f8904fe21840bc8edb01ee012c016892104323fc4894902e84ff000405680a704ee09fc13d8ff1205e083c026887b04e9071e0a781c68a3f029c05780ad109a40cc05587d71d063724000866d0ce6053c06590471976112428f8f890e4a47640bc827704fe3b6c7f8804922dd147e05580ad015e1f5c74180cb208e1124053884d2066372421588450e3a41243da8589230a0b3c21fc507087d10ae00086710cda19cc0568cbb04ee09ec215443f9aaa4112215ce23205d0f966e4814f130e3a0c06e90a086e741b482241c7a3b209dc13f827b1fe240bc0269260824f11fc82240f581ea3b6a000c0012091021e3a18f888003021c74181c7208600046e48295024e032c82384810a7e053c0628cbd130e1c6c3f389410971049e0008087014e02bc05681c720860a547e0884d206611040438e830196411c0008445208a147c0568cbb0c82413482786090c1a173c30186750dbe049a14ace831b9200bc06590470902053c0628cbd0ef21c843ae87cf0fc6085c820829509723d94220844505673e245089044852b032c82380c50ae646142838295088a41142918f8902ee06940e94295818a02ac61b807b210a0a5210bc9870e2a1edc38987bb005e11244348c37217e0102043c1c70002037410b9041008e36dc8268417078e021c8a6421781b63f0406e90331b92032c82390430902015c0a780c5006a39bc03085c10e261c5c3da8641209e0dcc81f81a9265241b4315902e838f00040578cbb209a10442ed8eec800302bc65d80012092071c821904d0822085c1fa85910ba1071e0659047209612d40e39045015602b405780cb208e15d47e087d71d06038481982b304f610fa159c0ab015a02bc06590470aea3f043eb8e831b9200bc02880e120664124241814f018a211439087bf27c60b7c903854b10d20f9482085c1082e17e20e3c0cb208e15d47e080e1206602ac05680af0fae3a0c6e48483029e0e6422282e1206a1c8438e87bf0f6a151c2a084288003032c823904b029e10ac82180011d060acc7e080e11b9240cc01781c7208a1c9c16e8ba2838f37240709033038e032c8238483029e031440584b90fc21c7c41f8844901703848198dc90196411c0a7844108921834820902f10161d9c3bb480b874244a470d8ff08567019402b80cb208e120c06281ab05661cb4384c7791b910ace1598dc88c57183482242b38356071c31080cb208e120c0a780c5015e32f43bc87e3101612e42208445089241148208ea30c1a141c8888555276a154a0e3c0cb208e120c0a780c5056641141cc8445038d0ace82782b32066038402b8709056640cc0708fc10356372406590470906053c06280af0c4e18ac48390410ef21f8c40584b90aaa11042838ea28ef3053c3b3c717130d1c267e080650196411c0a781550e261d9a159c0cb0c82411a000c42b2086412c065904701ba40cc00082b30923190482742b3a08a37240659047209611cc159904088e724143f087cd20d90ace82280db1f8206ac06e90331b92032c823814f08e640bc15987090b82182c8269049082e0042239c04701ba498c6db443f8c8220ba1f0c60d209d000606d8fc10356037481980570196411c241814f018a000425c864108824134827860d205e48cc21f87bf07c110fe1ca90412092011c20b903687c3053c065904701ba40cc320904f0906031425c844101b63f040d58dc9015e02ac1f0884b09e61704797860d0c1640bc3678e7d101a15542838cb9087d000606d8fc11b92032c823814f018a000406e88348857412c2488779208a10ac74180dd08e640ca215d04b0856) (q (ReplayFast.packedGroup 6 0x411c5b4848101a6012c82080ef0882001425c85c10fc61c5c8268987190a3a0c7f890d108de14dc1508f5f0bf504062c08587260d03be025904101a600ec020857300023b9ca138e830742261c822871b088a471a01ac0792086010401d85950b0a3f048258035208204c42808f2f09e604048b54035808216547e0858520963724067904307fa00d4030848b0e2501e627f8040809700ec020857300963e3c938886e807701042b9817300763a0c0c681831f823e240d28079208203bc82380d703aa049e3ae87171f1e3722077c079208200ec741818d1f82060c7c481a5032601040b98573000232ec6e48035019e07543ae871700c20fe43549049092a133423581fe80f300ec741818d1f82060c7c481a50326010c0b9804100f2101c6e485731976033c0ea875f01de3fc412a903320920f6c0ff40efa5aa119c65d921b05260a8c819902f116639f203cc03b1d0606347e081831f1206940338173008215cc82380d703aa1d743b087170fce01e4821805709024bec6e48b69190a03bc16f8ff1053240ca03ccdc900763a0c0c68fc103063e240d280410ae605cc82380d703aa1d843f3875d0e2e064c29c800100f232147f892891ebe03bc14c90a1081617fa077c44108ba049c25c4079873e00ec741804300da0fe48268079227e00b201dc0410a7205cc2b98075007641046e482191f8203bc823818507f209d45b486bb073e0fbca134185818e261c0db871920961d7c98540ef81de3e240c2803b2082010465d90490826280c0ff427ba05e2a7481940ef84323f046e4802f018e00ec8208075008214e40b985730002052c7b2819d0eba1d6c35f871723fa1c7c4c3807b07f2110413a80ef1742167a077c0410b0a509c8258131073e3cbc82180ef06a109d629c85a5130a1f6c5b4421983e6010201dc03b01e3031c6e4403b808241240788f2f00760ecc0b985730002372439290470b2a3f045f9875d0eb61c5c38f898700f61aa48268441092a48da10bc987018e12b2078c1312091010607880410413413420c9048838f37244c390a1234e492c74140f181e241220dbc0d7005e261c38a87190e3e1d7c03d92511eca1104159414f835608243f240f1808203c4821813b88224132078c04101e204b620b904c81e304c4797813b1f82411c6e4885309e6412c24080d700820fe40008cbd208200d47c783951cde1c4c38a87170e761c7c10b8e83025a3e240c180f1059e43443958740825b214c27884f5034e014406b806701de47b437f82f10b5a210c4208795242a0c32025c001088211243a08e8280834124020813b1f810106096800120923724067804b208200d47eb916302623cbc0d38041261a410c3548061080a1c4c27987470f6a412c9f5844100220eac8b081c50a0e3e24614908502ee411422c8e828083412409681311e5e00046e4804b208200d40838cbd208e0a447c784050e261c543db814f0e8211040b4904522da410c02084f1237905a63da906c829f41048238f8f0e2a1c7c38987b5197a3a0c10b904322da0dca096cdc9009641040b9812d208e053c3928e82829f0a440b981831f1206942c8412d8002372406781691f12053c09687130f6a456426484d11062412c24a904520861104a09412d809641046e48035025a01820a7c04b2082372401a8173029d05a602590411b9200d40b98183029f3a0c0a7807b0e421c5c0968986829f000422084472692238c46d9044825b012c820800105221aa45ca90468097412407b9043078e04b422990450732119c741846508c611046e4850511d6012c65d814f2096413435286cd023205cc0c2877b1f11053e096800122b104b61e3813b1f8204c47978dc90a0a03dc821904716d2214c279904b1c2600441d183a5001e4582080c4671d06114c822904d090e0e640808e2b07cd04066e480c7005e110402587bd0e3e01ec0b981771cda3e2207bc04b259d01e607c80f7073e32ec03c40f5a2da4112070c497099d036e2039042819737240698cbb0196100c1bf903f025a40bc9328db68197011c000928908de43346db40c58c4e413a043d033052e124203cc5d107e5012609a8f2e800301e47418dc901ba40cc07a904b00923f040659047018a01f48178001052636da03ec1ab0aea120c73e875f03b1000603c8e831b92014406e903301ea412c0248fc10356032c823857509060004338866d0ce603140568cbb043209d4711832f1f1240fc03389b880f303d482580491f8206ac06590470aea120c0a780c500fa12e43f2875f03aa036c76d80491f8201e4055817302ee021a03ec0cb208e112403e904081b7032c82380f5209601247e085750906053c062803702f60a54820807d275201ea03ec0790196411c0578441088a3a8c822404981ea412c00080af015602b43eb80e11d0640cc0248edb01b61d2c03e827704f610ac8178f890362086413a817901da4b9203ec0db0e4202ac05680af0fae3a0c6e4802f00f2032c82380c50f5640d403e9041208a110475140db815602b405787d70e123a0a024c001009209fc0708db68093038402440798a0e01e40808f8901b63a0c0bb81791f823b6c0708169009301246db41698002141c03c81011f12036c74181791db603dc97a40db8002141c0808f8900f205cc06d8fc102ea3b6c07b91ca820301e40b980cb208e) (ReplayFast.packedGroup 6 0x1e2010c0212086001c7e0804308b2411c06b9049000a3b6c8b6803b07f210444aa8f891b9215f428380bd0ae63af42b3403b838a00ea010c0051db6001c7e080211f1205d40d280ed00ce03c4025804308b2411c001904100e6000465e80f70562030c0e58049207d03de240839500ae035c01f87290e5a479439a87bf02220d4c1108bf6804303c4021846108be412465d802103121b342c382ce8043012c000807301e2071406185231b02482400a809100420d8c2b840f180861164823800320820fec24080071f82035c220904b0aea01e625c814f1b91012e0218459208e000c82083fb0902001c7e080d70882001476d849d0862412c07881ab0aea075425c817302ea1f7c7c4800d1e8a3cba021c0071f82000c82080051db60004021904701ae012c05f847d0936127424f9043209603c482781ab0aea07540b9817501263e246e480151f1e39bc0b587130a0e202431185548097012c0219047000e3f040028edb01de01e4821859913f6141c7c480f58afa372203ccdc90086411c240800320820e5402b80ef009614fc0038fc101ae001476d803f084a32f47c78e6f0e261eec3a388690d1201e42b982cf1f12019c07681a502ea1cdc0a892810dfa431c26d82ed0b5a467a03cc043208e000c8208f8f0e321d7c24080570096001c7e080d7209201cc0028edb000201e406182b101ea3e2416785230fd2161c2b8802900320ebc6658c471f66025207ac067034a05d4415404b800e3f04021904701ae000c82080051db6412c0d5857501e207540ba8f891b9210047c78713009603d4821404ba08e000c820804b209103c60018127208103be001904107f20fec8b690428087001c7e090490b6201f2003d0490002001c7418043092611640774049858a0f848884043a092411c0248043208501268248049090241240668003208237247c787130e761c5c069805100020d448258589059e09e47c482b100ce06b439640cd800a3b6c0758048800f000c00383f922da1aa2003c00500063b6c0038f8902f23724820803f042e110407b400780ca41240028edb026a3cbc0758007209606d406685eb0562049482188b309e603c48f141258b624122066d049026a3cbc003904b036a001476d80eb00a6019400190410002411c01780cd02e604942419043093645b449e83f908220ac48fb81c6824b0fec240810186a213cc3a287c52131000e82480051db63f0c741817720860404823802f019a05ec0bc8fc11f1237245b480030e2604d4797800d000e412a080d04902ee124c209812481ab163426740bd89420e9c2cc844100e6001476d800122da3e5c1fc80bd00f207140df81cb0eb61d643b08f891f8240fc38f87e702ea035495a9047205e183425c8485209d02f62d780c30ad215c4261883d258900de0028edb0376070428f8fc0805f001476d802f01d63cbc0768034805f41240c19047019a001476d80371b9200bc822844524a2085c3908b690e72413408891a1044e3fc2017cdc90306411c06680051db600dc03a817720862da41cd82170e261c5439d87470ed2044c0808fc1096a00bc8258351009100be00280cd00ea05dc821839b0e361f9c24083a100e6162401782cf0179040682380051db6060c1d98101030a412c2b982cf21ae13ec7c44183a08e41043928dc8817b141c05e8f8882ef10248b6412588a601f470f8fc08203001476d817b0aea061205ec0051db605e407687130e2a1d1c38f80bd02a103de0028edb1f1205e46e4800120821c948239049092603be2ca84ce817b001476d8179000206c40d7904b207e127442e87f704f501f66e4807d2086001476d80cf017a1c4c38c875f01de05cc0bd8e8306223ebc29186a9209603d600683ca81df124c00084cf0ae616140ea81ab209502f606780051db600c4249800100c20fe4266407d800a3b6c7c480ed02ea06946e48031019e01f43ae875b0e2e47ac0308151017a1aa203ed0431b92033c0028edb00623e240d281750926129c212800103aa15cc26583f9082601842be90410e261c5c88487bb0e7601f409290991e5e072445940d5800a3b6c2208459018f30dc741407d8002236c24980051db61d2c940807d206621641658d9880fb069403e40bd8a0e15aa03ec0d503a501060209047073e01f4872904f22fa128406080011976190481980bd078e14dc12285c4817b0e7c02391e7079214dc195407d8812412203cc0051db607240df81c51e5e3f047c4817517e5012e2399045008704ec8b64041a09241042b990471b9211cc03e9044807712848b689550a46104475e8570806b438c7c4402f893a23cc75384411d06033425c4005a092001403c802f01ee4102017c0411b9200d474180050ae600ec82385950b0a12547e0904b0356010c8228b35018e00bc0258f8900de111c0d58051000232ec3ad87590e3e4c3c89b82b105ba413406180bd2065012e0bb87c88087001403c916c807701e40028dc9009611fc07a40358002010401d8dc9197643443a0861f006a3fc4021904703fe0a7412a90328087129c020800100761d0429b90d1000a010c395807d89fe45b2021c043000a0e7c20483cc806b0104000803b0e8214dc868861f1b9232ec9258293054204049839033205e07fc82585971d66411c03e8fc0800b0004020803b1b9215cc8218079006a))))) (q (q (q (ReplayFast.packedGroup 6 0x34250904b1e5e06d46e480d3000a3b6c0188051000e3f046f18375207e0b142599287020609dc6ab8e8280330064823800d209a0a5c827839f1b92001c7e08003208a45f4250904b2092033409a8f2f036a46a404382c500430dd481f4019880e00360038fc1001a04d4824400d9e5e410c0019045000a3b6c6e48031003200340128546801b001476d800d1e5e03ac001904520860e6424383f916d2008482583511c4a1cf2010c00722b63f0200cc0291b9200347979043000e3f04279904b209200641fc915b16d100660028edb0062000c82290430732121c00c904701a600840304019a086001c7e08003208a0c1c00c850708ce421474187670f9d00a60028edb1b923cbc0758003208a410c24380071f8241043548101209606fc82485890052411c1d5904d08320042014c003208a3e3c0b487128033001c7e0858900020382006c0051db63cbc0758003208a410c24380071f820004220800d208e006482086a90202412c24b80d4804b1f043e291790e364d2c9fc40199e5e00348238441000e3f0482484130a9900362208003208a001c7e0844508863a0c82080471fa621e40b981911f12001476d80eb00064114821848700ae001c0658fc0800f1af4003800d208e15d406b8003208a06ac035801902aa1d640ec401980324104012802f006a263c82782b9005240ca01ac00d16d21c5c006904701ae001476d8de31b9100be0068007208e15d406b81ab1ae900a6006802f1d060064820804719760b1415f903f205e4b74237846d06d5009600c9041025a412200cc003208a001c00690470aea0122006c0070356000c82280051db60034820803f004a412400c83f9081a372482180cf00c21c5c17e4019804a00348208007000641140028edb00323a0c0648447186e1c7435e81288033003400c90430d5200a200cc03500324122014c025000a3b6c0069041007e001c0d58003208a012c17e871700c2372200cc003000232ec98683a9003200a424a8037257611a41eb86bf031205bc0f88090806f11ac14d9050806b00d40019045001a41041cb8007000a3b6c7c4850d09f61d443e987d1076e03d201ac0051db60034820803f000e000c82280351f1203b40ba850d006e044a01ac04b007600d479790490b1e15cc01280051db60034820803f000641140038489035614fc0358dc900a220ac39681730e2e3d1403085270d52137c9864035a09200ec2c785930ae600940028edb001a410401f8003208a001c24481ab00d6000465d80eb1c4200d48f181731d0613cc821930d005200641d4816f01263924048403b804a000c822800d20820e5c0028edb007e001c24481ab00d6000426484d108821254821805700961cb43dc86a9078100de18484fa804b3724104800d0006000401286a9209a12541fa85d7001648da012c00d056200148208007039e000401d9043092a4c3401280c3006e050201dc09d0562000c82284891cde170406280110c7d00de001904503821c0c01b400d800e06ac0028edb0076003479780411cc247f43ae806f013a074a037c007001a3cbc02080051db603ac0019045091206ac035804b23c5010627980da801b00341fc803b000641140038489035601ac65d8dc900a2033c0208f8903824134824840700f2410c28383991e8a05c4037882b05fa15cc2a087bf07ce17042fe86a50cf61322037c06f00020ac40618499209e0b1415f879b207d01e6203904300823e240e78079000641140068dc9019e01441fc803b000e12240d5806b1056497c2b987cd210a1104264407981f60704037800500020ac40618499209e0ae416282bf206640fc817833325b20d1c081923a8083372406780051db600ec0019045000e06ac2868d6909f5003601d80411f1201bc00681c11b92000c8228007091206ac0028edb0002014401880cf00c21c4c38c87bb0f6a04a43af82b103aa030c24a90430732151c2a0842e801b001c0028edb1e5e372401880cf00c21c4c00680da8083001c0019045000a3b6c28680f48077001476d817302f63ebc7414035888e162a003d0492096001c01a8b69209600ec00080d0806b412c01d80051db600040208dc90062033c03087150e3e00d424b85850996110423380c6806b001476d904b1b9200c406780610e261d1c39d8003208a001c821848700ae01ac0178e83006a3cbc07581a702461ca403c81c503963e2481f834d250100d6825802f1d06001c82180051db6372401880cf00c21c4c0e48079034a00d203cc06d0006411424383990f760f8c02b806b00021ca415880c3094a0312017c0051db605ec017404b819e3722020c0010082125c01d804b09a101060019045000e410c24383990076410402580410e2a073c47a8dc88097410400190450ae61614823804988e63722020c7cd000641140008043208e125c2658441008210a2021c7cd1aaa010628380110acd00ee096803b0832413201dd0410006411400390430732121c82384431b923e3c010c5570e25001e0e7813b0002001c02084a10002001c82387db208200146e4814108020724008856e800f12842c2926e8007001476d9049000e3f040108e8302f600bc2d880211d06001c7e080051db605ec0178003208200fc824807d0882372435482168043010c22c9047000e3f04010904b0aea120c06b844101de) (ReplayFast.packedGroup 6 0x1aac56681290c462b243588679158e18a442b8fa520ba29d4562821301ed04a68ae8ad1148603ce1a380f503d603ca093d231017102a635b906b0f224082007c5490d62253c597814f02e615240aa800f0152049c30d86cf0ae614cc21b84bb095e0f1433781231d1604a43c989c681530554424800f82aa053c30d83190a921a1400781590b5e028c3488ba70c4226dc90786111d5645f47cf80a910a905665978549024f3f8443890dd0652049c0258be0801f055433b814f0c3605cc18c86cf0ae614cc21b800f095e19bc33886691d16265c8ac8866801f10dc29986770c3616bc0518691001e19cc43384d12522301a0aac14f165e220404d85490d0a1ac40aa81271aa22c5a0aad2190c422e9a0a7c14f0a921ac40aa8b2f02b21c4486e415990922cea0aac6b10e0205462a486b1096e49d20a7c881137a0c4c0258bc682830d241e8413b85c2192200dc4db0a9e373c7828871103e1ffc00d937e80f33dc403c403b869200ea09ac3b70ad904561a18114825b21ac0cc4129804e058a051c6330145049e3598a4e824716bc30041138b524da2088c5011806167a080c3170a02243207ac31701e903ee22084c9096a439a07bc0f702222c6c08086770a32044c58f8acb0d0e03dc0888b1b02021ea42d780fb10ea0d14180826d048e188436a86d306960cec28e8b0a82272c7c565868702222c6c2d780fb10ea1e8c07b80b9069e1b543108aa31395044608080f70f5203ec3cc89271596044434781130172048c092c34b1349048e49380f702022b2c088868f068a0c5c4774113868a09b4897835d03b6375c0c5833a8223170407d887501ee18741a28b1f0c46214496b80b9069609b4442828705e60b8c4c540fb81f60402084c18f0341040601c8b1c81f71c2c07d810115962c7c07b87af0f262c540848b1b0b5e03dc3c98b150d661ebc51c87a90a5202e418082470c42117c0c0864482132c7c51c80f7124e17043118109031e0d2c444821f129a1912084c0b9029a25ac428410181ee2b2c34780fb005e1e4c58a84d90f5e28e4416882319a62c6c2d48829043e023405c868b121600744d740fb95ee03dc411861d01f62bac0808455005d04062d48849163503ee38587d9104635ac1dc85a7061d03de07b8b1b1502084456540f781f600e458e85f31cd603dc57540fb80720c5c58e40f7961a2c9c01740f58df24cca078d3cd0d8e2a82077c2791c7a2302076d225245902e607680b9170503b6594810915b503ae6cf86531aa1038626b8e8481b74e5481340b996ee00bc26b8adb165202e4083902481732ddc05c850316c600bc3868ada81730c5c725915d16522e045c2823d15b600044928dc704960b541c380c103d64b0c5238e95016f043401740478bb236da021cc43004334641fe8d0e803f23542ad86f3008e007c0f3889503f6030c31c86ec803f011c010855b0de602dca0d801f154e1bb4470835f098e039405c401f8ab61bcc05d801f015a506c2638043016e008405cc5010bea092c2e3401f8ab6011c00f86f30a62134c8554043a8360084166873e803f506c2ad86f3003e0efc6cb86ed059a0394021401fa836008402388e1016e23541af83470de6156c1b0831d01ca007a023c0210ab602e43798531018202bc05f80db2836124c25e8d010932011c3a640db817e156c05c853103e610ec3a640218ab602e4379853101c2036c0758527087614c42ad86f30172038406d80eb0a4e23541a283d10cc21bac01083151202225430682e52836037c96440db8ab60a3446a942d01c2056406d835f068a1bcc05c80ed063a228400fc13d003d03b6298815d146103ae33584e119161baa070c6f30a6224a433280d081b71bcc1df8d011141035666585dc81a30d141e840cd8dea4252065c6b30fa9032626b8910818f46dc13240c592be475415340bd876e101204ec4ff1805024e40c8ace81231b2c19b833b05ea383a043c35b211101f629e8ca480f3222c934406f8a7a405a030c6c50cce0cf202bc9610601012e342854909ae1ac47e790bf0c1e21945d392050352035c3fd8485058a477c27c404983963002023d2db0b6e010e3358730808308f4000403f804601c400980730466187430b403b81120aaa018c6b11aa100be5a08b0305d600bc1028be4805f00c40178aaf00761e4c5ef86b31aa22c0a01dc03b173a00c45e184c909660f1c5d28317219d00ee4248030806f0c1412b40358c3a3072018cbe71dca2c0a017cb41160643045818b410d621ad45f48b7100722f9c6ff84d517c900a61138d510cae4732012cbe9200e2f9440e93fb168100862ad831505b2365a00cc5ff001b310c658825519cd001e37a8dd0800b1b2435d89470761000e33e868280034124000813b0019000600190470032001c7e0800124f24122001c003208a00148208dc908023e3c23987130e2a15cc3da804300223554945904a803300148208dc9001a000c82284950942411c82584011f1e11cc20287130a821232002d049001a0e7c00c917d21ca474c0038fc1026a0034250904b080e411c827847d0b823cbc002802104cd00160da8dc901a6413c0288003208a01ac0028edb205e1ccc15f87171432497c6f1880f0f9a24d42a784b30859008600684a120963cbc0da8dc901a6413c02880071f82000c822806b004a1c5c90a8020804b)) (q (ReplayFast.packedGroup 6 0x199c44240bd8326260c02e83bf05b607cc37d806700d6019403488fb04460a0413e877d0cba0ba43fe926909de0b1c503873f277e145a02ec06700d6019402e812d017a281c4ec8f291002201c8ce87ed0eae24c44ad8fc5118e405447d80fb020e470c4fa40fb80ba04b405e81eb00d6019c50389d91e52200c3ec8065217203ea08ec8dd126103ee7c189bc817b02dc03183170a06113405e892313c6266c4e484d701f6244c4ba88dd0f421fb484140fb816e2724281899b13c60c5c37c867700ca01a45068567026a152477d89b10f4a21dc46e86d712ea0d2c19f8c83071227dc45c810d023a3ba205ec0b7089a140c18b86f90cee018c033806b00ca05fc40387570f4e068446e81991226159c07d89c31df23f1405e8c83116903ee03183170df202dc281817f100e1e9c46e819912260cfc3ff881500ce03ec4ef8d1b274103ee2a084db062e1be405b850302fe201c3d388dd03321d5c40087ed00ce01947e286772106228c33d80fb131906860bf88010fda247c487891b09b6420a0ccc17f10021fb44b686af12c905fe033806b1e5244944e1412d80ba285c4fe89e909b6018c033806b0a2a03dc40387a711ba02e41178a1d13d202dc033806b1bca20043f6850313423ab4017405d80ce019402e812d0cee1be405b817f033203dc28189e9134200bc22690031a1a14cc45d89b51f8a46ac97b419982fe02dc37c8677033211348018d0d0a66068446688a90a0622d409a88a2834314d44574199867e1be422690030a6606640d089df062e1b644e141a1816e019c032810d1f8a1d4c3f684eb2386140c05ec0bd1359066605b893712362454281891f026a243a0bfc6f90cee05fc4c486b112da242403380651cc61134686889c82ff1be433b819302fe03da0c9c06700d20c920bfc937050a247c686800f112504b60bf88c700ba28b450b86b1032604b47d689bc832724c402e898311ba1e745118a2c82ff24c402e8a2d0d62276403380651cc501760338065033205fc4988193130623743d2875500ba231c7e289d880bb24c40c9898311ba1e8c3ec878100ca01a429a895711f601747cd89bc83271bd419f835d0a4227d40c988c702be4f0c2978c530675064e498806700ca27640868f991f8905fe0bf86f5016e1a3c18b85031256243c44c890882ff05fc0c981a503a2068446e82ed05750686033806512da04347e291ab034106960328145112d05fe22680b70d1e19dc37a8d0d02fe22343c988a9115e0c5c28188b51256228c26b889d0d6a240a0bfc06700ca06ac0bf81a50ea506ae05b868f0dea043418b85031256264c44c896c834b1fb48ce934305f61974273894483431a3c18b892b12da470c4b8419980ce019450b80f7032622ec017810d1f8a3e644f441938cee1bd41a3844d20e9061629d861b23de11ec0458184832308b476b418f8a66204a0c6c53711cd049e09380f6831701c403980b3016a39d20c4c0130311060e93382ae805700ac0c14189804606220c1c61d0b6a09ac0c141898d8e08c4156418580e607720c1c613236a185a0c0c6b722e21e4417682ff04462a620bbcc630d9905ce228918c82e33d6c33f8bfe82df0bdc3d540b7862e02da0b5c20b253503ce0798cca82d3222c19c416380aa269a0aad273010d053e25b8972825327348e98b9282230d2c05040f3a376227a027c3c3009d02de05b812922ba2b440888ac9153e02dc29f854901e603da05bc111016e4574094814f169a16a446988250fe2470c5a3414f8252044405b814f068a32ac6d4414f8222188c37c86ab0cf21ac44be87d5111d05261a28389051649a2094c14f0223044405b8b8d22ba04a413b822d0a162d5c92e82eb029104a608880b7171a45740948b57044e1ac463241298222089c05b8f610f1e1fc42f78871171a457409491c317da1ac46a88110825304a408886f90d5619b45c6915d17fa2ad43d4815510660d5c3c9853517b62f2c50a8a6282ab0d2c1a7888516f1052665391708253243408880b7171a45740a486b1025205243588155169227bc53141558d62135c25189d1147d05265fe8b5720622fb2094d2d3168504460888b8d160904465c68b0f016e2e348ae86f9159a2c8c08880f70a92470c28987eb06960d3c40a8add0af20cfc7a941118df207e4079811122ba2e3449686f90d5619a43368531048623442ce82cb14a234fc17340f383f21be42cf86cb11c902de37c86ab02aa2e3405b8b0522ba058c0948b2309ae1ac433480f31506422c11282e10db62be2079cb230d6224b4334866d068a187407982e505c62d9c69f825d15ba4bac6ed40f38df20e444b481cf0d3e03da05bc155171a457405b80f302d502de0b4816302aa1be43558679171a1ac40a480b7005e2f142a480f314be12d4007857b16e648140e7892e816f04340a486b102d2058c0aa8b8d01e602dc52d84b528150526083814882d3055437c8b8d01e605a405b853703f204420b4d15d171a0554079816b0ae605a20b5ca71021a2fb205bc0b714d505a60b186f90d5619a43358b8d22ba15241c290ea82c705545c68bdb171a0554587810d01e6298a0aec2d51b8e0e220aac129029f1be48af8b8d047a00044f8824d05aa09246e38017004e0dec5b2412982aa053c09486b102b3089c5fb4155829e2e345a1810d01e628fa0a7cb8d0df2) (q (ReplayFast.packedGroup 6 0x1b04a00406b8cee17a2019c8db0c2100a61168dbc80370d2c0a5923880230eb400d8aed084e1a449db80331aa2109c01483170022101423a86f915e203dc561806b029e2ba40b186cb0db1058e5788199084e400c0b18f80829f109c37c81990cee34342998a372006003c569406b878e06b4264817f1e0d00a600d8b37002200a400d8aed080a2ef43438b9f00d606cc52a406b884e006c5da8bbd033219dc686834701ea2ebc1a58ecb0f5e053a014c6f9084d009610f8bf68037004400d802915e1006e00d8b2f0809006e21381bd068a06647be86f90cee00cc2d48025028206342988193080a006c5c78b8b1496136c4e8401b80363e945cd4025837a109c37c80110b82066433b803301ee01ac5c881f5175a34345298fdb004901ae07b84270df219dc0198ec514a601ac01241f5803610120dec0330ba600a453c41998c3a06620c9c193080906661d68427016e1b243638a7911ce089411683c7035a4ef4807419395c63dfc572417fa41a03da06ad015233a3b8a064c12d0b5e4a92044c2f31c6101861a1806d01060224030815b02ae035204fc17f0192007c04f81930cf21a6c34c86b30ca6213c57a8199103e35aa0bfc09f0d1e032400f8b170d66064c57d869301360de40bf4193813e05fc06480390d1e1a4c04d8b11270e28f4577409f8072027a0c4c1f90b4105fe34786930072026c583937d1689050629c8140819300e4064412980820332077c6b30a8208d46ae90be81931a3c349809b013e2c1c58880f70cd2032454282e11f4a2bec077880110761914310861b0e0a184470c8b1681df026c40d8dcc81931a3c04f869301362c1c5888acf0cf203bc06440f38f2e2692064cadf05de1ad406440ef8cd219b444286e11f65027e34786930052026a020c04103ea1a4c37a86310dd20dc41b6835d1d7602ec2d78cd701de24e2020c1bd013e03cc094835d05aa00e404d8041032504a609480390dea0e2467b806f02fe03440c4891c825300e41a2806f845a01ba079c1bd0bed027e0de85f706fa0dc437a80f30dd21bb404f813f060e1394094801081e70df41b881e303ea03ca0dec0b70d1e06f41ae90b71256235c48e86a7014a171a0dec1bd042e098c0fd421791fe0dc40db918e806b18dc1c786ef0069084e37a8ccb09da1b9a0bfc38102fd084637584a50dd1081645082e5040908264df8cd70d26131444182058ac222b20ffc6f50c3a4cfc7788ccb11361ba20fdc1f5199507c611e8ace83cf00e404d41dd86860b4a0edd1710cba46f20e8c75f03a1058e578834f15a5017602e81628097017402541d980ba48520eac05d1b19074e02e86fc83a3017439741cb80ba1ca20e3c4a50dca097a0e0c3bd044e282c32d865d0b7a3d249a841bf9aa2089c92941bb9e72026a0dbc5f7024e17e20dac6b112c506c678a812a835f2f5c5e68bc70a262f4a0d6c8ab077219320d5c2e120ad069636780fb81f6047c3478167160208ec9db80f681f7059c07d8227077616fc4138791204e047c347816704764edc5a74167823e059c772819883430d746ee80a586ba029418f810882cf047c0b381a1033200a46a8809b063e2ee20d0c11f0332059c0d08167176200cc73b8b328343047c0d08ab905c20fac12e8c730ed64fc411b821d0c622ea497041a18d5a19420ccc16700722c5a0b3c011024f140c05b411f963204761aa8d50817b0474349868f0136027c093816709b61a3c349809b024e1acc05e86f7151502f634786930136063c33080bd16a60b841118c17167a2e643bf919d033102f6347869301790476349868f0136027c08e811f031f290426a8a32823f1a3c349809b013e04740b38127023e1734400919d0a7a48b20b3cb4b09aa2ada08fc68f013e1a4c04d811d024e19b408f412796a2135455c411f8d662194402925702960ce454c84d516550476349811d02121a3c5dc86930136427408f86f71481047e347909d17721a4c04d811f0dee2d1208fc1a5021a2dec8008bf4813f1a4c08e86f50cc2007c0d0818f0072027c084868f023e03dc57d816715bd047e347811f0356049c5368167149106ae017816716e9049e347810d03562fe49a7812683571a3c0d28b7b02cf1ad40b341a5821a081c8e18b2b1d2e1fca08fca5d179a2f1c08f8b6c813f1bd4330809e8343068437a86610616158a0d0c68f0d26026c116853d0bee32cc5fb419981260bfa0bfc17f0dea1a4c0ae838b0d1e17dc79881bb025636b48d3419381362b3c8658b2a82ff1bd41c5868f00722b3c5a58227159e2d1407081eb0125059e25a927526da4d0208ed0b704c503ee59f90271aa21e3432990d8810f0d1c1ad8157010e066c0ce86a325ce36ca05ec4d5013502961ae83470dea076c13688e90b56020c19d81c5199501ae89d865d13a101a617086da80cf2bec51d80771509019630d8433014a184202ec03900b901867d8826d05ea0cec1b280d480bb017403080638a0202da030c0fb00c6231c02e86fb00ca01a41a2861d13b205fc3d2811d130609b403389c100c2312c4988167239604346304067918e019c0358065140e3ca44038757017905fe03188c700ce01943aa80bd9f8a24c2031c05d00c6019c03480bd01f624c49e78663026a0c944c14135a54a04b630e826d0d0103ee47d806907d624c205ec93100ba064c4c180bd279e) (ReplayFast.packedGroup 6 0x330c047927b02321f1401a8c5c80330004010800d0cee338c616905b19ce17fc015801919bd00d638d8de280571704000802b007a3382015c001006900a600680010cee00a4116820d24ca09dc118804d0056338c6168c4d19be1eac2008ce705ee0044670803588223392015c029041a08c4026822d04ee49940108013001a19dc0158253198e312465f8cd10f5617fc17b8cc10c82175c2088d32805700340149265041a08c4026822d04ee008433b8c3d183600ac6194033986a19042eb8c44805719043d58c43188a0bdc2eb8c348053004c011c023005600a4612402b84aa197a011c001185a00ac65140218026000433b85f70066310a009c0010cee004c2fb824d1886339c01080010d8a1b0410580348027004c006805100b6010c009800d045a008c2ec8020804708b4011405b802600342ef85e51a4e190469c4043802600340218051988630f42ec86411889010e009800d0086344c68c85d90c823472021c013001a010c2ec90770022107491a8020808709dc00985c1001a010c028805b1a220d4c3de871f0f56095462d816b1969016e320801280a3000482d8d291a0e123c7374043a46a008e01182551959008e32082551969004e000800d0b8230b467385df19c217646718013189a3abc33186c120ca337c7e18610802700046738ce30026328c1ff80110d861b1433b86c100ea0abc29e805b08f6006620b8ce48027000433b923502d608b466f8c4d04ee05ba006c0190026106400640138026008c657402b84a232da00cc013000219dc00c402984a63282011c001187e0954672400d80260004006402184aa32c2009c0210046004c207840d1a5d004e00080290026339c01580010d8a1b04105895f006b262c116403399ce00ae1298cd08027008c33b84190bee00ac1168f770026000436286c1006600d4105895f131500d608d814301c6000433186610cce1b1436086650be212644e281e30c76229c2b782ab10620272019cdad045a3ddc00086c30cc6198436286b90d8238dc76f8d95027217c40c1820d117a126406f84cf21561e1c1c6402b8026008c20c8c791b5a04cc00086c50d724e441c640298046310c20c8c3e804700448058043092a1b8c8be4021809a000436286c1045a1b8c11883cf08ce060a009c67719ee17fc20c8cf28003004c62180210002008c0728495099a0084000916d0d861b042e281030ec9008e000802122da1b0c360802900461712014c013000200848b680110cee0f1c5c985050ae6348469384731a1d00860008677004217fc68c402180420004008867707fe17fc69340218002004436186c50d7219dc360900b00420f1c233844118b233dc69785050b0a16542b9813d1a6a32741ea823e804746b42384013a0160006000801300e2008c0368e172661000601980010cc61b044af8ddf0c25000600081b700650006014803300021b0c36286b90cee1b04035802b006a037417288e50c0a11ec2b1807c806b00ac0008029029e01ac36286b9071600cc2e080350e9e11f41f688e50cee18146478c2f19d233bc67680d71cdd00d636286b90716198c33081470822061c0e38c8f185e33bc6768c6f16ba33d2015c0010d8a1ae4014838b0066198c330867701ca106473c90a5028d00a60a780010d861ae40148f6d09fe28f42cf82e7198a26040e4814300563b7c6de402986de00cc0008029081e102c2eb8411187e342c6918cff00a2034c7c78717006900a6019802924e609dc0d180bf01560dbc2e0800107f2052402e84cf0832110461f8d0b193634548ec80cf1cde315c24388311a3d01761fc86c50d72106c4fb813700ba325c61e8cc719fa31ac0a98c7680bb01746118c911926034c01e405d9b06017461a8c6718ea330467d8153860a0e7202ec0d70902054c02e8cbf1cde309a0a9cc311cde33e202ec48101ae0b0402e81d50e261f141a983e31f7630ca0a4c3f90cee181420a8c3f1936348c6648cff1a2a014406982c1090207540e587c50e26477204ec99102c634aa014c039013a00cc20883ed114200a204ec6630cc2199c33b86650be2027429e82e5114218ec24f84a51322058c66682511881027633186610be2188416d83030c8901ae36186b909fe02742cf40359936348c69981a903b100061c08c2f03d60dd41c083f90d86199c36286b90d8200046528153045a36b40a48d95189e09dc2e1817710c205e4640400183f20e04019867719e61814208841919d233b4677848101a609447378763000100ce01c803305ca01aa019c03903320fe436186630cc21ae4360806b032602fc0c680331a6a05fc5268163042600d20c9c06b04ee346433186c12802198433388a1032634fc0d685c10bda48f44af9243196233740fe81bd03ea340c15e831b04c232243bb81c521c61efc69a838318f907d61b78cf6837b19dc1138ade835b19dc04d824b22a633442e48d388327068c33086b90d9e226c2f386eb1a06092c0e281c90325066601c806b05ca1b0c33086670d8a1ae433b8cf706de340c44281ad159e2b7c1a78b25042206640ff41ad983235420ccc1a30cc21ae4367889b115a1ba468181c9038a336c0c9cc7d191233441ee82c11ea100ce05f80af0182198c36081210065063633186c120a505fe33186610cce199421d899082c719dc147407d8cee08b403e414f8cc6)))) (q (q (ReplayFast.packedGroup 6 0x187413680711352146c15680dd01e20204082864b19960d8c25480c2820b0d940a1408180e2146c30e8341055a03c44d4826d028e07bc16d826d0c3a19c42d7888503ce0d2c082843b0c2a18843228839106e419c8968e91031901c630e803f031603c4038403f810200fc052408184da19c49364071827e18740c5821f04da07bc1a08fb3048e188421e85091c36004412e89d52592020430580df10f601c42ea85e1083904fe10f86710b5e22140f3834b111204fa12ec61d031609b40a3d2a5028d07be0fa81e303fa07fc086903103dd095608681fe84a706340dd834f02ed09468118ffb0b9240b2126c4d70415092e1208fb8813b187c04e424985ea0fa209fc16f02c608fc69b818c807300e409f4139807204e2028c03900a1013601c804c83e300e40f8406f807201ba033c03900cd02f601c80bc848b00e47a641af807206ba0c7c039031d024e01c809282e300e40b8418180720602121c0390c5d090601c853c847f00e416b423d807241ca11dc03918f508e601c9296846f00e41f84233807242ba118c039216908be01c8932844300e4461421d8072232210cc03913b5085e01c8a2e842700e45ee421180722d2a107c03916f5083601c8bf8841700e458841ff80722f1a0fec039167907ee01c8aac83eb00e457d41ef80722f320f1c03914b9076601c8a6c83ab00e451941cb80722b7a0e3c039159d06f601c8b06837700e45a241b980722ac20dbc039157506ce01c8abe835b00e447e41a980722d4a0d2c03917ad068e01c8b88833300e45ff41958072303a0c9c03916b1063601c8bee830f00e45b6418380722a620bfc039165505de01c8b7482df00e4592416b80722a2a0b3c0391491058e01c8a7282c300e455b415b80722a120a9c0391475054601c8a64829f00e4520414980722982060d3d30019010e06080428283186c21c84ab03b901e629b8078808b3d042d786e31a8209b41808247254a0d0430e8147252a262c022820f011222940a0851d01ae1754850414786820b94450888b0287059419d41418682091c1368070827f089c51d413b876e004209ccb7526a62c1a09bc03909b904ce37a81238a760d1c06c411f8d6215144b3885f0c9e4c92078c15f0a6a09b46d980f1032a222a030c0610a3501b630f853700d9046e15c82c304ad046615b841b0021040e0958142803f007c0064001800225ea080c001028103ee0008a0e81a3000406840f58002166a074c00104dd038e000845681b3000483740d780020da2069c00113c102760008e5881370004409408b800219ea03ec00106d501e6000886280e30004292406d80022662035c00113550176000918080b700043664055800219d2028c0f714762b7c2e68b10808709c403c40358a660032019c001279d00360288043006600d400683470022015407a802f17b20d2c258820101f50156021803500220edc2208033078e0c5c0288043088200d400884c90966433a028c03302020032021c033001a0404019800d0f5e010c5b586b5006a004432c8bc08087000400680330df219ec5e789b3068e00d40088bc9062e03d4489834b0c5a047a01ec4fd016d00d6093803380722c5c113803317a200d41dc8fe9162d00d658b803317a2059c35886b70f220be432d906b077a2f8a019c03d107200d4358800d0066010c30f81611ada087c2538643009a09a420f810718ca2c5a021c0350d622ae43ba8b1680670ecc0198b7d143e2c5a019c839006a1b3c504800d068600cc35d804300a2015403a808b011e117455c805b065a38a443d83e90245016e1d9825d0f0a2c5a02ac05100aa00cc35d800d0a7628249b2805b11be01ac138805d018501ae01a80330d76003429d805100aa237c9b2805b0a362ae421a8a09009a191416d805d00f225bc0dc80c30ce20f142fa86350c25016e28d8ab900661aec01a800d00b609cc026933480b70d0c8cd81ef02b627fc3e34055876600d4253856b0c8638e4310800b01350146006803502c22ae4028827300aa188431189b70136028c02d84a7027501761a181df1eb1016e01986bb141200341529097111603a202ac0330d7628240068643094e0a9484b91ef011610d4219888b03b9014601986bb006a2824006832d009a190c25382a5212e47bc045843312dd013631086230375010e01986bb001a0d0c41c80350a76010c00b801508ee27b404587b1009a129c120815708f2190c46d86210c4609c40dd404380661aec0068343107228240218ab924c20cb443d833d02b62d943109334808700cc35d8a09001a023c1369295065a0b6c43d86451f6218841b3403d80422c5a01acbe302ce0fe434b4033800219ec006402b89660042014c3bb0021008e1148da88043089c6384019813e24aa006c00d04722c5c534801916a22f8c8188bf4803304345f1400d816e140400681270022069408f801902a22f6200cc1a5023e1ac409380138cb20042006c0f714ce2d3c01781b317e1000601480210b82004c0068677004600640008c3d184e30bc6158055188617fc0158033076630f406c83d309020d4c20d87bf026e04fc9198c1f034e308a015cc431866105c61f40018d820004362822d1316005c15586e31b5a19dc82d8253198e33442ff83f919a217040158cbf1f1e1c4c3dd83531982175c3208cd4805746847e18e1b1982) (ReplayFast.packedGroup 6 0xf40568017800a00f4000805100da0d14002803d00021bec08681f9002e0b6c1c68093069600e40158163008a1a1c17581670a1e1e2c3cb824e808b07e437d8345071a1874062806d008a26a2015c001007a13fc0fc821d005500e6086803d0002079c050807702c5005e002803d0002043400b883b0072079c03b909302c501de01e81e70002007c35984d90dee024a01cc017000a00f4000806d021a13fc0fc821d0a1e058c015c01f013e1f0c052895301f5005e086919d000a00f40008039200a024a002c00100c6005c015800500da095402840058002018c121807700fe018c015801700ee04340ff8537000a084c000824305c207e437d817b02f201ec25385a10a7e036c400850f1a96007c0c640db844646743b687f921e2096c008937480f703b403d858501b503b60c686b10355036e2ff8fea80f7027c29b86fb031227ac37584bd11c101de03181bd0416135c0798029265900ae00b800100c600ac03d824300ee032c0de820b027605ca065c07700ff0514049407b80c6005c0008051021a084c1a2802b03f21bec03d86b301963b8c82b8795233a0b6c1c6809306960bac346824f200901ee37d805f827e034200bc00100c605240a884d700be007c0b186b1002e01fc0f1401780c600040a9806d01e2005a02fc00100c6054c0a4810f0216088406d81e300da090c170822301e2059c9f780ed0f1a1e3c02f876f0f021fc412b82890506150c101807b04c6074c38e40f18a6e1bec19f80d881b71acc0a4815109ae01fe09d932c800b000403180050292054c06d853703c604ec03f8a1f02cd01fe0008063000a052406d853703c604ec01586c7043a024c03f80a502c603c4180826d0b5e18d495286211cea190c21288390f96112a03fc0db027e1acc0008063000a01fa06dc00100c60014049815301b603d4121818f202a079c8ce80810a1e058a07ac6fb01a1036e37d80d1000a000403180ad82ce1ad403fc15301264304121401782ce252412140058002018c0028241044e0142002c00100c617fc0498005045a01b4028813701b500160fc81071f7a05d40be8f868003041c00080330df607cc29c8347281e168406f8e4d01a6001423580951c0e005c03f803d0d4e1d245b08df080ff0004083940f1c9a13fc37d853903e6168406f803301a611ac7038122809300ac0fa400180c6041ca0781cf010a1bec06e90bb00fe02bc05681030b0a07cc29c834703362934024809f019a000407a85ff0435073e0838103281e085427f8033045a048e01986fb024617fc1209321039d085608185850aa108260de82230371073e09b901c82fb438c4e24103a81e273c29c81f3068e066c0e2803302fa13048288015020505f6a0789cf01be1bec29c81f31662133423580d2829b02bc12e40058722016c06e829f0009044e113800f048102ee11881950a82066203cc0790176044c0be820b029a05ba0bec4bd098227ac11782091136079c6c5820b03f2097c7ef414d8d0a3e04005897c824b226c092411380a202ec03381f5094e03cc11e88ec817701e437d8051017614dc0c440bb80ce07d40ad8153037a02ec09d81f90b4502ee37d81f90b4204fc2a187ef0fe61f643ab844f02fa143473f88b11fc501e6028807903ea073c079815b02a602ec11e88f08177129c2d1802a80f302ec079815310be44b40e3816f0d0e1b54005861b064e01e40e540bb838e007c0e786fb01e608bc09281bd06ba0d7c1b081cb05de044c05d81f4822714dc52c40bb89b202ec0f3868b0225049604f8d9681e71ac4359801f02dd002e0b786210c46079c10a800a80a301c401281cb0d6a01444238ec10f2e20540fa800f013e049400781c70dea02ec0794125803e4afc07b40f383ce003c37a8025039604943754051801e1bd403880250396054c0a6805104ce1b1c04f80fb03ce0ad4117800f038e00940e58041013e0d1437a8205071a0d2c19080f30f4103ee4df91c101f64dea133c00f0dea0342028c02503961ad442f87fd00a101c601281cb0d6a003c0a9885f0ffa1bd404d8035037a027c0a692a30a7e1bac0e3834b00e100461ff801080bf017c0084263876a0042130c4b70021097e1ec801084bb141c2b842498a0e138a0b6c50702d90036295800c848f14b40064215886e00320f7c43b001905960b2800c83bf10f400641c38ab200320afc15f001905a626f800c828f138400641438a6a003209fc531001903267a080c882230cfc0b4408783be021a02bcf4100ad010e0568042821318740c540e986860922073c1c30ab9013e2d9804e811b42dc07340718d6a4c02012c00f004a01c4006831f01d2079a012c00f00e20034359831f03ce009404640e9847a4aaa038c7ad00e1003e08881530c3a05bc084813f00e2072c1a280e9001d04fe0b7810902861eb40e58f4f038d04460b786b1021204440a18437042a129c9a0411183ea18740b786b1027e188431181e71d72109411e88cf006603da084c147001a05bc358885f0ffa1874084862303ce044475c41478c420426006810902dd050e0b786210c4648640f3413f806603dc25a816f102e082a088c4251f16082a084c63d0415003e00780f680d301a40f381cb0d6a174a034c27703961ad42d7824100d1041625a81f4801f003c10540f183ce044408440818c621a4c00340718682)) (q (ReplayFast.packedGroup 6 0x4a4c39f402b8046034c30d802d048208b429c80150b5e1aec367800d010e07cc0139355000200ac021803b285a1cfc37883b10bfe04f476b403b84ba2a9425292870c320ccc1df4027804e167a016c02d0073020400a402d82de006c11480d30c360034359823f015100ae011802d005600c629c81f318424144a16402b868614e4015402d8686008c367800d1d8e07cc29c814d1275003629c834302be002401880890072502419c833d05a2181c00682470386051c0f08117005900e61a1815f011214e4018867305ea091c039802d005707cc3d940279662097200dc02300360004069861b03f606e40e0815a803700e425380230076009c0d9802b037205ac0db81ad046e098429d81410036000a01cc023036e00ac01d8027036615140dc803903f614ec001814b14264a8a01cc023007200aa01dc02b0046186c0fd8237007306e40db81610a82031a015c023037206dc004861b03f608dc1de816104ca1c3c3f58425102a4ba40064011804e063401181b9001200440f38623266a20dc8968f050a9e084a008c0d30b5e06f4013818d001200bc2a286b310be44b400884250c22188436986870375004601181b9004e002435986b70f220634017854500b21974878400982be00aa001c02700460d0c044802b001202bc0f587b31276028c0f380030022028c013818b0d2a04541ef802d01c60e8c03240118146079c35982e90ce201941d985a904661c1a004c3430046009c0c5803903d206743d9801110620024015808526f60374212819b020e00ec1a580bb110e06bc0c6802f042612d4100403b8686067441883a1074e04647d0838680130d0c0448009012a044417a81848023009c015869d004e008c01c8e750686062c0f4819b0f660674015801101be037401d80d7007a19bc07c8e3b0c2209241d183a90232141420e81ed008d00f601380391cea0cbc1a187b30316045407183df1c7618442ea85e3214100ee1a18027031600e40f4819d03361ecc0088027005602ec1a1819d01ba0e1c01180891f4208ac12090288023008c013818b007207a401580c3012a0444445867310f6073402784d123de04c496780bb222a44640088e328057009c0a1802b00e6029c05880b3016a003406988c48057034c0a18027007200ac0f7800d048e129464f4039868609c419e833b0ce241fa015c14300620d0c04481e90f66224443d802d067a03044cb84f6804f0d0c015815f0286022402d8031007207bc01d8073004e07a43d9403b868609c472a40398286057c1a1800d048e1b7445f403182d2077c123402b8d66008c04081e70b52092a013c1dd005a1b740604023804600fc03040238066008c0af834304da21f419d807303de04b2011c023068618741368fb103160cec33881348047008c0a580270176083454f92590fea079a013c02302961ac401585ab0c42009a015c02302960d2c08f40279af6217a011c02700460d0c13680c90675009e013802302ae057c13685af0c3a015c952861701064dec371851a8047009c0d281e70b52065410b8023005620e440f823f0b7100ae13680e90c3a190c8f9862105b600ec2ee402784da1874047853b117a01f40464023896a0652006c15f0286003200ac01500da079c000894303ce09040ad882905c2209c3b881f104ad005600a81e70002250c01140158bee079c000802b002a00040f38241105217dc40f8839045a36a40ad82e10c8e1e7c0138048802b090411680010ae600540208fbd048220a44138771045a046c037812f0c4a3cac02981a71b8a2cd406781d0802b188c00a402b8bee09040c84027807a079c013802b09fe108412082c904a100ae9399331250e048427f8e92804f49cc998928725da009c090802a804f4a1c9769273004e2164072802b89fe108a013d28707ee25545d54015802a05ba011c03300a1005601181b2800b05bc08681628003001408384ff138a0004002803d0126009c00a81f902920864018813f005607dc2d184bf008a04940bb8327031900ae018800521c6160c02a803908b621f402a800103f2001401390e3020e00f400a8149041200ac0d88e6480ab0004002803d002a06f437d81f920b207fc0a48055019606e202ac005007a00540bb80ff006214fc09f86cb0002024c0a4821900ee015410982330b4e333a03bc18d04a6427a02ac1f90df6027c2af820500aa43e41c64031802a001401e81bd0df607e482c81ff0002052406580d10485009e00a8005007a0864013818d006206f2013c0bf015615840924017a2ce2e6200ac001000a00f40498017048600540a99015233a009c771813e804f00f410e84ff148a063c28781e70f86058a00ac0050002005400b810d00ee009c00284ff020e2712022c0c3067e1bec1ac804480ef00f4117833f09fe07e437d80790b46167c0aa834b0de2011694c8090804f001400b801500561bec0fc833f020e072409590e3004e3c545b08a268073072427f8a4d023204fc25090e30256097407e8c7e80571bec0fc905909fe00046ce80970fba21cc2d180ab015e033412e813e802b000400286fb03f2416427f8017020e00ac04b87dd013227146048d53002a4e42015c001000a005c01e802b021a07e40498039007a072c0a5804502da007c0da816e808b13fc37d81c503ca1b2c073403989fe3532015c001000a) (q (ReplayFast.packedGroup 5 0x1354016801a802f007c0eb8023002e02e40d4808109aa079a00bc023000e186c37a8277002a005c040806b03ce00d4077818e802f09dc0eb80150022005a011c4d704ee005401e89d10045007e00f83450066007c01386fb0d66017a013c0010226319200fc0270002075c01c801f02ee083c35990be804f000401381b3094605aa013c043004e06340c982eb032e0662013c6b1000231949698026808700540b186b1004500ce04e8006800b00540024025802a06e412191c302c1008e02281d4802b005401181130f15008e0218107004a00cc01180b9034605dc107824503d642e40c38783102a1fac1324043804a008c020c1390472076a012c003004a01040d989490345010600082390082060c860817e808325240dc81b7007e0582012c2390301006e00d8025041500fe189804a807b1ac432b801b032e058a00dc6b10331005e07082070446060a00ac133000f005c00386b503ea06f41268014802f075c00340098cae005c17c4007801200f400381fb03ea006c329865704b1006e00381f503f643040fe4007800600fc020801b0ca6195c040800703ce1884322883910761e2441082fb1e6a024a00dc0470036010a023c2231c7e0116860814e80873fbc0b5401b804e088c175801b03aa44ec0dc404182524a1c0ad803900064c4c00687dd02a6019c62a82251ab100fe16d8128800f0cfc1ae80bd000d00f600481870396060c1118fe9077a05da012d2d30421002601e86b30012009418f815903cd00260c381cb007a3b8c3f6817709b2002405c86f3020200449a8400982ee00f40c3861d0d660ef400488cf23ae079a01ec61d0342072c02e8143002203aa01dc035013500de01b816506b6159201bc0370ce226a495288a0806f0d04136888505520b941b7837700ae05742fb91a6800b06640c68005238500c6002818c8057098407b4027844605aa010c15b063201a200ad08b037900460b3810d02ed003608280f680130ef49554003801a005430d800901161bd405d853b0006052c11a8010802b006c00a802b00420d0c0a280eb01aa01d4083815f0286067a010c027004220e2015c00d0352006c00a822900564012016c08103cd00ae006801b04521e4411d8322804f34c40fe4015802a0034105823d037a07d48c687eb102a03dc7d284b503ce020486a816e802b0034011801b0a76022c30d86f50012000c0a580bb04661444400876d02e2082c0e3816f04824e8482f82e1006d0036069861b005a003429c83430d9e1aec0f98087002a009c2d7802b0cda0bcc5b08031285a230412e40318a7207cc01183430b0a00ec19887b3006100ee0f98539071a) (ReplayFast.packedGroup 4 0x23a00040938001062e018c07b826100062bfc002918f08ea2c242bb8b04800b000457f8261016e1a843078b0900322b5c35a9341003a49d2001c0290afe004a000c005000605bc0de820b09ae143c00480070fda00042748a3d0479001e0038005000605bc10581bd039600fc07b400980120014001816f0d621f5441c815b05c206f485f8649000200aa003c0050416000c0b786b1037a002c00090be8007002400281bd000e1bd401081cb067e000c1058153007203dc0778022801700140b7820b0d0a1ac40de80f700061f542a4860f02a621c4369800d01de002a004c005001e0014003809b0a7601c2002c01503ae00240028011030606fc020919d000e3b8c01d4005802e007c00a86b70f22001401781d90b9606a2002c015002e211c3f687d510e2006c0d0826d021218740b88005009a41745d3821302a21514086913d006d006e00b80092032009200bc33f00121ac435980170366009c00340178012005c32b86550d661ac400a81a1021200c401b821f12ed005e3588219037202940c6400983ae005413b8017029205dc104833f05c2006c35886b3001206340ff80278dea008e01a80d88037005c86081ba802f075c00b820f002e00540a88211021a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35567 : (runProg 6 (evenMask 217) (s35567,get4 s35567 0) p35567).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 46] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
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
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h46 h50 h56 h64 h68 h76 h84 h90 h91 h96 h106 h107 h114 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u56 (R u50 (R u20 Z2679 20) 50) 56)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u54 := (R u62 (R u56 (R u50 Z2783 50) 56) 62)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35567 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R Z7512 u28 28),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),Z4630,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,Z5818,Z1831,Z1831⟩,⟨(R u117 Z2746 117),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z285,(R Z3935 u106 106),Z7636,Z285⟩,⟨(R Z1097 u30 30),(R Z5201 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1984 7),(R Z6254 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),(R Z6957 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4254 u90 90) u91 91),(R Z7801 u52 52),(R u65 Z430 65)⟩,⟨Z1353,(R (R Z5374 u90 90) u106 106),Z1353,Z1353⟩,⟨(R u76 Z2287 76),(R Z6587 u44 44),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3321,(R Z7150 u52 52),Z3321,Z3321⟩⟩,⟨⟨Z680,Z4414,Z680,Z680⟩,⟨(R u96 Z1649 96),Z5567,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2481,(R Z6756 u68 68),Z2481,Z2481⟩,⟨Z3531,Z7313,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,(R Z7548 u44 44),(R u65 Z28 65)⟩,⟨(R u50 Z873 50),Z4702,(R u50 Z873 50),(R u50 Z873 50)⟩,⟨(R Z1869 u68 68),(R Z5963 u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2825,(R Z6866 u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z315 7),Z4074,(R (R Z7695 u28 28) u52 52),(R u7 Z315 7)⟩,⟨Z1119,(R Z5249 u107 107),Z1119,Z1119⟩,⟨(R u71 Z2021 71),Z6350,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3105,(R (R Z6999 u28 28) u52 52),Z3105,Z3105⟩⟩,⟨⟨Z512,(R Z4282 u90 90),Z512,Z512⟩,⟨(R Z1470 u30 30),(R Z5410 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2334,(R Z6666 u52 52),Z2334,Z2334⟩,⟨Z3375,Z7199,Z3375,Z3375⟩⟩,⟨⟨Z704,Z4487,Z704,Z704⟩,⟨(R u65 Z1692 65),(R Z5670 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2504,(R (R Z6783 u28 28) u68 68),Z2504,Z2504⟩,⟨Z3593,Z7364,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R Z7589 u28 28),(R u1 Z45 1)⟩,⟨Z943,(R Z4964 u91 91),Z943,Z943⟩,⟨Z1924,(R Z6018 u68 68),Z1924,Z1924⟩,⟨(R u56 Z2888 56),Z6888,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z332 71),Z4103,(R Z7723 u44 44),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R (R Z5313 u90 90) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2067,Z6422,Z2067,Z2067⟩,⟨(R u126 Z3204 126),Z7059,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4328 u91 91),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u126 Z1535 126),(R (R Z5466 u91 91) u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2402,(R Z6715 u68 68),Z2402,Z2402⟩,⟨Z3427,(R Z7238 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4554 u106 106) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1734,(R Z5709 u106 106),Z1734,Z1734⟩,⟨Z2613,(R Z6801 u68 68),Z2613,Z2613⟩,⟨Z3647,(R Z7413 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3874,Z7613,(R Z163 u12 12)⟩,⟨(R Z1046 u53 53),(R Z5019 u106 106),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1960,Z6122,Z1960,Z1960⟩,⟨(R u121 Z2949 121),Z6911,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4206,(R (R Z7757 u28 28) u52 52),(R u71 Z368 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5339 u90 90),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u121 Z2128 121),Z6506,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3255,Z7102,Z3255,Z3255⟩⟩,⟨⟨Z637,(R Z4368 u91 91),Z637,Z637⟩,⟨(R u96 Z1589 96),Z5524,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2437,(R Z6735 u68 68),Z2437,Z2437⟩,⟨Z3475,(R Z7274 u44 44),Z3475,Z3475⟩⟩,⟨⟨Z788,(R Z4590 u107 107),Z788,Z788⟩,⟨Z1787,(R Z5763 u106 106),Z1787,Z1787⟩,⟨Z2656,(R Z6823 u68 68),Z2656,Z2656⟩,⟨Z3690,Z7455,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3750,(R Z7518 u44 44),(R u1 Z13 1)⟩,⟨(R u1 Z830 1),Z4644,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1846,Z5837,Z1846,Z1846⟩,⟨(R u117 Z2757 117),(R Z6850 u68 68),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z290,Z3967,(R Z7647 u28 28),Z290⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5208 u91 91),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z6286 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),Z6965,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z447,(R Z4259 u90 90),(R Z7812 u44 44),Z447⟩,⟨Z1361,(R (R Z5381 u90 90) u106 106),Z1361,Z1361⟩,⟨Z2306,Z6611,Z2306,Z2306⟩,⟨Z3328,Z7158,Z3328,Z3328⟩⟩,⟨⟨Z686,Z4419,Z686,Z686⟩,⟨(R u96 Z1654 96),Z5586,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2487,(R (R Z6760 u44 44) u68 68),Z2487,Z2487⟩,⟨Z3564,(R Z7322 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,(R Z7561 u44 44),(R u65 Z32 65)⟩,⟨(R u50 Z882 50),Z4707,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨Z1893,(R Z5979 u68 68),Z1893,Z1893⟩,⟨(R u56 Z2833 56),(R Z6871 u68 68),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z319 71),Z4079,Z7706,(R u71 Z319 71)⟩,⟨Z1125,Z5256,Z1125,Z1125⟩,⟨Z2031,Z6370,Z2031,Z2031⟩,⟨Z3119,Z7017,Z3119,Z3119⟩⟩,⟨⟨Z519,(R Z4294 u90 90),Z519,Z519⟩,⟨Z1476,(R Z5424 u91 91),Z1476,Z1476⟩,⟨(R Z2344 u125 125),Z6686,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3382,Z7209,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z713 7),(R Z4514 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),(R Z5678 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u50 Z2509 50) 57),(R Z6787 u68 68),(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,⟨Z3606,Z7377,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3840,(R (R Z7593 u28 28) u44 44),(R u65 Z69 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z4977,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1937,Z6050,Z1937,Z1937⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z6892,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4116,(R (R Z7739 u28 28) u52 52),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2077 u120 120),(R Z6434 u44 44),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3208 126),Z7073,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R Z4334 u91 91) u107 107),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u126 Z1546 126),(R (R Z5476 u91 91) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2407,(R Z6719 u68 68),Z2407,Z2407⟩,⟨Z3443,(R Z7250 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z749 71),(R Z4559 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1760 u106 106),(R Z5717 u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2632,(R (R Z6808 u28 28) u68 68),Z2632,Z2632⟩,⟨Z3658,(R Z7419 u44 44),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3878,Z7618,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1053 117),Z5034,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1965,Z6146,Z1965,Z1965⟩,⟨(R u121 Z2955 121),(R Z6922 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z387,(R Z4215 u106 106),(R (R Z7761 u28 28) u52 52),Z387⟩,⟨Z1235,(R Z5355 u90 90),Z1235,Z1235⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6538 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3259 u125 125),Z7115,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z646,Z4378,Z646,Z646⟩,⟨(R u96 Z1633 96),Z5531,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2449 u107 107),(R Z6740 u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3505,(R Z7283 u44 44),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z795 76),(R Z4595 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1792,(R Z5773 u106 106),Z1792,Z1792⟩,⟨Z2661,(R Z6832 u68 68),Z2661,Z2661⟩,⟨Z3707,(R Z7479 u44 44),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3757,(R Z7524 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),Z4654,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1852,Z5868,Z1852,Z1852⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6856 u68 68),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z294,(R Z4058 u90 90),Z7673,Z294⟩,⟨Z1107,(R Z5225 u106 106),Z1107,Z1107⟩,⟨(R u7 Z1997 7),Z6318,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),Z6986,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4268 u90 90),(R Z7823 u44 44),(R Z461 u12 12)⟩,⟨(R Z1365 u28 28),(R (R Z5388 u90 90) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2318 u46 46),Z6626,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3341,Z7173,Z3341,Z3341⟩⟩,⟨⟨Z693,(R Z4474 u106 106),Z693,Z693⟩,⟨(R u96 Z1658 96),Z5656,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2495,(R (R Z6769 u28 28) u68 68),Z2495,Z2495⟩,⟨Z3570,(R Z7333 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,Z7572,(R u1 Z37 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4925,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1899,(R Z5994 u68 68),Z1899,Z1899⟩,⟨(R u117 Z2862 117),(R (R Z6876 u52 52) u68 68),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4084 u106 106),Z7713,(R u71 Z324 71)⟩,⟨Z1129,(R Z5275 u106 106),Z1129,Z1129⟩,⟨Z2041,(R Z6394 u52 52),Z2041,Z2041⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7032 u44 44) u52 52),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4307 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1485,(R (R Z5445 u91 91) u107 107),Z1485,Z1485⟩,⟨(R u126 Z2377 126),(R (R Z6695 u44 44) u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3388,Z7220,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),Z4523,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,Z5685,Z1706,Z1706⟩,⟨(R u121 Z2548 121),(R (R Z6791 u52 52) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3611,(R Z7386 u52 52),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3860,Z7599,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z973 20),Z4994,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6075,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),Z6896,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4190 u90 90),(R (R Z7744 u28 28) u44 44),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),(R (R Z5326 u90 90) u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2081 u120 120),(R Z6442 u52 52),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3231,Z7084,Z3231,Z3231⟩⟩,⟨⟨Z621,(R Z4342 u91 91),Z621,Z621⟩,⟨(R Z1574 u32 32),(R Z5486 u91 91),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2420,(R Z6724 u68 68),Z2420,Z2420⟩,⟨Z3449,(R (R Z7255 u28 28) u52 52),Z3449,Z3449⟩⟩,⟨⟨Z762,(R Z4564 u106 106),Z762,Z762⟩,⟨(R (R Z1764 u106 106) u114 114),Z5730,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2642,(R Z6812 u68 68),Z2642,Z2642⟩,⟨Z3668,Z7437,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3882,(R Z7623 u44 44),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1064 117),Z5050,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1971,(R Z6195 u28 28),Z1971,Z1971⟩,⟨(R u121 Z2962 121),(R Z6928 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4224,Z7769,(R u1 Z405 1)⟩,⟨(R u57 Z1250 57),(R Z5362 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2204,(R Z6551 u28 28),Z2204,Z2204⟩,⟨(R u126 Z3291 126),(R Z7130 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z651,(R Z4387 u107 107),Z651,Z651⟩,⟨(R u96 Z1638 96),(R Z5544 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2453 u107 107),(R (R Z6744 u44 44) u68 68),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3515,Z7293,Z3515,Z3515⟩⟩,⟨⟨Z799,(R Z4604 u107 107),Z799,Z799⟩,⟨Z1814,(R Z5789 u107 107),Z1814,Z1814⟩,⟨Z2665,(R (R Z6837 u52 52) u68 68),Z2665,Z2665⟩,⟨Z3713,(R Z7491 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,Z7533,(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z4668,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1861,(R Z5947 u52 52),Z1861,Z1861⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z6861 u52 52) u68 68),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z298,(R Z4064 u91 91),(R Z7691 u28 28),Z298⟩,⟨Z1114,Z5233,Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z6331,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z6995 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4274 u90 90) u106 106),(R Z7843 u44 44),(R (R Z491 u90 90) u106 106)⟩,⟨Z1447,(R Z5396 u90 90),Z1447,Z1447⟩,⟨Z2323,(R Z6646 u52 52),Z2323,Z2323⟩,⟨Z3355,Z7193,Z3355,Z3355⟩⟩,⟨⟨Z700,(R Z4480 u107 107),Z700,Z700⟩,⟨(R u1 Z1672 1),(R (R Z5663 u106 106) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2500,(R Z6779 u68 68),Z2500,Z2500⟩,⟨Z3577,(R Z7355 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,Z7583,(R u1 Z41 1)⟩,⟨(R u20 Z919 20),(R Z4945 u90 90),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u117 Z1909 117),(R Z6006 u68 68),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2866 117),Z6884,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z328 71),Z4091,Z7718,(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),Z5290,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2052,Z6407,Z2052,Z2052⟩,⟨(R u126 Z3200 126),Z7047,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4314 u91 91),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1496 u125 125),(R Z5452 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2390 126),(R Z6710 u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3415,Z7224,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z733 71),Z4535,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u50 Z1724 50),Z5692,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R Z6797 u68 68),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58)⟩,⟨Z3635,Z7404,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3864,(R Z7608 u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5001,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z1954,(R Z6094 u52 52),Z1954,Z1954⟩,⟨(R u57 Z2945 57),Z6900,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4196 u91 91),(R (R Z7750 u28 28) u44 44),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),(R Z5332 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),Z6470,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3245,Z7096,Z3245,Z3245⟩⟩,⟨⟨Z629,(R Z4362 u91 91),Z629,Z629⟩,⟨(R u96 Z1581 96),(R Z5508 u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2429,(R Z6731 u68 68),Z2429,Z2429⟩,⟨Z3469,(R Z7268 u44 44),Z3469,Z3469⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z4583 u106 106),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1773,(R (R Z5753 u106 106) u107 107),Z1773,Z1773⟩,⟨Z2646,(R (R Z6816 u52 52) u68 68),Z2646,Z2646⟩,⟨Z3675,(R Z7446 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z268,Z3899,(R (R Z7628 u44 44) u52 52),Z268⟩,⟨Z1077,(R Z5196 u90 90),Z1077,Z1077⟩,⟨Z1975,(R Z6218 u44 44),Z1975,Z1975⟩,⟨Z3018,Z6939,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z422 65),Z4235,(R Z7787 u44 44),(R u65 Z422 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5368 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2212 u44 44),Z6570,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7145,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z657,Z4396,Z657,Z657⟩,⟨(R u96 Z1642 96),(R Z5554 u107 107),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6750 u68 68),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3522,Z7300,Z3522,Z3522⟩⟩,⟨⟨(R u96 (R u76 Z803 76) 96),(R Z4618 u107 107),(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,⟨Z1818,(R Z5800 u107 107),Z1818,Z1818⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R Z6842 u28 28) u68 68),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3719,(R Z7497 u44 44),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,Z7515,(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z4631,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5821,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u117 Z2748 117),(R (R Z6847 u28 28) u68 68),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z287,(R Z3939 u107 107),Z7637,Z287⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5203 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R Z6255 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3029 57),(R Z6961 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4256 u90 90) u91 91),(R Z7806 u52 52),(R u65 Z431 65)⟩,⟨Z1355,(R (R Z5375 u90 90) u106 106),Z1355,Z1355⟩,⟨(R u76 Z2288 76),(R Z6594 u52 52),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3323,Z7153,Z3323,Z3323⟩⟩,⟨⟨Z683,Z4415,Z683,Z683⟩,⟨(R u96 Z1650 96),Z5570,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2482,(R Z6757 u68 68),Z2482,Z2482⟩,⟨Z3533,Z7314,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,(R Z7550 u52 52),(R u65 Z29 65)⟩,⟨(R u20 Z875 20),Z4703,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1870 u68 68),(R Z5970 u68 68),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u56 Z2830 56),(R (R Z6867 u52 52) u68 68),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z316 7),Z4075,Z7698,(R u7 Z316 7)⟩,⟨Z1121,Z5250,Z1121,Z1121⟩,⟨(R u71 Z2022 71),Z6358,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3106,Z7001,Z3106,Z3106⟩⟩,⟨⟨(R Z514 u12 12),(R Z4283 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1471 u30 30),(R Z5411 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2336,(R Z6674 u44 44),Z2336,Z2336⟩,⟨Z3376,(R Z7200 u52 52),Z3376,Z3376⟩⟩,⟨⟨Z705,Z4488,Z705,Z705⟩,⟨(R u65 Z1694 65),(R Z5671 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2505,(R Z6784 u68 68),Z2505,Z2505⟩,⟨Z3594,Z7367,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R Z7590 u28 28),(R u65 Z66 65)⟩,⟨Z956,(R Z4965 u91 91),Z956,Z956⟩,⟨Z1925,(R (R Z6022 u52 52) u68 68),Z1925,Z1925⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z6889,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4113,(R Z7727 u44 44),(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),(R (R Z5315 u90 90) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2069,Z6426,Z2069,Z2069⟩,⟨(R u126 Z3205 126),Z7062,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R Z4330 u91 91) u106 106),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R u126 Z1536 126),(R (R Z5468 u91 91) u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2403,(R Z6716 u68 68),Z2403,Z2403⟩,⟨Z3428,Z7242,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4555 u106 106) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1739,(R Z5710 u106 106),Z1739,Z1739⟩,⟨Z2625,(R (R Z6802 u44 44) u68 68),Z2625,Z2625⟩,⟨Z3649,Z7416,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z194,Z3875,(R Z7614 u44 44),Z194⟩,⟨(R Z1047 u53 53),(R Z5024 u107 107),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1961,(R Z6130 u28 28),Z1961,Z1961⟩,⟨(R u121 Z2951 121),(R Z6915 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4211,(R Z7758 u28 28),(R u71 Z369 71)⟩,⟨(R u96 Z1210 96),(R Z5352 u90 90),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6514,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3256,Z7104,Z3256,Z3256⟩⟩,⟨⟨Z638,Z4374,Z638,Z638⟩,⟨Z1594,Z5525,Z1594,Z1594⟩,⟨Z2441,(R Z6737 u68 68),Z2441,Z2441⟩,⟨Z3500,Z7275,Z3500,Z3500⟩⟩,⟨⟨(R u96 (R u76 Z790 76) 96),(R Z4591 u107 107),(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨Z1788,(R Z5766 u106 106),Z1788,Z1788⟩,⟨Z2657,(R (R Z6829 u28 28) u68 68),Z2657,Z2657⟩,⟨Z3691,Z7465,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3753,Z7519,(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z4646,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1847,Z5845,Z1847,Z1847⟩,⟨(R u117 Z2758 117),(R Z6851 u68 68),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z291,Z4054,(R Z7649 u28 28),Z291⟩,⟨Z1103,(R Z5220 u91 91),Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z6299,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),Z6976,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z450,(R Z4260 u90 90),(R (R Z7813 u44 44) u52 52),Z450⟩,⟨(R Z1362 u28 28),(R (R Z5382 u90 90) u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2308,(R Z6614 u44 44),Z2308,Z2308⟩,⟨Z3335,Z7162,Z3335,Z3335⟩⟩,⟨⟨Z687,Z4470,Z687,Z687⟩,⟨(R u96 Z1655 96),(R Z5653 u106 106),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2488,(R Z6761 u68 68),Z2488,Z2488⟩,⟨Z3566,Z7325,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,(R (R Z7562 u44 44) u52 52),(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4730,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1894 u53 53),(R Z5982 u68 68),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u56 Z2834 56),(R (R Z6872 u52 52) u68 68),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u71 Z320 71),Z4080,(R Z7708 u44 44),(R u71 Z320 71)⟩,⟨Z1126,Z5257,Z1126,Z1126⟩,⟨Z2032,Z6374,Z2032,Z2032⟩,⟨Z3120,(R Z7018 u44 44),Z3120,Z3120⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4295 u90 90),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1479,(R Z5429 u91 91),Z1479,Z1479⟩,⟨(R Z2345 u125 125),(R Z6690 u44 44),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3384,(R Z7213 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z714 7),(R Z4516 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),(R Z5679 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 (R u50 Z2515 50) 57),(R Z6788 u68 68),(R u57 (R u50 Z2515 50) 57),(R u57 (R u50 Z2515 50) 57)⟩,⟨Z3608,(R Z7379 u44 44),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R Z7594 u28 28),(R u65 Z70 65)⟩,⟨(R (R Z968 u84 84) u91 91),Z4991,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6054,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2938 57),Z6893,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4118,(R Z7741 u28 28),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),(R (R Z5320 u90 90) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2078,(R Z6435 u44 44),Z2078,Z2078⟩,⟨(R u126 Z3209 126),Z7076,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z599,(R (R Z4336 u91 91) u107 107),Z599,Z599⟩,⟨Z1553,(R (R Z5479 u91 91) u107 107),Z1553,Z1553⟩,⟨Z2408,(R Z6720 u68 68),Z2408,Z2408⟩,⟨Z3445,(R Z7251 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z751 71),(R Z4560 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1761 u114 114),(R Z5720 u107 107),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2635 u52 52),(R Z6809 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3661,Z7420,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3879,(R Z7619 u44 44),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1056 117),Z5037,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1966,Z6150,Z1966,Z1966⟩,⟨(R u121 Z2956 121),Z6923,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4216 u106 106),(R (R Z7763 u28 28) u44 44),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z5356 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6539 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R Z3260 u125 125),Z7121,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z647,(R Z4382 u106 106),Z647,Z647⟩,⟨(R u96 Z1634 96),Z5534,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2450 u107 107),(R Z6741 u68 68),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3509,(R Z7285 u52 52),Z3509,Z3509⟩⟩,⟨⟨(R u96 (R u76 Z796 76) 96),(R Z4596 u107 107),(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨Z1794,(R Z5781 u106 106),Z1794,Z1794⟩,⟨Z2662,(R Z6833 u68 68),Z2662,Z2662⟩,⟨Z3708,(R Z7481 u52 52),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R Z7525 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),Z4655,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1855,Z5899,Z1855,Z1855⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6857 u68 68),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z295,(R Z4059 u90 90),(R Z7674 u44 44),Z295⟩,⟨Z1108,Z5227,Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z6322,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3055 121),(R Z6990 u52 52),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4270 u90 90),(R Z7825 u52 52),(R Z462 u12 12)⟩,⟨(R Z1366 u28 28),(R (R Z5389 u90 90) u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2319 u46 46),Z6634,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3351,Z7179,Z3351,Z3351⟩⟩,⟨⟨Z695,(R Z4475 u106 106),Z695,Z695⟩,⟨Z1659,Z5658,Z1659,Z1659⟩,⟨Z2497,(R Z6772 u68 68),Z2497,Z2497⟩,⟨Z3572,Z7337,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,(R Z7578 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z915 u90 90) u114 114),Z4935,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u117 Z1900 117),(R Z5998 u68 68),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2863 117),(R (R Z6878 u44 44) u68 68),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4086 u107 107),(R Z7714 u44 44),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),(R Z5276 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2042 56),(R Z6395 u52 52),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7037,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4308 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1487,(R Z5446 u91 91),Z1487,Z1487⟩,⟨(R u126 Z2382 126),(R Z6698 u44 44),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3390,Z7221,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z722 7),Z4524,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z5686,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6794 u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3613,Z7387,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,(R Z7603 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z976 20),Z4995,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1951,Z6079,Z1951,Z1951⟩,⟨(R u57 Z2942 57),(R Z6897 u44 44),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4191 u90 90),(R Z7745 u28 28),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),(R Z5328 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2082 u120 120),(R Z6443 u52 52),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3232 u64 64),Z7089,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z623,(R Z4344 u91 91),Z623,Z623⟩,⟨(R Z1577 u32 32),(R Z5492 u91 91),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2423,(R Z6725 u68 68),Z2423,Z2423⟩,⟨Z3454,Z7259,Z3454,Z3454⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z4570 u106 106),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1765,Z5736,Z1765,Z1765⟩,⟨Z2643,(R Z6813 u68 68),Z2643,Z2643⟩,⟨Z3670,Z7438,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3883,Z7624,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1067 117),Z5056,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1972,Z6202,Z1972,Z1972⟩,⟨(R u121 Z2963 121),Z6932,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4226,Z7773,(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R (R Z5363 u90 90) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,(R (R Z6554 u28 28) u44 44),Z2207,Z2207⟩,⟨(R u126 Z3293 126),(R Z7131 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z652,Z4390,Z652,Z652⟩,⟨(R u96 Z1639 96),(R Z5546 u106 106),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2454,(R Z6745 u68 68),Z2454,Z2454⟩,⟨Z3517,Z7294,Z3517,Z3517⟩⟩,⟨⟨(R u96 Z800 96),(R Z4614 u107 107),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R Z1815 u107 107),(R Z5791 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2700,(R (R Z6839 u28 28) u68 68),Z2700,Z2700⟩,⟨Z3715,Z7494,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R Z7535 u44 44),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),Z4670,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1866 u68 68),(R Z5954 u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6863 u68 68),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4066,(R Z7692 u28 28),(R u7 Z304 7)⟩,⟨Z1115,Z5234,Z1115,Z1115⟩,⟨(R u71 Z2016 71),(R Z6334 u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6996 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4275 u90 90) u106 106),(R (R Z7844 u44 44) u52 52),Z493⟩,⟨Z1461,(R Z5398 u90 90),Z1461,Z1461⟩,⟨Z2325,(R Z6647 u52 52),Z2325,Z2325⟩,⟨Z3359,Z7194,Z3359,Z3359⟩⟩,⟨⟨Z701,Z4483,Z701,Z701⟩,⟨(R u1 Z1674 1),(R Z5664 u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2501,(R Z6780 u68 68),Z2501,Z2501⟩,⟨Z3579,(R Z7356 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3828,(R Z7584 u44 44),(R u1 Z42 1)⟩,⟨(R u20 Z922 20),(R Z4950 u90 90),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u117 Z1911 117),(R Z6007 u68 68),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2868,Z6885,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z329 71),Z4095,(R Z7719 u44 44),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),Z5296,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2057,(R Z6410 u28 28),Z2057,Z2057⟩,⟨(R u126 Z3201 126),Z7054,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4316 u91 91),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1497 u125 125),(R Z5459 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2394 126),(R Z6711 u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3422,(R Z7225 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z736 71),Z4546,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u50 Z1726 50),Z5700,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),(R Z6798 u68 68),(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58)⟩,⟨Z3642,Z7405,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,Z7609,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z5007,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1955,Z6098,Z1955,Z1955⟩,⟨(R u57 Z2946 57),Z6901,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4198,(R Z7751 u28 28),(R u71 Z362 71)⟩,⟨Z1182,(R Z5333 u90 90),Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z6471,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3246,(R Z7097 u28 28),Z3246,Z3246⟩⟩,⟨⟨Z631,(R Z4363 u91 91),Z631,Z631⟩,⟨(R u96 Z1582 96),Z5521,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2430,(R Z6732 u68 68),Z2430,Z2430⟩,⟨Z3470,Z7269,Z3470,Z3470⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R Z4584 u106 106),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1776,(R (R Z5756 u106 106) u107 107),Z1776,Z1776⟩,⟨Z2647,(R Z6817 u68 68),Z2647,Z2647⟩,⟨Z3677,(R Z7447 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z269,(R Z3911 u90 90),(R Z7629 u44 44),Z269⟩,⟨Z1079,(R Z5197 u90 90),Z1079,Z1079⟩,⟨Z1976,(R Z6219 u44 44),Z1976,Z1976⟩,⟨(R u57 Z3019 57),Z6940,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4247,(R Z7791 u44 44),(R u65 Z424 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5371 u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2213 u44 44),Z6574,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7147,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z663,Z4402,Z663,Z663⟩,⟨(R u96 Z1643 96),(R Z5557 u107 107),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6753 u68 68),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3524,Z7301,Z3524,Z3524⟩⟩,⟨⟨(R u96 Z804 96),(R Z4620 u107 107),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1819,(R Z5809 u107 107),Z1819,Z1819⟩,⟨(R (R Z2716 u84 84) u114 114),(R (R Z6843 u28 28) u68 68),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3722,(R Z7499 u52 52),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,Z7516,(R u1 Z7 1)⟩,⟨(R u1 Z825 1),Z4642,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5830,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u117 Z2749 117),(R Z6848 u68 68),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z288,Z3947,(R Z7641 u52 52),Z288⟩,⟨(R Z1099 u54 54),(R Z5206 u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1987 7),Z6266,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3030 57),Z6963,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z436,(R Z4257 u90 90),(R Z7808 u44 44),Z436⟩,⟨Z1358,(R (R Z5377 u90 90) u106 106),Z1358,Z1358⟩,⟨(R (R Z2289 u106 106) u107 107),Z6602,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3325,(R Z7154 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z684,Z4416,Z684,Z684⟩,⟨(R u96 Z1652 96),Z5571,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2485,(R Z6758 u68 68),Z2485,Z2485⟩,⟨Z3534,Z7315,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,(R Z7557 u44 44),(R u65 Z30 65)⟩,⟨(R u50 (R u20 Z877 20) 50),Z4704,(R u50 (R u20 Z877 20) 50),(R u50 (R u20 Z877 20) 50)⟩,⟨Z1871,(R Z5974 u68 68),Z1871,Z1871⟩,⟨(R u56 Z2831 56),(R Z6869 u68 68),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 Z317 7),Z4076,Z7699,(R u7 Z317 7)⟩,⟨Z1123,Z5251,Z1123,Z1123⟩,⟨(R u71 Z2023 71),(R Z6362 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3114,Z7003,Z3114,Z3114⟩⟩,⟨⟨(R Z515 u12 12),(R Z4286 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1472 u30 30),(R Z5417 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2339,(R Z6675 u44 44),Z2339,Z2339⟩,⟨Z3378,(R Z7205 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z707 7),Z4506,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),(R Z5672 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2506,(R Z6785 u68 68),Z2506,Z2506⟩,⟨Z3595,Z7370,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R Z7591 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z4967,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1928,(R Z6026 u68 68),Z1928,Z1928⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z6890,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z334,Z4114,(R Z7735 u28 28),Z334⟩,⟨(R u7 Z1149 7),(R (R Z5316 u90 90) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,Z6427,Z2071,Z2071⟩,⟨(R u126 Z3206 126),Z7068,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R Z4331 u91 91) u106 106),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R (R Z5471 u91 91) u106 106),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2404,(R Z6717 u68 68),Z2404,Z2404⟩,⟨Z3430,Z7245,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4556 u106 106) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1751,(R Z5712 u106 106),Z1751,Z1751⟩,⟨Z2629,(R (R Z6804 u52 52) u68 68),Z2629,Z2629⟩,⟨Z3651,Z7417,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3876,Z7615,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1049 u53 53),(R Z5027 u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1962,Z6138,Z1962,Z1962⟩,⟨(R u121 Z2952 121),Z6918,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4212,(R (R Z7759 u28 28) u44 44),(R u71 Z370 71)⟩,⟨(R u96 Z1222 96),(R (R Z5353 u90 90) u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6518 u44 44),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3257,Z7106,Z3257,Z3257⟩⟩,⟨⟨Z641,Z4375,Z641,Z641⟩,⟨Z1595,Z5527,Z1595,Z1595⟩,⟨Z2443,(R (R Z6738 u28 28) u68 68),Z2443,Z2443⟩,⟨Z3501,(R Z7276 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z791 76),(R Z4592 u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1790,(R Z5769 u106 106),Z1790,Z1790⟩,⟨Z2658,(R Z6830 u68 68),Z2658,Z2658⟩,⟨Z3692,(R Z7466 u52 52),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R Z7520 u52 52),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z4647,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1849,Z5846,Z1849,Z1849⟩,⟨(R u117 Z2761 117),(R (R Z6852 u44 44) u68 68),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z292,Z4055,Z7654,Z292⟩,⟨Z1105,(R Z5221 u91 91),Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z6307,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),(R Z6980 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z459,(R Z4266 u90 90),(R Z7815 u52 52),Z459⟩,⟨(R Z1363 u28 28),(R (R Z5383 u90 90) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,(R Z6615 u44 44),Z2310,Z2310⟩,⟨Z3337,(R Z7163 u44 44),Z3337,Z3337⟩⟩,⟨⟨Z689,Z4471,Z689,Z689⟩,⟨(R u96 Z1656 96),(R Z5654 u107 107),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2489,(R (R Z6762 u52 52) u68 68),Z2489,Z2489⟩,⟨Z3568,Z7326,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,(R Z7566 u52 52),(R u65 Z34 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4731,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1895 u53 53),(R Z5986 u68 68),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2842,(R Z6873 u68 68),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z321 71),(R Z4082 u106 106),Z7709,(R u71 Z321 71)⟩,⟨Z1127,Z5266,Z1127,Z1127⟩,⟨Z2035,Z6382,Z2035,Z2035⟩,⟨Z3121,(R Z7020 u52 52),Z3121,Z3121⟩⟩,⟨⟨(R u76 Z573 76),(R Z4296 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1481,(R Z5443 u91 91),Z1481,Z1481⟩,⟨(R Z2346 u125 125),(R Z6691 u44 44),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3385,Z7216,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z716 7),(R Z4519 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),Z5680,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2522 57),(R (R Z6789 u44 44) u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3609,Z7383,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R (R Z7595 u28 28) u52 52),(R u65 Z71 65)⟩,⟨(R Z969 u91 91),(R Z4992 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6058,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),Z6894,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4119,(R Z7742 u28 28),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),(R (R Z5322 u90 90) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2079 u120 120),Z6438,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7079,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z609,(R Z4338 u91 91),Z609,Z609⟩,⟨Z1564,(R (R Z5480 u91 91) u107 107),Z1564,Z1564⟩,⟨Z2412,(R (R Z6721 u28 28) u68 68),Z2412,Z2412⟩,⟨Z3446,(R Z7252 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z754,(R Z4562 u106 106),Z754,Z754⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5723 u107 107),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R Z2638 u52 52),(R Z6810 u68 68),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3663,(R Z7421 u52 52),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3880,Z7620,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1058 117),Z5040,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1968,(R Z6162 u52 52),Z1968,Z1968⟩,⟨(R u121 Z2957 121),Z6925,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4220 u107 107),(R (R Z7766 u28 28) u52 52),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R Z5358 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2200,(R Z6542 u28 28),Z2200,Z2200⟩,⟨(R Z3261 u125 125),Z7122,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z649,(R Z4383 u106 106),Z649,Z649⟩,⟨(R u96 Z1635 96),Z5540,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2451,(R Z6742 u68 68),Z2451,Z2451⟩,⟨Z3510,(R Z7287 u44 44),Z3510,Z3510⟩⟩,⟨⟨(R u76 Z797 76),(R Z4602 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1797,(R Z5782 u106 106),Z1797,Z1797⟩,⟨Z2663,(R Z6834 u68 68),Z2663,Z2663⟩,⟨Z3710,(R (R Z7484 u44 44) u52 52),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R Z7526 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z4666,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1856,Z5907,Z1856,Z1856⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z6859 u44 44) u68 68),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z296,(R Z4062 u91 91),(R Z7688 u28 28),Z296⟩,⟨Z1109,Z5228,Z1109,Z1109⟩,⟨(R u71 Z2010 71),Z6323,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z6993 u28 28),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4271 u90 90),(R Z7827 u44 44),(R u76 Z467 76)⟩,⟨Z1367,(R Z5390 u90 90),Z1367,Z1367⟩,⟨(R Z2320 u46 46),(R Z6638 u44 44),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3352,Z7182,Z3352,Z3352⟩⟩,⟨⟨Z696,(R Z4476 u106 106),Z696,Z696⟩,⟨(R u1 Z1663 1),Z5661,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2498,(R Z6773 u68 68),Z2498,Z2498⟩,⟨Z3574,Z7346,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,Z7581,(R u1 Z39 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4936,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u117 Z1903 117),(R Z6002 u68 68),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2864 117),(R (R (R Z6879 u44 44) u52 52) u68 68),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4087 u107 107),(R Z7716 u52 52),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R Z5280 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2044 56),Z6398,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7038,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4310 u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1490,(R Z5447 u91 91),Z1490,Z1490⟩,⟨(R u126 Z2384 126),(R Z6702 u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3412,Z7222,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z723 7),Z4527,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1714,Z5688,Z1714,Z1714⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6795 u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3620,Z7398,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3862,Z7605,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z982 20),Z4997,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1952,Z6083,Z1952,Z1952⟩,⟨(R u57 Z2943 57),Z6898,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4192 u90 90),(R Z7748 u28 28),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R Z5329 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,Z6446,Z2083,Z2083⟩,⟨(R Z3233 u64 64),Z7090,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z625,(R Z4350 u91 91),Z625,Z625⟩,⟨(R Z1578 u32 32),(R Z5501 u91 91),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2425,(R (R Z6727 u44 44) u68 68),Z2425,Z2425⟩,⟨Z3456,Z7262,Z3456,Z3456⟩⟩,⟨⟨(R Z780 u12 12),(R Z4571 u106 106),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1766,Z5745,Z1766,Z1766⟩,⟨Z2644,(R (R Z6814 u44 44) u68 68),Z2644,Z2644⟩,⟨Z3672,(R Z7442 u52 52),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z247,Z3884,(R Z7625 u52 52),Z247⟩,⟨Z1070,(R (R Z5193 u90 90) u91 91),Z1070,Z1070⟩,⟨Z1973,Z6206,Z1973,Z1973⟩,⟨(R (R u121 Z2964 121) u125 125),Z6933,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4227,(R Z7774 u52 52),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z5365 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2209,(R Z6558 u28 28),Z2209,Z2209⟩,⟨(R u126 (R u96 Z3294 96) 126),(R Z7134 u28 28),(R u126 (R u96 Z3294 96) 126),(R u126 (R u96 Z3294 96) 126)⟩⟩,⟨⟨Z653,Z4391,Z653,Z653⟩,⟨(R u96 Z1640 96),(R Z5549 u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2463,(R (R Z6746 u52 52) u68 68),Z2463,Z2463⟩,⟨Z3519,(R Z7297 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u96 (R u76 Z801 76) 96),(R Z4615 u107 107),(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨(R Z1816 u107 107),(R Z5794 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2713 u114 114) u120 120),(R (R Z6840 u28 28) u68 68),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3716,Z7495,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3775,(R Z7544 u52 52),(R u65 Z26 65)⟩,⟨Z859,Z4671,Z859,Z859⟩,⟨(R Z1867 u68 68),(R Z5958 u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6864 u68 68),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4067,(R (R Z7693 u28 28) u44 44),(R u7 Z305 7)⟩,⟨Z1116,Z5247,Z1116,Z1116⟩,⟨(R u71 Z2018 71),(R Z6342 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z6997 u28 28) u44 44),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z506,(R (R Z4278 u90 90) u107 107),(R (R Z7849 u44 44) u52 52),Z506⟩,⟨Z1464,(R Z5401 u90 90),Z1464,Z1464⟩,⟨Z2330,Z6650,Z2330,Z2330⟩,⟨Z3372,Z7195,Z3372,Z3372⟩⟩,⟨⟨Z702,Z4484,Z702,Z702⟩,⟨(R u1 Z1675 1),(R Z5665 u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2502,(R Z6781 u68 68),Z2502,Z2502⟩,⟨Z3589,(R Z7357 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R Z7586 u52 52),(R u1 Z43 1)⟩,⟨(R u20 Z926 20),(R Z4954 u91 91),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u117 Z1914 117),(R Z6010 u68 68),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2869,Z6886,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z330 71),Z4096,(R Z7721 u52 52),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),Z5305,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2058,(R Z6411 u28 28),Z2058,Z2058⟩,⟨(R u126 Z3202 126),Z7055,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4322 u91 91),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1498 u125 125),(R Z5462 u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2396 u106 106),(R Z6713 u68 68),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3424,Z7232,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z739 71),Z4547,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u50 Z1729 50),Z5701,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),(R Z6799 u68 68),(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩,⟨Z3644,(R Z7409 u52 52),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R Z7610 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,Z5010,Z1023,Z1023⟩,⟨Z1957,Z6118,Z1957,Z1957⟩,⟨(R u57 Z2947 57),Z6902,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4199,(R (R Z7752 u28 28) u52 52),(R u71 Z363 71)⟩,⟨(R u20 Z1183 20),(R Z5335 u90 90),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u57 Z2099 57),(R Z6486 u52 52),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3247,Z7100,Z3247,Z3247⟩⟩,⟨⟨Z632,(R Z4364 u91 91),Z632,Z632⟩,⟨(R u96 Z1583 96),(R Z5522 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2431,(R Z6733 u68 68),Z2431,Z2431⟩,⟨Z3471,(R Z7270 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z785 76),(R Z4586 u106 106),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1777,(R (R Z5759 u106 106) u107 107),Z1777,Z1777⟩,⟨Z2648,(R Z6818 u68 68),Z2648,Z2648⟩,⟨Z3679,(R (R Z7451 u28 28) u52 52),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z270,(R Z3915 u91 91),(R Z7630 u52 52),Z270⟩,⟨Z1082,(R (R Z5198 u90 90) u106 106),Z1082,Z1082⟩,⟨Z1977,(R Z6226 u52 52),Z1977,Z1977⟩,⟨(R u57 Z3020 57),(R Z6942 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4248,(R (R Z7792 u44 44) u52 52),(R u65 Z427 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5372 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2285,Z6582,Z2285,Z2285⟩,⟨Z3317,(R Z7148 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4403,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u96 Z1644 96),Z5564,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z6754 u28 28) u68 68),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3527,(R Z7303 u44 44),Z3527,Z3527⟩⟩,⟨⟨Z811,Z4623,Z811,Z811⟩,⟨Z1822,(R Z5810 u107 107),Z1822,Z1822⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R (R Z6844 u28 28) u44 44) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3733,Z7506,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3741,Z7517,(R u1 Z12 1)⟩,⟨(R u1 Z827 1),Z4643,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1845,Z5831,Z1845,Z1845⟩,⟨(R u117 Z2755 117),(R Z6849 u68 68),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z289,Z3955,(R Z7646 u28 28),Z289⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5207 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z6271,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3031 57),Z6964,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z440,(R Z4258 u90 90),(R Z7810 u52 52),Z440⟩,⟨Z1360,(R (R Z5380 u90 90) u106 106),Z1360,Z1360⟩,⟨Z2295,Z6610,Z2295,Z2295⟩,⟨Z3326,Z7155,Z3326,Z3326⟩⟩,⟨⟨Z685,Z4418,Z685,Z685⟩,⟨(R u96 Z1653 96),Z5579,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2486,(R Z6759 u68 68),Z2486,Z2486⟩,⟨Z3563,(R Z7318 u52 52),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,(R Z7559 u52 52),(R u65 Z31 65)⟩,⟨(R u50 (R u20 Z879 20) 50),Z4706,(R u50 (R u20 Z879 20) 50),(R u50 (R u20 Z879 20) 50)⟩,⟨Z1873,(R Z5978 u68 68),Z1873,Z1873⟩,⟨(R u56 Z2832 56),(R (R Z6870 u44 44) u68 68),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z318 71),Z4078,Z7705,(R u71 Z318 71)⟩,⟨Z1124,Z5253,Z1124,Z1124⟩,⟨Z2030,(R Z6363 u28 28),Z2030,Z2030⟩,⟨Z3117,Z7011,Z3117,Z3117⟩⟩,⟨⟨(R Z518 u12 12),(R Z4288 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1475,(R Z5419 u91 91),Z1475,Z1475⟩,⟨(R Z2342 u125 125),(R Z6682 u52 52),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3380,Z7207,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z710 7),Z4510,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),(R Z5673 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,(R Z6786 u68 68),Z2507,Z2507⟩,⟨Z3596,(R Z7375 u52 52),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3839,(R Z7592 u28 28),(R u65 Z68 65)⟩,⟨(R Z966 u84 84),Z4972,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,Z6030,Z1931,Z1931⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z6891 u28 28),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4115,(R Z7738 u28 28),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2074,Z6430,Z2074,Z2074⟩,⟨(R u126 Z3207 126),Z7069,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R Z4332 u91 91) u106 106),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R (R Z5472 u91 91) u106 106),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2406,(R Z6718 u68 68),Z2406,Z2406⟩,⟨Z3441,(R Z7249 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z748 71),(R Z4558 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z5715 u106 106),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨Z2630,(R Z6807 u68 68),Z2630,Z2630⟩,⟨Z3656,Z7418,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3877,(R Z7616 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,Z5029,Z1051,Z1051⟩,⟨Z1963,Z6142,Z1963,Z1963⟩,⟨(R u121 Z2953 121),Z6919,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4214 u106 106),(R Z7760 u28 28),(R Z386 u68 68)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5354 u90 90) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6526 u52 52),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R Z3258 u125 125),Z7112,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z644,Z4376,Z644,Z644⟩,⟨(R Z1605 u91 91),Z5530,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2448 u107 107),(R Z6739 u68 68),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3503,Z7278,Z3503,Z3503⟩⟩,⟨⟨(R u96 Z794 96),(R Z4594 u107 107),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1791,(R Z5772 u106 106),Z1791,Z1791⟩,⟨Z2660,(R Z6831 u68 68),Z2660,Z2660⟩,⟨Z3696,Z7471,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R Z7523 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),Z4648,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1850,Z5852,Z1850,Z1850⟩,⟨(R u117 Z2764 117),(R Z6853 u68 68),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z293,Z4056,(R Z7665 u52 52),Z293⟩,⟨Z1106,Z5223,Z1106,Z1106⟩,⟨(R u7 Z1996 7),(R Z6310 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3045 121),Z6985,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z460,(R Z4267 u90 90),(R Z7817 u52 52),Z460⟩,⟨(R Z1364 u28 28),(R (R Z5385 u90 90) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2316 u46 46),(R Z6622 u52 52),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3339,(R Z7167 u44 44),Z3339,Z3339⟩⟩,⟨⟨Z692,Z4472,Z692,Z692⟩,⟨(R u96 Z1657 96),Z5655,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2491,(R Z6764 u68 68),Z2491,Z2491⟩,⟨Z3569,Z7329,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3820,(R Z7568 u28 28),(R u1 Z36 1)⟩,⟨(R (R Z913 u84 84) u114 114),Z4732,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1897 u53 53),(R (R Z5990 u28 28) u68 68),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2851 u53 53),(R (R Z6874 u44 44) u68 68),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4083 u106 106),Z7712,(R u71 Z322 71)⟩,⟨Z1128,(R Z5270 u106 106),Z1128,Z1128⟩,⟨(R u56 Z2036 56),(R Z6386 u44 44),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3123,(R Z7031 u44 44),Z3123,Z3123⟩⟩,⟨⟨(R u76 Z575 76),(R Z4306 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1484,(R (R Z5444 u91 91) u106 106),Z1484,Z1484⟩,⟨(R Z2347 u125 125),(R (R Z6694 u44 44) u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3386,(R Z7217 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z719 7),(R Z4520 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),Z5682,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6790 u68 68),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3610,(R Z7384 u44 44),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z88,Z3859,(R Z7596 u28 28),Z88⟩,⟨(R u20 Z971 20),(R Z4993 u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6062 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z6895,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4120,(R Z7743 u28 28),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R (R Z5325 u90 90) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2080 u120 120),Z6439,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3211,Z7082,Z3211,Z3211⟩⟩,⟨⟨Z620,(R Z4340 u91 91),Z620,Z620⟩,⟨Z1566,(R Z5481 u91 91),Z1566,Z1566⟩,⟨Z2413,(R Z6722 u68 68),Z2413,Z2413⟩,⟨Z3447,(R Z7254 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z758,(R Z4563 u106 106),Z758,Z758⟩,⟨(R (R Z1763 u106 106) u114 114),Z5725,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2640,(R Z6811 u68 68),Z2640,Z2640⟩,⟨Z3665,Z7428,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,(R Z7621 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1062 117),Z5049,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1969,(R Z6194 u28 28),Z1969,Z1969⟩,⟨(R u121 Z2961 121),Z6926,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4223,(R (R Z7768 u28 28) u52 52),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R Z5361 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2202,(R Z6550 u28 28),Z2202,Z2202⟩,⟨(R Z3263 u125 125),(R Z7128 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z650,(R Z4386 u107 107),Z650,Z650⟩,⟨(R u96 Z1637 96),(R Z5543 u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2452 u107 107),(R Z6743 u68 68),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3512,(R (R Z7288 u44 44) u52 52),Z3512,Z3512⟩⟩,⟨⟨(R u96 Z798 96),(R Z4603 u107 107),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R Z1813 u107 107),(R Z5788 u106 106),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2664,(R (R Z6835 u44 44) u68 68),Z2664,Z2664⟩,⟨Z3712,Z7490,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R (R Z7529 u28 28) u52 52),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),Z4667,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1858,Z5931,Z1858,Z1858⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6860 u68 68),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z297,(R Z4063 u91 91),(R Z7689 u28 28),Z297⟩,⟨Z1113,Z5230,Z1113,Z1113⟩,⟨(R u71 Z2012 71),Z6330,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,(R Z6994 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z477 76),(R Z4272 u90 90),(R (R Z7828 u44 44) u52 52),(R u76 Z477 76)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5395 u90 90),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2321,(R Z6639 u44 44),Z2321,Z2321⟩,⟨Z3353,Z7185,Z3353,Z3353⟩⟩,⟨⟨Z699,(R Z4478 u107 107),Z699,Z699⟩,⟨(R u1 Z1666 1),Z5662,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2499,(R (R Z6775 u44 44) u68 68),Z2499,Z2499⟩,⟨Z3575,Z7347,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,Z7582,(R u1 Z40 1)⟩,⟨Z917,(R Z4940 u90 90),Z917,Z917⟩,⟨(R u117 Z1905 117),(R Z6003 u68 68),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2865 117),(R Z6882 u68 68),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4088 u107 107),Z7717,(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),(R Z5283 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 Z2047 56),Z6406,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),Z7045,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4311 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1495 u125 125),(R Z5449 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2388 126),(R Z6703 u52 52),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3413,(R Z7223 u44 44),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z725 7),Z4528,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,Z5691,Z1723,Z1723⟩,⟨(R u50 Z2570 50),(R (R Z6796 u28 28) u68 68),(R u50 Z2570 50),(R u50 Z2570 50)⟩,⟨Z3633,Z7400,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3863,Z7606,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5000,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1953,(R Z6086 u44 44),Z1953,Z1953⟩,⟨(R u57 Z2944 57),(R Z6899 u52 52),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4194 u91 91),(R Z7749 u28 28),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),(R (R Z5330 u90 90) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),(R Z6455 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3234 u64 64),(R Z7093 u52 52),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z628,(R Z4351 u91 91),Z628,Z628⟩,⟨Z1579,(R Z5502 u91 91),Z1579,Z1579⟩,⟨Z2426,(R Z6728 u68 68),Z2426,Z2426⟩,⟨Z3458,Z7267,Z3458,Z3458⟩⟩,⟨⟨(R (R Z781 u12 12) u32 32),(R Z4582 u106 106),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨Z1770,Z5752,Z1770,Z1770⟩,⟨Z2645,(R Z6815 u68 68),Z2645,Z2645⟩,⟨Z3674,(R Z7445 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z267,Z3885,(R Z7627 u44 44),Z267⟩,⟨Z1076,(R Z5194 u90 90),Z1076,Z1076⟩,⟨Z1974,Z6214,Z1974,Z1974⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6937,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4228,Z7777,(R u65 Z421 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5366 u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2210 u44 44),(R (R Z6562 u28 28) u52 52),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3302 126),(R Z7136 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z654,Z4394,Z654,Z654⟩,⟨(R u96 Z1641 96),(R Z5552 u107 107),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6749 u68 68),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3521,Z7298,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z802 76),(R Z4616 u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1817 u107 107),(R Z5797 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R Z6841 u28 28) u68 68),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3718,Z7496,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3776,Z7547,(R u65 Z27 65)⟩,⟨Z864,Z4672,Z864,Z864⟩,⟨(R Z1868 u68 68),(R Z5962 u68 68),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u126 Z2818 126),(R (R Z6865 u44 44) u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4068,(R Z7694 u28 28),(R u7 Z306 7)⟩,⟨Z1118,(R Z5248 u106 106),Z1118,Z1118⟩,⟨(R u71 Z2019 71),Z6347,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z6998 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z509,(R (R Z4279 u90 90) u107 107),(R Z7850 u44 44),Z509⟩,⟨(R Z1469 u30 30),(R Z5402 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2332,(R Z6658 u44 44),Z2332,Z2332⟩,⟨Z3373,Z7196,Z3373,Z3373⟩⟩,⟨⟨Z703,Z4486,Z703,Z703⟩,⟨(R u65 Z1689 65),(R Z5667 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2503,(R Z6782 u68 68),Z2503,Z2503⟩,⟨Z3591,(R Z7359 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R Z7588 u28 28),(R u1 Z44 1)⟩,⟨Z928,(R Z4961 u91 91),Z928,Z928⟩,⟨Z1919,(R (R Z6014 u44 44) u68 68),Z1919,Z1919⟩,⟨(R Z2876 u120 120),Z6887,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4102,Z7722,(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),Z5312,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2061,Z6418,Z2061,Z2061⟩,⟨(R u126 Z3203 126),(R Z7058 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4326 u91 91),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R (R Z5465 u91 91) u106 106),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2401,(R Z6714 u68 68),Z2401,Z2401⟩,⟨Z3425,Z7235,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z740 71),Z4548,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u50 Z1732 50),Z5707,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),(R Z6800 u68 68),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58)⟩,⟨Z3645,Z7412,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3873,Z7612,(R u20 Z160 20)⟩,⟨Z1044,(R Z5016 u106 106),Z1044,Z1044⟩,⟨Z1959,Z6119,Z1959,Z1959⟩,⟨(R (R u57 Z2948 57) u58 58),Z6909,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z364 71),Z4200,(R Z7754 u28 28),(R u71 Z364 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5338 u90 90),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u121 Z2126 121),Z6502,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3254,Z7101,Z3254,Z3254⟩⟩,⟨⟨Z635,(R Z4366 u91 91),Z635,Z635⟩,⟨(R u96 Z1588 96),(R Z5523 u107 107),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2435,(R Z6734 u68 68),Z2435,Z2435⟩,⟨Z3472,Z7273,Z3472,Z3472⟩⟩,⟨⟨(R u96 Z787 96),(R Z4587 u106 106),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1779,(R Z5761 u106 106),Z1779,Z1779⟩,⟨Z2649,(R (R Z6819 u28 28) u68 68),Z2649,Z2649⟩,⟨Z3689,Z7454,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z284,Z3931,(R Z7632 u52 52),Z284⟩,⟨Z1088,(R Z5200 u90 90),Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z6247,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),Z6943,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4251,(R Z7799 u44 44),(R u65 Z428 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2286 76),(R Z6586 u44 44),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3319,Z7149,Z3319,Z3319⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4404,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u96 Z1646 96),Z5565,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6755 u68 68),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3530,(R Z7310 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z814 1),Z4624,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1825,(R Z5816 u107 107),Z1825,Z1825⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R Z6845 u28 28) u68 68),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3735,(R Z7510 u52 52),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35567 ok35567)
