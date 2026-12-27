import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s40788 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 999910174259494934) (lf 57349)) (node (lf 126455045701766) (lf 102258474123304) (lf 126455045701766) (lf 126455045701766)) (node (lf 129206375243971) (lf 8486421113790339317824) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315693645) (lf 138004682702958) (lf 7315693645) (lf 7315693645))) (node (node (lf 13490069641) (lf 1035922481624170540) (lf 747687700915863588) (lf 13490069641)) (node (lf 3288719401) (lf 1053965465221333032) (lf 3288719401) (lf 3288719401)) (node (lf 123709085556937) (lf 123159530176596) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147447) (lf 828747002958528520) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 1053954472319729740) (lf 999910174259494954) (lf 1543675923)) (node (lf 1126004373065261210) (lf 1053942375476805684) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711950553) (lf 137998104789004) (lf 16711950553) (lf 16711950553)) (node (lf 3195149) (lf 6124985642184786214924) (lf 3195149) (lf 3195149))) (node (node (lf 103914386137229) (lf 1026906483658752028) (lf 103914386137229) (lf 103914386137229)) (node (lf 15369609417) (lf 8265060179407863906358) (lf 15369609417) (lf 15369609417)) (node (lf 15369789605) (lf 138001460477984) (lf 15369789605) (lf 15369789605)) (node (lf 3440955) (lf 693635708220522516) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204357) (lf 3391869) (lf 7010510430214329516058) (lf 1204357)) (node (lf 58827026571307) (lf 1026920777309929512) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912724082829) (lf 8634103152771341254720) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411994831) (lf 1130525565549002822) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 42334217805837) (lf 864791188308672523) (lf 7453340379872779288612) (lf 42334217805837)) (node (lf 105564995944592) (lf 1053936877918650412) (lf 105564995944592) (lf 105564995944592)) (node (lf 14295916691) (lf 15704342618) (lf 14295916691) (lf 14295916691)) (node (lf 1007707) (lf 6493992579054663139336) (lf 1007707) (lf 1007707))) (node (node (lf 10537312403) (lf 1035951068926492768) (lf 936853188446388286) (lf 10537312403)) (node (lf 1432179870104240174) (lf 954873077803057204) (lf 1432179870104240174) (lf 1432179870104240174)) (node (lf 1576312652513886286) (lf 1130488178797658132) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3227927) (lf 6125012663782550487052) (lf 3227927) (lf 3227927))) (node (node (lf 1297089471455658000) (lf 7822257242551085383708) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 56630151028807) (lf 7379562422871689527354) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805189808295) (lf 909817292534661156) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211591) (lf 936830091722489876) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 900805696709787676) (lf 7453340374375221149722) (lf 1409359877)) (node (lf 26941055082509) (lf 1026926274868150312) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 9150593976835685220424) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 6124949611188743929864) (lf 974899) (lf 974899))) (node (node (lf 647185) (lf 954865384912748602) (lf 891813892429758502) (lf 647185)) (node (lf 1499191) (lf 9150485875051465343020) (lf 1499191) (lf 1499191)) (node (lf 16577667271) (lf 137999850315814) (lf 16577667271) (lf 16577667271)) (node (lf 2007229) (lf 792708304429465608) (lf 2007229) (lf 2007229))) (node (node (lf 14496727176) (lf 1117021359777448042) (lf 7674755366246876266558) (lf 14496727176)) (node (lf 106115691421881) (lf 136347495645236) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025179345) (lf 137999849668630) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277089) (lf 972854491231813644) (lf 3277089) (lf 3277089))) (node (node (lf 15235080355) (lf 9150485866255372320796) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 8412634134196832010298) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912811049) (lf 1130514568285077542) (lf 6912811049) (lf 6912811049)) (node (lf 3375445) (lf 7453376399873705295892) (lf 3375445) (lf 3375445)))) (node (node (node (lf 73735) (lf 112159246352424) (lf 891809487940616224) (lf 73735)) (node (lf 1062952877965025420) (lf 1117004865827602472) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16040845519) (lf 123158993305676) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 7674512142180183867400) (lf 2056419) (lf 2056419))) (node (node (lf 3288473613) (lf 1053947873035026439) (lf 8191264187117543702566) (lf 3288473613)) (node (lf 1107989974220161190) (lf 8634085127377715462188) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12691900407449987481672) (lf 1103490769484300296) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3285391) (lf 999900281473581064) (lf 3285391) (lf 3285391))) (node (node (lf 6862900449933387776138) (lf 1008892084880736284) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 6644359235) (lf 837769592289312822) (lf 6644359235) (lf 6644359235)) (node (lf 7181459523) (lf 1130500273828397082) (lf 7181459523) (lf 7181459523)) (node (lf 3522861) (lf 828759097855049740) (lf 3522861) (lf 3522861))) (node (node (lf 1026915284114751620) (lf 9150620974244193681436) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013001) (lf 123157785346106) (lf 119311039013001) (lf 119311039013001)) (node (lf 109412288176133265261609002) (lf 101166881923120) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3318163) (lf 909817289648668694) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548869) (lf 3359091) (lf 891797393312579610) (lf 548869)) (node (lf 26940786663461) (lf 116553870114856) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053955576194228362) (lf 8265096213702441074752) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 15906726093) (lf 1103492972131467326) (lf 15906726093) (lf 15906726093))) (node (node (lf 221195) (lf 11543863340) (lf 8781397866791225835556) (lf 221195)) (node (lf 35737416605713) (lf 1053967664244621352) (lf 35737416605713) (lf 35737416605713)) (node (lf 8265082710607389065360) (lf 8634112170965712289876) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712130743) (lf 7969687068957837836296) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 1053958870366240852) (lf 7453340386469849055280) (lf 10403094675)) (node (lf 12685107373) (lf 954865381221548084) (lf 12685107373) (lf 12685107373)) (node (lf 12765696389844703002698) (lf 1130500272888872972) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326221) (lf 7010429357724455305228) (lf 3326221) (lf 3326221))) (node (node (lf 990895282651873428) (lf 10469408796) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15369674957) (lf 9150539923744552026166) (lf 15369674957) (lf 15369674957)) (node (lf 7449927779) (lf 111058929401888) (lf 7449927779) (lf 7449927779)) (node (lf 3244351) (lf 972858889278242836) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1204359) (lf 3506557) (lf 8191102050933888303130) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 12214255656) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14832771277) (lf 126456722931776) (lf 14832771277) (lf 14832771277)) (node (lf 16040935630) (lf 1130517869235929162) (lf 16040935630) (lf 16040935630))) (node (node (lf 81000834017453136398098442) (lf 100064886997046) (lf 7969885242734605287460) (lf 81000834017453136398098442)) (node (lf 3959873587) (lf 7084387488397454164012) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369429) (lf 126458870415456) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007725) (lf 7453223270889304653832) (lf 1007725) (lf 1007725))) (node (node (lf 14295474325) (lf 15033491552) (lf 972886383511928902) (lf 14295474325)) (node (lf 106115691405471) (lf 1117002666804314164) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321375) (lf 792714906532446228) (lf 15101321375) (lf 15101321375)) (node (lf 3162395) (lf 7010456379322219577356) (lf 3162395) (lf 3162395))) (node (node (lf 1335331) (lf 8633913981795782049820) (lf 1335331) (lf 1335331)) (node (lf 12027736542807803314182) (lf 8412580091001303466042) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1108012517094375590) (lf 1130525563267301412) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342663) (lf 7305658332095684329492) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483200005) (lf 85771235835932) (lf 7969903251635556663322) (lf 2483200005)) (node (lf 11068532859376786292772) (lf 12885426216) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6375989319) (lf 125357748158536) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 7010393326728413020168) (lf 811059) (lf 811059))) (node (node (lf 1187975) (lf 1026922978950807610) (lf 999900283486847014) (lf 1187975)) (node (lf 65425170161687) (lf 8412634126500250615852) (lf 65425170161687) (lf 65425170161687)) (node (lf 122060287918278) (lf 137997836271624) (lf 122060287918278) (lf 122060287918278)) (node (lf 9445858999802391134396) (lf 909801896485928968) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1269787) (lf 15704612970) (lf 8781623061066245931070) (lf 1269787)) (node (lf 141300197744817) (lf 1117015860944044084) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345441489) (lf 138001460477974) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162407) (lf 7969732107153134878732) (lf 3162407) (lf 3162407))) (node (node (lf 29140078370853) (lf 8412670146501176623132) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973352521) (lf 8265096210403906191418) (lf 5973352521) (lf 5973352521)) (node (lf 8121000009) (lf 1130534359494672422) (lf 8121000009) (lf 8121000009)) (node (lf 3490133) (lf 8191264177221939052564) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122439) (lf 123154631229480) (lf 114361557975072) (lf 1122439)) (node (lf 3288719399) (lf 1026937269984591912) (lf 3288719399) (lf 3288719399)) (node (lf 53331750412361) (lf 8634112166567665778764) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859763) (lf 792708304429301768) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 12886040640) (lf 891809487940616234) (lf 5435957257)) (node (lf 16711688377) (lf 125355869110316) (lf 16711688377) (lf 16711688377)) (node (lf 1777877) (lf 909801899774525448) (lf 1777877) (lf 1777877)) (node (lf 3416479) (lf 7674737322161552801800) (lf 3416479) (lf 3416479))) (node (node (lf 837756402512576650) (lf 1116978477548240924) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1728707) (lf 102266795671606) (lf 1728707) (lf 1728707)) (node (lf 15369789635) (lf 909811794976522266) (lf 15369789635) (lf 15369789635)) (node (lf 3375413) (lf 891813890684928012) (lf 3375413) (lf 3375413))) (node (node (lf 30239724216359) (lf 136349911810076) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829174317131) (lf 8634112156672061128762) (lf 58829174317131) (lf 58829174317131)) (node (lf 1126030764565946594) (lf 1130514568956166192) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3514795) (lf 111055640805398) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3408249) (lf 738675004102967322) (lf 286731)) (node (lf 3288670247) (lf 126450682724392) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921869) (lf 116561118134336) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 1130517868430622782) (lf 15906480301) (lf 15906480301))) (node (node (lf 1269899) (lf 123151745187851) (lf 909817289648717860) (lf 1269899)) (node (lf 4362477609) (lf 1117019159478976552) (lf 4362477609) (lf 4362477609)) (node (lf 1008921229187940496) (lf 1053965465221333082) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2039929) (lf 74769609523208) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 14228217940) (lf 8191246178216592326704) (lf 14161240211)) (node (lf 12684992669) (lf 12482723892) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 909804098395127820) (lf 15101305045) (lf 15101305045)) (node (lf 3260687) (lf 7969660049559096819724) (lf 3260687) (lf 3260687))) (node (node (lf 12819095707) (lf 7822239228152575868956) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276964864194) (lf 1116992771199811638) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 65428391780423) (lf 138004682096672) (lf 65428391780423) (lf 65428391780423)) (node (lf 3375425) (lf 7305604288900155785236) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 112159246352395) (lf 972862187813290010) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 102260621656104) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323533) (lf 9150503904843137646664) (lf 130306155323533) (lf 130306155323533)) (node (lf 909361) (lf 1130525566220091472) (lf 909361) (lf 909361))) (node (node (lf 95118293049477) (lf 1116992772475125814) (lf 909818389160345638) (lf 95118293049477)) (node (lf 12550824099) (lf 102266124582956) (lf 12550824099) (lf 12550824099)) (node (lf 1531287650886656020) (lf 9150621013826612281444) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 2056413) (lf 6494001586253917896712) (lf 2056413) (lf 2056413))) (node (node (lf 152833659912198) (lf 15301927012) (lf 972888582535184458) (lf 152833659912198)) (node (lf 105565935583390) (lf 1117004865827602484) (lf 105565935583390) (lf 105565935583390)) (node (lf 53332690018337) (lf 1130512368053829652) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293467) (lf 7969687071156861091852) (lf 3293467) (lf 3293467))) (node (node (lf 3422871587) (lf 8265006121918684200988) (lf 3422871587) (lf 3422871587)) (node (lf 13893181639) (lf 105565599039546) (lf 13893181639) (lf 13893181639)) (node (lf 8121016421) (lf 101166210785318) (lf 8121016421) (lf 8121016421)) (node (lf 3260747) (lf 7453277320681902964756) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1122437) (lf 1053928084040663068) (lf 101166210138144) (lf 1122437)) (node (lf 97318390243469) (lf 1035937872303685672) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 128656283091016) (lf 14027448519) (lf 14027448519)) (node (lf 2056437) (lf 7969624018563054534664) (lf 2056437) (lf 2056437))) (node (node (lf 1695883) (lf 1116994971498381370) (lf 8781505954281794551846) (lf 1695883)) (node (lf 11437512780695877238806) (lf 112161729380396) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135254830104774) (lf 747672312786239496) (lf 135254830104774) (lf 135254830104774)) (node (lf 141303889002688) (lf 7305703361494888349704) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 50031738707987) (lf 85765396955164) (lf 8191291226307494019142) (lf 50031738707987)) (node (lf 9445602264933595545776) (lf 15435874356) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214564942032) (lf 138003205521430) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309863) (lf 7453232280287582666764) (lf 3309863) (lf 3309863))) (node (node (lf 88253503491431971867082756) (lf 1053928081825939484) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399367) (lf 116560715481146) (lf 14027399367) (lf 14027399367)) (node (lf 598057) (lf 138001997414442) (lf 598057) (lf 598057)) (node (lf 3277145) (lf 891797393312530454) (lf 3277145) (lf 3277145)))) (node (node (node (lf 40134926016521) (lf 136348770959400) (lf 909831583300042784) (lf 40134926016521)) (node (lf 4228243499) (lf 14227767336) (lf 4228243499) (lf 4228243499)) (node (lf 5436448841) (lf 136353133035596) (lf 5436448841) (lf 5436448841)) (node (lf 958565) (lf 909801896485765128) (lf 958565) (lf 958565))) (node (node (lf 9731940489) (lf 1117002668079775816) (lf 118759604551722) (lf 9731940489)) (node (lf 32439015923739) (lf 128654404042796) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885001) (lf 1130525561388253192) (lf 16711885001) (lf 16711885001)) (node (lf 3383707) (lf 7969903241739952013320) (lf 3383707) (lf 3383707))) (node (node (lf 15944730714125) (lf 8264916049926136627228) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 105565330604086) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 1130522264061280282) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 999900281742016524) (lf 3506485) (lf 3506485))) (node (node (lf 56628540203047) (lf 900814488306286632) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979639883) (lf 136351925076026) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941613) (lf 138001461477438) (lf 1941613) (lf 1941613)) (node (lf 3457381) (lf 111063023042582) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548899) (lf 3539321) (lf 7453223280784909303834) (lf 548899)) (node (lf 2751766537) (lf 900819985864507432) (lf 2751766537) (lf 2751766537)) (node (lf 1495254455082893324) (lf 1116998268757950528) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 7449960495) (lf 1130534361105285182) (lf 7449960495) (lf 7449960495))) (node (node (lf 24740957921293) (lf 1105972) (lf 7305703376888051138596) (lf 24740957921293)) (node (lf 12886352044) (lf 16643981352) (lf 12886352044) (lf 12886352044)) (node (lf 6107586627) (lf 1053968763756265562) (lf 6107586627) (lf 6107586627)) (node (lf 9445854497302812229816) (lf 936823494652723208) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 46732801187861) (lf 136348770959450) (lf 7969930285327948841008) (lf 46732801187861)) (node (lf 35738356244527) (lf 1026926274868150324) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832803997) (lf 1130517865075179532) (lf 14832803997) (lf 14832803997)) (node (lf 3195157) (lf 76968632696844) (lf 3195157) (lf 3195157))) (node (node (lf 35736342732817) (lf 9150404801462079504412) (lf 35736342732817) (lf 35736342732817)) (node (lf 1026937276964814980) (lf 125356540198966) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 127008828350631) (lf 1130500274499485732) (lf 127008828350631) (lf 127008828350631)) (node (lf 3522881) (lf 81366679289876) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597603) (lf 774704907143184412) (lf 909828290133966874) (lf 1597603)) (node (lf 59926672416811) (lf 12482723880) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695823) (lf 116561655005256) (lf 1695823) (lf 1695823)) (node (lf 663601) (lf 5460866824533992112136) (lf 663601) (lf 663601))) (node (node (lf 7527046280383705464964) (lf 864793392096739386) (lf 7010555472807673069606) (lf 7527046280383705464964)) (node (lf 1387172460461703204) (lf 7822320301741961707564) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9003002018649834406036) (lf 136354743648356) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2105565) (lf 7453232278088559411208) (lf 2105565) (lf 2105565))) (node (node (lf 14563844233) (lf 1117019160485757030) (lf 1071971072872398928) (lf 14563844233)) (node (lf 35738356162593) (lf 14227767348) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457250336) (lf 1130534358286712852) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522845) (lf 855760899175350284) (lf 3522845) (lf 3522845))) (node (node (lf 11208532131) (lf 105563585773596) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 8486403096093294919738) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 843849) (lf 1130507971215212582) (lf 843849) (lf 843849)) (node (lf 3490125) (lf 936849887495585812) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074183301) (lf 10470121500) (lf 12348375072) (lf 11074183301)) (node (lf 130303739076749) (lf 954875276826345512) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 116561923440716) (lf 14966972619) (lf 14966972619)) (node (lf 2056439) (lf 6493920521460625080328) (lf 2056439) (lf 2056439))) (node (node (lf 927828394321723526) (lf 918839886428602432) (lf 8191246172719034187814) (lf 927828394321723526)) (node (lf 135802102669479) (lf 1035922479141044268) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426865737) (lf 134702523547656) (lf 66526426865737) (lf 66526426865737)) (node (lf 3219847) (lf 855785093397463048) (lf 3219847) (lf 3219847))) (node (node (lf 10404369013426299748362) (lf 900805692213231644) (lf 8191291228506517274698) (lf 10404369013426299748362)) (node (lf 1153027620096901296) (lf 7084387493895012302902) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6913040483) (lf 1130493676758532122) (lf 6913040483) (lf 6913040483)) (node (lf 3260715) (lf 891789696731267084) (lf 3260715) (lf 3260715))) (node (node (lf 94569074278532) (lf 123155772080156) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455614601) (lf 1116994970223067194) (lf 114912455614601) (lf 114912455614601)) (node (lf 61030211084331) (lf 138002668585002) (lf 61030211084331) (lf 61030211084331)) (node (lf 3440987) (lf 111055640723478) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9740205152082650513412) (lf 918828891312324652) (lf 972886377069330464) (lf 9740205152082650513412)) (node (lf 7449600047) (lf 136347495645224) (lf 7449600047) (lf 7449600047)) (node (lf 5436416017) (lf 8412724220483030745172) (lf 5436416017) (lf 5436416017)) (node (lf 2007269) (lf 6051225685288554807304) (lf 2007269) (lf 2007269))) (node (node (lf 14026940553) (lf 112159514902604) (lf 972886377069330474) (lf 14026940553)) (node (lf 105016045559963) (lf 954863182198259764) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101272277) (lf 666609718919331852) (lf 15101272277) (lf 15101272277)) (node (lf 3260681) (lf 666609712141336588) (lf 3260681) (lf 3260681))) (node (node (lf 1279038238836817932) (lf 94568469331996) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14295867587) (lf 8486403093894271664182) (lf 14295867587) (lf 14295867587)) (node (lf 1876069) (lf 137999849668640) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 7674737324360576057356) (lf 3424567) (lf 3424567))) (node (node (lf 88859811120685952419553286) (lf 1053936877918584872) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291233317385855918090) (lf 8412616123096857378880) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742765) (lf 111063023444042) (lf 7315742765) (lf 7315742765)) (node (lf 3228009) (lf 909831583300042774) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 90117) (lf 3408241) (lf 747682203089240090) (lf 90117)) (node (lf 1035927981061849222) (lf 105557411659816) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1053955576194228418) (lf 8633995066380284166208) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 7315693613) (lf 891817187676307518) (lf 7315693613) (lf 7315693613))) (node (node (lf 900799099506311300) (lf 1053936880133685292) (lf 6494001601647080685604) (lf 900799099506311300)) (node (lf 4362477615) (lf 1117015860944044072) (lf 4362477615) (lf 4362477615)) (node (lf 123709085556881) (lf 8486529211176512684116) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798647) (lf 7010456377123196321800) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 116557561413716) (lf 1071967769371164714) (lf 1812111379)) (node (lf 1126003273486450842) (lf 12214255668) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16711885001) (lf 1130493675819008012) (lf 16711885001) (lf 16711885001)) (node (lf 3244301) (lf 666609713483513868) (lf 3244301) (lf 3244301))) (node (node (lf 121506572181645) (lf 1035913683047710748) (lf 121506572181645) (lf 121506572181645)) (node (lf 15369674953) (lf 9150503894947532996662) (lf 15369674953) (lf 15369674953)) (node (lf 15906676901) (lf 134703462531104) (lf 15906676901) (lf 15906676901)) (node (lf 3506491) (lf 81366008119316) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335429) (lf 3416479) (lf 7305658335394219212826) (lf 1335429)) (node (lf 58827831877675) (lf 1035927976698888232) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832738507) (lf 9150611986836148224064) (lf 14832738507) (lf 14832738507)) (node (lf 131407344877774) (lf 1130534361642156102) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 80999653353768227677749252) (lf 900819990360948790) (lf 7969849213937586257956) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 1116987273641361452) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 16643981402) (lf 1728707) (lf 1728707)) (node (lf 1007675) (lf 828752500516749320) (lf 1007675) (lf 1007675))) (node (node (lf 14295408787) (lf 1053965467436007520) (lf 972881985465417790) (lf 14295408787)) (node (lf 1432179870104207406) (lf 109957203165236) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 192420978090062) (lf 137998641659924) (lf 192420978090062) (lf 192420978090062)) (node (lf 3277079) (lf 693631311247785996) (lf 3277079) (lf 3277079))) (node (node (lf 10625756967207516209168) (lf 837755298638151708) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 56630151012419) (lf 7527136375461634375738) (lf 56630151012419) (lf 56630151012419)) (node (lf 1108016365720846534) (lf 909817292937314340) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3227975) (lf 972858889278324756) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 918820095219302428) (lf 7969849208440028119066) (lf 2483101701)) (node (lf 59926672416805) (lf 1035933474257109032) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302214727) (lf 123158724870216) (lf 5302214727) (lf 5302214727)) (node (lf 1007699) (lf 630578717441228808) (lf 1007699) (lf 1007699))) (node (node (lf 647215) (lf 102263641817146) (lf 909828290939273254) (lf 647215)) (node (lf 34638307680279) (lf 109962706092076) (lf 34638307680279) (lf 34638307680279)) (node (lf 14967005383) (lf 138002266234954) (lf 14967005383) (lf 14967005383)) (node (lf 1941725) (lf 101164196904968) (lf 1941725) (lf 1941725))) (node (node (lf 14497022100) (lf 15704342535) (lf 7969903271426765963326) (lf 14497022100)) (node (lf 106115691421873) (lf 737332) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345490649) (lf 16844668950) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326241) (lf 6493992581253686394892) (lf 3326241) (lf 3326241))) (node (node (lf 1017911383462019235) (lf 109961632350236) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 5973286983) (lf 8633995063081749282874) (lf 5973286983) (lf 5973286983)) (node (lf 991333) (lf 1130517866820010022) (lf 991333) (lf 991333)) (node (lf 3391829) (lf 7674737328758622568468) (lf 3391829) (lf 3391829)))) (node (node (node (lf 188423) (lf 112159514787880) (lf 909823886718533664) (lf 188423)) (node (lf 1062952877763625100) (lf 13690830888) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1712209) (lf 8634103159368411021388) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 693629111150755848) (lf 2056403) (lf 2056403))) (node (node (lf 5435957261) (lf 1116998270033264704) (lf 8781559997477323096102) (lf 5435957261)) (node (lf 12953526455) (lf 123156845821996) (lf 12953526455) (lf 12953526455)) (node (lf 15101272277) (lf 1130512367248523272) (lf 15101272277) (lf 15101272277)) (node (lf 3293443) (lf 7305766411889671651336) (lf 3293443) (lf 3293443))) (node (node (lf 711654513434574986) (lf 1026906483658653724) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 11880144581317376917571) (lf 8412553067204515938358) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 106993846205060452603936802) (lf 138001058578458) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3178801) (lf 7010555458514021908492) (lf 3178801) (lf 3178801))) (node (node (lf 125355869642884) (lf 126454307012636) (lf 125355869642884) (lf 125355869642884)) (node (lf 972891882211819656) (lf 8486529196882861523002) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 109412288176133265261412394) (lf 138001058758704) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3342687) (lf 101166210138134) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 286727) (lf 3424627) (lf 909811792090497050) (lf 286727)) (node (lf 22542605918217) (lf 6040223784) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053954476615417994) (lf 8412670166292385923136) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726061) (lf 909831586588475454) (lf 15906726061) (lf 15906726061))) (node (node (lf 352267) (lf 112159514787892) (lf 792723697592254500) (lf 352267)) (node (lf 4362477613) (lf 1117018059967332392) (lf 4362477613) (lf 4362477613)) (node (lf 941365585509941392) (lf 126458065109076) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023655) (lf 8781343808202534502408) (lf 2023655) (lf 2023655))) (node (node (lf 12013707411) (lf 1117009264881107028) (lf 7453376415266868084784) (lf 12013707411)) (node (lf 12685107357) (lf 1008908577555300404) (lf 12685107357) (lf 12685107357)) (node (lf 12765696389844703002650) (lf 138001058463756) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162383) (lf 7305577262904345001996) (lf 3162383) (lf 3162383))) (node (node (lf 990895282651873420) (lf 6863008536317934354460) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14295867525) (lf 116560447045686) (lf 14295867525) (lf 14295867525)) (node (lf 7449927751) (lf 138002265882656) (lf 7449927751) (lf 7449927751)) (node (lf 3277119) (lf 6125012668180596998164) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335431) (lf 3539325) (lf 792718200034115610) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 864793387331960872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906513101) (lf 128655746220096) (lf 15906513101) (lf 15906513101)) (node (lf 16040902862) (lf 1130522267282505802) (lf 16040902862) (lf 16040902862))) (node (node (lf 95118293082253) (lf 1008906381418037302) (lf 101166210170918) (lf 95118293082253)) (node (lf 12550856883) (lf 837764094731173932) (lf 12550856883) (lf 12550856883)) (node (lf 1531287650886656082) (lf 9150639026026098540640) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 208915397509228) (lf 7969732104954111623176) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 14295408773) (lf 1053967666459263076) (lf 999907981276201030) (lf 14295408773)) (node (lf 105015911309471) (lf 13422362676) (lf 105015911309471) (lf 105015911309471)) (node (lf 123160269275294) (lf 1130500273425743892) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195163) (lf 7305604284502109274124) (lf 3195163) (lf 3195163))) (node (node (lf 2617548835) (lf 9150422815860589019164) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106405347334) (lf 8486367067296275890234) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1108016365720617126) (lf 1130534359360454692) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162443) (lf 7453232284685629177876) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9463472261) (lf 1008892087766876188) (lf 8781623041275036631066) (lf 9463472261)) (node (lf 11068532859376786292748) (lf 954873077803057192) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449731143) (lf 9150620998433449492552) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 7305541231908302716936) (lf 679987) (lf 679987))) (node (node (lf 1302673) (lf 1053944574500093959) (lf 1071957877524906022) (lf 1302673)) (node (lf 65424633159703) (lf 8486421102795223040044) (lf 65424633159703) (lf 65424633159703)) (node (lf 135254830153938) (lf 1130488177992351752) (lf 135254830153938) (lf 135254830153938)) (node (lf 17249018081) (lf 972852292208640008) (lf 17249018081) (lf 17249018081))) (node (node (lf 32437539397651) (lf 16644104312) (lf 8781650082664010203198) (lf 32437539397651)) (node (lf 106115557171377) (lf 15033172020) (lf 106115557171377) (lf 106115557171377)) (node (lf 9445746397716005191888) (lf 138001997414422) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3211559) (lf 747674506776330252) (lf 3211559) (lf 3211559))) (node (node (lf 55528357437477) (lf 8486457122796149047324) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852041) (lf 8412670162993851039802) (lf 48933703852041) (lf 48933703852041)) (node (lf 8120999977) (lf 138000520839210) (lf 8120999977) (lf 8120999977)) (node (lf 3539285) (lf 8781559987581718446100) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1368199) (lf 125353654517800) (lf 118759604551712) (lf 1368199)) (node (lf 4228259887) (lf 1035944469373550632) (lf 4228259887) (lf 4228259887)) (node (lf 5436465225) (lf 126457528238156) (lf 5436465225) (lf 5436465225)) (node (lf 1728691) (lf 101164196741128) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 1026930675532202056) (lf 909823886718533674) (lf 3288604689)) (node (lf 136352328261814) (lf 8634112148975479734316) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101272265) (lf 1130514566271811592) (lf 15101272265) (lf 15101272265)) (node (lf 3449251) (lf 7969885227341442498568) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 10469310492) (lf 1286173) (lf 1286173)) (node (lf 1859779) (lf 7379562420672666271798) (lf 1859779) (lf 1859779)) (node (lf 15369789603) (lf 909811795379175450) (lf 15369789603) (lf 15369789603)) (node (lf 3391797) (lf 909828289194442764) (lf 3391797) (lf 3391797))) (node (node (lf 56628003282983) (lf 94561490010152) (lf 56628003282983) (lf 56628003282983)) (node (lf 50032947060803) (lf 126456320278586) (lf 50032947060803) (lf 50032947060803)) (node (lf 1126030764565946570) (lf 1130517867491098672) (lf 1126030764565946570) (lf 1126030764565946570)) (node (lf 3539297) (lf 909823886718533654) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548875) (lf 3424633) (lf 6493992588950267789338) (lf 548875)) (node (lf 2751782921) (lf 136347495333928) (lf 2751782921) (lf 2751782921)) (node (lf 59928551710733) (lf 1008911876090445888) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 972881980969123902) (lf 1957999) (lf 1957999))) (node (node (lf 1663115) (lf 123154631229492) (lf 972867685371428900) (lf 1663115)) (node (lf 91880723694654925561987088) (lf 15435874344) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728595) (lf 1117015860944044122) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583256) (lf 101164196823048) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 945853788618653843) (lf 123154631229530) (lf 7674755358550294872112) (lf 945853788618653843)) (node (lf 864795044787617948) (lf 900825483422728244) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15101305037) (lf 909804098797781004) (lf 15101305037) (lf 15101305037)) (node (lf 3293455) (lf 8191020978444014092300) (lf 3293455) (lf 3293455))) (node (node (lf 14966579355) (lf 8264961085922410414108) (lf 14966579355) (lf 14966579355)) (node (lf 954875284611940484) (lf 12214550582) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 61029808136231) (lf 1130494776941264932) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408193) (lf 7453178241490100633620) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 136348770959367) (lf 7305703371390492999706) (lf 1597579)) (node (lf 1417261) (lf 1008908577555300392) (lf 1417261) (lf 1417261)) (node (lf 14832738445) (lf 112163608428616) (lf 14832738445) (lf 14832738445)) (node (lf 7449747505) (lf 1130534362313244752) (lf 7449747505) (lf 7449747505))) (node (node (lf 112711552966797) (lf 12214919222) (lf 999890383049932838) (lf 112711552966797)) (node (lf 12550824083) (lf 8412580083304722071596) (lf 12550824083) (lf 12550824083)) (node (lf 14295916693) (lf 126459138850916) (lf 14295916693) (lf 14295916693)) (node (lf 2056381) (lf 828753600028393480) (lf 2056381) (lf 2056381))) (node (node (lf 152835740327942) (lf 15301640203) (lf 999910180299456586) (lf 152835740327942)) (node (lf 105565935550622) (lf 13690830900) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332689952801) (lf 1130514567077117972) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391773) (lf 747674506507845644) (lf 3391773) (lf 3391773))) (node (node (lf 6644097059) (lf 8412580074508629049372) (lf 6644097059) (lf 6644097059)) (node (lf 15503794375) (lf 7822320309438543102010) (lf 15503794375) (lf 15503794375)) (node (lf 6913040457) (lf 134702523793446) (lf 6913040457) (lf 6913040457)) (node (lf 3293515) (lf 7969786154746709934100) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10000375941) (lf 1116978478555529244) (lf 891803990382395424) (lf 10000375941)) (node (lf 130304007577765) (lf 1053952271081603112) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989007) (lf 136352864600136) (lf 14966989007) (lf 14966989007)) (node (lf 2007267) (lf 5682263782215928414216) (lf 2007267) (lf 2007267))) (node (node (lf 1302663) (lf 12483354682) (lf 7453376409769309945894) (lf 1302663)) (node (lf 105015777091763) (lf 8634031084182186917932) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777753) (lf 1130494775062216712) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 7453277314084833198088) (lf 3162371) (lf 3162371))) (node (node (lf 10404224881745549475850) (lf 819740897712603164) (lf 8781587036667273412678) (lf 10404224881745549475850)) (node (lf 1153027620231151800) (lf 1117021358502264884) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564909264) (lf 138003608223766) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3162411) (lf 7969741114352389636108) (lf 3162411) (lf 3162411))) (node (node (lf 88255274378863047984037892) (lf 1116978477548650524) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270279) (lf 1008908577555562554) (lf 14564270279) (lf 14564270279)) (node (lf 8120770601) (lf 111058526748714) (lf 8120770601) (lf 8120770601)) (node (lf 3342681) (lf 909811792090447894) (lf 3342681) (lf 3342681)))) (node (node (node (lf 9740061023700435124228) (lf 1105960) (lf 972881979022753824) (lf 9740061023700435124228)) (node (lf 7449468971) (lf 123151745499176) (lf 7449468971) (lf 7449468971)) (node (lf 6510223437) (lf 1026937269984641108) (lf 6510223437) (lf 6510223437)) (node (lf 958549) (lf 936823494652641288) (lf 958549) (lf 958549))) (node (node (lf 11879456909) (lf 13422878792) (lf 909831583300042794) (lf 11879456909)) (node (lf 11585104751532957909034) (lf 136350985551916) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1777865) (lf 1130534357481406472) (lf 1777865) (lf 1777865)) (node (lf 3178761) (lf 8191264170624869285896) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 8412490002516081475612) (lf 18143888187405) (lf 18143888187405)) (node (lf 13758963907) (lf 7527172402059630149686) (lf 13758963907) (lf 13758963907)) (node (lf 15772442819) (lf 1130525562596212762) (lf 15772442819) (lf 15772442819)) (node (lf 3522869) (lf 7453340366678639755276) (lf 3522869) (lf 3522869))) (node (node (lf 88858040197222780681601030) (lf 954857684640038952) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979607107) (lf 7527172407557188288576) (lf 58829979607107) (lf 58829979607107)) (node (lf 893035) (lf 138001998348358) (lf 893035) (lf 893035)) (node (lf 3506533) (lf 114361557975062) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 7969732114849716273178) (lf 77978150488493595035746308)) (node (lf 3288670217) (lf 918834384642424872) (lf 3288670217) (lf 3288670217)) (node (lf 1495254455284244492) (lf 12885639232) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 7449927759) (lf 1130514570432561222) (lf 7449927759) (lf 7449927759))) (node (node (lf 42334217707533) (lf 1138740) (lf 7453277329477995986980) (lf 42334217707533)) (node (lf 11879678096) (lf 819749693805723692) (lf 11879678096) (lf 11879678096)) (node (lf 6107586579) (lf 1117019159478976602) (lf 6107586579) (lf 6107586579)) (node (lf 1121531563521802424) (lf 972852292208558088) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 46732801122309) (lf 1106010) (lf 8191327243009885143088) (lf 46732801122309)) (node (lf 35738356211759) (lf 1053947873035026484) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832738461) (lf 1130525561656688652) (lf 14832738461) (lf 14832738461)) (node (lf 3227925) (lf 909804095509020684) (lf 3227925) (lf 3227925))) (node (node (lf 53330676293661) (lf 100066027552796) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026937276964864132) (lf 126456051843126) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 135805726941383) (lf 138001058660388) (lf 135805726941383) (lf 135805726941383)) (node (lf 3547567) (lf 855765297221861396) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 85771235524636) (lf 972878684917268506) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 900825483422728232) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 1008916274136957000) (lf 5436465227) (lf 5436465227)) (node (lf 1657385143260282928) (lf 5682227753418909384712) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 7527046286980976582794) (lf 864793392365174842) (lf 7305703377987562766374) (lf 7527046286980976582794)) (node (lf 1387172460461703188) (lf 8265042159511796252716) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14967054547) (lf 128658296356966) (lf 14967054547) (lf 14967054547)) (node (lf 2105533) (lf 7674593206973476683784) (lf 2105533) (lf 2105533))) (node (node (lf 14564139157) (lf 1117019160754192486) (lf 7453376422963449479230) (lf 14564139157)) (node (lf 175926223028272) (lf 123151745499188) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401054597152) (lf 137999044263958) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178785) (lf 891789696731185164) (lf 3178785) (lf 3178785))) (node (node (lf 12013838499) (lf 7822320292945868685340) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 9150485882748046737466) (lf 1646665) (lf 1646665)) (node (lf 843817) (lf 1130512369261789222) (lf 843817) (lf 843817)) (node (lf 3178833) (lf 972878684514615316) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1220741) (lf 94567328481320) (lf 108856349114400) (lf 1220741)) (node (lf 846773498580074636) (lf 1008918473160097832) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714443) (lf 13690945612) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 7010429355525432049672) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 105562445135936) (lf 8781541983078813581350) (lf 1187857)) (node (lf 105015642841255) (lf 1053936877918961708) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769417) (lf 138001058430984) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227907) (lf 891813890416492552) (lf 3227907) (lf 3227907))) (node (node (lf 87421711769747) (lf 918820090991149084) (lf 8191327257303536304202) (lf 87421711769747)) (node (lf 1597507) (lf 7379535399074901999670) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 1130494776270176282) (lf 7181475939) (lf 7181475939)) (node (lf 3309867) (lf 909804095509184524) (lf 3309867) (lf 3309867))) (node (node (lf 125355869642914) (lf 9150611967044938924060) (lf 125355869642914) (lf 125355869642914)) (node (lf 14564335817) (lf 12482986042) (lf 14564335817) (lf 14564335817)) (node (lf 59930564976683) (lf 138003205521450) (lf 59930564976683) (lf 59930564976683)) (node (lf 3473755) (lf 118753161642006) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9740205152083120300038) (lf 94564040146951) (lf 936859778536783904) (lf 9740205152083120300038)) (node (lf 1450033) (lf 737320) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 8486511196778003169364) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007253) (lf 6125012661583527231496) (lf 2007253) (lf 2007253))) (node (node (lf 14027202705) (lf 1008918476045942860) (lf 1071965570347876394) (lf 14027202705)) (node (lf 105015911276699) (lf 100061598367796) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368585) (lf 1130484879725854732) (lf 14564368585) (lf 14564368585)) (node (lf 3293449) (lf 5682263784414951669772) (lf 3293449) (lf 3293449))) (node (node (lf 1279039888305586188) (lf 819740897712701468) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15369609411) (lf 8633977046484216512566) (lf 15369609411) (lf 15369609411)) (node (lf 7315693605) (lf 16844668960) (lf 7315693605) (lf 7315693605)) (node (lf 3522871) (lf 8781541968785162420236) (lf 3522871) (lf 3522871))) (node (node (lf 88859811120685952352403462) (lf 1116987273641295912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 9150485886046581620800) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 893029) (lf 138002266783818) (lf 893029) (lf 893029)) (node (lf 3359083) (lf 936857579513495574) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 84665214173210) (lf 155653)) (node (lf 126456052375686) (lf 109955995041832) (lf 126456052375686) (lf 126456052375686)) (node (lf 927853687049044106) (lf 9150503900445091135552) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315497005) (lf 1130512370872401982) (lf 7315497005) (lf 7315497005))) (node (node (lf 1138699) (lf 1116987274916986924) (lf 828753601907441700) (lf 1138699)) (node (lf 35737416605737) (lf 15033172008) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085524113) (lf 9150611997831264501844) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130791) (lf 7305604282303086018568) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 1008922874092453972) (lf 909828291610361904) (lf 1812127763)) (node (lf 1126004372998078618) (lf 864793387331960884) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 52232909840411) (lf 1130494775330652172) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 6493920523659648335884) (lf 3260685) (lf 3260685))) (node (node (lf 846763051944411276) (lf 1053928081825628188) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14295834757) (lf 112162400469046) (lf 14295834757) (lf 14295834757)) (node (lf 1099008066820260004) (lf 138001997414432) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3522875) (lf 891794094777614356) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597573) (lf 3441021) (lf 7453232287984164061210) (lf 1597573)) (node (lf 58827831894059) (lf 1053942375476805672) (lf 58827831894059) (lf 58827831894059)) (node (lf 15906480331) (lf 125357211287616) (lf 15906480331) (lf 15906480331)) (node (lf 16040935654) (lf 936859781019861066) (lf 16040935654) (lf 16040935654))) (node (node (lf 81000833945388945089052676) (lf 918834388870463542) (lf 8781505953182282924068) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 11543150636) (lf 3691421747) (lf 3691421747)) (node (lf 1728659) (lf 125359358771296) (lf 1728659) (lf 1728659)) (node (lf 2056427) (lf 7010501413119470108680) (lf 2056427) (lf 2056427))) (node (node (lf 117108525670547) (lf 1117015862219309152) (lf 909835988728627270) (lf 117108525670547)) (node (lf 1432179320012849198) (lf 1008916274136809524) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 192420910940238) (lf 1130494775867523092) (lf 192420910940238) (lf 192420910940238)) (node (lf 3293463) (lf 6493947545257412608012) (lf 3293463) (lf 3293463))) (node (node (lf 1297089473536073744) (lf 8264979100320919928860) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 12027628456416746422278) (lf 7822284280641524072506) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1108016365720846502) (lf 1130514568150859812) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3260743) (lf 7453223277486374420500) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409392645) (lf 954848891969896476) (lf 7674737332057157451802) (lf 1409392645)) (node (lf 59926672416781) (lf 1053947873035026472) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989323) (lf 8486529204579442917448) (lf 6375989323) (lf 6375989323)) (node (lf 1007667) (lf 6493884492663606050824) (lf 1007667) (lf 1007667))) (node (node (lf 9961593105863934033926) (lf 102263910252602) (lf 936849888703545382) (lf 9961593105863934033926)) (node (lf 30239992635415) (lf 7822338316140471222316) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577716423) (lf 1130480481410842632) (lf 16577716423) (lf 16577716423)) (node (lf 1941693) (lf 855758700152176648) (lf 1941693) (lf 1941693))) (node (node (lf 118759605043336) (lf 15704580202) (lf 8191264200311683235902) (lf 118759605043336)) (node (lf 106115691389105) (lf 1026943867054456884) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345490641) (lf 138000520839190) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195173) (lf 828752500785184780) (lf 3195173) (lf 3195173))) (node (node (lf 1351717) (lf 9150503880653881835548) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 9150503897146556252218) (lf 48933166964745) (lf 48933166964745)) (node (lf 827465) (lf 1130522264866586662) (lf 827465) (lf 827465)) (node (lf 3424597) (lf 8191246162823429537812) (lf 3424597) (lf 3424597)))) (node (node (node (lf 319495) (lf 9328869416) (lf 108863999754272) (lf 319495)) (node (lf 8707709976289488437388) (lf 116554273030184) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523156041) (lf 9150611993433217990732) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056371) (lf 738665108095549448) (lf 2056371) (lf 2056371))) (node (node (lf 2214731785) (lf 12886007872) (lf 8781587019075087368230) (lf 2214731785)) (node (lf 136902151184567) (lf 8634103141776224976940) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564368585) (lf 909801899371872264) (lf 14564368585) (lf 14564368585)) (node (lf 3318163) (lf 7453340364479616499720) (lf 3318163) (lf 3318163))) (node (node (lf 837756402579759242) (lf 1035913683047612444) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1630403) (lf 8486340043499488362550) (lf 1630403) (lf 1630403)) (node (lf 15504023779) (lf 1130507970409906202) (lf 15504023779) (lf 15504023779)) (node (lf 3244337) (lf 7453277316283856453644) (lf 3244337) (lf 3244337))) (node (node (lf 1368103) (lf 9150638988642703196188) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 9150611983537613340730) (lf 1663051) (lf 1663051)) (node (lf 131407411962059) (lf 1130507971886301232) (lf 131407411962059) (lf 131407411962059)) (node (lf 3408225) (lf 909818389160312854) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548871) (lf 3252619) (lf 936833390257373210) (lf 548871)) (node (lf 2751782949) (lf 123151745187880) (lf 2751782949) (lf 2751782949)) (node (lf 1053955576127045770) (lf 8634031095177303195712) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906676941) (lf 1130514569895690302) (lf 15906676941) (lf 15906676941))) (node (node (lf 614411) (lf 116557561364532) (lf 855774093314965540) (lf 614411)) (node (lf 3288702993) (lf 15301640232) (lf 3288702993) (lf 3288702993)) (node (lf 1008921229322190992) (lf 128657088397396) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577781943) (lf 738665108095631368) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 14227767303) (lf 7674737344151785357360) (lf 14161191059)) (node (lf 12953559213) (lf 1026922976333217844) (lf 12953559213) (lf 12953559213)) (node (lf 12765696389844702937114) (lf 1130507969470382092) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3211535) (lf 7453151215494289850380) (lf 3211535) (lf 3211535))) (node (node (lf 8117414155484147122316) (lf 7379517370382741323804) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15369609349) (lf 1008906378532306998) (lf 15369609349) (lf 15369609349)) (node (lf 7449927719) (lf 138002668584992) (lf 7449927719) (lf 7449927719)) (node (lf 3309887) (lf 693635709294297108) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597575) (lf 3383707) (lf 101165404864538) (lf 1597575)) (node (lf 90068884532267570048622602) (lf 918836583665713192) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027432077) (lf 136352327729216) (lf 14027432077) (lf 14027432077)) (node (lf 131407344877774) (lf 1130525565817438282) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 112710479126669) (lf 1026920779927552054) (lf 855775192826593318) (lf 112710479126669)) (node (lf 12282388643) (lf 8633913990591875072044) (lf 12282388643) (lf 12282388643)) (node (lf 12544308436063486623764) (lf 128657893703776) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2105595) (lf 8781388844198808289288) (lf 2105595) (lf 2105595))) (node (node (lf 954848892909928580) (lf 1117018061242564708) (lf 1071965575314260038) (lf 954848892909928580)) (node (lf 864796144299327646) (lf 1008918473160097844) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843297) (lf 101165002874900) (lf 1843297) (lf 1843297)) (node (lf 3244315) (lf 7453178237092054122508) (lf 3244315) (lf 3244315))) (node (node (lf 2885984291) (lf 102265050841116) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106338197510) (lf 8633941019886220738618) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870067985174806694) (lf 137999849701414) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195211) (lf 909808493555695636) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000343173) (lf 1026906486276390940) (lf 891802890870751264) (lf 10000343173)) (node (lf 11068532859376786243596) (lf 1008916274136809512) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449862223) (lf 126457259802696) (lf 7449862223) (lf 7449862223)) (node (lf 111830139851395718072385586) (lf 7453115184498247565320) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695889) (lf 1053944576446644282) (lf 7453340380972290916390) (lf 1695889)) (node (lf 11437512784544503578662) (lf 8633995055385167888428) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135254427451590) (lf 137997836353544) (lf 135254427451590) (lf 135254427451590)) (node (lf 17249018049) (lf 828759097586614280) (lf 17249018049) (lf 17249018049))) (node (node (lf 50029725442067) (lf 16644137080) (lf 8781560015069509140550) (lf 50029725442067)) (node (lf 141300197695665) (lf 1117018059967332404) (lf 141300197695665) (lf 141300197695665)) (node (lf 1013431976714764496) (lf 138002265882646) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227943) (lf 828753600296828940) (lf 3227943) (lf 3227943))) (node (node (lf 55528894308389) (lf 9150539909450900865052) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436416009) (lf 8486457139288823463994) (lf 5436416009) (lf 5436416009)) (node (lf 991305) (lf 16845832234) (lf 991305) (lf 991305)) (node (lf 3178841) (lf 84664543035414) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1630343) (lf 126453166161960) (lf 122058139484192) (lf 1630343)) (node (lf 7449485359) (lf 1053958868151468072) (lf 7449485359) (lf 7449485359)) (node (lf 6510223439) (lf 9150639015030982262860) (lf 6510223439) (lf 6510223439)) (node (lf 9224480056518695862450) (lf 855758700152012808) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436088337) (lf 1035937874786959432) (lf 972874282441244714) (lf 5436088337)) (node (lf 1531963) (lf 9150620983040286703660) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 1130517864806744072) (lf 16711950553) (lf 16711950553)) (node (lf 3482023) (lf 8781541966586139164680) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236565) (lf 774704901304713244) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 7527136373262611120182) (lf 13624729795) (lf 13624729795)) (node (lf 15772475619) (lf 1130514567479771162) (lf 15772475619) (lf 15772475619)) (node (lf 3424565) (lf 936849886958714892) (lf 3424565) (lf 3424565))) (node (node (lf 56628540153895) (lf 819749693805658152) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829040083011) (lf 9150639005135377612858) (lf 58829040083011) (lf 58829040083011)) (node (lf 1126029664987136202) (lf 1130525564072607792) (lf 1126029664987136202) (lf 1126029664987136202)) (node (lf 3162467) (lf 972874282441244694) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 286739) (lf 3449251) (lf 828752501724708890) (lf 286739)) (node (lf 26940786647049) (lf 426024) (lf 26940786647049) (lf 26940786647049)) (node (lf 1495254455284244554) (lf 1026926274868363328) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 7449960551) (lf 1130522266477199422) (lf 7449960551) (lf 7449960551))) (node (node (lf 1155085) (lf 128652189450292) (lf 828759099465662500) (lf 1155085)) (node (lf 106114751766673) (lf 1117021358502264872) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107603027) (lf 15033172058) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315284696) (lf 891787497707929608) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1220629) (lf 125353654517850) (lf 7969903263730184568880) (lf 1220629)) (node (lf 1564735) (lf 105559156588596) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 1130514566540247052) (lf 15101304989) (lf 15101304989)) (node (lf 3326223) (lf 8781316788803793485836) (lf 3326223) (lf 3326223))) (node (node (lf 14966841503) (lf 8412535038512355262492) (lf 14966841503) (lf 14966841503)) (node (lf 1026932878649868420) (lf 9150593966940080570422) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 131407143526599) (lf 137999715483684) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440961) (lf 7674539170375017906196) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 85770966990876) (lf 7453277323980437848090) (lf 1335443)) (node (lf 26941055131685) (lf 1053944574500093992) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906480269) (lf 8634031099575349706824) (lf 15906480269) (lf 15906480269)) (node (lf 892977) (lf 1130534362850115672) (lf 892977) (lf 892977))) (node (node (lf 6346382602072256233604) (lf 12214951990) (lf 1071947978161602598) (lf 6346382602072256233604)) (node (lf 837769598262853778) (lf 9150449846254446313516) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14564368533) (lf 9150639028225121796196) (lf 14564368533) (lf 14564368533)) (node (lf 2105589) (lf 7010510420318724866056) (lf 2105589) (lf 2105589))) (node (node (lf 1252030384766599174) (lf 15301959780) (lf 972891881070067792) (lf 1252030384766599174)) (node (lf 105015844192414) (lf 1008922871206674484) (lf 105015844192414) (lf 105015844192414)) (node (lf 53332287299617) (lf 1130517865612050452) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440925) (lf 76968632778764) (lf 3440925) (lf 3440925))) (node (node (lf 3422904355) (lf 8633941003393546321948) (lf 3422904355) (lf 3422904355)) (node (lf 15503777987) (lf 8265042167208377647162) (lf 15503777987) (lf 15503777987)) (node (lf 6913040425) (lf 101166210834470) (lf 6913040425) (lf 6913040425)) (node (lf 3342667) (lf 891813891221798932) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074117765) (lf 1116978478823964700) (lf 909818389160312864) (lf 11074117765)) (node (lf 103915728511117) (lf 1117002666804314152) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730831) (lf 8634031101774372962380) (lf 16040730831) (lf 16040730831)) (node (lf 2007251) (lf 666607513789169672) (lf 2007251) (lf 2007251))) (node (node (lf 1695879) (lf 12483387450) (lf 7674737338654227218470) (lf 1695879)) (node (lf 101717107957927) (lf 9150539918246993887276) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 137997836435464) (lf 53332287332425) (lf 53332287332425)) (node (lf 3187075) (lf 7674638242969750470664) (lf 3187075) (lf 3187075))) (node (node (lf 10404368996933625331722) (lf 837755296490520604) (lf 8191327255104513048646) (lf 10404368996933625331722)) (node (lf 1153027620231151792) (lf 15704342580) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153045214430691536) (lf 138004682096662) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3195179) (lf 8781397853597086302220) (lf 3195179) (lf 3195179))) (node (node (lf 125905692565667) (lf 8486511165991677591580) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512009) (lf 1035930175722438714) (lf 13490512009) (lf 13490512009)) (node (lf 13282196221107966115880) (lf 111058929401898) (lf 13282196221107966115880) (lf 13282196221107966115880)) (node (lf 3359067) (lf 972862187813158934) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205138888510980100) (lf 1138728) (lf 909835981346619424) (lf 9740205138888510980100)) (node (lf 4228243495) (lf 125351037190184) (lf 4228243495) (lf 4228243495)) (node (lf 5436448785) (lf 1053958868151517268) (lf 5436448785) (lf 5436448785)) (node (lf 958517) (lf 972852292208476168) (lf 958517) (lf 958517))) (node (node (lf 14026940557) (lf 13422911560) (lf 909835981346619434) (lf 14026940557)) (node (lf 11585104751532957909018) (lf 900819985864507444) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2040025) (lf 666609718516678668) (lf 2040025) (lf 2040025)) (node (lf 3211529) (lf 7969930263337716285448) (lf 3211529) (lf 3211529))) (node (node (lf 1279039888305635348) (lf 8633850931400998748188) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14295834819) (lf 7822320307239519846454) (lf 14295834819) (lf 14295834819)) (node (lf 15772442787) (lf 1130534358689366042) (lf 15772442787) (lf 15772442787)) (node (lf 3359031) (lf 7969849200743446724620) (lf 3359031) (lf 3359031))) (node (node (lf 88859811084653856798556166) (lf 1008900880973791272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 7822320312737077985344) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742821) (lf 111063023394890) (lf 7315742821) (lf 7315742821)) (node (lf 3539301) (lf 118759604551702) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 747682203357724698) (lf 1106053)) (node (lf 25841543503907) (lf 954863182198259752) (lf 25841543503907) (lf 25841543503907)) (node (lf 14027432139) (lf 9150593972437638709312) (lf 14027432139) (lf 14027432139)) (node (lf 61030076833871) (lf 1130517868967493702) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 42333143932933) (lf 837769590141796359) (lf 7969786163542802956324) (lf 42333143932933)) (node (lf 105564995944592) (lf 864785690750517292) (lf 105564995944592) (lf 105564995944592)) (node (lf 1745107) (lf 15435874394) (lf 1745107) (lf 1745107)) (node (lf 2056315) (lf 6125057697579801018376) (lf 2056315) (lf 2056315))) (node (node (lf 10182836931262867980292) (lf 1138778) (lf 891817192172601406) (lf 10182836931262867980292)) (node (lf 34638576148527) (lf 1116998268757737524) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826911) (lf 1130534357749841932) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 972854491231731724) (lf 3162391) (lf 3162391))) (node (node (lf 53330676293649) (lf 7084387479601361141788) (lf 53330676293649) (lf 53330676293649)) (node (lf 1630279) (lf 128655075131446) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 1130507971080994852) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457347) (lf 891794094777696276) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1089541) (lf 819740903416971292) (lf 999900282681540634) (lf 1089541)) (node (lf 59926403964965) (lf 918839882200645672) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465223) (lf 13422510152) (lf 5436465223) (lf 5436465223)) (node (lf 1007735) (lf 630578716770140168) (lf 1007735) (lf 1007735))) (node (node (lf 7527046286980775231620) (lf 918836587893719098) (lf 7453277330577507614758) (lf 7527046286980775231620)) (node (lf 11363716796102272647188) (lf 8486403088396713525292) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564352199) (lf 136354877866086) (lf 14564352199) (lf 14564352199)) (node (lf 2007277) (lf 7969741112153366380552) (lf 2007277) (lf 2007277))) (node (node (lf 14564139145) (lf 15436144742) (lf 7674737351848366751806) (lf 14564139145)) (node (lf 175926223028256) (lf 126450683035700) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025212121) (lf 16844587030) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211553) (lf 909804095509102604) (lf 3211553) (lf 3211553))) (node (node (lf 15235063971) (lf 8265042150715703230492) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 109963645616186) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121016393) (lf 909818392046288934) (lf 8121016393) (lf 8121016393)) (node (lf 3244369) (lf 7305766418486741418004) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1351813) (lf 9328558120) (lf 111055640805408) (lf 1351813)) (node (lf 1062952877965025444) (lf 1026932871938015272) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14966972615) (lf 8634085144969901506636) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 7305577260705321746440) (lf 2023635) (lf 2023635))) (node (node (lf 1140957193) (lf 1026926277485690944) (lf 7674755353052736733222) (lf 1140957193)) (node (lf 1107989974287311026) (lf 1116987273641672748) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1549291054346960968) (lf 1130507969201946632) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3252619) (lf 909828288926007304) (lf 3252619) (lf 3252619))) (node (node (lf 102815008792731) (lf 954848888546983964) (lf 8191327260602071187536) (lf 102815008792731)) (node (lf 5033746499) (lf 7527109351664846848054) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 84670247419930) (lf 7181492323) (lf 7181492323)) (node (lf 3440941) (lf 936825693676060684) (lf 3440941) (lf 3440941))) (node (node (lf 1026915284114751620) (lf 125354795368476) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027399305) (lf 8412724206189379584058) (lf 14027399305) (lf 14027399305)) (node (lf 61030076604459) (lf 138003608223786) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490139) (lf 90162772344854) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9731907717) (lf 94567328858156) (lf 972888576092618784) (lf 9731907717)) (node (lf 35737416622125) (lf 1026943867054456872) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085573325) (lf 8634085149367948017748) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023543) (lf 693629112224530440) (lf 2023543) (lf 2023543))) (node (node (lf 936845489248239752) (lf 1026932874555457612) (lf 936859778536783914) (lf 936845489248239752)) (node (lf 1126004373065261234) (lf 1008906378532012084) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711885013) (lf 137998104707084) (lf 16711885013) (lf 16711885013)) (node (lf 3326217) (lf 666609712812425228) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 837755296490618908) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369674947) (lf 9150485880549023481910) (lf 15369674947) (lf 15369674947)) (node (lf 13134604257418382426148) (lf 138000520839200) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3359035) (lf 7674755338759085572108) (lf 3359035) (lf 3359035))) (node (node (lf 127005875298467) (lf 11543085096) (lf 127005875298467) (lf 127005875298467)) (node (lf 113813212455107) (lf 109964048269376) (lf 113813212455107) (lf 113813212455107)) (node (lf 893005) (lf 138002669437008) (lf 893005) (lf 893005)) (node (lf 3457387) (lf 972886377069330454) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 855768595756744730) (lf 286725)) (node (lf 1035927981061849222) (lf 112155286732840) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634004080183119200394) (lf 112163071557696) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726117) (lf 909831586185822270) (lf 15906726117) (lf 15906726117))) (node (node (lf 106507) (lf 11543830572) (lf 7453232293481722200100) (lf 106507)) (node (lf 3288703017) (lf 1035953265466703912) (lf 3288703017) (lf 3288703017)) (node (lf 1008921229322191048) (lf 125358553464916) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2040055) (lf 7453178234893030866952) (lf 2040055) (lf 2040055))) (node (node (lf 5570256915) (lf 1026937272601968724) (lf 936849889374634032) (lf 5570256915)) (node (lf 12953559227) (lf 900822184887795764) (lf 12953559227) (lf 12953559227)) (node (lf 50033349713947) (lf 137998104870924) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293453) (lf 828743704692031500) (lf 3293453) (lf 3293453))) (node (node (lf 990878240020267148) (lf 1116978477548339228) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15369576581) (lf 8265096208204882935862) (lf 15369576581) (lf 15369576581)) (node (lf 1892455) (lf 111058526748704) (lf 1892455) (lf 1892455)) (node (lf 3211583) (lf 909808493555531796) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1138823) (lf 3473789) (lf 7969741122048971030554) (lf 1138823)) (node (lf 58827831861283) (lf 1116992771199516712) (lf 58827831861283) (lf 58827831861283)) (node (lf 13758980237) (lf 9150620994035402981440) (lf 13758980237) (lf 13758980237)) (node (lf 131407344877774) (lf 936859781422514250) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 81000834017446539126980612) (lf 954863185889493046) (lf 7674737337554715590692) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 8412535047308448284716) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 9150621011627589025888) (lf 1744981) (lf 1744981)) (node (lf 2056379) (lf 7305649318299359805448) (lf 2056379) (lf 2056379))) (node (node (lf 10537312389) (lf 15033171975) (lf 936857586492899398) (lf 10537312389)) (node (lf 106115691405495) (lf 1035937872303685684) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321423) (lf 137998641741844) (lf 15101321423) (lf 15101321423)) (node (lf 3326231) (lf 828747003226963980) (lf 3326231) (lf 3326231))) (node (node (lf 10625756967207516209168) (lf 8412553052910864777244) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 98531217785703672605851654) (lf 864793389076840506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071983720075411622) (lf 1130517866685792292) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3293511) (lf 828753600833699860) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483134469) (lf 954848892238331932) (lf 7674755346455666966554) (lf 2483134469)) (node (lf 59926403915789) (lf 1116998268757737512) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731147) (lf 9150611991234194735176) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 828739306377019400) (lf 811091) (lf 811091))) (node (node (lf 1187979) (lf 1008908577555300359) (lf 972878685722574886) (lf 1187979)) (node (lf 34638307581975) (lf 8265060173910305767468) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568621060294) (lf 1130484879457419272) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1810621) (lf 891787497708011528) (lf 1810621) (lf 1810621))) (node (node (lf 14497022088) (lf 15704342539) (lf 8781560010671462629438) (lf 14497022088)) (node (lf 141300197744825) (lf 1035951066443415604) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709890961617) (lf 16845832214) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227941) (lf 7453223273088327909388) (lf 3227941) (lf 3227941))) (node (node (lf 29140078338083) (lf 112160655638556) (lf 29140078338083) (lf 29140078338083)) (node (lf 4899528713) (lf 954865381624414266) (lf 4899528713) (lf 4899528713)) (node (lf 827433) (lf 1130525563401519142) (lf 827433) (lf 827433)) (node (lf 3473749) (lf 7674755343157132083220) (lf 3473749) (lf 3473749)))) (node (node (node (lf 581639) (lf 123154362794024) (lf 111063023042592) (lf 581639)) (node (lf 3288719403) (lf 1008922871206674472) (lf 3288719403) (lf 3288719403)) (node (lf 53331750412365) (lf 125358016593996) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859795) (lf 747672307484508168) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 12885426187) (lf 855780690384781354) (lf 3288473609)) (node (lf 16711622839) (lf 9150611975841031946284) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 1103492968507588616) (lf 16711885013) (lf 16711885013)) (node (lf 3350935) (lf 7453376393276635529224) (lf 3350935) (lf 3350935))) (node (node (lf 837755303000948874) (lf 1053928081825529884) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1663171) (lf 8633913996089433210934) (lf 1663171) (lf 1663171)) (node (lf 15772459235) (lf 1130512368456482842) (lf 15772459235) (lf 15772459235)) (node (lf 3309873) (lf 7969786150348663422988) (lf 3309873) (lf 3309873))) (node (node (lf 30239321546787) (lf 128653330300956) (lf 30239321546787) (lf 30239321546787)) (node (lf 50033081294923) (lf 125356808634426) (lf 50033081294923) (lf 50033081294923)) (node (lf 9224444023324234498250) (lf 1130512369932877872) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3490145) (lf 12348375062) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 155659) (lf 3375481) (lf 972862187813208090) (lf 155659)) (node (lf 26940786663433) (lf 125351036878888) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679437) (lf 9150539929242110165056) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 936853183950094398) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155211) (lf 9328869428) (lf 891802890870800420) (lf 1155211)) (node (lf 35737416572945) (lf 1053968763756265512) (lf 35737416572945) (lf 35737416572945)) (node (lf 1008921229322158224) (lf 136353669906516) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023607) (lf 747672307484590088) (lf 2023607) (lf 2023607))) (node (node (lf 12013756563) (lf 14228185172) (lf 7969885249331675054128) (lf 12013756563)) (node (lf 12953559197) (lf 1116994970222805044) (lf 12953559197) (lf 12953559197)) (node (lf 12765696388194831515674) (lf 1130512367516958732) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244303) (lf 7674512144379207122956) (lf 3244303) (lf 3244303))) (node (node (lf 990895282651824268) (lf 7527091322972686172188) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 15369674885) (lf 1053942375477100598) (lf 15369674885) (lf 15369674885)) (node (lf 6912794663) (lf 138003608223776) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 7010456383720266088468) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 94567060045835) (lf 909811792090578970) (lf 1204363)) (node (lf 90068884532266470469812234) (lf 954865381221548072) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 121510062301325) (lf 8486421118188385828936) (lf 121510062301325) (lf 121510062301325)) (node (lf 909393) (lf 1130534361910591562) (lf 909393) (lf 909393))) (node (node (lf 112711552868493) (lf 1053942377691824182) (lf 891803990382428198) (lf 112711552868493)) (node (lf 12282388627) (lf 9150422824656682041388) (lf 12282388627) (lf 12282388627)) (node (lf 1531287650685304852) (lf 136354475212896) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2056429) (lf 747672307753074696) (lf 2056429) (lf 2056429))) (node (node (lf 1252030384766599174) (lf 15301640199) (lf 936859785516154954) (lf 1252030384766599174)) (node (lf 105565935583414) (lf 1053954470104891444) (lf 105565935583414) (lf 105565935583414)) (node (lf 53332690018385) (lf 1130507970007253012) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277083) (lf 7674539165976971395084) (lf 3277083) (lf 3277083))) (node (node (lf 2886000675) (lf 864776896402423836) (lf 2886000675) (lf 2886000675)) (node (lf 13490512067) (lf 9150449853951027707962) (lf 13490512067) (lf 13490512067)) (node (lf 843877) (lf 1130500274633703462) (lf 843877) (lf 843877)) (node (lf 3244363) (lf 7305703368091958116372) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074084997) (lf 1053928081825431559) (lf 909817289648668704) (lf 11074084997)) (node (lf 103915728511141) (lf 1026930672914726952) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448523) (lf 9150639012831959007304) (lf 14027448523) (lf 14027448523)) (node (lf 2023669) (lf 7674476113383164837896) (lf 2023669) (lf 2023669))) (node (node (lf 1302667) (lf 1053944576715079738) (lf 8191210143922015158310) (lf 1302667)) (node (lf 11437512784544503578646) (lf 9150503889449974857772) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135254830153926) (lf 1130493675550572552) (lf 135254830153926) (lf 135254830153926)) (node (lf 17248821441) (lf 7010555456314998652936) (lf 17248821441) (lf 17248821441))) (node (node (lf 50031738724379) (lf 774704900767809564) (lf 7969930297422576746566) (lf 50031738724379)) (node (lf 869299194305118384) (lf 15301640244) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1153045214564942040) (lf 138002668584982) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260711) (lf 7305658327697637818380) (lf 3260711) (lf 3260711))) (node (node (lf 55528894341157) (lf 116558702215196) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286921) (lf 9150539925943575281722) (lf 5973286921) (lf 5973286921)) (node (lf 991273) (lf 138001460477994) (lf 991273) (lf 991273)) (node (lf 3227993) (lf 101165404733462) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1122313) (lf 128652189450280) (lf 891817184522125344) (lf 1122313)) (node (lf 3154468903) (lf 1117009263874179112) (lf 3154468903) (lf 3154468903)) (node (lf 53331750395977) (lf 128656551526476) (lf 53331750395977) (lf 53331750395977)) (node (lf 991349) (lf 891787497707847688) (lf 991349) (lf 991349))) (node (node (lf 5436219409) (lf 1053952273296474184) (lf 111063023042602) (lf 5436219409)) (node (lf 34638576050203) (lf 9150638997438796218412) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843417) (lf 1130522262853320712) (lf 1843417) (lf 1843417)) (node (lf 3547567) (lf 7674755336560062316552) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236557) (lf 774704903854850076) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 8412580088802280210486) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 1130517866014703642) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 972878683977744396) (lf 3473717) (lf 3473717))) (node (node (lf 56628540137507) (lf 864785690750451752) (lf 56628540137507) (lf 56628540137507)) (node (lf 58829979623499) (lf 128655343566906) (lf 58829979623499) (lf 58829979623499)) (node (lf 1126030764498763978) (lf 1130534360165761072) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3424613) (lf 108863999754262) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548883) (lf 3506553) (lf 7305649328194964455450) (lf 548883)) (node (lf 3288670245) (lf 837769590141796392) (lf 3288670245) (lf 3288670245)) (node (lf 12249124497688531386380) (lf 1053947873035239488) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449960527) (lf 1130525565012131902) (lf 7449960527) (lf 7449960527))) (node (node (lf 24740152582149) (lf 136348770959412) (lf 7010555471708161441828) (lf 24740152582149)) (node (lf 105564995944592) (lf 15704342568) (lf 105564995944592) (lf 105564995944592)) (node (lf 5704933443) (lf 15301640282) (lf 5704933443) (lf 5704933443)) (node (lf 1153058410315284664) (lf 909801896485847048) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29139004465157) (lf 128652189450330) (lf 8191264192615101841456) (lf 29139004465157)) (node (lf 35738356244535) (lf 1008911876090232884) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832804045) (lf 936825696562053132) (lf 14832804045) (lf 14832804045)) (node (lf 3178773) (lf 693631310174011404) (lf 3178773) (lf 3178773))) (node (node (lf 122058542669978) (lf 8633895967397272535068) (lf 122058542669978) (lf 122058542669978)) (node (lf 1026937276696379524) (lf 123157516910646) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 131407143526567) (lf 792723702625468452) (lf 131407143526567) (lf 131407143526567)) (node (lf 3506497) (lf 7969687075554907602964) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597587) (lf 85771235426332) (lf 7969786158045244817434) (lf 1597587)) (node (lf 26941055131661) (lf 1116994970222805032) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132620) (lf 9150539933640156676168) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315529777) (lf 1130534363252768862) (lf 7315529777) (lf 7315529777))) (node (node (lf 7526974222789667537028) (lf 864793387331960839) (lf 828759099599880230) (lf 7526974222789667537028)) (node (lf 29140480991253) (lf 105564659515436) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832803989) (lf 128658162139236) (lf 14832803989) (lf 14832803989)) (node (lf 2105581) (lf 7305658325498614562824) (lf 2105581) (lf 2105581))) (node (node (lf 12416360585) (lf 1053968765970890854) (lf 999913478834339920) (lf 12416360585)) (node (lf 1581121) (lf 1117009263874179124) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 1130525562193559572) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490077) (lf 101164465258508) (lf 3490077) (lf 3490077))) (node (node (lf 6644129827) (lf 9150449837458353291292) (lf 6644129827) (lf 6644129827)) (node (lf 15503843527) (lf 8412616119798322495546) (lf 15503843527) (lf 15503843527)) (node (lf 991335) (lf 138001058676774) (lf 991335) (lf 991335)) (node (lf 3457357) (lf 909828289731313684) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1155205) (lf 10470088732) (lf 972868784883023904) (lf 1155205)) (node (lf 130304007577741) (lf 13422362664) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 9150539935839179931724) (lf 13893198023) (lf 13893198023)) (node (lf 2007219) (lf 6124985639985762959368) (lf 2007219) (lf 2007219))) (node (node (lf 1695903) (lf 900825487650652224) (lf 7969885243834116915238) (lf 1695903)) (node (lf 105015777091751) (lf 116559775957036) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 1130500272620437512) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195139) (lf 7969786148149640167432) (lf 3195139) (lf 3195139))) (node (node (lf 10404369013426366930954) (lf 864776894657396764) (lf 7969930299621600002122) (lf 10404369013426366930954)) (node (lf 1153027620231119024) (lf 16643981364) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1859683) (lf 137999044313114) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 101164465340428) (lf 3244331) (lf 3244331))) (node (node (lf 125905692565637) (lf 9150593952646429409308) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311039013063) (lf 1053944574500356154) (lf 119311039013063) (lf 119311039013063)) (node (lf 1925227) (lf 138002265882666) (lf 1925227) (lf 1925227)) (node (lf 3391835) (lf 108856349032470) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79791760605864921497911300) (lf 94567328546860) (lf 936857579513495584) (lf 79791760605864921497911300)) (node (lf 7449468967) (lf 128649974726696) (lf 7449468967) (lf 7449468967)) (node (lf 6510223433) (lf 14227816532) (lf 6510223433) (lf 6510223433)) (node (lf 2040053) (lf 693629111553441800) (lf 2040053) (lf 2040053))) (node (node (lf 11879456905) (lf 954875280517398604) (lf 936857579513495594) (lf 11879456905)) (node (lf 11585104749883086422042) (lf 918834384642424884) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136904298930389) (lf 1103463281961631756) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227913) (lf 8781587002582412951560) (lf 3227913) (lf 3227913))) (node (node (lf 1279039888305635340) (lf 9150359765465805717532) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15369576643) (lf 8265042165009354391606) (lf 15369576643) (lf 15369576643)) (node (lf 8634112179769926238370) (lf 137999715434528) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408183) (lf 7453376395475658784780) (lf 3408183) (lf 3408183))) (node (node (lf 88859811120682653817520134) (lf 1026915279751708712) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291179273090748661770) (lf 8265042170506912530496) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742797) (lf 134703731900490) (lf 7315742797) (lf 7315742797)) (node (lf 3178857) (lf 122058139484182) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 828753601236353050) (lf 1138821)) (node (lf 32438747504683) (lf 1008906378532012072) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510062301387) (lf 123158187999296) (lf 121510062301387) (lf 121510062301387)) (node (lf 13503516619794991923246) (lf 1103500669249847366) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 42334217674757) (lf 837769595577647158) (lf 909828290805055524) (lf 42334217674757)) (node (lf 12886352016) (lf 918828887084269612) (lf 12886352016) (lf 12886352016)) (node (lf 14295916739) (lf 1117021358502264922) (lf 14295916739) (lf 14295916739)) (node (lf 1007723) (lf 738665108498317320) (lf 1007723) (lf 1007723))) (node (node (lf 10182981046450943836164) (lf 1026943869671735392) (lf 909831590682116158) (lf 10182981046450943836164)) (node (lf 11732417495893935570990) (lf 12885426228) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 53332690034767) (lf 137998641578004) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211543) (lf 6051225687487578062860) (lf 3211543) (lf 3211543))) (node (node (lf 1297071879269613584) (lf 7527109337371195686940) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 43435608825923) (lf 136351656640566) (lf 43435608825923) (lf 43435608825923)) (node (lf 131407143297191) (lf 1130512369127571492) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162439) (lf 909808493555613716) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 900805696441352220) (lf 7305766421785276301338) (lf 872488965)) (node (lf 59926403964941) (lf 954868679756480552) (lf 59926403964941) (lf 59926403964941)) (node (lf 6376005711) (lf 8634085142770878251080) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 6051162634893771505672) (lf 974931) (lf 974931))) (node (node (lf 385041) (lf 954865384644313146) (lf 855785095410728998) (lf 385041)) (node (lf 1387172460461588500) (lf 8633977040986658373676) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14967054535) (lf 136355146301546) (lf 14967054535) (lf 14967054535)) (node (lf 2007261) (lf 8781397851398063046664) (lf 2007261) (lf 2007261))) (node (node (lf 12349243528) (lf 15436177510) (lf 7969885257028256448574) (lf 12349243528)) (node (lf 175926222913568) (lf 128649974726708) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025212113) (lf 137999715434518) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244321) (lf 936825693675978764) (lf 3244321) (lf 3244321))) (node (node (lf 12013854883) (lf 8486403079600620503068) (lf 12013854883) (lf 12013854883)) (node (lf 5436416071) (lf 8265060181606887161914) (lf 5436416071) (lf 5436416071)) (node (lf 8121016361) (lf 909818392448942118) (lf 8121016361) (lf 8121016361)) (node (lf 3342673) (lf 7453340371076686266388) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1105927) (lf 102263909990440) (lf 118753161723936) (lf 1105927)) (node (lf 1062946280693858444) (lf 1053954470104891432) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714439) (lf 9150593979034708475980) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 7453151213295266594824) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 1035933476740448320) (lf 7969903258232626429990) (lf 2214731789)) (node (lf 1107986675685277862) (lf 11543461932) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1549304248956297288) (lf 891787500862357512) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3260675) (lf 936849886690279432) (lf 3260675) (lf 3260675))) (node (node (lf 102814874558611) (lf 85767947091996) (lf 102814874558611) (lf 102814874558611)) (node (lf 5570617411) (lf 7822257256844736544822) (lf 5570617411) (lf 5570617411)) (node (lf 6913024067) (lf 137999044395034) (lf 6913024067) (lf 6913024067)) (node (lf 3457325) (lf 972854491231895564) (lf 3457325) (lf 3457325))) (node (node (lf 125355399856260) (lf 8634112140179386712092) (lf 125355399856260) (lf 125355399856260)) (node (lf 14564270217) (lf 9150593969139103825978) (lf 14564270217) (lf 14564270217)) (node (lf 109412288176133265261609034) (lf 138004682096682) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3277151) (lf 792723697592205334) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13490004101) (lf 1026915282369413164) (lf 999910174259494944) (lf 13490004101)) (node (lf 35737416622121) (lf 1035951066443415592) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085573321) (lf 9150593983432754987092) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147495) (lf 6493947543058389352456) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 1035940073810214988) (lf 972888576092618794) (lf 1204243)) (node (lf 9224227824150620029082) (lf 1026920777309929524) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272265) (lf 1130488178260787212) (lf 15101272265) (lf 15101272265)) (node (lf 3178765) (lf 6051198665889813790732) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186389) (lf 900805692213329948) (lf 103914386186389) (lf 103914386186389)) (node (lf 14295867593) (lf 109963377180726) (lf 14295867593) (lf 14295867593)) (node (lf 15906676963) (lf 16845832224) (lf 15906676963) (lf 15906676963)) (node (lf 3391803) (lf 7969903243938975268876) (lf 3391803) (lf 3391803))) (node (node (lf 100066766635142) (lf 100059182432296) (lf 100066766635142) (lf 100066766635142)) (node (lf 129206509478091) (lf 8412634137495366893632) (lf 129206509478091) (lf 129206509478091)) (node (lf 892973) (lf 138003608961118) (lf 892973) (lf 892973)) (node (lf 3211631) (lf 936859778536783894) (lf 3211631) (lf 3211631)))))))
set_option maxRecDepth 524288 in
private def p40788 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47b403180eb2439490e19b924185820cba43ec87d0e9148fe36a871d026148f640d8748a47748bc2e082510d661ab4353833506620b8c1ac522fa45e033c91d522f9a3a364406f80870d661ac46ef922f2476034c0ca81911c6e35546ba818b02de041403191ed0d4a4864062826f1b9207fc160812f0e3e1b643958153044a279a91dc5c1246e1a9c91d522f8b8248dc353922f2477483c198522f9a3a17046c88035242635d40b78ddf0d661abc13181b91b9209bc032803901be021c35280d7032a103471b8d551c5e47b40828505245d48e640e872aa46f1acc3578260a3f7170435986af0d4e032c198829504c2170435380cb06620a546f7833715ba033406382330d661ab435280af01ea03c42048e3306b233cc71782d700c202346e48269041e47ea91ac81b0f3d48ce062870f24631b743d183a4a45f0554062922d8e5648ae40e870c8f630554395872f0db21b8438687b1018a00341fa45c18b823802914c72f10021ec2913c6d5244b1cec0d05219820a018c90c49f18d661ab435389f0a4471a9c19880d9066e10e40cf9221818a47f439d521f8d4e48560488164a3ef47dc0b7808f1a394846332865900d60b7c8f245c18d4e17046f783450662482606582968b83377c2e082351b5608dc68e8055011e099c3538d91242a33cc908816b016a032c56e816505820b5c6ba8d551b9204140d79208a42301840758267011648440ca81911c6e35546ba91ed243b041490dc0c524331c3c90bc6dd0e4204c2908c26701161a9c19a833105ae0cdc6e481af2421485602a808f0d661ac407881d9016a00d409b8189242706448f45211841e03ac032819f0e761cfc36a86dd0e161d2437b80c503ea01ec2c383a108d6388c8c58e32a4130194107812f03e6481639188010e9d480e097807323f31c7443ec81b0de51c6640e87188b8347e470083451bde21f44fe85c10d4e076c6d582091b920b5c19a51f9a41221f6902887d10f6377c35286630cb2032c0ca81911c6e35546ba810523f2480a907c3451c0148360768e32a417108420451a78126469a904c6a70661481e3728750a40b1a943318659032a064471b8d750a0a480e7179201a38213420f1c751018a1b9438941db83b6008c0f14971835e07ca2e0c5c123ca25c28ffc293018a1d8c8fec81b0e1547ee35280ef05261d8c36a870b018a10ec21e91eaa3f335d46c891f723da022435986b10d4e1a942828adb155608944b7815503160624395805301721b6438680c501da10b471951f782d605b40b78d391a3a47d602980b4a3db1a94224844523d7388c8e08e2ea3cb1a9c069833495db08444fe49718b821a9c1978335032a06444b88cf313fa38041a28def041e08546e48aeb900a36aa4b8ce011b2235d471b86b30d621ab409e81371c6a153c69c81890a6205b44b84add8d4e2b2e0658334958301ac402c1b903fd17062e086ad0cb2194417386968ddb1bb440249f181ee1dee1ac83308b8347942e085cd0cc219642db877b0b460f4c4f8477b8d4a2af44408aeb15b20e041bb91eb15951706330865915ba2b044fd85c115da1dec2d24add910a2b743528aef07020ddc8f651f3804a00e40ec51f180a246228f7c0f10105207e40f86aaa3db2b3c8f5c40b07de38ba8f4c6a723cf02440b451e58ef6198c33086590b4a132c266819508ba462c8c9852a8ef70b5c70046f18cc6196426646ef8dde1dea374c2f50efa1dfc37886e90ed21ddc15c820d0599474e8e9877ca3c719ec2738698a3c306fc0e0866ca3930c3c28d91c8a3bf053c0ba476b90461daa8eed1a90075476e3788790a3b31bc43c8833ca3af1e443bac82d0ee91f963e188230fc947560cd833c8edb19ec24e84e90a3204a425c46eb8eda0cf43758794a3a720b43b451d1857646ae35591ab0ed9471e19e87930dd220848e346938cde1a4a405c80b0c991f1640a87c48f071f743f48782a39f1f043eac82d0fa90c063538300a39b1cd48e5c8150ed94726056818a89230c3c3644487890e033424849f18b9a173c4f851c78bfa1aaa8e2c021006e0e4a8e1c1bb2379133e1b684cea383024c22b836d08190f261e48ef5077e3baa1e4c3c907863ba28dfc81b0ec50c0e3538309060546f63538302a377032c066852aa3731a1c34d51b7861a1b228dac06d0d160ee2000c009000a000421e83bd074a04c48d9c7a52363200439151af81a2035401d51ad8d561fbc8d5c815104946a60dd81bd0cd9469e22c840ca34b1a1c34a51a388c203628d0c513086d467e32d866709954676342869aa3372ad41848baea3331a943538beea32f01a407b8082a32b11ec3cf881b0f75133e049845708091326267865d0991464e35686b10aa946462a2853f0d91463e675850519e1463626584c90d16462a8c3c09306ce461a8c5c45100da0f441b283b8a31301a407c83dd0105461e20e844f08094616355833b1042208c3c951838a360c4436451818a361b228bfc6a107de17dc8bec50922f71aac3ea9179905a207a2f1c6a10bee0fbc2f151778d4218148bac24922e71aac3af8807104d45c628986c8a2df1a841f7850ea2db11fc24280d8a2d704440b151698cce19740ff85a8894319bc3408692893f127c250803aa2cf19bc34986410571459635182a9062e0bca8b1c5fd0829458614585ff0491457e238847718bd) (q (ReplayFast.packedGroup 6 0xcd2958c449088a4ac2974c59f09a14b9e0789284a5cb1a9431452e38212484a576caed04f61b7435292dd25b54b860dc81d8a3eb032c06791f4a5bf4b7c9708cfb02da33fa970c17302de348296fcd231aae05c468052db8d4e4b6a956c67525594b7606b8628a5b70cd41718330a55b0a9c95652d9825e04140808d20a5af08ac96ac0c524561d52969c81b0ea54b462a084cca3df112c2238441087201a495286e71a2a38a41ec804b23dd4b3e952803f00e549163528dd72382374291dc6a5035e491491d8a96a59b1a9420492a5081e4b2e01f80a4a59306bc2c981faa58f49b44b852c5901a1d32961c10524d54b060978d42a57f1cfc95ec80d0ded4aa63528ceb2382338a94fc065041e4a7a36ec6d925764aa436e52bb811636b2954c0eb1af11b7636c8d4100c61704959826d018a1c3c36e872125514ae6160926aa5534aa495bc06302614ad62ee8dc0a5671a94223844b256337048e08dbaa4d7018c93552a981fe041495452af81de0312956c2b923a60bd2955c82d0ef94aa69098d5aa54f035c19a52a58d4a024c8e084091a1e108470e52a381d6039c66652a18d4a2e7294fc04100e54a766e085931c354a6e40e8700a5330b044b852978d4a356c6b685932382359a8bcc64d0d5645e440452958c2a3282949c0f52523015405a528f811601940d792550e9708ac3a5928d903a1d52936d26d0e994a2e0329254a51305bc06280a5250f1c2c40d86fea50b023c02580b4a5071a9c5f552818d661ac4025804d0319482e227920a8dcf111c2258e1a8dcb1ea406286e70e291b563a487510daa1b9437987a724c549fe38780c4a4fb18cc6ec527b818a1c2c38786d50dba1bcc3d19263a4c601da93cc0c5074e1c3c93bc80d0f4549c603280671b75498613686331b86387492a844b0ea21b943d383aaa4ab06bc0fa520b811e1a94905524d8d661ab435386650cb20b7c1ac832e9c030d741d64de38d4a111c2258d039bd247046f3477ba382388236cc77b0b821b646e685c10ef61b6435986ad0d4e022c6818359065e0cc41608195032249526ccc073000a04ba681c5c10ef61b646f147b18126113c06c46d9a46e01ac35986b10d4e1a9416b833503fe033c06b8195032200e40d481b9031610343d886d91afa35846848d991b9637b46f4816f0a0a08ec4b746d980c64944700924d0db208d411b8d02a49b09b46c58d6d24c238b2700c6b30d62062c6838d951abe35ec6eb8ddd048205bc282896e8f63033c9268d428ef701ac3d881b91c02170435986ad0d4e1dec0ca819106b20cbc1609270a4eb49bc0625273901a1c82938d2511bc649561368d471afe358c031810501d604bc92a926f8e4249b6406870e8ef71acc35686a70ef549ae062870f24d31b7439081348ecf1b943b352678c6635ba931c009074d494e2ee8d4ca4a302240458d5ea49f01540ec47b18d661ab435387b124a521ee40d871c8f631ec435986af011e097403585c10d62032c0ca819110f6022c1399263249e07fc16b92510096020c05c80b5031204841b9803aa4cb073455252639b3234fc6ac8d771b524986075844d24bd493e2e0808f0f6221ec139808b0322065406586b30d5e0974352924f1afa35846a28ded089a497466b804b0172497c0768deb084237a42ee850514ed497e031921ca4bb018c02180e524b701cc92bc0c523fb47f4379524f8b821ec443d81ad0322065406b86b30d5e097403582351c02493a92acd471bfe018c22680c4a49f023c35286331a8e37f403186d9241637ea914c06b1c030b5c0ff487b80d607fc16b8dcc8f631acc357808f04ba170435886a5004600d401c921310f6495406580d7032a02e405a840d0312103c0b58e01006a484c0d486b30d5e09740458273249e018c3d892571ac237b46f48105089a14142ee83f92452055292cc8010e5d495e10a82350db237ec09b8cea8db309cc04586a5088e177456d822b0eaa1b6438680c501d6355c2828d8e8f6336646ac8d771b52369408280eb0f61495635986ad0d4e494e198833505ae0d62928cde3042a336a927c6b30d5e0974353924d066a0b5c6a3524d806a484c01c86a501ae06542068d451a7e34ec6a68d53046a17742828ada9c0338046a1487b8d661abc12e85c110f60b5c4fe924b24763732925c6a5152d48ee3538223147121ee01a92130072008c35986af011e097435386a5065e2b7419a8337017202d406b8195081e05ac206923b1a8a350c69e8d531a7e34ec6a6826d011603ac2268505046a21ec8ff523b80c6380491d8273011637a46d28d8b1c5a08d4075844d23fd48ee35285dd152d38066bd8dcb1abe37746eb80eb04da022408287b1889a14143d845c18d661abc2e0923b04ba47ec9078e00a493161c1d6522f866e067a907c6a7068a0b5c19751fba47636ac6e4820d247636ac6e481ab00ca48bc04791fb0d4e49246f78ddf011609bc925920f066a0cc4160834503e61d3440692110e1e036421c80c4a41f377c137808b00ca1a9c0ca8e3723da031438786dd0e9a25c4160920ea49748bc6c880e501da33cc719804b2311483e907832e8dc31d3c3708723025d492691d85c10d661abc923c27b04b9491613480650d4e03148ff870f066e1b74197874d058207ca91dd22f0b8209446ef8def0116099c91d8195032238dc6aa8d751b22) (ReplayFast.packedGroup 6 0x4dee3f0875aa6f303142c3844d0c5a47b29bad3751ae94dde2068da4a6eb0bbc6ef5373881a37a23d4c78f0f514dc60798dad04e236e49b7c345053d4db6352843925664dae3148dc8a6d31e343f08730a50f4a1c06253678e1a0312916c2ef018a48b40a953659b960bbc6f246e98dd20cfa9b1c16b02de1ffc685536182d6067a9afd2bf033d48a60dc9228a6bb0164970535b85de054a9acc06101ba028c03a9357a57a1c0a9aac105025d4d361778228a67313cc0a053378d4e0644198531d811608a2986c12f263a08b296dd3390189059604886b30d621a9c14b80cb01e605948f48109031d492e04886b30d621a9c010805900aa4cda4a2d24b02b6251c037934b0d4a1a9c5f78b5505ce32fc332865925b60b841538675128a328404886510cc21abc98682b90ee61e6c3e585d30b7e172c6288cbb196e07f42c2805d07060ddc646803b092a04249a684aaa61b492c0ad894700de4d2c35282e316aa1acc35781c503924c3412e935384c64d46079829ea69f04549a6c4d302814b6e0c892daa697199432c813f25c60b72974d2e90c591dfe411877ea68f0184072819f025e4d16939873ea63320043ac52d981960a7a4a3d24b128e348496c8d612632086c6655319826e358a96cd2d926164b640ad86650cb24c62999c0f326914cc6379881b0e3a04ca96cd2d9128e348409d8d62a5b34b6414f532b8eb61f8438352d99ae21ac435686a501f635bc6ab85550a6a32b2950c0db053d35666ac8c0d81e62c6e1288296928f251c6b086b30d6204540c48d6302b60b8c58d92df0ffe356407982c12542359469d829700c64b646af925104661c8c13881ad10023032950c9471ac21acc35881150312358c0ad82e316364b7c3ff8d5901e60b0416b8d5b1a760a5c03281ab25b208cc3918d5f24a220041378c0d8eb208aa58dc6a513cd251e35986b1022a06246ab815b1ac60b8c925869d0d4a1a9c4a38985136a26a419c92ad1aca082416b8d5a928f1ac408a815b1ac60b8c92586510d4a198c60684b90522251c58d4c0d9aae056c6b182e324961a9409e8ccb041e356c16b8d65067230aa4a3c11918191ffe04780f304a24a42374c8130f29056e35986b12662056c0c486a513ce3484328866316aa04649958c8c82b7492c37491992662056c3ff46e3827a132a0adc6a502b62e7230fc75b00361f84371415b81224ccc352831d128e4a849a380d70326354c0ad8d41040a20140ff85871a8634fc01c81a916aa0724206822b1a9a1d542228629103a187c6aa415ba5424d1c06580910d5a1acc988930f062a0d5435886a702b6059c0c793450d5a1acc988930f062a0d549a4c2510535056e0658d1f01221a94010815b268a279c0b98cfd04a202d29a3d2a10d5a1acc988930f062a0d5499991e9006a07fc6a09323268b083469f52a18d5a1acc988930f062a0d5499982c7254247a401a81ff0d4a194433086af16aa4c8c6c981cd0b0a32da9a1c6ab1022208c41052a1858e024499986b30d621a9435392a1031e279c0b3803503fe34940b98d04a543064c06582c701221ab43599311261e0c541aa93330d4a1a9c95089e702ce00d401081ff016a02dc69282511b262d540e68119196e0e2464652a1858e1a944a186b326224c3c356831506a605ac9508d25266a040409e8cd301ca4d060cf933fa42e1cfa950d333100a1a9495085c7196d4a8632886610d5e16123ffd3310dd24664999924b0d661ac435286a725420c746508949128e355c69e82c71af2081440281ff0b0e35ec6bb8035007206a45aa81c902ce05a4578822b031e035c0598755081a18a4637881d1b1636441f3861f8ffe187a99ec6590cc613428fec0c523fa01d299dc02100964cde0c78166a6631ba4998810923d2064c99b533990021c4299bc6b326224c3c356831506a61964331813b09954cd632c866309954cc6374831526224c3c9978ccb1a764cc4999c6a512894cc63528b9d0dd2492c1638d5b100a08646ac532f8d661ab409b8352a65b18a46aa46e98dd24662995c4e909711f5e35986b101961f5c14b53298d4e0d1419746e98d4a1ba45ce532784564c9690b8756a6470244353816902ca1acc3588035004204240ec87d784a2063a3c8c6dd1b5d1df641187d68dd30aa4925869d0d4a1df465f866f0d021ba45aa477d8d4a1df461586a705d237c49808d628efb492c34e879105521df2990c681059a084419d531f825e4c7693987568f231a94925869d16020a9c3bec2f50efa20b43c8931b85220cea8ecd1d90ef94c6617182dc9027205440953178e2603123e1c8230f854c5633a82a705754c4e2068e0ca6230cdc9849198a37f1d4c8df8292a61f1a94353930e8e9706bc3a58970a61f4c245d6530d8d4a2bc2985c3451ac54c2635292a1062e30aa8edc33b23b61df2983d2550b0e188a982c2a705714c0e70684471c314c060c88334a5fb024435392fca5ff0244353803f0082343469792fd821205f40b352fb8d4a4be622a862895db2bb44fe524d9abe17746b64aed84f6493436c8aed042236da4f8c0cb13e1493657686650cb21a9c926833525f20b7a8c7d18f19954be635286250cb2198c2cf92f789a24bd635292f388c218a2926caed04f61964352866301ae065431692e924994bc622a80d8a5df099c1348daca5db118429552eba5ba))) (q (ReplayFast.packedGroup 6 0x8047068e190b0e167c7008e04a4970374925422180de0884998819104424e140309383a70603129c2c27104ce3792110c1930322035c03086590d4a198c110924b27060314138827325d238629c1caeb0c3a01849c2870ea49705244a280d70d4a03940748d8d1a02482c9d28d8a844305ac0a4894500c2025406e93ad0466088411d80c50e16206c39d93830372492c0ec53ad81ba2bac30e806101461c0c9c2c80d0e4204ca473caeb0c3a064c0c880cb019e01843538e171b1e3774072808b04e24e14062870b0e1e206c40686ff0e761c84473812f066e0ce407f8005020237b40b38d37052e05ac97e82330146346a9c2c19301ae1a949d58e2d2382388422586291c6d2bae30e81e50326064406b80cf0d4a0b045758dc71c2e363c6ee808b04e2348c6d4938524ba4eac9c58e2ca757035c3528443088e388471b93a98b3e18b29c2caeb03260b040f28dc71a4608646d44aeb83ca2bac958cdad03ca05244a280d70d4a4e446e085dd26d5492635292b095d7035c3528aeb23db113431491ec95d706440308aeb0f3e206c379924900864e149d48d80a70b49240218aeb0f3e206c3798061270a35ec9d4c0e5043201ca9d3c2791bbd4e169248aeb0f4620343878149128a035c03086a5011609c406280e5270a4e962ee9394a4932bac3d1880d0e1e0b040c880611a464e6c6ce8d77011609c407280c495d70b040698aeb249220149d0c0d7019e1a949c58da4a737348c6ca524995d64e12103c0d701a6033c3528e0d23821034702803906b649241035385858218740c880d701a6033c35281ff007210346c58e0d1bae022c138938495d70b0430e8149128a06440468aeb0bba373c6bd82791a464e5e6ca938584324972691c0d310092bae16080d300c2348c9c293970b0e3804575859f100a367a575c2c101a62baa9cbc0d701a61a94103862d037236aa9c2c08d0c3a064406b86a5272e18b404680610b0e38042cf8e051b0a4e146e853979c3236446ef938584e24972691c0d300c207fc10281b90b0e380445082191b5522862cf82191b3d18760f28149128a064c0c880611a8234f46a48d5301ca4e146a1808b04e20314385870f1036203437987a311420b049c88d4d0bba355430e8d22a723035c067938f8d4a4e2e1b3840ca4c7161c1004d2381ae0184352862d0b3e161c6a583c724c522860c98d53270a06446a48d4304e234f407280610116031438888010f1622846a28339064522860c98d53270a06446a48d4304e234f407280610116031438888010f161f5e06583230e030cdc14f461d83ca35040698805043234fa0f2c149128a064c0c880cf00c2199432c86a703ca0b84380861d1a7a35246a980e504ea4e14450938f0fae031467e870b0e1a00fc40d881d0dfe1b5c6a181af2722059c0b580a304462da2450c1910c3a352413a8d3d01ca1c04332865903ca0b840a4894500c21acc35683551a8a083c19c88a1272d18760378d230c3a4cc607292a31af918766918701029225140c980d700c24cc41078dcb0c3a20049cd53318e024cc413a9202a6f325c46bd520380c236643f0875103e6005400392029a471c040c9806127164cc413a8d2326f236643f0875112e237726ccc0610df61c946cc4d23a7164cc413a870100c2039406e8d0125fa348c6bd81010dc225c29bcd38b266209d438080d700c21a949d088010e221d3c0f981f900224de29d1c44d23d94e86380939aa4db49b40fc53318e02064403092ff1b0203949988072a717032c9c5829ea73f362c8e08d84a7371c8c9ccc06102654e2e105939b0e02018419b938b04ea4e646ca81931bba035c06586a5053618a41288ddf1a0e113404380c506461c449cec8010f154e6e06580e501ba35dc9a48d00a73309d43808149128a064c06b80610c3a20043c58322a72b18a46c848e7819e018435388e6a7171c040a489450326064406b80cf00c21a9c6c080e51b9e187440087230e82239e097819f01fe4e2a380c149128a064c0c880d7019e018435288e7058e1c046c08e1703d207b40728dcf011618a470c844d0bba0314706870f238210344068e0506b61e8c1d648e7829225140c880610d661ab469e8d4901ca09d49ca8355245e083c19c88e7272f34f40c88d490672064c6a993850d4e47fc6a1822317614e563eb8cfd007e064c6a993850322352413a8d3d01ca01849c780c50e1a207436b870b10361cec37986ff0292251406580cf0d4e01cc0f3939102ce05ac0cf80a3066e4e4e1198296a72334f406b80cf0d4a00dc07f8109081a006c68f8d4d07da05cc05247d78326354c9c281911a9209d469e80e500c24e3c062870b10361cec37992fd1a3e0104039820b1a7e1f5c3ff538f8116350a9c2c6a5088a11246a691c11a951c060c88061058e4bfc6c080e500e61bcc37a881b103a1c2c38e8701270a4e361378dcea71705ac0b35385832201849c293899a5e04040985387888a03129c2c1911b0203940c98e1701ae033c03086a725fa04246868167010e05ac0628445087e11249668e0ca45f37941638d448faf05ac69f8d3d245e1f5a9c1c0cb0d661abc1318d77270348bc14b461d84de06bc04586a50e221d3c06281fb0b0e187431691ed1c6d4c063539300a6ff041404582ef058e054c9aa92730e594df69888baca457006c062922b0dad) (q (ReplayFast.packedGroup 6 0xb04370827727291b8603081050dc24de2473c1af05de1b7611982288c371a9c5c9831717b507de6bc81e783ee239c0f3861b0dba0b049948db68dbb07dc47381e7032a371c92492bb03ca356c07280d700c21a949aa872310021c440628dad04e64daa30dc8e703ee079c06b86a51b5e18a436e4221885a0d9425a839283cf065407281e501ae033c03086a50442342c30d873f0e82203440086db0dee1c843888d7100e6083c0f481e71ac237b40448105018a006c222835b26e535c60308d21800a04c230dcd0b044206540728061034a067c0b58d210e3a1c8c40d88010de61d8c388874f1ae201cc01e8003000e00fc30d8ded0a6635ca30dc0d70196033c3528269052603140fa82330c3602d43148d1c9ae7032c0678d09249637aa6b8c19501ca0794030820f03d235846f680890a6603146f58de325f637ba690c0e5034a1ab4353822105820cbc3598d0b06b206540f2806123da35cc2988d710262040409d8d20a3db04140984d0b84420b040ca80e503ca01849948d631bfe04146858d9b247e4a5a685c1e51ac6022407280d7019e01849b18dcd033e48641378741018a200421f844508921c149668dfa8443079457582211ac2358c1a291ec84432bac0728061011204149aa93470e3a1c8c0b5816f103620048f686f30e221d3c94b8221068a342a94bc0610416010c0394d0b9a161ffc6cd48e783ee03940f2806111ce4b2c57592971aca37940829355268e1c740b5816f10364ac468686f300ea1ffc0218d9ca52f4b2c47386650cb20b840fb81e501ae1984352933f128a357c3148d75249a17748e092970b5a2e6a99fc0e504ea035c03086a5011204149aa93470e461c84400880d0e221e24062831f0c520bbc0a78ddf2663185c5c752cb91ce07940fb80611ab636e49aa8721101a1e246d6925784e23496177831e91cf07940fb806111ce356c6dc8089020a4b2c682925702d605b469291f5046636b413882ef26621ffc6c981ad264a08a2998c1e51ab636e46d682ef0d661ab4353835517614ba606b92e48ecb4af43b2525783ca356c0309256a59707946ad806102de495e90b922f85de36b290bc1050112485a473c1e501ca01841638d65020a239c6acc16b2681239e0f282c71aca022407280cb019e018495892cb1c224ba401e803f008634346ce80b5016e1ffc1198427245e38341078269087647fa0fbc0e503ca032c06780610d4e0cdc0fb82c1065e239c1638d650112356495892cb1c224ba401e803f008634346ce80b70ffe109c9178e0d041e09a421d925700f54ba60f28d65020a039403092e8a5974ac40f28d65020a039403092cb25d301d491fd23f0de54b2e06580cf007a00fc9258d0ca56307940cb83bb25964ac470852cb87820f2c70284bf1c294ac60f28d65020a022407280d701960184098871d10361bfc39d92b1034214b4244840f085a4b2c68652b18196033c0b6816f1a5e3434029924b885a02da6acc1e50d4e0b0419782c71aca0414072806102d6356499f81a09ab31acc35881e503161a9c160832f058e3594082819701ae032c030852d02621c7440d86f31ab20eec9588e15097e38141e0924aa5630eec29680d7019614d4925ce11085a12226acc6b30d6207940c5816b0d4e0b0419782c71aca065c28e80e500c201d403d8043041e356491748e7866e1a9c0fb82c1065e07940308d5b1b72022408283171b6e239c0b5921782a6480690b872c91cf07946ad80cb019e1ac435686a7135a05b40b7819b1a4a34145f08053027602dc216855483ef0cdc07281e5019601840fb91ed1ab602249aa871d0e46206c40086ff0de61c449b680c52402364c0218073042a36bc6db829726e208cc4738d04a4030394030920100e600fc68287ff25de36ba900c1e51ab6022419b80e5019609fc6d787ff052e3414119803f11cd47b60f280cb15d647b414f8d60a3db2bac072806101124d5439188010e221d3c96c822095d7039410782692405239e0b780a28443035c3528dcb035e09bc06281fb1bc6161c3168dee83ef0cdc0f286b30d62062c1108aeb01121acc35881e50316018457593550e3a206c379872310021d3c0fb820b041e1c84406872d020a05ac473815502a614146ac8ded032a4d926accc0d1b5236540ca937f1b3907de07280d700c21a94901807304de09dc00381f70b0e18b46ef4aeb81ca0794575920304de357a575c1e5041e082c6ac48e780c2239c40087230265239e07286f915d6239a6accd591ac12bae3a786b30d6207940c580d7019e1a9430e8043000e36948f6820f15d547b607280d700c21a9490181f704ea09dc2c38e0d0c5a47ea473c6b30d6207940c5806100e6083c10588e71b4a2bae6068de891cf035c06786a50c39088635986b103ca062c0b580e501ae033c03086a51ab6022408293550e461c84400880d0e221cb40a981550442370430ec4270811088604486650cb214146e3819505c236e4988831907e203120f2c1e52562064c06b86a511ce18748f682208c3b19643528663011602349008dd68443064c0c880610442373c6bd80e52706035c32c86a50cc609e49748dde8443492c575861d03220184110800525fe04bc13892748443492c575861d0322035c06980cf00c21a94353822102ce00d401b80ff081a04bc39188010e221e94062827104e6) (ReplayFast.packedGroup 6 0x1a946a98505271635320a5c14b0dae06549b553a18dae081c0f3920f267e49a60f2925100c20314387880d0e424eb46a346d782d6349c99f92e9040e079492880611b9e38646c0827302da05bc0628d2f1a1a1c343ff91f5103a367411986d70eaa49a26d5c23303ca4944114822d035a36ac2ee93a09a4f349c9d2d2e901ae033c352938b2735349e0f29251267e01849749373018a1c3c40687210e16206c39d8d27274a4dc29d4c5330a414e9669381e524a24cfc03092e926e60314386881d0eaa1cac10380cb05de054c00a822926ef08cc14d5371a6ee35ea925c40f0811349e0f29251267e01849749373018a1c3440e87550e56032c067816b275e492c96f8d2705de056400a82290466015c05a4d279af605b4693524ba75e05ac92581e524a24cfc03092e926e6031438888010f161c3440e87550e56081c06580cf27620bbc9b881592752005c00a805b045208cc05a93a5078234629d8c16b24960794928933f00c24ba49b980c50e16206c37982071bb235ec1e0816f1a0e1ffc6ca804300e94ebe0f2925125d24dcc99f8061018a1c3440e8755029e081c387880d0e2220043c59371275205340b58721275e4ec40988d3ca76305b49d68d1ea75f079492893ad1a7f350c67e8d3f23ea1b760d686dca75b018409853a982de35ec6bb81ad047608a29d3c53317c14dc60f393730196034c0dc93a8a4970794928933f00c24ba49b980c50e1e2034390870b10361cec9b8939b274e35ec9bc937702d605b4693805324954e9e974937127360794928933f00c24dcc062870d103a1d5417793ad045208cc9d353ada5d24dc49cd82ef03ca079c928933f00c24dcc062871110021e2c10380cb01a606a49b993a983fe0b04380831ea74f081c065829aa74b07940f39251267e01849749373018a1c44400878b0e1e20343d182070196034c1d38587273f081414b82c1066e0c7a9cdc1e5272b25149c1d24d1ae90fee2ee83faa497032c067924aa6ef07946af806126ed4de66bd81e51abe0184683816f26ef350c9aa9217062e067a9b9c271274d4dc606b80cf0d4a1074204536d8a3a4dae1ce933ca6c70b040ff533fa5d20e740f28061089610f43738d751bbe1704719920b1c3234741778d911aaa05bc90b5313a41e37fa691d20f1a8d081e0f381e501ae018435282071ac2348c6f281950db235146f6862d24f604142c38de7078e112409891b30755348e10380d70d4a348c6f186291bdd2fbe2ee8beea4f71a949d44d2b84e20bbc00b801902b20fcc1184d2383ca49441038dcb04e20184062870f101a1c840f282071ac2079c6e582ef00c21acc3578d7d1a8a04140979217058205ac0b6816f1a563424691825d23e9081e06b86a50c52081a8ccc21b078e2ac6030927a8f131b941d542c985de2ec2103c7891b2201840f281e70f121b64967820701ae033c35291991af617740fb82c9271635b2164c2ef0f1207940f3925100c2031438888010f160c9416086b30d5e1a9c6918d7704ba08d455842c385920b0c8bc5199928e35ec1779198a49347047164207a4a21a946858d651c32373c70b8d49020a49241034239847245e2103d2cb018a1c3c40687a32572081a934cdcf03ca494406b80cf00c21a9402181ad003608ac1ad85dd26251e260f380d70d4a18a436c8789067218c470c478983ce035c35286290db21ab4359835526824b3c0f286af0d4e4cfc9b18d751bbe2aa412e81b903ce07949ba8d7501a601840ff82c1063e35543c4810524d14d8e0f281e724a2035c06980cf00c21a949b191ff042a4dac0ff939b261e00e40dc85dd26ed4dae0f2925100c24d8c062871110021e2c1608322a67f07940f3925100c2359470c9363018a4cfc8ff53638d4a185c6155341850e0a2c524533f842a1c3c6ce880d1a46352439082c126a91b9e3738e23088638ba996c70b01892aa619c82ef15514b3e9c2826b1b9d4b369288d5f035e078a965c6a5088a112470691c11c094aee95d827704f236e295dcdc904ea38623bdc77b1c591c4e2ee8bd683cf079c3898d4283c7078c0fa471383ce035c352932d03ce1c4c6a981e51a761a949c88d4d249314143a8c5dd19411c4e0f381e50cca1964353819505c2352469d8d410e26350c177875103da2da23a8c1e71a824ba40f28d3b032a35246a182ef2492022413a8d3d01ca018435392190ea22faa90ccd550cc2196435286a704622fa43aa85ad103a47043868d4d088e03123a8c6610cb21a946aa85ad0bba47046a6471383ce35040ca8d491a7a199432c82e101ae1a9490c93110c364cb492481e51a76022413a80e501ae018495d87510fc21c4c37d80c507e2110422592cf1a994aee13a86a703e60c5c51c521983ce350492481e51a7602240ca8d4904ea34f407280d700c21a9490c81f50b0e18b46aa85931a9647046a68447018a1c3440e87551a860bbc2ee8230a49306bc6a1521983ce079469d8d41032a352413a874d101a1e246a186e185de0c820fbc6a5088e112c9cf41e783ce07dc37086650cb20c5417081e51aae0b1c3538d7b1ae70bbc5b446e183ce1b846c04d718bba373a370c1e71a16363c0fb81e51aae35c437081e51aae022406b86a51afe0d146be80e7272a35f4226923b1af535c6065820f1afe4dbc6be4d0b832a3602370c1f703ce035c35286a7065e)))) (q (q (ReplayFast.packedGroup 6 0x187c9318e0d066a0b049e080c50e1e2034390939aa78303946c552639bae1a9c17788d511a6036407d92628c3f14149dd84510c3e386a9dfc0cd053d4ef671786610cb21a9c2d6929d17d54eee2828e2901d24de471793a30112052c03086a71bae09cc062870f101a1c849dc8e0d066a0b049cd53b985de4e9a9dbc6331bd14e9e71486b10d5a1a9c2a893a71b154ed60308971041e37ec1a28de8a7674af43ab53b181ce110c8cc53a5887601841ae93a4a75f01849d2c3c1074d4e861a28dfea7374d5436b5397818a1c3c40687a3074e4e462c38624a6f31a9431492b18cb2198c22f84d0a4c737a46eb83150d661ab435786a701ea362c1aa8d1504c2480611b8aa8a3ef01841e083aaa3d7005c1d24d3f80c206a400c81af074e498c6e04d37805a03620f2c23515d9053622d862882971a9406b81e502960374074814d19fe35bc9058629273534c608293ac9143346c9058e308c3f4db471641e79bba341c6ec85052416375a0a6c14b01ce03940f38d7d029a483c6bf414d8296039406e8d0101d236349058d8b1af64ba46c885dd0d4a1a9c6c0814d05de2f5c1f58d30829b052c07280dd1a0203a46c6920b1b16079c6bd92e91b2217740738d7d017e07949288d8105de34f4082814d1aee06e4128924e829b018402181ad0c3e08c20a5c1e703ca035c352814b029a359c8e0927b27351b763a88e0c840f0bbc0ac414d829a052c0f281e724a2035c03086a523d6065492292e9040e22848e086dd1a6e1cac40e870d2402031269bc15502ae04141778d488dbb035c0f3814b032a49140f2925100c2342c69f80c4840f4ba48f58195029a052c06b86a50d4e05ac69b82070dba470499f93028dbb388c6c286e7088205bc952420782d634dc97480d703ce052c8f58195248a053410381e524a2032c03086a5018a1c2c386881b103a1bcc39587550f5a47dc36e91c126e204140ac82ef1b02383495883fb001201d29b8cd491a9a34ac1fd46dd9c0a0bbc36e4d37a5d2035c0f3814b23d606549228d0b1a6d47ae0f391eb25d2035c0a592450b8209cc1039269a41e37328f5d2e903ce081c0a591eb03ca065c90785c103ca494403080c50e1a20743d6814d0d4a37349b891c124d2005c08283fb1a994dc60a58df2a6b71a9c99fc2ef17b547de6c88e1923ee0bbc1198159002a08a238ac715018947d61778bef8d4a1a9c5f746d79aa614146a6414d8296079c06b86a50dae06540a6924523ea494c45091c124f6480698182ef2402485e6aa84471a9948060309216914306540a581e524a201846a588a1020a4802929cdd124f6342a922d24504e209cc702927b1c3149166e78dd124f64dca8fac14d0dae06540a581e503ce494406b80610d4a0314386881d0e561d5445091c124f634fc8fa8153002a041411892531aa947d636b814d1a7e1c3c4068721032a054417793b09a7f1c3c40687210e16206c39d819526e2373a450cd4b1ba23814082935a829b2284974814d03ee36420a6c14b1a16030c0a6814f02d6081c0f2925101ae05b40b78d3f0882111c9528d4d1a6634543ff91f51b4a08cc0d6822924871d5c6d5c80d1b3f1c849d64d3f82de053c35286a71a4e347421d83f107ce38cc698c42d1785342e92284471bbd228636b81951142342c68fd373276d342e36b81951142053c0b5814b040e079492880cb019e018435280c50e1a1c3c40e880d0e561d543d687211a6e1b748e08d1f1b22342c6c58d2b0bba0fdc116840f014208cc05d8d009a3f05340a7816b040e0794928816d02de4eb468f8cfd0ffe34fa36ec16b1b0a05b40b78d311a1e1ffc8fa86dd1b3d34de0f2925100c20314387880d0e421c2c40d873b040e373c6bd8d4326f21ffc9cb48a182d6052c10381e503ce494406b86a50c5a49ec6c28d4b1ba238140b782711a1e1ffc450925d1b3d1b5e0a581e503ce494403086a70dae47ac0cb933f0b8209cc062870b0e1e206c406873b0e4234dc6d58d532486363a6d5c1e702961b5c0f28197267e170413991eb24a21a942828dab2382497c6a64dab82960794928925f1a9534de0f281e724a2052c8f580610dae065c99f85c104e60314386881d0eaa1a940b5814f1b5634dc7104dab829e05ac0f281e724a2081c0a591eb00c21b5c0cb933f0b8209cc062870f101a1c84386881d0eaa1a9428293912382362c0b6816f1a6634543ff8dab23e94e460a693ad1a954cfe10381e703ca065c907814b01ae49ec6f951eb81ae1a9497293a31c424eac9244d379b1e47040b6816f1c5a34dc68d85dd23ea08cc1164d278d4a47aa691c6a51c0a385c8e085051c191b5e92285051bb9052e9d28d2725d21a94353814b0dae2f5c9b581951b9e38649c885dd1c191b5e0a58d2700c21b5c6918195242e3522691d33f25d2079492880611a464ed40624d23a75e1b5e974814d0dae06549da93a08297052c693933f25d2079492880612766348c06293b926d5348e693820703ca079c928870d103a1cac0aa81051a4635229d9c14b1a4e4cfc97481e524a201840a893b3018a4ed49dcc195276f373c1398e18a76b079406b80cf0d4a065c2e082731bba14149c58dd6a767349c387880d0e424ebc0ca93b1a75a35229d7c70f101a1c84385881b0e76081c0f381e500c21a9c0cb920f1afe4ebc921c19f24864d529d7c0d7019e) (q (ReplayFast.packedGroup 6 0x52c0a883e7036a0224353843d25ca38643cf8e0d1bae0cd413982c1258635323cfc1b500c2054430f814b0a5614b430e83c125ca386421e808906ba0e943cf87a3103620343dd870f08f610441f792a501894f462758554a54b1a941398d07129203cc685461d82a206d430f808900c24b9470c844b0c3a4a943728dc588960e740a5852b00c237141ad835d278a4a741af83aaa78b1a949e0c09308194a9613982771b59484690880d89b8b112c0a5852b00c20e941d683c50b26371230ec06102a2187c0a5852b0a5a06d49728e1907824a94201844b011218729c7c5931b59100e225839d0d4a1c2c387881b101a1eec3d1847b074a0eac207835b08064a72952c3c1036a05449728e1908960224030835d074a1e8c406870f0c3b031413b93c082a306d430f845d08c238640a88bc30c3a37f63198de68c3b052c35381b50c3e11749e28151836a187c2308e1908ba114c330865902a2384430e8deb0db2370c2d68593041e2a4a30ec14b0d4e06d430f845302a2384419883451bf905460da861f08c238640a8861d24c31b643198de48c3b187c230845302a206d470c861d04e60f0422c845d08720224030938f00c237a46e0929d041e4982941c70f101a1e8c918c3c100c24a920a8c1b50c3e116494181511c1a483c6fd415182a24a0c0da861f08c2386430e8273078210e406680d5011201841ae85dd27a208040d4823124621d5a9e8c587274a1e8414d881d04661d5411641518c3e11640da814b0d4e053c0a893d11c1a0cd419882c1066e4f6e6c593471a994f4621c8089036a187c2308e190c3a09cc9dbc061271f0314387880d0f460f04952c35d07494a0e0da861f08c2386430e827308b210e4044814b00c21a9c062870f101a1e8c3a693c1035e164c9d281fb2786383230ec61f08c2114c30e81b523da386293ec26d04ee36ba8f6d27d1b9518760da814b0d4e373c19883451b9906d630f814b0cca196435286a7062a06d406d80e501ba03a46bd82ef1a02023c30e8bc31a164a946c58d7925ca0b8469e8d911a7f0b1c660c5dd16cd2f0e229845d1c3918760da80e501ba34040478d7b05de036c0a586a51786342c30e8cc09a1701ac06c4bc38c3e11645e14cc1873a198432c86a50d4e4b942d68d8b1b2235e42ee93cc978706d4074861f08a64f5c71491f51bb106d630f81b508b20f9e049938e836b342c177861f0112052c03081b5087214ac2968cc107ce386c0368d4d020a04c438e87211036203439d872d02a6362c0d2816f067234546f4808f27a523361638b6887cf187c68581b5029610e429582ef0d4a1a9c223843b07ce0fc45e188cd119e4b94719848301b1330e19c8bac99830e74221843d0dce4bec71448a180f64afc0d241b59a1609c40448061018a1c3c4068721036a47d48f68d4c836b06d4685827101120184062870f101a1c8430f81b725ca176603091ed1aa9164604488a0836f11742308e22836b342c138808900c20314387880d0f461c3440e82ef0c3e14740a5869d27a247d466181b50a560d7c0db83a486bf0f141e08e2b0a8238a20dbc755011200641af82310bb245f20dacd0b04e2022403080c50e1a20743aa93d123ea06d4035870f101a1e8c177861f08a638a41e08d3f045208cc9db80cd053506d69e88613073a342c138808900c20314386881d0f5a1d5439582ef0cc219642d681b5253a4a0a0dac6130cb20e7433085ad05de09c4044869d0d4a1a9c2838d2b0bba0fdc1188be9045a18140d781b7036a16446609178a7a3187c35293d125e638ba9e8cd0b04e2022403080c50e1e20343d1870d103a1d54395861f1a564f4471ac14b00c21a949eb852b074a0eb41e285870c5a38cc2a08e34a7af114c2308e32a7a301849eb4d0b8c3e4bd49e893db0896342a9edd3d104f2022403080c50e1e203439093d9a3da350a6edc06106ba4f640a580610a560e941e283c11bb54f662298dd927af0f041d253d580c247b46a04dc59b8a15046e153d38d621ab422e852b01b212fc07d8554a6f309e49bc53d18c3e4bd46ef53cb858e480a9d0c26b04ea36ba9bcc0891b5a22846a14ddb9bb215046ed48a1820a0b1c935461f8d4a4de430f93cb238238849ea88a12776385c989ce37262609cc225808900c206bc9d0859327a6078a9ddc8a101120bbc9dd48a181ba03a445053bb9c6e09cc35291c11c42112c0498061018a1c2c40d86ff277637b43198e312416113c9258d1aa7771a948e093d11c6e3884225827300c20314387880d0f464f5c035871110021e2c0a58d371c624eec9d78587040a0b0419253bb81261a941ad840d019a4eea9ebce371c42112c0308dc70b260eaa9eac61f1bb94f4e1078deca7a31a948e08e210782461c71853cf9b8e38dc33086590d4a1a9c71085ad279b164c5f453cba6f2187c71b8e2d2796385c6ee85dd279a4c4e6e393130db14f3630f86a5274237b41078a96a743052c35393a106614f2e9bc861f1c6e47d46ee53c9846200540a9524b846e492a8fbc61523ed492e925939aa78f34dc6c653c59c0a0cc41a28df2a783052c3538db927820cc29e1c2c1066934de04986a5089e03ec69b840c8c3f1a9430f91c126794f061a28db69c33170470c53bba6e61c04190539b807e029a931c61513c5187e9dd93790a0a38bc9d18089029601843538dd704e6) (ReplayFast.packedGroup 6 0x18493081b5018a36041388d7aa4c3118c0a8808900c21ac43568551036a031464a85331c2e09c46ee41b58d4a4e44387880d0f461c3440e872b274a4ebc0da8e0c836f052c33286590d4e49840db52498c5238626bfc14b0d4e0cc41a28d7ea47735e423186b10d5a15446e392118a663252687d26d018918761378970836f18740a886a5036e4b9470c8d0f1c0a47049f08e0c9a431a946b889169a1f38646908db8836f06dc30e8e111b720544330865908a2115470285ad23d6386230ec1b702a2052c33286590d4a187421c8d0f0a564b9429692112462470417092170c3648ec95982c7266148ee2ec871d1b22206c69852318dce461c70e5211873a112c37391871c65343e3528bc3274638dc225844724924a525e1c43925c918760db808900c218745e192e525760314387880d0e424f5430e81b717860224030814b02a24b9495d80c50e16206c39d852b0a5a199432c859105c234f430d81a497870544330865908a6117423093d71786343c6e1461d8112018430e92e52576031438888010fbe0544353933f1bba239e0a885248c3b06dc0a886a70c3a4aec473921108a248be5ed82ef1bb1239e0448061018a1c4440087df02a2198432c839d0b5a48ec0a888e723d7164c64e48e782a21a9c99f8dde8c3b06dc044806108b6115422f8e291b8638741ae8275018a1c3c40687a3075a100e3529390836f1dec0db8db90806022403088e725ca4aec30e4d218cc219641ce8d0f8b2616b464e48e782a2022422e846108b2381470c8e0d0b260d749d292830f421e2640e87ac836f06dc3bdc439087a110421d92e51a4d06de0a8808900c21a940db92e525760314386870f103a203439587550f5a1c843bd85d927aa47042c8937126f11dee972808900c20314387880d0f461dec6dd85911a95102604984088ef701841e08788836f100c044806108ba118422c92bb018a1c3c40687a3036e36ec9188dc0836f022403080c50e1a20743d6875508b211740a8877b078206dc70d88e707f217746e8477b81120184062870d103a1eb43aa872b08c2117422c81510ef6343c70d477b81120184062870f101a1e8c386881d0e5605443bd82ef23d605623bdd3791bbd100e0a8808900c21a942018d210ef648bc70291c11c1a4b9495d8e19018a1c34387881d101a1eb43909283002e04c46a4477b8d4a10fc21d877aa45f34840a886a725ca4aec9c6922f17b54e360448061018a1c4440087df02a24e3294ac6610cb21a9471185ad252a32729f2c061018a1c2c40d86f300ee001c0f14d21880605443528d211c0a470422f8e0d1c324f863a88dcea5070fec6e74d21880601840a88d210872022495d80c50e2220043ef928308724e362c885251aa54a0e21c923b8a4a371a908c1510d4e37165ed82ef1ba1348621c808908b6117c70d8dbb04ea0314386881d0e561d543d68d0f91ce34841fa48e784ea03340688089081e104468780571ba2239c05c4d219a563742201c40325ca4aec1e0843d01120184062870f101a1e8c3c4c39d074a0eac1ad835d278a4a747174403878210f40448061080636e46908e192576164c3c44d21887a022403086a508b638346909391274934863d1880d0e1e4e340624403887a0224030840325760314387880d0f461c2c40d86f3078210f43cfc0612505100e22d83c1087a02240308403018a09c430fc2751b59100e030870d0e1e2074406872b0f460e940dac1510112005c1ae815905de375a0a8c14b0d4e187c0da815101b6039407380dd01d236046be8d010662023c6c6834508a648420a8c61f0f3e054469092f50db105463cf93e50806187c0a581510a5601bc690920f1b8a15040a34dc58d621ab49f18e1c9a430544201879f25ca0f9c0da93031b891e7e9f284030c3e052c0a8852b0a5a1a94353879f0c264f849f4927d27d6150437891c10f2234840fb8de3242e041457593ad05821c74197881b066e34c639d81a49a43022403080c50e161c3c40d880d0de61c84698820f247601cc6908d429a6334c46a253eb81121a946e18deb1c3a083c8e08e29088e48ec6ec53e9a7c24f7e0a593dea7c31e7c3098403036a1a9470293e123824c0a3cfc1b50f3e38629f3d2e51c314f960da81510c3e052c295840325ca3864220846301121ac435686a727ca0cd41608555097e37446a5827325854f960da815108064f949728e19088237169228dc4a7cb118c201861f0296054429581b50d621ab43cf8e1908824f849ef8dfd27c712fc2aa53e1a57637129efc6650cb21a9c930c331066a48761a282de9b8b06d404480610c3b48746a444038c3e052c0a8852b036a0224030861d080637149728e190db2112c6f2926104da0f14968c0c50e161c3c40d880d0de61e8c941c07500120e926e2c4030c3a05440da861f011201843cf8e190896371493e86e4a4c338442a08e148f3f054497244038c3a05440da840325ca498470c4403878210f430e861f02960544295852d036a022403092e51c3249f40629283080518761ce861f0296054429581b50112018432c86630c3a0f9c3cf92e51c321b9c9528273018a4f7c9688e28a7bf17741ae806b0296018435886ad0e1a1c3c40e880d0f5a1e8c1fb83a5075a103c1dd85870402008c01880391a1603ec2aa93dd89c60e4a952c52b0cb2198c9688dd88f3f))) (q (ReplayFast.packedGroup 6 0x22403086a7018a1c3440e872b0eaa2b646dc82ef118a05640ab801502d608a41198237046a34149498d9295b31c3c406874d08aa0184352820f260d081e29081b502a21a9c6e182071c211d4635292f9036a3762290c1b5036e05443528deb1b76349c6f78ad90a421d446e54ad98db236bc6f786b30cc2196435786a50d4e0e742c985ad19322f546e585dd044637a456c920b04c1349e6dd8315036a06dc6f5861308aa4f9a3bdc6f300f506d63bd81b49a070bbc1638b60840f083c10345218d4a340a0dac1b70a42349c36c91fb0c6606d23c8c20f0f2106d60da81b70a42349c36c91fb1bfa36bc6e586a5238237a40a88dc58bba084c53b4d279b7618cc2908d1f011201840a881b51b764924062870d103a1eb43aa872b0e16206c37981491a4e377c9ba8d2b248a11c41fa4dbb836e05449074521836a052c3538521066a36ec97282d71be536ee0db8dc525ca052c353833505820224030845f1b76083c13480c5258e37426e2cde708be4b92290c1b502a21a9c972845f1b8906d60db81510cc219641ce81b50a421b648fd85ad0c6647ac6d74521836a05440db8520836b4b940a881b7036a49b436c8521a41e347c1e0808900c20314385870d10362074379872b0eaa148492282ef249318cc70c524582a202240308159000a005403b82870451483e353936517b514866e586331bbd06d60db81b51c6a02240a580610d4e0314290870f101a1d34907833523f60b049648790a41f06d429083c1036e38d40a891ed241e4d6c6dc520f81120184062870d103a1cac385881b0de605440a4820f27ca01dc2c980051c324dd40ac51eda6b6379271ad2bb24fa47ea290c1b708c606d48f68dde836b06dc29081b50dbb4bbc1378dae836b14840a586a7036a0cd4160833108b6022403080c50e1e20343a686dd276a370236ec089276d14861e081b701121a946e58dad04d2083c9c893e4840f0bbc51841b782a2052c0db806b040e10e4290924524a64b9436e8e19088e38d490746dda74605440a586a70dba0bbc91888c527a549162908439073a110c9078d3725ca1b9a907c3e71c51148621c843d088210ec693927b07ce386a103c521036e01ac0a880890292052c03086b30d621a943538207241e0cc419a83370582492497285c1250609cc062870f101a1c8492280fb1a6e03640478917031617744248d8b02de3452941c14b1bb235ec6a180fb020a03649a3808f02de341a924c08900c217641af8273018a1c3c4068721248a11449c6524580c24d546a7520f840e14840db806b02a2052c6ed92e5245e4d6c907522f9c22386407d8d37273e0362907cdd91c6b03ec9f04ddb8bb24d6c473ce1108a238121afc35f1c66114471145d99bb211446e8435f88aa117c70e42078a4202240a586a7073a081c19a82c106be4b942e085d9020a4db494192a504e649aa1afc2070a420544044806124da17049b6928308a611646ec8e2904e60d7a2ecc14b0a42054404480611a9e350c69b82731a9a0d7e06293710f121c32103c52102a202240a580610bb24b9468f80c50e1a1c3c40e880d0f5a1e8c90788e7040e4eec29583e71bb60d7c1ae93711c69239e04480610bb24b9468f88e68bb3148404480610bb248bc68f80c5248a38442298e16a48b1c3440e87ad0a4248bc0a8808926624eec229845927ae4dc4714522f88c2115471845d98a4205442ec8d1f2529483e6e78e111c3234dc9b88e0c8bb31a9c22a8525a45e3842290c521036e052c35383350582483c18a85250d4a4de492445218a4a06dc03581510112052c03086a527d24914062870f101a1c8429092e50bb2386470b8e0523824f4c9cfcd211c191766035815102961a9435386dd0bb20f9c38982ef17ae23142ee93d31c351c4e03093d88dbb1a943538e211bba38dc8e082ef0e2638b2290c08900c214940db93e9248a03140a886a5273e148436e53e98a4a0544044806107824fa49728d1f018a1c3440e87ad040e373c70c937107ce3832103c70f101a1e8c386881d0f5a1cac0a8808900c24eec1f383a51bb6005c10353bb82a2022471b8ddd27764dc471653e98a4a054404480610d4a4e7c68f80c50e1a20743d685211b9e38649b88e0d2717024c9c553e1923a0362290c71110021f7c0a886a717b6148417785331af54e7e29292e4a4d3104447c4525836e052c3538525066a483c16092691be64de42e0538da6aa352a9bcc08900c2373413980c50e1e203439093551a8d37ce22f8df2a6274d140d252698a4a052c35383350582022403083c124da17049b6928308b249a413980c50e1e20343d1872126254dc61ae83faa6270e9400b835d026a3532934d269036d4a0e9898ddca4db198c32c839d08c21342292d28324da054435285250dbb373c7028e1923821b72292d26d1a3e022403080c50e2220043ef928302a21a9c292933f1bba11746e85283a4da347c0a8808900c2031494a870d103a1eb49b88e171c321164706835d25054dc60db926d1a3e022403080c50e2220043c5870f101a1e8c386881d0eaa1cac94a80cd00d6054499882ef02b2005c00a93af0452161c119939ea663377422c8ddb8e1e20343d18ddb1bad4a56044806111cf031438888010fbe239a936c1510d4e117c0da8dc59b8a3812930c4630d621ab42998551192906d622d84610112) (q (ReplayFast.packedGroup 6 0xd1436e87ae928b1a9c05d814b066201c46ad82692616358230dc61b017601c44a28bc30c2e17025e1cbc30c37186c68fc6a70122052c0b480ff243e05ac05d806106620cd419b82c10f5e022c062870b0e1e206c406873b0e42067c0978d3c8c370f9c05d831500e235846b68d5b0c3610e422393e68c37083c0388d6d011a02ec0a580610d4e03143878d5f101a1d3494c833487cf4f7c05dc0710296018435286a701760f9c6b28de5012205a4690803701fe186c706840d0872116c2278dcf1a3e38640458d750189186e03883e71a9235943538091029605a407f8029006a02ec6908945011a186c6dc8dcf15b2177470c8d7f1b4f018469b80c49aff10e4221927b1c0934de030870f101a1c849b1812e8c3702ec1f38de500e235246b286a70122052c0b481091a5e348494f86f310361c7407f93ac87cf02ec30d86e70d4a4704049814b0cb21a9c3318d3707cd35d6030870f101a1c8431981311a9d0f9e1f380711aea358422792669a6f05a401b840d08b21342373c45b07cd186e30d835f0d4e02440a58169021203fc05d8d2126e634dc030806f0dce386c6a68dd70116369c06293a31b7638b2373c61b06be1a9c048814b02d2042407f80bb1a424dcc030806f011a35fc06286e7088a111c71b8dbb897e05026bfc0711afe25126d3cdab0e1d34de30d80bb1a424dcc69b4d938672067a69bc35f0d4e02440a5816901fe0e743738071128a018469b808d018a35fe387880d0e424eb45eacbd51aa934de0308dd71a9a022c90d4d359bd2372c2ee8dee9a4f17642954d2181ca039c6be4ad9a70a4b3c6e5420786ba48ca05dc071128a052c03086a50d4e186c05d8d651c3202440b492ff006e2b6404582730bba38348e0840d1c0a10e422782071c220f048fe4ad99b9e02ee30d814b0d4a02ec0db938b06bd176627784cc836f1acc35886a7036d0d7e03893948177186c05d835f26e6035430d85d90d4e03440a58169006a03fc90f816b087207fc1608ad91a6e081c6a78dd9011649aa56cc0cd00e2251414f83370f5e2b642ee93da95b335549a38d908f5f350c9a38d7a8bb301c44a2814b1ade35d469b924c86bf01c405d87af01a2186c4a2814b0d4a1a9c95d936b06be34840b480ff0bb2177456c91c11a6e387256ccad9040e114470d4d219ade11446b347af80e2251422993d708b238a42ee8dd88177034430d814b0d4e02ec3d7816902124dcc074843900c2348404580c50e16206c379862f01d2018469c8041079a01d2690c62f1bbd2b6621c8071128a018456c808b018a1c3c40687211a4217746e08cff1a9934860308d5519fe372256cc43900c2375c6d68d43011a0b1c062926f25811ebe03889450d4a359c6ba91c1249902ee06a80d10c36052c35387af02d200d4084937315b208042c3936b08b20f04074843900c202ec6eb8d33011601048fe4ad98d4e03440a5816901fe199432c82e126d6116456c4bd58bba350a56cd37301d210e4038894500c22b64473808b018a1c3c406872117aa01842c98d5519ff0b1c0974ad9873a196433085ad01d210e405d8dc11187230c6a648e7a71e377a461c2c717351ebe074843900e225140308d7504f24944062870f101a1e8c8fb461b8d4a06d60da86288a4b1ac43578091011e024c67f843724d235b20dbc091243e05a40148109036e0362103c0e501d236320dbc0f3031d054691a86f28177018404686e5274901c605d80e501ce35f403880bb01ca35fa038c0bb01ce054429291ed0a4a052c0a880bb01d206dc10386a51a6e186c70c8e0d0bba29dc04481510176030429281b70c363864074814b118601ac91788e7040e34dc70693710f5e20343d1835d00c201c41d248c38a4a054405d80dd01d206dc10386a50c36343470c8db92416371470647919b72386433086590d4a16b470285931931186e6938525817603946bd42078d4e14920dbd2fb036d07de91c87a0836f02ec07480dd01b605440a586a71c2234646ec82ef011e230c06c81b588c24ac205dc151036e02ec0da861b0b821b641038ad9256506d60a886a703ee4cfc0da475186722e9a0dac0bb0c3606d435293031c32470422592308e270b84290461b978602ea290c61b183507de05d81b5036e054435986ad0d4a1d441038ddf0896111c918835503ee470470683fb8672306a103cde31bdd02ee0db81510a4202ec10386d90f2229ea103c6a5017606d40a586a7066a14843a8826725f20b0404492c31a9d02ee29081b5036e054404480610d4a4b3c062870d103a1cac3aa87ad040e1c4c69a935b1c22386470291c11c1a34842ee83fb07f2005c00c840f02aa08ac0b58233046e343407a80ba9a6b1c4c10381b50112018429081b7259e0314386881d0f5a1c2c40d86ff02a21a9469a8e111c324dc470680932416113c9258d0c9a6b1c4c693c15126b51c4e04480610a4206dc96780c50e1e20343908712840f06d404480610a4206dc10392cf018a1c3440e87550e561a946938d351c221154316927b0b0e46647024d35836a054404486a705de23140ac8157002a040c0b58229046608dc11a92fb1a6a34646d392e500b2033405a4d278d4a376422a862d24f6161c8cc8dd097ab4ad46e442078112018410392bb018a1c3c406872127aa14840a88ad9841e29ea103c751040e06dc9c2852102a2) (ReplayFast.packedGroup 6 0x37b40b7850513452d9e6e58d071af637740b783390a0a26ba3a8c0710d4e335466b8ccd231e0bbc3a845ad8b5a36b417780971b5e1acc35886ad0d4e0d546bc8339174e14145b38dc68f2310ec95746d78b2233f22d6c0970b5a4e8435986b10d5a0d543c886d716cf11845b0c52b13bf13bc2aa46d781e20194044889d05de06bc4cf870d103a1cac3aa822904664a140b5815702a6041436b499f931637ac6c68e3101d64e1a4c5c43b018a03bc0768d7c913b1ab435885511b9635ec6ee8dd9067214142998c128f23199432c82e10f2116b69d0808900e2334c6768cd519ae0194077843b018a1c44400878b00e2333419c8d25058e332204bc0970b5a4ba430f45ad812e22742d689df0cb201c466e80d701a619842d2836507aa0ee244ec6650cb222746e082e11a9a0b1c6eb86a71ae5227604b86650cb20b844ef92bb0b5a032c069889d133e0f645e1898a935301949bf498b8cca1964170889d0d661ac435286a703162d84177898b0bba4c444d48bad265e4b7a4c5c6a71b92364468e8d55058e05bc4c54b619b5a341c6a18d7b058e05bc4cd499f913a267c1778bef0cc219642d286a71b9235541638b650b720f545ad4b5d80e2463c9ad8cd493bf4ba404b499f9bb235ec6d68d43087603b42c847918d661ac435786a7086e062c4ef82ef0f222d741638dc31af2267c6824b5d8d4e34f46a7899f19f9277e6ec8d7b1b5a341c6a1841102de0b1c4c7499f82de10444cf48cd8d5a1ac42a880710d4e463c6788ced199a22f62998bd28f231a943538b6716c20fbc5ae45ad812e035c97288bd1c1a38646b886591b72035c9728e191c0a164c0388cdd0cc216b435986b10d4a1a9c3c88be9029e277c6f888c3826e062245ec659012e035c97286610b5a1994461809701ae4b9432c866505c222f446648e7841a078a45ec6590cc216b445e48cd8cb219842d686a71b92355471182c70b1e4dd45b248c39b8238bc94e82e1118522f645e88cd23ea36b2466c2c71a420bbc6a148bd8d4a1a9c45e889f85de330244ec07119aa0bbc68146e781f6114406c461b81f6149622980d887e74a1c0534097a4a201c435986b10d5a1abc35285250c3e239c68f806d012e33747068e1901ee17741f9839d0a5612fc2aa83d901060134027804b25024b7c1318d9d1a1a08ec4ba439d80e233741ce806d0d4a348c37383d901060134025928125be27421f9c45d0c35025e332865905c21a9c17780971b8223346a640978cca196417081b505de340c07b80971a6e0b1c8fa8d54826b141436b82c71b8d025e17786a50d4e227444f8b6116ce0fc45ea85dd07e604146e481af0b2204d439187211002203436f87590e5a006c1148153007a025c119816b016a347268fc65900e2198c68f8cdd1be204f42664d1f8cb2149433085ad11ce187c33282e10d4e0bbc68f8dc11a9a38bc94e82c716c9347e47385250c3e199432c82e1036a494499e8d2708a6347a693c6590cc6349a690c6a50d4e0b1c6a58d5517aa4f3268fc2ef1a3e348469bd1f51b91348693881af058e352c69e8d4f1aaa2f542c980ed2431347e32c86610b5a1a943538b6716ca17746e4858f1c45340e03886a50d4e334c6648d3f19e5239e292861f0cca196417081b500e233546e78dd71b5a350c6ef806901ee0b1c22388bd0b22239c1ec8d7b01be341c5e1c04b0105239e0388cd501ee01a46ec80e31a0e012c1ea8082917b198432c8dd10b5a239c5cd45258cca196417080710d621abc97d88bd128e35946b68ccb1ab634ec6b7806901ee0b1c3d7845f01b2023c5e18524917b4bec35886ad1a3e1ebc036839d08be22f49f1852a919f0bbc46a48bda5f6199432c82e10d621abc68180f701b2023c21b88bd1c1a348c70892691a1922f635286a705de227c46288cf117a1b5c1f782c71b81340e332865905c201c43538cd3199233748c78d029a3f4bec332865905c201c435886af0d4a33546e78dd71b5a350c03480f7058e1ebc22f80d9011e22bc4548bc3886e0fbc45247af8cb2198c97b46e79c2e360435886ad0d4a1544708853319211b76282935a8c3f4e0c4a3461b8c360e74228861f1c1a4ee4716461f8d5a1ac42a8861f1c2e47d471b461f8d4a14146ed935b1b02386429985dd1921186e30d8e0d05de4ef230dc61b1c2e38dc17785dd279d186e282935b0f22177470c440d9c5203b46c543e79c2203b46c0435f80e233340768cec836b06d4138826f1b7106d630f8dce829714146ff40bb8a0a4ea2038c0bb036a0d7c038814b0dce1b620a5c0bb036a0d7c038814b0d4e0cd41608331066e024c1f3921f02d22f0c0db816b01fe116c3d782730b810f9e0a581b501760d7c36e807086bf052c07280e9278e3482038c1b50126052c35286a707ce01c40b48037081a10e422d8e351a3d01c60da83e70d4a470405d807100c2356c6b38d61041e09a437385c10896164c96641b58176186c0a586a7066a0b5c35381b5029602ec19a806f269506d635281b506bd2f0e3538091029605a407f8035243e05ac05d833505820cc419b806b00c206dc3d780cd0872022c91180c51a6e34f236ec6a7066a0b5c0388d628c3702ec33286590c361b746908945a66e487498046dd81ca01c46ab461b8176052c33286590d4e186c1988335066e0b044a28091243e05a416f816b01fe))))) (q (q (q (ReplayFast.packedGroup 6 0x13cc04145ad858e36da201c0bb01ee01a4201804b01060f543d744038d6202ec09e81370d661964331818f243e0fee0c984ca826b04d404b42c980c601946a04135a5d24c8a05dc14902b601c46698ceb199209d416380bb19e6177466a40bb811a019403892fb19da0d7c21d80c50e1e20343a6840303f606bc66a4097817635b404b861f0c66359c1ae84431aca357c138925125f635bc1df8d5700ce1a9407693968177025c92881350592383405d8e190c62379205dc6a525f235fc6c08de501d62b643198e0500ce031438888010fbe384497284610176385a164c6ad0d6604d41aa86a707f637a46c58dd706720b221fdc1350d5a1acc1aa83fb23e216b236bc1b903bd188e21d84471c6516b604b81350d5a1acc1aa83fb0b5a0144311806b0dba020c1ea86d68dbb1ac435680cb019a2d8236bc06b0cb2198c04184f30999188e44e86dd05de37b46c78339116d16b635292f9012e18cc09a86ad0d660d541fd8ad924a201ac35292e501a2033406b846116ce227444f85ad0096267c386870f103a203439587550f4634ac3128633113e01ac2c386230776020a311c623074e18e470e43fb80e2335c3a892f50dad04d609a809700e20fec66e4135826a01c467583fb012d230e9068d90826b025c09a88c307f703dc03586b30cb21ab43578663053e0a6c1a983fb04c6012c04182e3027a0814463c3b30999230e0388cf323ea335209ad2f5026922f645e8d8d01c6340245ec0ed01be3462311c443087638721cec07119aa0d7c6768ce304e210ec033835d077e49e209ac071026a33747068dcf1c2e03dc28286231c3217741ce936b1c09188e70b8d8125f649847084135812e01c409a8ceb1c5a375c07b82ef0c464e9c14f80971bae362c0388ceb0d661ac435686af06a622f41fd8d150316098c6d2816f047625e2311c6590cc618cc2684135812e04d45ae80f7053e03dc92886b30d5a1abc1a983fb0c4622f4131829a917b03dc03586610cb2012c04182e307b2168c1024623918622f46c780ed0876188a461ce310dba3762311c6ad0d6215449b986a50d4e188c45e8e371bba0bbc2ee81ad11964b5411848bd8d5a1ac42a885050dba48446bd4135812e4bec09a80f7053e18cc35986ad06a61964331813d098d227e35686b10aa21a9c0338dd11c4238746c282ef0a66231a319c45f24f5188e3538d951b5235dc177850511790fee03582e3100904d60388cd505de233204bc1351ada025c6b293a11ac21acc35683551aae187c6b28d5b128e188c1f883fa8c4703ac31c8d6f0422019435284550c46161c9664135826a025c7068089113e4c0c6f88de51b0203ac6dc806504d20314386881d0eaa38640388cdd0c6603e46e7826900e2337435986b1035e17741158233046e343446192848c6738646f286331c21227e6dc92f5113d26d6034804f0105227e6c086ad0d660d540448e17088a141444f84551bca03ac0328269018a1c3c406874d1b9e26d413480650d4a0a4498349b59b9e379413480650d4a1a9c5d38c17044608448ff489f9b0202246f280eb00ca09a470b8445018a1c4440087df0a0a4ea47084135812e1acc33286590d5a0d5409a8dc11bd2362c19c82e11a9a0b1c5b84135812e04d4332865905c21ab4359835527421a9435389b5155235e46bd8d911a7a0b1c44f4aa98a42022419c80eb261e0fc45ea8063018a1c44400878b155217742c88dac955337246ef82c71a4926d635286a71a6a4d949be48b78d4a1a9c5d38bad0a0a177471b4713820a33fa0d1c1a30de11b5e03886a50d4e33cc66a8ccd0bba0bbc66145ad80e21ac43568cd71afa37b4078850501b211542a892111bd504d635292dd0269068e1ec8082826b025c09a81a2845303bc21f80c48347375c1778de90d661ab41aa8d8b06721a9c5d841358b5a115404b93a101121acc35686a50d4e0d5409a8dad1b5e35e4177833901d622dc5d68ba707e214140628dc70e1614ac40d852d1a6104d635686b3012e0d542d6845527421a9c03281350a5614b411480f503460bbc55486d700961c4c5568aab178626d41478a389787164469e4aad80d21a943538339175a0fbc5d1848101051b5e03886a50d4e333419c8bad0dae2e9a554c0970b5a019409a93a10d5a1acc1aa84550a5614b411481a305de35f43898aab155226d40cc937f1a8926d635286a713692aae33286590d4a1a9c1f88bad05c24c42554c5911a89068e22a852b0a5a1ab4359835527421a943538dcb1af60ce40758713034626d65d686d787de10b45d141a38112199432c814f03461d044008711018a0fc417093088453019404486b30d621abc35286a704c2062c4da82ef035e2f0c55586d71a0208dc0708aad04520fc496a46d785de2aac35286a7067203ac5548bad046e0fc436b4bc385de1a9c6be8d0902de26b24dac0890d4a372c6838d7b02de038419c81a3136a26bc3a083f125b5079e38880c4826b019435686b3012e0d549d080890d4a1a9c5b381e705de2f0c5f485051b1e0ce40758bad07e2031438888010f1604d46924be98d5a1acc1aa87138cca19643894bc38cca19646f685050e25079e04a86ad0d660d542318dcb1af6079c1fd4b678d661ac435786a704c2062c5b382ef17862aac2828d8f2402346a555c6a7174e2aac19c82371a012f0e3538d7d1a12) (q (ReplayFast.packedGroup 6 0x1d5440e87871fb20ce419043fb82063e1a1cfc2750c3e3a1c81a83fb1fa50d3e1cf840d069e42f48588eb9204a3d44135808b05de039c01f8237045a1d6c3f0870701461b760b79054869f0b1c1a78fd2881b0e7c206839f0112187c85e90b11d723f947a8826b05de018408282372619187e044806504ea187c8758feb05de06bc328c1050c674c7c118461f84ea0194044861f05de06bc1188757101a1c843a68971041e4d54738461f84ea3fa476483fb841e0fea1cfd0cd221241048798ee51ff23dcc0328269011206bc10780e7020a00fc11b822b251e1d5c3aa8587101a207436d86f70e1a006c03b80c5073e1486235913b23164502206d0251d0e40d4796902f00ca09d41078087046e1d2a201c35704610fee073920286af4c64397434f8112019413a82c71fd639c47f48f1b041e039c17781af007e08c43ab880d0dee01ca0dac7e10f19056e35c86c706a1052e1ab86bb069d04d604b86650cb225140ad8403026a052c04b93290d4e0cd43528b8f0346012c0ca91e515ba020c53b840d036a32640f6933524760f846e141b58cc219642d2414b8806251c04b86a702b606d209ac403128e025c353815b066a065499486b30d6219643528663031604d40a583fb13a1052e04b86a7066a06540a5413580e2463c09a440d812e1a9c97483348807056c04b93290d4e0cd406b86a51b9a177431491fa87f74b7c09c84ca836b0cd40ca93290295056e332865902b60b7a0b4c78f0f69056e04b86a7068a4b64198413580e233344a386b30d621a940c58cc502de274205dc81b0e51025e0da8dfb036a37c404b80bb036a068c0b4840d00d20524332865905ba056c35686b306a2024435886af0d4e04d41fd91e902ce032c0c981ff0372097405c818f02724cd21fdc069006a07fa0b4c097081a01a40da81690196020c1fd92fd07be050a1fdc6b10d5e462421b4169812e103403481b501221acc35886a7243e05a4084818f028603c430f43f1810e0384120804701450d7e40687470e9a074c2d781f4859301c411b8cd4836b02ec04b8071036a2b641648d4919ba38346c08de500c604dc04680eb1a5e040409e8e1506be064c1f8921a86bf025c6a48d8101763794706807119ba10340318ad9243e05ac20191891c210b2605d809700e2196433182c919d637a46c5813701d60ce409e83fb1a9a34cc08080630a42362a164c0bb036a2b6435686b306aa025c1648137027a0d7c0c9933487e311149d5435f812e02ec35686b306aa2b64164835f00c6103404886b10d4e487c0b4818f01fe03c431981310e462004388918907e118ce03585ad887203621afc08d01762b6435686b306aa025c69e8d45067216b41af8443242e18cc6a545ad8d4a019c4708d4b0c662f52164c08d00e2335c9518cc9199a018c19c82c9198e04042d6819319e2111490d45ad80e2332403185219ab2487a164c07119aa335c35986af25fa33141308237156d06d605d809700e20b240da8d4919ba38346dc8d811bca103409b808d01d609a46978101027a148490f81931c2e4b2c90d45218d62198c70a8d811b7209a40388cdd00d20b24359865902d6063c0788083080616b4708440381d602343c88535244e1c2a0dac097059202ec03881b519d637046f48d8b1a9a103409b82c701d60ce46998165027a1c74715881b0e76069429a91891c5106d604b80bb0cca196417086ad0d660d540da813d0ca21a5417543f1811a262c0628deb01d636321afcd3d1a8a03ac19c80c50e16206c39d81a5033e3544298816b1aa6064c90f41b58a4205240ad83f1011a4e84164809100e21a9c6698cd72546332466682c706720314385870f1036203439d872102ca331c084936102cd0596080812e817702ec04b81651c1a37c40a4807119ba01ac07b8dcf073a056c0ff85dd006a386497491e882cb02ec03580970d66199432c86ad0d5e06d41a982dd02ca20149a941b5817601ac04b81490cb2198c1af815b03fe00d48f481930dc602ec04b807119d633540da85dd19e50d7e1af80f707390f9e01b839886bf02ec04b807119d606d4679835f01f60e76171829e86bf01c466a85dd088e09c46648063011a33b41af80c50e1a20743aa87ad073a0594119822b003206b41fb8ccf08223034662439d8e2220043c5827105820cdc19141b5811a01ac04886a50d4e18cc97d839d0b0e18b410080d7006a05a20d1c07119b502ee04b80bb1c1a02340a48d490592199432c82e102b606d46e785dd1c324bec70883e708760314387880d0e4237c40388cdd026e4e2209ac4030a4102ee04b86650cb20b8409a92bb0d661ab40d183530176188e07b829e881b013431141a3817603dc09b813d081a068c311c0910d661ac4353933a834701a40d145ad87b21332206c0bb026e05240ad87510dba04dc16480950b5a37046eb840d1c5e36940d7808b23de163447345ad859202345ea86230f46177469c88c3020216b23d1cdad1af6377c6ec8d95058e03b42c6820d1a1d1d4605d813701ee4d2436ec14902b6024435986b10d4e22f40c7816701fe16b46e08d8b1a9a34cc68a82c702e6266a2d6c2c9011a2f5431180c50e1e2034390812f058e36b42ee8dc888070fbc6a385ad170904d604b86650cb20b8405d80f700d21acc35686af026a100c1a9829704c64bf402581430c3f) (ReplayFast.packedGroup 6 0x29e04380a6845f022c117422b811608aa0aac08902a9056604481588753019c1d443a780ce0e9a051c08701450fde04683f6874b019c1d243ad80ce0eb21d5c0670755055e044815683f701940fd41f580ca07d20fcc06503f104ce031813287eb02341fa43f9811a0fe2052c087014902a604380a88ffb11cc8b142bd8cea0af215dc67505750afe33a82be896319cc25844af8ce612ba256c67309590ae633a82b88463022c11842f38d460bca287c6a10a1d142e350850a85ef1a8c17b42f58d460bd2255c673095508b6045822c8e5f19dc39747f9902a202a3bcc8150ef11fbe40a87ee8fdb208c3f6473390461cca36dc80d0db51fa640687f88f9f20343e74747901a1d1a38dc80d0e35158e40d85628f57206c99646d390361b4a3cdc81b0f551e663cd87988f0b1e6c3c247738f361dca3b0c79b0ec11ce63cd87388fcf1fa43f347dd8fd21f723e4c7e90f911ee63f487b88e6f1fa439b4363900e0d8a3fdc8070ff91ede40387b68fe3201c3f8464d905a19323f1c82d0ff51e3e3c787e28fa71e3c3e947bf8f1e1efa3e8c8010fa11d0640087408e8b20743a246ab90561aaa404c8290d551fb641086aa8f3b209c35546df904a1aaa326c8090c99158e3f6856286c71e741b1401b8dbe006a36dc6db00351b4e369801a8f1b0394030878c92e30184073820f008205b43c6461d80ca18724a3c105025f018c09749458cea4c12473c677233910160498404817b023c05e40b9811e02e22c2c6790b0907fe03581fe880f024c203440b8126102a2f4c6a50bd1080e0358202840301ac100420580d6081217fc6a705fd1a5633b8694897319ec25c45ed8d4a17b21dcc06d077102de04780b6816b023c05a45eb8d4a17aa2f7c6a50bdd179e35285e6810701a404146978cee1a5a34dc6770d351a6633b8698860b1a9c18242fd8d4e0bf2470c09122d5058e048816282c302440b041678122059a09ac3e50269233603892a89197013c8cb48c380e233ca45ec07119dd22de0388cec914301c4675489f80e2338a44ec07119ad20160388cd48fc301c466947df80e2333a3dac07119991ebe0388cc88f5b01c466347a380e233123a9c07119951d2603485ac8e5346fc1154239841e03ac0d7808904d20194081816d00824a7c379881b0da61ca43a4875300361dec0aa925512e208ac2af849905e21a0c11c47918c1a1b223c6d35f00e51e2e11981d88def1d5c40686f7030d1e1e0458f511f5608dc0818171045a0d5c0a9477b8112040c0b681528ec714d41e588a08ebf15cc01d475b885a122a3aac76f0ea3201c3af474d8262067a0c3c0e7253d06160c386c703091d2e308825c8e5f13c48d2435f80ca0d7c3ab472b8e5605bc0b68f0c8e573cf40b88f9e8e47022c17782310eb61f843838403000a028a319c26b01d60ce4149440381160bbc20181528263022c3a0873d100220743ac872b279103160628131219a442482090f31ff209a404481af20e203ac3198f73046e05bc115875b0fc21c1c05180450e433efc388c137223d18ce8208105011218cc02580f1011e08cc11a80b9214219464da838103b518ce0d7826900ca4c9a098c131206a42f48758feb01120bbc082806504ea06bc1638632826304c43888651205e3fa47ad80e120ba0ce40b7870f881a4d140cf465184d6022c0d786511fa63c6c17780e1046e08c43ad87e10e0e1cc47ec816f014600140a94651835e022c13582c70ca23cb411b822b0e1e1d5a38ec7570e272034390840c8ca30b1c0d7808b00ca09ac17786508e2309ac85890251fca3d4404582ef020a08dc116875b0fc21cc436e81528c3f112486e83d921a504c6098861f205e3fa4078826b081a1c7440d873b0ec641740758339033e05ac942823304220a4a30fc61f1fa61c44075900a8e230b1c0d7826b20160ce4388870f901a1c3c81c4711811603c439f8757033e08ac0b5823325091c3e032872102ca1c3609b8f928c3f06bc045806504d60bbc11887570eaa203440e87210e9a1cf43c3861f01d63f641638971051e349230fc40d1fe23f6419c819f02da04dc7c3440d80ca1c4a098d025026203ac82a434f820a0c86031932482633f94082806321620bbc078826b026205ac20641319fca0414177808b02a61cac40e873d1b264152062c34f06424334884904121e63b947fc810501ce06bc044820f04d20194062813120e1031630f8fbf00a6039c0d78089041e09a4032816b20e21c2c03d80c501ea0f348a0470b820a1bcc371c81b0e3a4eb2062c0e700f60eec371822b0eaa2074386873d018a068421c852d08d2123c8a046e381ce01ec0478233017210b48a0822907820f2c8a2913b097e450a30fc1050a43039c032923f253d04c6098928f0456161c3ab8755101a207437b870d00f603141d085208263039c107826900ca023c11982352142015405a80f5228208a48a28d9f101a1c3c062843d227612fc09891430e3a0f2c40d877a873f0e240964229845214cc385881b0e760a2c0d24321869e0c8485e90b11d7240947f2808b05de04141cf815320aa05b47d5924300a6022c1358231045a06a40d6823303b2421a206d3250116023c118822d035a08cc9489086873f0bbc045826b0e5e20043ac8231045a06a40d68233249e421a190c275073e0b1c7e98feb1fd2022417781af0462))) (q (ReplayFast.packedGroup 6 0x22c6638233016a05ac67381e30b0e44bc1149133051a11741ea8d0299cf01940d78cc704ce10e40a183df19ce1cfc962928b0b0e340c1464ce781d60a2c0cf4cc781d6099c045822b251a4d9c7db816d01d6099c11587590e8244bc236c46d03410d1e684800b018a331c0298347019603c473881051a3239c46868233046a3aa419a8333060e29de8e181d8868f03140058d09198e014c07581af00ca099c09b813b1de229dc7778d191ce2041467388a100a606bc1338d0d046602d405c816b0302060c21883469a1b06bc133832094ef023c0458d0d0a6a4c5c3d5937b0e7608ac0d0823314ed343621c843f087a3bcc773819500da0362663c1af04ce331c0788e5f02da040c6868d1a998f03ac0d782671a3e397c68c816d02060d5c1af82ed1d52015468a822b046602d405c851b03120c3c68c8267035e397c081816d198e0d5a38dc1a10e7e1c6c96286db2516157c6794d158eb21d0468a819e9a3f023c07581af04ce012c6788d1f045608c4119823505da02e43288fe1248220b268fc0eb00ca099c04587570eb24a3493992590e824d9c21c8d1f02da040c0d081550a3e34840ca92b72001348603480d89a3f33f47c34d1d9a3a05b408181a102aa147c2d6819522b214d48ad4d1d88723f1c21f8fc9032a036268dc0cb066a3466160882d1ce1345619b832e9a13002c108825e8e5300ac0ec425f801606bc133808b018a0c5412f80e71a12361c6c48f3d046e08ac394937b0e0e471c4064d0f835e48f496981f304620b0467f4ce381ce06bc133880b04561d5c2dc8ce29a13097c0058d0920ce3404827805501ce099c7ec8105027641f468782331a3203d468a907a9a333f6405c8d15085a41ea68ac10507962d8403d4d0f835e0c821a3c6c9068e3436176835782a60d5c1184d0984be340482780551b12361c00581af00ca099c04580c51f3e040c0c380410de61bd491e92d30da61c640f9928b045608c42af82c10d0608cc1788cf305da05ac56580b49a0f46a40f04d0588be340e1b283b899e70474679811e9a03039c133823519a51bde0d7806504ce022c37b82351f4a36846d18103030e010437986f5247a4b4c369871903e64a2c118855f023a047c34182f119e7251424b87478c9a1da237bc0e7035e099c669822b0dee3e92146c58f2249097e12f80ef01b6002c74b907b0e8e413c679828d101533ce2c78cf28e8f06bc133823504561d5c8339273026e3e7c3a38fd899af08cc66b4cff85da0cb2522c43101711d1e08192b684bf002c0d782670e8e3cf474b823704564dec3838a451e7a1cac12f8f9e99fb041495b4cc588be036212fc0450145096e12f86c504b51d1e3a38e97148b04dc83347478016031474b81af19e2012c0788f9f1b12361c0478267062a1d1c8278cc525ce02e428d81890d8a33fc67e928d148a08aa67fccff148b0a2c52281bd83b206f42f64cff80d206bc0328267011608ac2d692d4998b0c546c38d891f3e1d1c82781af01e201a4047806504ce022c119822b251a4dec6628cfd80ca022c0ca936720fe10fc224907b19e741d41ec89b4998b16b498b4747835e099c11a8049198a1d1c115435f835e099c11a835f045533c602580f101160cdc394823325ce02e428d830f031133be8d892b699db0bb4920435f835e099c024835e8c3f46b42be400b818a4154005861e97d304146d5400b97d2002c86147498146001c115400b8e9204dc0054ceb820a1c0c37f870524e602ec3a0812f02a6067c160878785da0cdc196400b84ce03ac7a8823702de332c0458fab0f0e040c02280a30e061bfc382871b01764b4c3a0811f023a055411581a1092a251400587690f56305e3ea851f0a11187e82a80c50c3e3ae460b90c299c74af403d4cdd82da01043c64c1781d6305c7d58fe50276437c371c6e30de60f3c03d46e3820a1b8a66dc0f519af10b405c4cd586ca0e5a1a3c347065d334e0d6804304564ecc0394c1781d605b402080730f1a1bcc19b887b0176305c3bd8cc785da0cba30fd05501d6099c04580c5198e3d4411b816f218604dc7f28fab030a018c02288370146187c37f870501f202043d5874121ba2564667c4690341333630582609997011c0d68cc981464cac1154cc7a0aa1d2604780f10c3f03ac133808b1fca018c0828749210e26d430f921a8e93099c11a81ad06430c84115461f8e920654870843f0c3d33160458235035a1ca2661c171014633063818c99a4e64ada60bc2c1128e3f923a3c7570e8e074c2fd8bef8d561e6419e4be984363ae25eac36b17870da43364b8f80e647e44a34b6780e62d863798b5d90f64ada56cc7750ed12ab60b8898a8a6f20243f3853695571ee44044aa9892a12aa53bc16b0169267e34782e09317040c201482d8c3a1d3c8d88946905701ac6d3422981de08a23b1c0610ec51ca613387288e4709c439143f3810e0fca0f1c06503c520a606f9288904f02349d846d580ce1b52201c27108052096045934c8b2309d42c84823888a3802410c08726b1207633b91a4903719dc8dc46e780da1b9a40ac43d275d2036043939a901709bc94748078d464ab2400c05903b101de030807680e70184039407980c201e203ac06100e901ee030807a8bc31a7c2f045df8d3e177a286c6a10a19142635085088afb19c42be41538112054a0f9c06503e5) (q (ReplayFast.packedGroup 6 0x4dec027878b0459002e000902521624154861800b0e164332194c32901b11d6e0ca861a8e5706548d1471b8c5618a438bc56d0bd91c3629a847a8e170d1407b82970466023c0258c0d026e04f40419087035a1c2c07683dd21b91c2e7f280631f5605b408190df01ee01a40448d2121c2065430d91a321c609cc663822a80170bbc138804b026e3eac081816d06ae06a40d6908704a20762000c0010016441237bc05d07251b8e0d080a50b5b4a6c39e400b8002002c877446d807e05bc3c6446588c218aa146c5670bd903162b685a8807b48140fc400b800240e400581af04d200f411b822b26f61c1c3ac874101c2022c03280011a1205bc0d09317059602a42968439081e119c76e912f01f20f74244403d800240e40008f6b1a12002c000803d1dba03147f84239879614d403d8229a57e0682062c0c501ea18e489740c5841e0314029823922621d6c10780eb011609a4032912f12e21c2c114807b22660f0425f91248473083c08280c500a603ac686823301721c2c03d83cb085a44ba062cdf51bf208e47db403d80023fc4146800100163424134803d020a0314075808b00ca04e48988d212266486c0ca80f100d2023c2d6428d81e2002c0008211051900f6005800102d64b9c1198ff104d206bc1a7822a8003031401e8001217a40d48758f6520c6037c2328ed3007e3fac082821316cd11ae06f86f90e8246140cf4465826e3d9485e826f206a418c0b780df068e3ec402290bd04de06bc081835705e20c5438b887b256e3faa1a3c23b19950b2e01f80dd199108860b88103007e03740d7808904de019403986f30dea48f496986d30e321874945822b04621a0c2af823b05e233ca000c03d018a002c134822101d600048178f2d035e08dc1158757257a33b4134902f1e5a06bc38680eb02e60114678400180020b2c7ad803f02de374c6ea820f01d61e3403986f30dea02ec94d80a3048a1aac3c28fe9020a2bac8b28152859709a40d78347007e0b2a1a3cd111a2608e4786813b1efe03ac10786e31e3500060008fe900023d6c7648347008a04dc7d64347842204140008f5b02de3b2404480eb04d2019409b813d030a43fc41b8d21220206541a3909106be26d44ac80f919d643f4052853508ca346a1afc08901020f7487e85350dee346a1a3c1c50482096c4a7400184220002162c517097100060d7826900ca00041628e7123e204dc1af80451e350b1600081af04d20b2c78d4001835e09a4162834723e200021a3c10501d6393411b816f04560d5c1768346800304dc0d7808901d609a4032872b030a0d7c0228f7d027a3dfc29a800103423ddc39d83d50f5611ac4ac435f8e5602240758f0d1f8e08dc1158759251a1d042369366858b06bc13482cb1c9a04dc8f882c4859703ac0b78cf0858b20b416582c5020a06bc04480eb04d2019439583570d4633c46888f7d1e1a0d7c09e8f7f0a6a1c6a678c23719910886110900a99db3a1c671c20f0ec700fc03942219a124172005d025001642c201ecced044242f481a90eb1da6418c3b19113042600f266bc3950072077a5aecb5d0e2f1c5c39d811d033e202e15c876b0f260cea01ec0e5011200f47f5810516cd00f607a826f035e019401e842d017208cc115880b0eae4a342c392bd26ce462c03d83a122151d8e07287631fd52d8629a81a08ec7084c3b1432184660c823bcd1a903bd1d8e0828b6700823ec45ae86f300f60f2c09d911484bf4adc90281fa844333b4062825f216240bc764806504d2083c07387791f5a3fa4082905d15d60b043b190fd1fd2039c1078b6100a601ec1dd83cf078e43fc11090f48f032d8494b4763a05e022404787810dee10f421f80cb21ea440419983370ec612fc87f47818f561bcc1e6807a8ef340bc08185211fd11bde68c843d00da43d212fcd1d0422097a217c0f5030610bc05b43478eae345493982c1128d097e3c080f51a3a33b4062831504be0d1c74387791f26014c3ad43478f02097c68e83470dee014c07a875b99ae03ac07a81af00ca099c045822b0eae4a3495e936700f610e41dd875a8def1bdc02a80f519ae338a3c0cd1d04221e046784d25a556207a680c36507252fa601c83948f03097c68e83470f0204ec5f486391ffd2fa60758d2501d61b8c8ab497181d606bc03282670456349c3ab8be91ffd1e0603281af01d61e046938d011f0e0a2c4b84d0181d634923c0ce251c4e08e47e3425f84be402a3bcc1af04ce01040c38d010de61bd480c923d25a61c6402a81f3251608ac11886830466201c15480b505ea05ac3c0811d0ef204041674d2784ce022c1158757251a4af49b3846b00f506f630481bc8def340437b816d1f4934961e6870b00f5348e1ee80829a4314c40d08d1fa68a4ada676d1f119d93476005902499db03c4034808f018a33b485e903521d6444c032826f0112347c09b813d20c63ec488a80ed1a39347e21f85ad032a445a676c0f100d2023c0628ced216240bc87e806504d202240778d19026e04f482e8fad21fe34760b685351a371eac9124d19887e16b40ca910099db33b4678c639208d33b6037800b04220d1a663c759251a49643a08d1d26cd0a360258d0901d6002c0d780c519e20a3466b8cc699cf15042474cc7835e099c11587570eb24b1492c8fb703e633b43bd428d835e03ac025806504ce) (ReplayFast.packedGroup 6 0x375413d835f1eb600fc03986f525360d5c05180a50c0a11ac82e435f9fd204141a28c0d0f024242110c1070016060c109822086af05bc82e4221a1e609d49e58fe8843f06ac94b887d03e5060e083902f00160004764818321de03dc1a28137043e0a5c7f48fad1eb608cc08280451985087e09b8fad01ee41740b68fe9020a01a4032808f0096020c09e90ff06be348413b91010e56440a0c1c10721e60004764800b21de03dc14f902f026e3eb40c18f5b02e20cdc82e870f1fd1060e09b8fad01ee012c0418fe9027a417420690ff02da21ec1ee873b16c243f2083c00b0002041c0c1821f04423cb41098356874303ec14f4357807e01cc3799039035e09bc969822b04660d149048d0e8443087c110820b203240e41a28c0c8443087c81c80f3068a303480c826f2726334a10fc213043e06bc13783570456088411883150d4609ec7b5906708da08fc6fa9184844306bc1378357045608cc11882ed068a0a5c0658d0f065a1bcc1608073105a00fc78d421f84421be43a0821f04164d4419b8345213e419c9b087fe843f09bc11086f3035e4b4c115823304621a8c37c87410742419c1d18fb71bea087a1d1c0f300a602d40b5938087430884379826f035e4b4c115823301e60d1414b422181e64a5c9a883452692427a0c1c1070306002c820821304410d8e1a586c8844309bc9e58fd28307041c0058001030603cc07d83631ee641c48a08213044108e69ab80a48443447c0b78e0b1c0e088411c8fbf0276450a1b1c26f035e022c03282ef04621d5c3ac928d257a49cc92c874126ce10341b1870b000a01d47ec8ccf1ffd0d8e78d816f1fb1060e083800b0426041c005818300010d5e137808b00ca1d5c94692bd258a4d9c039807b251610e401f83bb0742161c6818f7685e318242f642cba3ae0cea10fc26f035e022c0328103008205b403983570de61bd437c82f1017648f436987190e82055430e928b0abe068424c868316ce33ca0c1c26f035e060c7fc82ef12e208c40b58757257a4a5c0398fe1007e087a0c1c26f035e09ec90182c71c0e382c83881831ee600fc0b78073059608fc235418384de480c16381050f02428458d833704de06bc0c18ff905de25c4118816b0eae4af47ec929708da3f8410fc7ff1e35060e19b826f24060b1c88f834d069641c466e8fbf08da3dcc0c1823304a2334c85041839c1201c402980b50172060c21a86c8820f002c0008107043e3a1c07b829f068a40e210fc21f019603dc0798e4d1d2e05bc738826f035e04141ab82ed06620d1476e413182620a5a1a3c87b2449087e9b78ff104de06bc032821f26ee08aa10fc1052649055e198833306161cc2098c2330455041e005826f035e022c0328001020e03dc07980fb1d0e3b9474b8e4d1dde0bbc0b7813106ae08c43c581a1000a4a3437f936708ce0292083c00b0002041c8208e871fa6087c796900b1ad635a413781af0116019416381571f2601140b9816502021c7c39291b100364a6c38c928d240e079c3a4811f03f608fc24b855f07460d8c3ce421f9fa6087c80c804b04a2194405c421f858e0d1c0b5821f04de06bc03281650092040438f87250e324a34903811d0456072430e434784de06bc973823304561d5c9398fd300ca0b1c0b2821f9f26055e09b9038820f002c13781af01160194000821f069e0d1c6728ce91dca3a5c17784030e4604c41188107047e06843ac928d24b24d9c40f8c1702ad0d1e13d86e104de0d1c0d78ff9020a0d5c17887111ff204148388fbf008a2d72370c1af155a26a43a6434f84de06bc0b782a1a0e20bbc118875724e610347ec421f8016087c390800b0dc2002c000878d0e221e347fc826f035e447c025834f045608cc97380b90a3606241a582a08f1b06bc20189a902061d367c381371fe11c8677289a91ce11b867b989a91e35087e000800b04de06bc36e826f035e087c14f81af04de05ac973823304561d649ce83370dc241c40b687208dc309bc37046dd9dca0bbc118875724e61034738421f9ee60bbc118871d1e35002e0008dbd204a36fc858800b1d721e347a8803f01ba1d3436e90551996331c14f80fb21ba0f3403a88210de61be411f821f01761d040a981570342041c299917c998f0004812800b1d721e347a890550dba037401f80610112331c07d90dd079a01d437986f50df21eac94d8741014a119c0d04cc78002331c3a64ccb868a430a664c0fb09151d360058eb90f1a3d4406e803f2162409400090cd04e20bbc664878b0dfe1bcc051807504660f3486e80fb20aa1d3419b8296999340943c686dd1ea11e3600080f30f1a331e9b790c28f1b331c8589025219a1e3481290b120aa43341388cc700163ae407282ef0e9a0cdc09881a10f161bcc00080f3011201d46648b1b210d33261dd852d00c206b4118928d26ce10e4234848f21b9331e00080f321864dbc00080f302d6409482a816d1f56014c05a823300163ae43ff9087216206b48668271104a1d5c9398cc7020a3f92663d3ad1fc92d9e03087ab19a6147c11e917c936b145c36449718f161bcc039878d800a001c201478b85de09c405d92d30e160054118470b85de054a005d0250002002c38590c28e630aac8de470b9ea203dc858870b26de4332385c70b026e3eaa385c171020609c41778aad02a606a40d68731210e)))) (q (q (ReplayFast.packedGroup 6 0x24411d82351e4937c61118d249b97372c6f8816f02e23e626f8cdcb011e3c0c0b68f349bd7033c0498335012d20de2e788369b7b138c2aa4917922e2142556c66f09ae202436f87c91559362604985f90c0636f247dc30f01a2033c013808f012236840c28711022a04a444593150ee21dcc3e48d8911f623dc6f388f89b131a8c3378dea91171a8c33788931116223444786051b1137be1f785de9bdb42347ee82c7210137ae30286aa9bd30fbc2844de7892a12b26f2c4ad092a22a26f1cf811df205bc7c14ddf84460fbc8798fe9058e42c26eec4ad0576376e3b987ca9bb3023c0488f1f202208dc8094dd7803e375601881d89abb35741638f811f9a05cc78b4dd38b8e21c26e8c51d0a15373e14f825a923b053c48e4d5d811e02448018f8b02e63c82692c6a301220bdc6ae8d249b9b0ba46c84dcb811e0244791900502e63e326e4c2611b8f031c14f4651888619426e2c5650cd9370e00f8dc18062077a376c79d0dda18ea6dfc0930be617f42fd8dbd92020d5c47e4917829e245a44ac6a30fd921de43b85f9112935c63518d709aff023c0488d7d9afa35fa377c6810ddd35f66be8f9b02e23ce26bfcd7f200d367618a8d9c8ddf0b3c34986ef103136ee017801f025936e640b84a09b53024c2fc86031b5222ba6d7c48f086d36b615391d09b5700fc03a9357101936a61ab88ac95b31a0415482bb15b20b3a6d3c2a90cde1a8c26b91d1111923ee47d84d711ed369648484d71245368e45384d71155368604780911b3f14540c54d9d812240ec87882ef2245365624a93151b271dc43e484ae9b231a1c34c4d8f82e605b47974d8d8466362e063829a9b13135c24a8b1b96361b7a6c3cce9095536163438d8189ea1b3434c4d7f9f1e05cc7944d7d82da05bc7844d7b82e23d026bccfbb207605c47b74d77a3f204ba6bac057017135ce33a876b0fda091c15f4d718bf2088c40f92ab05e535be0dc82009adb342418880b69ad7023422287aa9ad309d493f4d6781c203ac71e4d658a5e148a409c45109151e563c987950ed6204c8b34d63892a142a6b0c55b0af9357e04891bc9ab719bc6acd3430941355e145918488d711ac1d24d5580da13226a9c43d078205460a883aa9aa3099c1348f4a9a9f167c101400d888e177413980e30822029437f879b07ee00343904d4d81d210ec6a14d4b8c1217a26a4d1871e19351e29684dc9a8b04040828efa9a87018c90d4d41a7664c7269fc237193306bc98e472d99321cb40a94d3d80ba00ea69dc56f0d1a19b269cc0cd0c5134de14a830d0c2202bc1304d3584ce06b411a822a8737115c1cd4d33a4ea04ca698c31505f934be27184eb072534ae07980b89a4f472c3ca4d23864e348615582fc9a3b146c059818e9a33346450985c7169934662e785c3141d34561ac875b0aa9344e2808d118a2a153a687c6cd0d913436084816087370db41dc4391872200941cd4d0981ea02e2679c057084e33c61b3839299db1a5432d858499d70a943b982b899d31f244044ce5893a138c25c4cdd8bfa1b7a669c68f09a1333e333858500ba0da41c94ccb893a12e2663c57500750b7634782dc9987159c2f34c178e6e2022606c68f09d2132a5b3c56b00752d763e488170d252c6e3e284ac955b204c256863f0d2529162b58569007526a6320869293170c24364497189c6153a416c12909711e9e3fd879c8f1b1aac31e86928f17207c15392ab05ed1e063db87da8ebf0a9c17b474da6861a4a0bbc19b02ed1d2624a850e8e4701943d39277240e49fc00881f48e43023422387aa8e2700840ec47118a36472418780d9011e062a370c057016d0c9617783248dbb01640ef46d3a5361e82328c35d078e16b61d3815182a201da2bbc063104646cc097455f808a018c06f854d02ca154e43d86fe8a9b05cc05144998ada179a24bc26b06724c5c0da831e88db14540c7446b82a201d2233c04b016d10d6066862b085f15b4314440d89fe100e2a986b90a990fee05185ad03410e8e163812e86af181c14642a18aea1d7a098c5950b3619b2083c5770cd9002e045827124590006083800100163b24072905c8017000408380db20ba037c0768f5b21fa012c6914001820e04c4072900b020e04c407480e500020d5c083813101ca002c0d780bf05410d5e83d906706430d141d0422197aa0e4a0c1c451077104c608381311d0e402c07691f1208d04c6083800b0002060c1108131074604dc1ab413184420c8476e8e71020a0d140d781308643036c05f813720ce03b4897813700a610bc1a783fb035e3fc4082832087f70d0c1a48dfb1bee1b221a7c257148908861a782208747393406f8e96844308841abcf6b01be419a1a7c34f1cbe3b7408181af068a39c4098cc99017e036c3ab813086430c8414b434f81b6012c1109067010603b40a183e1225d08861a292a0830708840c1800b020e02fc1d18137223e26a47f842218016041c0c18221017e0d3c0b58356844302fc09b83a28307002c0d78107017e060c11083fb20e203b48f8914087f706bc4d483fb08050886772898b1cbd060e0d7818305de08c43ab9273081a08821abc1af06ae0e8e0d786dc86af3dac973823304561d5c88f87131fe108867ec816d1f0d060e7df816d20e1041e0058001020e060c110835721dd0d7e24a850886af084c18a902f1ba6) (q (ReplayFast.packedGroup 6 0x1b540fa4d7f85560c2417f4d7984ee07d26b8d1af077134962138d2386ce1012678d1e103fd2ab61859180955714140ac437189460dc4336492384de07ea48fc0f1010524760bf8d0c922f13ac2a58d5522d924563fd87da92230c1c691490980d6080401880d8920f1a9c18386c89207181420a4901893a1a3c33648fd8d9e46da47dc63f0c8237722a8c5150aa123e635286250b8123de0c5818900a602e2477c58500ba33c2476c5670bd123ae30280a1115f1e743db841a8ffb2aac3fe48ad8c2a15742ef48ab862218440598260914b0ddc1c3803a87cf00841f348a380ae02f238bc0930e2d223e0e288778cea23ea42ed0ab21861774865415b90ca056c42e8d8110ee222e49d85bb10e121760ad885d10ef173c2db886c90bb056c42e868710e121762e885bb127623b4428c6cd0e5d056e0ad8685129a20f62e78874906f15941d985a882b7056c3518001061a024c04788370cde170c2e7886b06ae183c437826310ba17cc0e288fa906f21946c0815b0d4600041868093011e22c443882a90b8e24b41ab860f1282098c44b85f30e230714283c6750dbe472c15c431d8d9a478a000c00102b7056c6fc42478d0e1a5a000c00102b625320dec6830aba45e20c6c0930bd60344049871a830b00c40ff415b90ca361204cc4ed1b2100064328d7f01320614000883d1152053c049808f003e02448168f270446028411d88af114a06f480a400190ca35fc04c81850d0200040ad818d0bfe223c33786a30d561fb43b98811262a1a4c08a823f89a6050a0c6c66f011e00c4048814f05521a8c8168f271f9e08fc355878505ea0b1c0ff901e82b7212c424815b10ca024c0c688430b8621341ab824710a1063630685c31099056e288883b0e220aa4340866f0d461aac3f687731022251415d888b0d26071408a884d09a612e43338584800335fc04c8865030a20dc00082230bf20aa40478d251eae05bc82c40019afe026433786a3012600044918357123e180c35587731116224a000c9491afe0264432818502b620dc0c680010d8a1b3c43280cf066a0d4a0c6c09306ae023c019801f0c12369a0adc8651afe02640c2809310ee144c18e822302b621240c6884282b70aa433782230bf21a8c6b886ab1a4a0c543b0815b1bb10c766bf809910ca061443b85130d860aa4340866f0d4600040498711108e212442884950bda155c8bc400185521a8c04780910002240448b831c80031a043378093011e00c404883570bda155c2b682030002228c30280a122f23c9c28385c31229228e6c488f722f2125447c48778d860aa4340866f0d46024c4258905122612540a7887712460d5c2f6891f0aae180c8bc4877855217e46f841859b4222ac43b8184848f088c0c6c3ef21dd02666bf808f0122026412388a3061e0632451c09910b1222e0e789448e23024c2fc860310a20d5c42642479146091c2968184848f219445186810cde1a8c047884709ae20ec34988110ed61fb44a28247047a3d5a0c2c2a90cde1a8c06880cf004e023c04881850e22045444582bb0ee61aac453c6051b11228e296866f0d46023c0488da9107a21dc6d188a710121f240c281151bc921de1878dfc813335fc33786a310ca21dc04c8da9114e1aac39c88a9029e228c047809109d23cc481880a1046e08ec452903720360dfc46581469147134c26d88a306fe22940508179022a050a04cc877122221946bf8877013214b406880cf0126127429584e90996467c345862b0bdd026633786a30132180c3558785055205ac29688eb11de245c17a84e91b3a136c45648ef8c060aa4111891d1a4923ae3018909044634940a7890282b7056c050827b04950266340852d0cde1a8c049808f010a02442ff88090fda1f9c408869309b602644568357120e23ac48a837f029e23f418ec0a11e4d026615482231ae240b47f38f5721de0c7404c816f24be10ec2228538915b05ac04780911b4a23bc48b837f1bee3c9a43bcd7f0cde1a8c43284d710ee22b43408693102217fc3f648ad89ae023c0488da9115a2ab408a8d790b9213cc451487789ae36ec3e484a702d61a8c047802f003e21dc08c812d095a18fc3498f071ae6204243bc4d7116a024c1ab866f0d46128440888770fd936ee33786a3102e20242508da89a3f13cc26548699a3e0692432cdeb05d225344328e0110d235fa6d3c43709020e5a6bfc5cf10b5220e04988829abb0aec3b988190d25220e30085f710fe0d5c4414869916a21a42e785c310d522360ef826290d3382401881ff068a0d34186808f012219e430782630d92071443481851aba20da434c6a30cde04544348dbb0a2e36fc2e786df1bea2172434c68101a2033c01380911b4237f43888dbf111a369c2e78868911b1a4c408876b0f8625144468de7111d35766e58d7f05de3572704c30d1c0f023c130825b0c1e370a702c7f10edd38061748df99bf225326ffc2a505752196174894d10ca37e26fec08f0122063628c8129031936861878da09bf71a2c4634df98b9e217a672c51119c937de05089009beb472c4a24d5d811e02446ae8d7e9b1b08ec11a8f6291f746ac4a2486585d2253447d8d8d106e053c2e788649be71c6c2f54dd99086053c47c4d8d8466007c0188df51b1a37cc0ec8dd89beb08cc063808f01223c8c6eb901104820a6c8154df3811e) (ReplayFast.packedGroup 6 0x6ce0d9805f0a461c520f4c06d03d238c42a2813b0a7d0a7603686670cb613420f4c5450a7e074c1dd8e250276151c0368069113e389c2a185490d9200b400e8f9d27ba01a40368e5d1f0a03940358fa90a5a034c02f840f083a10b47e08f0b011a111401f81e91f220a7490a816b0dc50a76034806d1cba03947c2806b1f52032402f82ed060e0c2417c829d1f7a3ebc163849683d303940f447078ee60afa2a2c545077614fc378c4ef1b21151603485450de20f1c76f46f183a61514034853f07823a4c29984ef1251148e3c785228a8b01b4893806900da0f3476d41e9820a07a229fc1d30a3a355229ec7ab1a861bcc0028072873f06bc0f141d3873e0f1c7068e3d0a7a0e7c2a281d307761bc20e9ce0d1c7a14f41cf87070a8a01c41dd80d300da01ac29f882922523ff486b90791c3e039410985430d92074c887826915d64f2c160913f06820cca0e9c06d00560d2c40090a9008601b403590d70426032403986f30dea48f43a2829d035608cc0e990f90b6620c6137928a9003093c4004829879e0e7a2a1c0d50192150a10fc20b043d1c1e2a283bb00da45541e591511062153a2a2c06d0d9e1c1c41488350a8a0e84888483580da36ec88683cb221d20a636783c1078a20a42a28dbb223120a66f2915c8e0f0f1c036806b0e0e43642a28df88e0f083c439439f8a7a01b4034839f07911bc62aa802d003a12dc2898392873f14f4034814707760354064839f091516ae742830902c10e7e71e8e0d0a7a355437883bb0856389c8c885ab0052007401588010dba0c441cf45ab8b56383471e853d1aaa103c20e842d08560eec7138707019220a414f806d00d23542414ce0d1c7a14f46aa840f083a10b421583bb1c4e1bc48c880d30052007441a830b025a058c414483584f616ac7068e3d0a7a3554207841d085a10ac1dd8e270e0e1bc48c880d3123a221c414c06b00d2017c094883507863af474d8ef11ca23aac7448269011a110c414483580da01ac0348eb71d2a392c7538e85041205bc41a47078de2359c71587068de301b43784e2b8a7e00ac47e88009acf01b4034882f23220d2c6a8ced107863b5a417c0691cb62272383c33704f61c1c18682648e0f38ac0348d6700da017c4178d511c661c1c7538e8d1d52069422192208e0f01ac0348047014e1c1438387410ece0a4c10481a51d1d38ce035806904d2099c7574d5180d2359c036806b00be392c71f8e4d1c823544104844323fd38ae03488e51c7e08d47214e218be646aa472c23704823a7a443c069005200740968311110e23947228ea119b308ec76048e585162392418c02d003a10a425b83928a8710ac245453d9c7a38340348e330a7a15042a1453d9c663834034853d0a8704ec770453d9c1a38f47198e47077601ac034853d0a8638ac09d84f903463acc7358cd91d2639643648e211d020414418826f1d8520c603483bb005a00741c9840f106203b4735843d1a8507960f288049cc3032414d4e5b81aa01ac034802d278a04d609a88a09c5738cc0348e2b1c19391e7198e471c1938ce71e8e0d00da38cc2a0813b079a0f1c8934e59805a00741cb860d072538ce719813b20d938ce0368e33027644aa719c3bb078239642a3854909c60394038806b00be00b400e8397072619e4306840f083a10b4364813b1c4240f48648ff722663dc40828e329cb304ec89b4e4780da01a409d8eda9c7b16ac4944e3b90221dac6ff4e37858e44f26fcc06d00d6435c6fc90d49c6b0f341e7914e9c633f0c0368069079a3972706ce0d00da01a472e8e31079a3f0a718c06d1c1a3f147188e249c1b0f1c7064e33888607a60b781e89c6301a42a081409c1b01a41dd80d501921934706890b891e3982326c06909de05020d9c06900d6395c064827504d2396c9b78e58836306cc0d8864c8b5701a429684770b56242c7128e609c5f1e9493b91b124fe003c95b490b8a5a16ac23b83bb01aa032403680691216123c774490b8b560eec06a80c9091e242a716c5650b0920a602388289273199c32d84cc921711dc6ee80d500d601a475d8e2d1dea136c48589390b2618ac77b4e2d80d211dc715c13b1dbd38a613a93ca9217136c26a890b1c471a2c6f845ab8b56388c23b83bb01aa032403683c7079e04ec247914e8b570f1c23b83bb01aa03240368e288b4f16ac32d85a69c53123c7e14e27805a007433d8679072d388e23b83bb078e388a712c3bb1b21388e06a80c900da123c8934e21805200740bf812c83d3021c01f80a50e061bfc95e92730f5601cc0f4812e9c3b387480481711e7538760b9816d1e55386e12a82969c330c2c1984e1790221dac15c4e15839a2512708ce111c7a05c473b4e1182e605b471d483180d2021c04688311c8e109c76e4e0d80da01a41df8e5c8b5b006400385ac9c1701b403483bf1d293826379923507491b4e36980a485cb1a241728d809c0b183c364480b854a202a700c76b0f2637f6148833e9bf301b40358069077a0f2c75b47478e8e0ae26fbce05057137d63438df180da12742664de58742446a217c5a9085e16aa6eec4f51aaa0354069852a9a3b0c4468e4dd98ed60aea6dfc1011a8536ee064829e9b53376c98a4da7841e082c84a4da580320eb26d1c06d00d636762b285a89b230354064848e8f3f1be43d283c10f3d36268fc81328dab))) (q (ReplayFast.packedGroup 6 0x20fe02f883e9c3b376c15f4e1b833605d2706d3152335382e2568df98c960aea3c5c6a30f1537d62fd8cb49bd71284581436389aa135c59440d581aa0d8a1fdc0df07f51e7e074879e9ad301946b44de581ca06826b2c43f1ac9354e0748d52864b09c41924dbb8cd20c12400c08f1001240633d89008e5b0414396454d808a1532412c2711049208e0338822904300fc4104469832611a26c8c19302c5150e02285429ac317d46b0431d85d20c72456c5f31159361607b829a9adb0654199489f81ea35b21a7c0f5069d203606e880c905f1a9c0b380370d4a485406b93c10322025a06ac6a70d4a00a406991e924a201a43d78753020a01b444f802d01aa4f044508443105e01ac3f08269012e4a8c95c83349987181c6614829832620a26c1c4e71be90266365809891071814441491f8096247a6bdc2e91b0935e60c988e09acf1a9c6f54d518cd646f26a0c79d0f6e10623d3c6750f4d092e8b9824a8ebb1d748e587610cea0ae432286aa9a7f13cc2644d2f806a00840ef4d0da5a2000c009846a99c306e41014cc18cd216a264cc5670c0e161236ad1f900e918ce11a86328b5b16b436a4c4b88c2311e0ca852a924706bc4914c4580b204b2528c5f30bfa17ec63147298e5235ec8074a4f8a2212e24c0c0fb0805219e2e2886692e717142dc85cd196125b6626861518a1247634685650b45242e2db85cf14a10f261e483c71c69221e4338c470b9e293a433c5d10b9a2a2a430c5af0b8a170c6254835988e16dc62248298222479a400c06901e2468a378d2050265119e07884668dc7064c68645498cda2f542a2c571007514fe19a8333060e46f2234c4590a551096212846912da07344b944698392072c4c04425929e258c0e78950863f1a2c2d141e9854a45e20d9c5931af1017e234805f078e01a40d984ef00be38941df8e7283a7045467241b380be06cc234831f03a60efc378810100d601a47778ebb08860d7495b87270f52163c1d641d388d20eec016801d03a60eec01680d5278a389c29f8423084a0d8c21383bb08d207a418f805f00d2151404383bf1c9d15161dd846903d20c7c03485451c163a622a2c427081e0eec23481e9063e06cc080805f00d601a42a28e4f1c82391421e86e28a8b06cc080854483d310740f4454582e633042a245478a8e152436441e981aa0324016801d03d11bc61dd86f08e5305cc0b68f3088d306cc08a84688dc709a4326c0eb1a8516ae19f853b0fce1e5a196c65d0cd60b8218fc3c700bd095e08092b683570a2c19f4187849e0cb202fc05f036601b403581ab20ca414c0c39061063e398412b85ab04a2413410580c9003a02dc0368d8300d2227c1dd80d506c6218428a848910ce11bc83b45ab9cc2095c0368d8300d2227c2198362863f01b47eb810100d6414c02083bb005a007479d80dd063e193438180a3014a08cc207832d209a4a5c37a87190b5519360368f3b01ba01ac82980410c990c7e0368f3b1fae040403590530082034c064802902d638740b082ed0e5241bc13a82c707461c940da831f066e1b8a394c02901a6058417680c900da0d14371d05b272601ac0369053035e09bc06e931d0eae193695e8431842601ca0c3c1b300da06ac035905300be034c014818704d21bcc969843102d6193479d8e1d02c2416c1768d3e8c9b06cc02f81ab00da10c40b580c9003a02dc1e6842d20ed14862fd86aa886301b47eb810100d6414c0c386f50e324a6c07380410776047c25383cd20ee01b4016801d0726103c21680a51e7506ae21881ab00be06cc036806b0c9a43547fd910d020214820d5c64d035516ae08f84a7072506ae0d5843100be06cc036806b224e43547fd81011b760cdc1a28e37268d06ae218805f0366039406980c900da01ac014801d02d605cc0b6864d21aa3de482280b502c208cc17685ab0ffe429c87b9297035609bc6a045ab8052034c0b082ed00da01ac86a910d0b56061c37992d3193243da326c3cd00bd16ae036826904de43a229fc1b3022a01a409f4431877603540648431091d11a60348140886306cc08a864c865b0074394405f80da01a444f81b3077603246708edb1cde04041968eeb1d2a4adc939873f08d216ac774854700be037c0758e4b1da214fc218834d1c35017e2a3852d00d201b4670889f0342017c0b9853f1c9516ae296806900da39bc08092b724e61cfc069802901da06840b5816d02c63a12234c06900da39bc0d98e9502024adc939873f0776364477480ed08ee06840b581731c9601a403680c9003a02d41198ec701da01a40368e6f02024adc939873f0e3e4a340358eb701a600a4045826f035e350c98e846905da06840b0816d1d09150e0b985428a8b01142a1c0df01490cb6034934e82cb04540a0405f80d201b4737810100d63adc069805f0a86068439f873d24e648e40b283a305823b8c1a0832d05da0be43bd8e848a8701b403481731c96034c064806d00d200a400e816b02da16ac05a453f8a921b24218c0d5019210c4245452380da01ac34585a888f30b1c57541e99a5e12220d9c53f077600b400e81b303a713a41c941b38a8a14fc09d853f09de06cc0f483bb078e074a1b1cdbb069b0d341b141d380d20354064890a8367074c0f484490a8a01a41e081b30a6639520d9c0690a4611e40d94523810e023471c84271cbd) (q (ReplayFast.packedGroup 6 0x2a842de8b4095432a7c7b245bd964616f46c38ffb16792a7e54f8b2f154140ae3a48b3307de2d5280cc76d1671240e0a689030eda323c1858c630cea3f1c40487dd055646f40a48ca3202b1d2463883ef197d402624a916ea00f008c01c839299231a8434f8c909ff7124c6e24e8f8b9a30e2481c14d120637ac33a8acd18ba135c3a6863f1b0d371633c8dc492071db46f58675029a31645668c771872320456b8c8d101211bc1f789029bd71a7c7474c5d9886325426c8f648f1b1e343b982b90c8a19043a64ae195c217dc2fc8ac695c331743028ae098eb15ac2b48fe095b70c2c7fc860d0b0a0dec8e18fe094ef1a8434f8c74829b18340a6830b1ff20e3453b8584853b3f648de414d9ff624441c0876d029a2d5c1b18deb167105363068ffb071a0a74488858515823fac1c0876d029a3a647e38c8f2012328c24a90071b0d05363068ffb071a0a74488858515823fac56d814c9fd71a2c2d485a52382405256dc6751fd6402c26b869310221f0c55484ab15b6190c3a6500b8b9e16dc53f414d8eda0534805868b0b52169480ac3b70e35402e53885bf191537ae6f588110f862aa45a150099f8e19d45ca8ca7164238ec655500789aa314a7ffcfff1902401626d8c38a007076415882fca0032e5426a8b7c9fff135c26c8c429ffb0a9434082cc829b11a40a6429d82be0574048856b0ad246bc14e8fe09ff71b447e64ff98cd246f25facbf518112c96142833a9643324c24a8c7e86c70d8c5948b4909aa2cda1b1cb2506c6136c5904b25964a136459a4bf589b62fd27fbcb8709b22dda6d7c08f0126031c0688dae9fe33f6417e4feb8d0219fc5cd45e18aba18542f04b3f8d421a7c59f429d8a560a727f4c5cd140b173c5024fe78b9a2c92597c605165d3f96048830092071ee44814fe186163f6401d815f23793f6615882b3007535360468d4c9faf15ac0e14fd38cea47427e3c6a10d3e327a3c6c8190f193ea640f87d522dd3e9633c86a7056215ac3364f9b8be63e9256dc5f30bfe2b6a74cc5f31f51318e63185f70bf22b3a631caef0c0a31b2566c5f31599313e1528a5b06e3072415c414d9f362b5c62785f91f361a7c33a83e5238205343ce87fb115a3f1c645414d989e3e6c8e085f90d3e19d41f28c77191e1e7440f87fb0faa22b464585650d160dc45c58681029a3a621b8c6790d4e0f94155866d06e2124c205850f1f9a052463186d09f9b19e43068aac9f9346a40ec4fc7829a39ba627cc4f196e3f162e38a969d1f1a846504d17822a0622627cc4f06ce19d41f28e8f159a228c203844f195a279c5788c6f08e6345a747ce8f070232b47d28fc3991a31446508fc189aa3d927dfc1c91e693ef63408ee6989f0d9c747840b195a3e9433c860d155a0e046468fbd0d9a313c6508f658d423d927dec3672782116c8e086790c1a2ab41c086d11cde3eee62885b919753ede3f68fb18f260cfa7d7c19b1f2605ea7d6c28b0c753eae79489e69f5317fc5774fa58bfe2bc27cfc6a700760ac42a44f9d84820afa68bc7fd0142345a747cf9d238212747474acd8bfa17fc5664f9d9f36170c65b4f9b871238c61b3840a8c7b38c431e86451ab93a3e7478cbe9f332bc43018cb69f2719d439a873923961aac32282ba9d1f139c7474f91854a2e7a2b8c68d0ae219b27c7c1cf039a27ea718c66f1c613e36337874c9477172451d4f8b8cd20bf27c3c5cb12d53e161b38f8380b60e527c0c1151bfd38c677386df0c8238c27bfc68b0a913df633a8f2c9ef319dc35382ab0d1219b27bbc65f0b513dce15583049d331a2c3a684d31d32131a4f7c1cf039a27ba556c6a715593dc62fc88089ed713547b2c4951b0d10660b884188ca7193c32985a29ec707344fe4b678b0a0e345b34f5b838a16127abc4f5103937163478dc49b0f19cc6c34f518202193270bce1709413d2e34784ca9e7b1a2c1d984c69e77015405e4f39839e3cd615282b88e0f1c1c3554f2f9e523292795c5f51e552a7e2fc85f7153d3cb667586aa98c70c1c155832705fd2b9657286030c022b32572cae50c0a318a795c5f90bee2b226a0c0a11a813ca626b811911f53c9e02a80b69e4b0a947794f1b83362fba3fac7f30fea1dcc3e48f170579382e26b88fb91f6382a78bc64b095d3bde2fb85f518c93bd607a80b69de7071415c4eef812a0992774c7710ee61f243558643095d37e66fc84ae9dcf19d43a64ee18292143276fc3031dbb0bf40c881629c2f0a9470b4edb8aca3b4e345866c93171a9c4c54b63a62a0aec1528b629d93035c1994ec38cde19c45a64ebd80be23ca46bc05f11ad3aee07c80829d5719dc36586c89d33199c2d146e98dd21a4a74bc14903153a562e58a969d1f1a1c2634dad8d4619d46d64e8d8f921fca743d17b0e913a06252803a987f135c26c8c3e9c171a4c408876b0f86382a73bc371278139be2b28e6e9ce7066c0bd4e71a39e12ba674cce9095d39be34285a29cd7472c15f4e4d82323932730c03b0566397e252866c9cb7134c2644e1d9c3a12ba72cc66709a139562528cd29c9f12940894e4d8336391e6ff8d27067d38f601281de9a1f19dc6874e3b854a06f271bc75f23a6251271ac637067d38ce71d84a09c63472c15d4e2b8cde19cc59b4e27a39637fa699c0631a65389626a84d71381313e26a84d7189d387e0a183df027d) (ReplayFast.packedGroup 6 0x2d3c64386750e421f740ce8d6302921cc40a68b98833b19d43f687930e421f743e48495051624cc497851f15ee186419f819d0a624d9c256923925361dec2a187490bba092a57bc7ed0f260a2c2c48533067d2b960248ae50b8e27f2572c4f50ce21a1c5708deb0d561dcc57281cf1e6a1fe41598b9c8ff319c43fc4ae58b8e285256dcb43039e1aac6758ada95c71fb43c981aa95c317cc7cc4adb97261a2417385c50d36140c61e4ad3825213f425c4ac585ce1a62125c28b04952a7e48a85de928701b4662441587de1052297c52f082922b67958ae491331a7c33987f9a35a35823e3c4cb099a1174295447188e21052390c69f1ee115862e78a1882a705246e8404982a601245a141538ac20e04024876d167215845668deb00920c2c339889b1132207c3ea902b0292054a2b0c049169601243b68b39009215845a1458985161bb22b0c56109aa3e6c7b2456180922caa0dec65f03d101260248d7b03790a2634281e985d236020decdeb0ac219d4024876d03d206f42c487c7159a1aac3b9828917262b7c79a81c914f50a262b286751bd62b3435587730512131c5c28f35038a2a7c2c242898cea0a24263c3ef0ff90a2662c8f6b186506f60f48deb0ac219d4024876d098e2b343f6881f10061f8c3908ac50ff219d456688090fba1aac3b9830b092a06f46358b9b201205247fc8288837b19d440f87e3037a0a9445641bd903e1f8c0de88ad915a2e12390c76d06161cc40a487f70e411fe662d8c9d15be306c23986151f591fde34485bc8e431fe46f58acd10121f743fb900918d616e461944c783d2158426383810eda17cc6f587210ff330f42dc8c9c8e4319d43fb84951eca13545bf8e3b1899131e0f480490be60e0418582ab1abe0e346f5876d098e31dc48d8c750e41131e3fb8f650d12131a3fbcc8b0b7230e2390c6891ef2124c2638d8683d337ac2b0867500921a443b6830b0af207a42c385650b121f1c56687ed0d5620243c988030ee61f743fc83bb191a30ac578894318de32845ce828b08e63cd431d8289067e07248c285d50292067418d87f70e421d223fccacd1f851f1e02486851b461594185860d071a1f1c2c2815d0666400a2c4c0490d0a368c2b2876d06160aac7bc8d5f0b121cc40af87f90aca3de415586850eda0c2c66786b70d2e1a5425e85a90e9b0b5c17e458986160aac6af8da30aca18341c6858506f63f840dc8fea83d31db46f586750e9a2b4c56687ed100632346158af118de32ec6508b9d051611cc34184950c7616240f4474d8eda37ac33a830b15a62b3439887ed101205243c987dd191a30ac5788ca105161d347b24ad387023eea563c45908112b1662c8c77191622b61f788ac8ac30c2c2b08ff90cea2b145708cad0d3e1aac3b982890e622e5a144c2a51e6a0aec0e281150b0a1b0c0c4427d851209f40f34ac58ac224a43e34aa18c2a32a23e3c51b0c1a0e041c68daf15b515860248d7b1922052433a876d0ac22b8440487dd195a1f1c64047f98ff22a7e35b872e924f0b9c34b47f98aca161466788a5076606e42d447c798c2402464a45bd89e20aca2b0cc910cea158465685f30fda1aac40488030ec21f741c6851b0c1a05240488c1f12522b8c64a828b18ea1d241f285bd0bba3d6c8b045bd8bfe183431d8463086e161404a81c50499131e26982b385ce1a6a0a6c2a51a2e3f4a024c049168601240a68b56836315940d8414d80921db45a58b3909ae1db40a6804915422ce20a9d1bd05620acc4524049829a16f4024815319450b461528fd282a73f1c16884c7197e134c24a867518c620243ee830b202a05243e38c7122fe3e4428e8153173d1f1e7e38c6310121f7480a81490e611d363fc8d62898f0b446318f6482a706f40a98cbc85a31db46474049829a012464a82d109ae2b3433a8deb098e18fc3a644c7959a135c6f58d8685a31db463b4049829a1f1c0248acd16b906c61d9831e82a70ecc3458d51098d01266568ae10d422a7c56286750d4220243ee849522de022436f91cb103e1dd40b582ed0e5a249c5cb82a50d020b4415c8fd3036201240a94ac58cea2b8436f91cb158e313c5c04a9f85561a8433a8ae110121f74656849506162a7c63047f98a620cfa3e3c76d158a1a8433a87c715ae2e2c15286df23960ae40e48a708f8f1f1c3b68ac50d4219d418582ab191a0fbc40487dd0ff2134c56984931e9646f428e8ee095a70c2c54fd16f029246f23fcc6750d4220243ee873102922cf48b747c78eda31622b0c76d1901054e35087f922de158408181528b7b05345698a9f0eda0d8c2de8b2f15ee2cc45948b3716822d4c24a83ef0f8d2bde569814d0eda16f45978a9f06c62cfc7158af915ee356457d4af7953e2cfc7158af71602356457a4b01892a1f1c55483ef0f9236e45804af7953e356457b4af995a605343b685bd153e0d8c59f8e2b2686128457c4b2f86c62bf45a48b35165e2cea569c5bd029a2b4a3e3c46f095610543db87c6967b18fc7734b2f8d022cf2569c76d15a62cbc62a8c6319463f046294c55959a135c6f58fbd17262d7626b8f64965f1db45698ae1165d2cf65ae8aa8965f3174657415382a6496400d4ad399022b1464790051bd63ef45c54ac5958a18142fb8ad2958b31542fc8ac4920745ec6b145bd8eda240c1b1814d20322a7c59f82ab0d4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3620882370bba09b40778447001a029c37f92d30f3608b40a783f89fff4784101485b811e096c42d452581f201a40ca85249ff7110c1ae83a49ff314c46f2442181ea113c21080b7004a10127fbc0e700ed3fae18c833a9f8b1be403a4fc38ada3e723fec5fd0ff920b628c882c9f8304646ff4fbb854e0bd2479d2bf00e919f67e0868b127a19f402f88f3070616c4498467d9f7624a47e0867d00d2050408a890f09ae1a4c40887c309613f06343894a9f77017c27988f29f630aa418b82cc9f5b0c2417e4fa99f163e7630585e89d87167c1004ad38a322b4a400c1951001344e3658d128a9b037c2a64e3b8c1e38ea717c6751d85341e3538d068d331a2436582e70d311f5e13c87d68f3f018c717474f8e9e1be4039800703e911ae3cf83c123624eb400b800508d535ce044925e8d533e74122c6a9048a35cc7d84f9d8fda1b7c3c991cb1f3a0cfa7cdc3b309e60f8a14ac29501b13e6608c93148d33140434c4f9180b60e4a63ec4ef080530fe8e69314949f13e45274c35987e30d426d8c7c9ef317cc2fe8c6c9ee30d141804f6b9d12406c82190271faa082c7144f63899a32842654f5198ba2aea7a3cf4b0cd60b7232ec65d0cbe044a795c30b0122033c0ab8fe49dcf03c405c4ee18d1e1332766c4ef12713a5e2ce866c9cef0c3c2364e71892a12ba72fc19506612e2634685a896eb2dd45c44c958d1a127c64a4e3b8ad607542c24b7d96fa30b271ac03b02be0c02715c2ab18392f0e3478bc28bc7088c2f14249844609226fbc49d1efd36e644e82c90f45369e35086a317b5358e3458e5e9ab31aec0c74d519e8e426c11b90909a1b024c68642ff832a0bfa576caed21da3d9c11d909c95db2bb411a82411ebd2bb67a482372125079644e809703ca1f7a164c2c915d9345e0c891e68e2700d43894d0d86ce00ea5d9cbb3176a13645e44bb389ae2eca683c039006a479c90980d719b74f1404b4ccf86de101259fc567167d2dd67fb84db16e91bae37582b8998b19d47154ca984023072192d0370672403a081c1030e164da41924ca188ba0ee25becbf1062e2e7a5bbc08d088e3d425bacb7516ee135c5be4c9f8c0a298a64ec68d192b31743364c8b8c0a093263aca2914720c5c524420984123a8c6d390849767136c5d94c6f83922512635c1950991318e065833095771a3c72f4ab99576135c55c4c5d855a31725c0c05719b508261048b80967f2cfc2f44c5d855e00ea244c4530911316e31f84aa841308541048eb298ab2294627c68f094a0abc33641258a32127c01d8125097130ae7ff8c2a983b1a3c16f478b8cea1e2a5c4d00117112fd65fa8bfb181e135460e4bf597ea136426b8bf69857314c64784d5195d2e0685b8da71d992d7615a8bd496a7019c6864b49821604343364af995f242dc1098ecc967f182c2b3858503aa017459f85ec968338d429c4b3f86ce116c0498311080a349428d88ab053e032401d8d1d0212062a59ec31710152be6108821b1d652bc622d862a805b159c30585e90bda116c691802d0ace182c2f68093062202cc28d838d1156100413181d5053e032401d815f031500b601685670c1617b42f48ac588b6348a016c5670c1617b42f4845b0ef600b432f8093071a10047ec8da30c5524be30586a50a2a23f2016c09306220c0c17e815d01b200b42028fcd069222aa3bdc31101560a5413041538b86012428a877b09a6054c3678555090235ec39047f99ce2142a390c5c518a5054e3bd84d30ff2054c18582ab1abe012428a86a719ca1a3c8de8df115f1054e2e187f90ef601240a987210d1e134c3658ac482a72bc43bd87f915c21a3c2698049167a328c6168deb0ce21aac3cc88090fba1254155804906160a2c2e2892f02a52cf626986cb0d292bc65788c8e82a70cec18a82ff02a6100a1fed1a127160ff48d347f98b862b8459e8af31f8e19c43fc4b3d80921b2c3bd84d310392cbe34585a495f305740be847d15f11dee3b6877a9603032c199477b8b861dea57dc68d0b4924be2408c528ff31aac3b9892e8ef72bc43bd8c8f0ff23d9464f4af98806155429386b70d6a39dc8d04af78a2a1b2c276855495e3012448ac6cb0d0e13b434a47f98ff22bca241c48127a111f6241847d01b122b624e84c6829b24548b74049915a01246528049115a32dc3b6814d115a012457b8af10cde2d3c574878d03922a3257bc5f915d12bc626b8c86898f0a942638fbc95df34c419d44c789a6131c25c4ae589ae2ce256fc69f1f5115162b7854495b71f042564ad19bee35823f7c6df0fde472c15c86490af92a962728cca9267017468348ad8b8605360a68049197205344568af2925f2d5c79c8b9e915b053465f814d0ff31dec7e38b57039e1fe23f8c4a31a751dee30185f515dd1d1e334831e8e43171c4fd414d95ca05340248ca48c330a943a3414d9af60532263c1151fa506760e7819c882f05240c4424b89ce332a0cecf6315490536024830b1bd605340ce8c97115a319c65b8b4f0cea1e743db881f0faa0fbc3438473082e13d43b68095190e1a5480486b91d2d0676024814d033a19c44568deb04962b442638af084973f143388deb115a1e743f8824b039e3582125c6711bd6131c599419d8092053433888ad1bd62b6c56f414d95ca012428d8ae1081e37ac6128c970eda0c2c1768cb715d2) (q (ReplayFast.packedGroup 6 0x44742c790be83f309d40fc45638d0607b47d844f7a2ca0c5c8ed44e189c2085c10690b689c34254108908489371b2c27b8694886310c4869858b21c510c62c7858d2299031631480c50c550fb67888f9702de3e8a0d3c341034e2a2c2d78a9087d72a2c50981cf13f50d360e481cb16990d062e785c30b6e2a1a164c2c915fe072455342c9839a072c54d422d809e3f220d3c5c70b7632c20a5c18501b104a602190468147086c03d409f808601d2038cce5045a037c8028095066e14b40d3873f0e7a49cc94d8e6309c21d4c1a68071012e227491b82c880e314443a9867b0d9e1b2447e80df200a08b467283370a5a069c39f92730e7a4a6c73184e1025201c441684b50aaa153c229873b257a241c37188f3069a12cc3a08341029625e402f80a3013e4d7421882e915da332466b8269075b083c3a740a380b617b41b585750246414a04fc0df0146027c20783ac813f037c051814b00be49cc02d833702460b8c17483eb072a414c2bc81a9013d0fae06f803903fe33645768958814702a4051896f12ea00fc1f78ea8813f02546a8809f075b029401f88e51d41027e93b8087013e0fac4e889a304460fb41f483ad211d0fae35083ef07d6213c4f28997130a158c36d866f0d02126c30c43418682051a4bcc58701be0cdc0a5897905d210c45768cc919c6335e76583c31d8d33266878eae886310c485d83c71d612bb611b8977929e173c4bb4979840a080416c91e092b340447ee8ded128d0d363678511096a155407d867b0a9e114c245840f014a00144ac834d028d256695b87ae91e7011c052840f1992011c05183f111e608ec0e2809515da0f148744753905a01c409484e1045a1b3c2888ce5096a15542a78453200a19ec35786c5085640e44ac84b50ea5256602d858319ad1d4e04a825b0ea625e2424c033072920ee01f80a28ea702543a98aec905b339425a84b310591d4e1e183cf11ca3b42038c4e10d9e144467284b50aaa153c22984b3012a19ec0368365236a462c29480711b42256443340718cf61d4c03884e106ca1b3c2888ce5096a15542a78453236a12cc8c5805b01be08b419b852d034e1cf494d803f014a103c1ca85650cda0a8c5a480a300da04a408a9005012a051c82083cf109220ec01d4849a3522bb241dc605109220ec3508fd28ea708b43a98da110b11d4e28886cf19ca12d42a7855509c214a48c5836508a646d403683370a5a08b406f81a70e7a4a6c39f92730966401433d895902460254433836508a646d4036805b01be00ec3a9836500da016c01d8453236a1ebc8d48e65028e41044794753a56e001408280a30ea646a473e823b1cf1256602d81091f3e479a094c22d09c2339425a900512b2051c09482e91381256609485cf12b1138673183370a5a08b406f81a70e7e1f3c95e92770d9e144467284b50aaa401425383bb07060f44817812910a213844b185cf13b513862e185af09c23bac81a8ef09cc714443678ce5096a461c2aa470fa3521b72218c0df0e1e00fc218470f9d9e39fc3878e689a1f00fc10d807299b33f7c84b90130e1e420a479c04707e233640514867861e062a3b2c4591a4508b66728867200a05ac0b7875311e60eec6de86cf066e144433d84b50966153c22981951a1e3f441768307120e0c9c1ac822d0c2f04240b1422d877610ac229805b01be14b47318063034a1cfc39e873b257a4a34116901706ca46d48c5839519e215fc30386290b4908b62298e7f1cfa021c11b8267045a1eac2eb86170c523a2a149c76505253f4628886cf096a153c0b586e311e6037c802816f10ce0cdc2968e63034a1cfc9398fd0a02f413401f80732066405c107922920453f460ca93c30265398e7ea83cf1cc5343e1a1903890cf40144338ce5096a051a433c6cf0a2225c467286cf0cf614446de88f3077640140b5816f0ea6114c8208355060e1b8c0b586cf0cf614446de88f3077640140b7875308a641041aa805b09660c34362854100be0cdc29688671a1e0df48268fd10e261614822903f8aca462a7e8c30d0d8a1d4c829856b0b0a4d748d491b51d0a3f44819903f08f2408a822c0ff2089414e183803b05c62192687c05b00be0eec06f8337072a00e4019803706ca343c0d2873f257a413480b486791e60e241748866a09f47847b5504d87860f1c744504581be21a482250179d0a405c819803f208f085403950459cc63f541e28fd0a0830d2c81c4753905e1d4a81cc6c908563322479cce5096a05ac80283370a5a129c47981090a221b3c6c8854e91e705bc06f903911e540f63a081a4a073069439f87cf09b940d61ae8443074d40be01f807491e7037c744803f11e60692816c0cb01ae122a6dec6cf0a2236f280cc021203140ae15482f49a1f017401d837d1a1d3c8e04580891e45406601b839496bb00e401b8b5ca02b4c4c09750058d9e144427c8b61a3e21552391c0ed16c1006639183a7002600640f15003a77e18aa386c3bd0e1923b630388eca00331b462e8c1c9a1f01740f04cb583fa0762636c56f076a16a252fc45908091ece335865f09951e6e35286091a1d1e0e25284cc87ef017468643f58f06142a0b4c5f30bfa297a077ccb50c0231b2053c35d0886019c046871526ce05a4946929b07ea4c740a780a8801b177413684470822003411b8009000e0fdc115937b0f65) (ReplayFast.packedGroup 6 0x6f46b884f10e5e1ae435d809b040e07761ea814081370e0c04d41bd81a21a140de80cf006213d434d81dd05ce14ac0ff919f0b4908b604786b70d76098a103c08f005e007c048818b0259077634280d101261a5435b871a837b24540aa41858c161c5a0adc611230505564458001076623c42e88870814f17ec2f9892d181a2502013c5ff1aad000600080c7129a029c0ad8027010b0a7c703402790ea009c05380c7052e086410d80610126023c042801f006207640aa9095213642647a1908b04020b5c221835d078e03742c39097074e09c4372415b804e1a2435d8926804f009c43a4155818e007c018815a804f009c06780d1018e052c053801f00620ccc0aa885f02b70a5c0ec809c82ab07740538027019e0344063814b0426055419980930122056c80e90b1215a141446288db062e22a20adc0a7004e033c06880c70296084c0aa809106660184049808f010a056c81290231e42408422283c701ba09c4103415b814e033c199821b0426009c06880c70296233c14f90b882ab033c19980912166433c4679028814f0b940ad80cf05ca024443781bd0a7d0276109821b0432420a006c6a303363eda005d2771ff50006005815500020614445869905b60b940688c0d0c4e00c4100808f005e007c006822511e6146c28b81d9025a02740538880844b1834116400d8062080406880c7091a003443688df124223fc14884731da9003600682251d7d08b61c08dae844f0aac6af400d844e024c218808f012216342c5800d2045089e113858d0b1642ba113d0fb0b1e42d2112c58f1dd905560058155000107a6155830282ab031c14f82e51115002e0008185123a30340688628800306142f780010016362a053c08f012205540f4858f1d8e3a9c0538e5c83d3023c0488eaf1d3a395c053c23b1c2220e2005c001014e02440f4815b10be0c0c1a2800b0cbe360449d41e99b8e0002053c0c7003e020c14f88511115000600080a7019e031c00f8083066621444a641559c96163c72040a7814e00040678091066614fc005865f03d224ea053c001006207fc06780910b7a14fa04ec08f1aa2027471f82351c89027611b823b1d4100060c28c0d0126023c0428091000208b434b883311622504471886b0732234427083171d063b147248ee51d9e39b41128223044e0384221835d020a029c0f3922b07de496404e815487330244180842f0d8a0e62435c185181a250434f88e3116200c4048893b040621ac43f88d1060a0c0442f88970cd21b1444285850bf20714796487f89c20c5c2c78eb490d7337c2c78cd08d2f06141168697127e002e0c28c0d01a218b401882030016336234bcc0d01a218a473744e181223b1c6878e848017163c0054399958238b2116c22d0d2e13841cc80c7003e1cbc0414399981a023c35b86bb04c222d44448949062e0a2c1cc44e191aa0244180885f0d8a1aec2704697800223a2270c0c7003e00c4041850303b233b2116c001045a238a000c08f10de0004307830d04c108b643888b10cf20cdc11688d1062e1a5a116c027019e0344063814b1ace0244182885f05d619ac32f822d09c11a5e19b8027019e0344063814b0bde24ec17586188bdf031c01380cf01a2052c60686290b4d0e6611190e6830b06141cc8dd28b7b197c660442f81220c146dd8f76873303440678027018e052c1cc842f01350e66342809a830b06146e982db8d12031c00f85bd010506160c2809b90d624fa005c0d10c5600c410180931d72110c0478e41012239ec7578067019e0b6c75f858b126e17ac2f7860b0c1219a444088ff0a7e0e64050809b00163ad21ccc0911cf6041473342db9d5e177475f4185819e02440c282db0cbe1a3429f42db87320b6c72c85a285b710bc0c2803105b61a5a217c0d1085d1a5e67180d101261c6c35b86971ba50e6606880cf0066007c29581dd0d1623241cc84eb072d0e66496887f0731232624e84e30999226e0b781a090ff1714478848107c5216e25a8396830b06146e941dd81a2033c48a852a830b077434280d1030a10ba0eec685018e023c00f803101220b947b982e70d2e1adc35d8717053e09840ee885b1d8a007c01881df012224d446a88751136073473c82ef1d3d21be048882290bf0244184830090470c1c18041f7904607dc555485b811e096c42d85c7125621fc11188c890b721bc42d822310bd374e6e9892c9aa3390c74f82411d810e66019801f0731343e1778ee299c7033c04882d70a7d21ae2d785bb10d53366776858d1d6d2d9e3068b6683070e6c0c1843699af1a7c2fb87ec9993159c01b8f9d06ae32c622d8404981b024c1ab49df84c603cc05b46bf8d3e17cc7c646b58d7e1ad44ef4be9876213325a6c9dd039a25aa57fc05101052bb60e68968954f039403a4a9ba32a3fea548c42d0dc11b4e0718ffb08221b4a543c5290a9d245e29389169427180445749d18cf219dc0d34323836a0c8a17bc2a704460bda1b7c36f2781268e0118be885b70b6c0ff499780b6332a4c2c6a10dbd25e6307858492eb3d4401d42ff83260bfa006d0d521b642ec0068f4e83cb1acc357825d03c925be03080e704ce079a015c039006200ac011830b1fe10a4e09482150525256624e8ee091e71b0c363826091cb012c773484f80aa34223a9ccdb06ce025a39ec49d18191b6e02d8ce48c33))) (q (ReplayFast.packedGroup 6 0x33e467b820503fe2b042c38023035207040df89371e063bfc0418f0b07763be41e1819503263c2477d8d45060a0bbc95b8a170e3e1c9c1cc928d0f5228bc51888250752125411e836105850f0e0ff80cb004624dc69f808286973be41a58d2707850d2e0ff8023040a032c1e180830696167c1ec8ce31e290d2e0ff802301960f0c04183bb1dfa3c0c04581b91dfe08142c38f0b1a92085c7838f0506963c3c076843d075620f43d2827123623c246a9d2b7032235121a5c1ff0372035c1d08d850696098c30586289a9307fc0e0831f0409349e1ce88519e0a47c4580482b85363c12328cd5724d50f0e71c82191dfe3c1c56082d71df2034c77e40799d863c2c1e181ff1df20b04100858702661c9c8d887a90df223cc71c83c700f200241d443c384023b0c78581ff0582161c78883c31df204cc39391b10f521be41d483ab001210f403c8f0f06df47c471c427384323bfa118c44b089a3c2c25f8f12832f184c16080cb03fe08140dc8f031dfe022c139819710a2349c71c4197858207fc0e082050c26034c49b831e81a738e40728f0901a63c5411882191dfe2b046b7882b0582161c78583c7032e3c4c0c98efb128e1c9c8d887a90df201d40048815074e3c3c2218d488463034c78a8e3901ca3c2406b806119f633dc6a982c115823bfc021820503fe01cc2c3859d0b3e06a478186f3257a4784785827117ae4b4c32884491e1a3c4c1b781930bae08c477d4d539c7203946a98eff0086337c0394d5381a63c5471c80e51e1220ac78583c7032e01ec78986f3032621ec4a4c9471df51f5e71c8f09067209ac072810595823bfc4a4829281a7336471c80e5020a3bec0c98f131aae3c2406980cf19f633dc3eb82191dfe3c1c0dc8ac1032e35bc16c82d51e161664336811115bd1f5e789844d0fae0b045608eff24ba2d4e0458f028faf3c240728d99036a1f5a415c59f1add065e07283c708922d4c1388f02820b355c71c8089032e3c2c2c5844b078e2ac4082821903723bfa0cbc149032e33ec67b88b11aae38e40828441088e3c3c7868d5306da034c0008cfb19ee2b0402e918b1a1a31742cc8aba820b0414044882a9aaf09cc7814d539dfe010c10c8b8f1aa30b040ff4d3d80da34d600080d890a3065477e88511e25349e01180831a4e0f547854d278046020c1dd8f031e2a09cc2c3844b07563be477e879f01d603b47828f0f07c20e841a28142841709cc78a82671e0a101c1054d0f8002343c7814ced84d609e46764d0f84ce09cc676cf051e2a03ec22a8d0a873b03dc1ce8f068c4f117c3134ce38c5e3c3a66cc6311e092c0631c8f0e807b00f4099425f80c60b1c008927f24d64b1400a81fa8023003c008825e880f033406580c7080e38e407c8beb126a3c3a203c59f1e16161c06d80cd00860f1c10c80770ca21bcc78692d316023c1469a85d70c720d9c787841d080d2c0607d8f0f160210f42208f0b0b3e3c52580c0fb1e1e010c2c38b011aa63c2a580cefd0116167c78a827324ba3be2105c0f71c723bf407d8f0f01b6082c7808b0119b2080266fd1f927312c0606d80f71c7203ec7878efd04163c0466f8f0b1602080266fc0f71c7203ec78780db08d52c0606d80f71c7203ec7878efd04163c040df81c1007201840668cfb19ee0ee446283bb1e22027c29a86f30df24af443d874117ae04cc0d28f0905820cdc5804cd999f633dc21e843f1e1622c4789420b811609bc105821f24ba38a4160843f1e0e3c247898787868a35b211ac267046a0a4c3c3931c99a33c1c9148efe998303e478780f7126930a625f8f1083eb00540fa4beb80d203dc06c416185da05ac0b04bd7811609c493f4b2584de3c0a43ec87d00f52b7e5ea8d3c8e031c040d24a9f84ce3c0a4d8c3bd11fd252611a8f0290db06e412d8f0f087a019c1198efd01da252418682630d86063c43683451e0d21b6781808b037e06a401a8f0905fa09c40b0936710da3bea4a4c1b90c46096a49bc1b91dfe24dc011893b87aa020a49bccf719f607040df88c5038a03e407b8f0504b63c0c11a8f111e1e3bf429a8cfb19ee22c4201821713e9149622485251e2524d631c8f04925b18bc78a492b95823bfa493c2d71e0d24861ea8afe873f022c1cf48ff9e2223ce09e8f068a4b110c21e8f0d1e1e024c29248f1a7963be2474c2151dfd238e1288b8086e32c94693837090ff1a7c43f48df83922d3a46dcc2917d60c5c5cd48cf9732309418b8be6918b130425e866c9163130c26291e0915303940cf4833861220ca445c4d7162e135c08c89b09113303c4db81191639220662e82dc90ff1a843518bd684630bbc11847038e0649cc12b48758cf21b5a436d28d104921ae7948a7c90cb03746d5485f80b604b2428c44d24b920f66a1879f002e0e9241cc839042608347514839a10a086475948338606064417e4697832648522f7c20d04263ab204ec697013a17bc34b809d1d411ca65c58bd1062e304238bca0313de2902372c68709ce1a5234dc16f07f51a5e10b8219041a3ac22f7c2111d390be617c8c628b7b03dc57f450988461d92270c1191e2e3f4a217c5f715bd0fb60cd91de873312747694001907a000216dc30d01220b8c7b88864852f17cc103c1191fa506f614584f682ab1ca41f640018002055204dc3ef0bee2a7c2844001800200cc017801f0062) (q (ReplayFast.packedGroup 6 0x38e4001858701a603fc16181eb841e33bc3a7410f880e001a00cc003076600dc0108019010603348da84a511e6132a051c1ff1e01000e01b80a30772000c1e88f0e800700dc051810f1c72065c1dc83bb1df2034c07f92b7000635348d88f0d0df209e403d82131e01043e01b80a307aa0ee2001c03701460ee41dd8ef901a603fc95b8d432362000c7e240a39df2034c07f843908ae11447868f0f011a065c6a140079df2034c07f80070872115c2288f0d1e1e02340cb926a800f00840f580071e1e028c75d8e38814707ec782803703d612941dc8ef901fe028c25f8f13025e46c416185871df2034c67d8cf7075a3c041ce859f021e3c5477d844d1ae5028e0fd8f0505863c442d091b10df20f3c05141fb800e3c3c017800f0dcd001e01b81eb0772161c06981970bca3c4c25f8f11003238e427b85a107963c1439291b1041a481c37c8f0100ea001c0fd44f78bca3c4c25f8f110b4246c41e586f909ed17960cb803703d60ee42c384a51df2034c07f8cfb19ee10fc935808900223bec780810f073907ae1dd85a123621be41ea8e3903d63c041068f0509ef0b0c051427999f633dc2208f1504f24702106c035001e13dc10641eb87aa38e42d091b10df21c9490383bb01a607ac2f28f05018208322f2c3bb01a6084c2f2807683d7083c0f585e5800e07ca2d0cef901fe04ba106cef901a603fc014802f001e03643738beb01b63c3c71c812f24d646c400186f9041913de1a58ec31e29101e01a8d5087b30abc72741b39b4a06ca190c3211e0d0f0e109807a8757003c10882131e0a2fac71c43a9805200bc00780db032e036422a8f0e873b16642d0866c86df3c3c07d80f91e0a38e41e380a284f300d46a785e5189d034e177803503fe0bbc1b78f1504f2034a1b7c2ef01fe00d41ce845508be116c7878f0b1e1a0dbc10182c107463be409791b31ff50e8e1e089b11c710dbe1ce845f1e16116c786835d08c23c4c22a8f0f05de030c07f8037004200a40178cfb19ee161c1df83a70f4248e41d182ed1fb22aac1b781111df50e8e1ce858708b63c342308f1308be3c2c07f800f1e0609c47848335073f0b042bb8ef8873b0bbc014802f006a003c06c8f0304e23c24100840719a10dbe2cb8e9686c33f64727434b8882112c2238f0f1e163c3404986e684eb4af4031819717ae3c0a12fc1f919be08c60cb820d879a01d20fcc063032e000c0048005008604bc77f872724e635bc3d48587102a3c2c2cf8f15088209e493f41eb841e3fda0f1c47b081e133a0acc45f001e00045f5407d8c623c5203cc79f074900661b28ca100323c042cf8f15007b18bc8f88f0e803300f48f88f0f08ba003c000801900f209a45f58f0480f332842c38197073e3c0a01ed1f11e1e3be42618ca10b0e01a40078cfb19ee030c220843b1e2a3c340988093003201e4784872b007a0b0419a807d1fb101e616386f103f1006610682111dfe232c782400f803238e400783bb01962bfa00cc00f00320f34787400f80323c3c007843f1e2608c47858c2900f23c0400c8f0f001e10fc78981951e123be41638efd032635140cb853503d64052007c0191e1e05647848191032a3be46a28f13001e3c4495b87270f1e3592007c00f06dd056600c8f0f032e05640f18ef883d7032c19b8339053e3c120f1c0791e020064787819704ea097a007c0191e1e065c03c8f0103c60224001800f1df6064477c8f090daa0e8a0f1c0191e1e065c0ac80791e02084c0f193e4832f03b477e41598b0e08c478581591c720f541188f0b01ae340a0acc58704623c2c06b81590696340a0acc0791e0209d40f881eb1e1205640cb434b80f23c041a58f1104260f0c0018360869708c41e98f0a84633be400c8f0f1dfa10f4076846b1c7223fc77e80191e1e0ef421e853504621c9c3d487d3075616dc26f423180f23c04099823106950dbe4798e38803300641b742ef964a3c0200cc0190177039477e401985de01e4780821301763c2c2c783c70032078e13a8f09046205668fc807a81770f641d48f0d011a01e47808213073a3c4c17780bb00e6001c8c58587164a078a05dc08d00f23c0403280d701961bcc37c92bd10f602ec6b587411ad209bc1348f090322065c77e8ef91df6123c6a285050a5a056427b81a4878701e47808213079e0f0a1ecc3a91e1a023403c8f0104260bbc1dd83c380f61bcc95e887b1ad208c478443a987a20ea21b0c0791e02019492d80891df606441b043a981ae032c1d442ef80f23c0410980d7019603041ce8f13088a3c3417783bb0753107424542ef81820bbc379807a873b01e4780819506090d864788f0886970b1c78442ef90f6030403c8f0105de0c167848e291df10bbe0c88ef91a8a4eb2161c0eb1df908c60c882311df108f60738128832f06444a48ef881a7249c784407980f223cc11e40799dfa3be40a08e39069603940cb8f1500f206e477f804300e61bcc43d8d5301a508c66a292b6832f38e4072834b0462065c1618003000a1942161c34b032e03941618073001e35da161c061069603940cb8b8f24b63bec13c81911e1108f611e834b058624dc03c8f15073a3362161c1431df208f416081330e3e1c9491c81b5099208f416a82d705823bf41a581931a8a064c77d8f091e060c1417792570e16066c2948a32847b0d2c0658cfb19ea) (ReplayFast.packedGroup 6 0xf471c8ac11dfe010c00380fb1e1e036c0308f0317ae4af41184077800600f471c8079042a083c03b8eff03723c0203cc00701b600f471c80611df23c245a9927f258a49cc0518f01058e01e400a812e8147000c01e8e390146010c49540a3807a38e4030800701b62d4c92d4079858e07ca03bc03d1c72083c05140039e1201dc7808b530582001c06d803d1c7201843d5927f0e7649cc03c8ef9000e036c01e8e3900c2000c0078f0f01f63bf478289470672125c77d8161115102ee0dc8ade80f300f406a8e3880ef3be4784800701b600f471c8019842638a2003c00700323c3a003c0071e1611440078d3c800f001c03b8f01007a38e410782c30b1e0f1c781887d106101de035800f00323c3c3d88f0d00f201dc785407980323c3c035800f08a234d203bc0191e1e01ac003803d1c72003c00080d908aa3c542c5826d104d0066003827b1269001e782803d1c72000400c858700f202ec780810f1ade056477f8043000e3c2c2c583c71e2a01dc22d86f301923c32003c03d1c72041400340bb80320004007858d0b1e3c544a18f0a80333c1c00c936f007a38e40358f01042602ec1824019800200f471c800319f633dc00c821304323c0477f8f07158206e416c82d515bd006600c8f150002003c0a881871e0105460d980190002003c6858439076e3c2c3a381511e1e113c6878f0d007a38e404683c701762ac20a8c001000633ec67b819702a23bfc56081b90d1a2b7a0d9c001007a38e400781b31e02043c6b78eff02b2054478586e7020a3c3a0dad1e10401054601e8e39078e010c21c81508367006478a8001001e061e06c8277000200f471c800f087205640c38f0b0dce338a0c3c3c70b59056601e80bb1c710066000800f0032036203cc03d1c72084c10c8f011ade3bfa00cc00f00020064787803d1c72116c786845f1e164e943d486fd08c23c4c1e6819700f23c0403a803d1c7200140218eff073e2b0203cc03d078638e201ec0790b0e330401e4079998201e478581591e02163c01ec85100f23c2c01e8f1500023bf4034800f0032061c14f8f0f01b23c3419b8197087a0efc230835d1e260e9c299903d0f49056603c8f0b007a3c540008069001e080466080d908aa3c3c4368639105501e601e8f1502b23c1403c80f9160101e601e8f1508be0004034800f01b1004e21e83bd00f2004c41e4079877a01e20c3c45b17d50416082845f12590416082800f1211034e67d8cf701a5043e0078d0b020b081407d8f0f01ab3c1c16082d71df2097c78440c9a46a3fea060c001001e1b9c66c405f80223c4c2248f0b088a3c340a083d7083a121a00cc0fb25e1004677e8e390022006478281fb00da3c2c2218f0d0182030c0358f011e0e032421c8cfb19ee0b1c10f8eff0536061c12980d52322107c24640118002003c30d8010803303040358f0115d611e4107805f05823c2403d8d6d0df20cdc3a081a50a5a312a008cefd1c723c14060843900223c0400c8f0906720414160810f0a5a40540d2862b000a1cfc2cf92bd1e160f1c553410f85823bf419c8e39021e3bec9cc8725036a495c78141059e120ce471c80c101860412087ccfb19ee043a00ccefd1c72004478080191895043e2348f0d08863c2c2cf80d39162080200cc439001e150423e84650b3e167478584431e1a333c26640118182030c575847905823c246b68337189614b40d284650e82161c1d64003801e00bc014803700063c2c0878efb002210e42248443087a3c4c7868f0f080a11f42344011806a00447808d5100223c0477c80d301fe00645a9926a803300d413c85870401004677c8011058e0064784401180063c2c0fb8f150b263be406980ff04f20044935401983663c1400782c100323c1a0fdc3211e1107de77c80d301fe0ea45a98d4283670b0c5a98ef901a603fc6a1410f83ee3c2401781b31e0a00a4007810f1e0205240018f0b1df200dc01081fb0a4a38e477e8aeb058208320fdc1f71e1200bc014800f029200dc01081fb05820d8419a41fb81123be40d98f05058607ea0fbc1b303ee3c120d9c1b31e2a3be404480031e16034c014802f001e0ea41b780d901f63c3c21e925e86df06cc78a8ef90112000c785806301a610e422d84550e2a3c3478787a906ba0e8c1d2420d866a3f6429f41f78586043c7808ef90b22000c7858ef9005200bc0078439087a036478780f91c7211e477e41b380063c2c0878f010b263be407f8029005e003c1b781b301b6065c161827901b23c3c78282c708a6113c7848f071e263c341a28cff03ed06ce0018f0b0896043c78085931df2022403180d3262e1c5490387a9041a3c1410881b2841b3be40878f01041a3c1c1638f0906de003c00c420d80060834785436f80063c2c225810f1e02164c77c808901a603fc160926b04f3000c7858ef901fe00a4017800f01b6065c06c8f0f08a6113c78985771e19043e0a4810f006a0f64101410f806a043c49381fe841b112c77c808903f703fc069926a821f05240018f0b1df200a4017800f021e0ea40fd8439087a0364787836f01f603e477e86f31e0a21ec4a382c10fad07ee0018149021e0ea477c808900c6034c0f391b1080e251a087c65d0e8e168c3338112800f114478740039df2001c0878f011e0e0b1c78482c1001e000c7828019868a0cca001cef90032)))) (q (q (ReplayFast.packedGroup 6 0x4aac40b89a905e91c766d48de68e2b3f4c385c11501851bee8f0899e8de3025413d825a8dcf1c8465c46d595320a4461646bd862e40aa35ac317133519f633e81190c8a126415d467d8cea197640487c909c1194635d8f568c9f19cc33a8a088c67279c6568f29191916b62d68b4e8c6325ac2e989c28c4f31844e38f2918b1186e2e18a8c8bf304644ec45ef987e0ea22f2d19f1eb517862fe85fb18cd177e34384cc8bb319f46f845c18cbe1332169c2d3065d16b66438f2f13b916865868bcb17ba269c7948be485e740ac1798cfd240a20c22cfc123025600ea21ac51112e109ce139843483eb1a2c0fa401381da004a1ccc67b073109262fc82488b3b022c4b741538af2054a2c9c6cf1a2104be345812e8b23167c3134589a46e36e22bbc0dd205d15c627489588adf1a2c6364549810e3c8a29fc6a50cb2198431285a908be18a229ec0f51521149633d8df68a470c2c71a44f78cea1e3225dc601113112c62ff8588893319cc77444838a26120a24bc2ad0ae112163b6816288f301648ee446b81be226a232c42719e61db42334457846e20ea1a4c05706ce109c1ca434386860d24364444189ce0b6221ac0490c222ab220fc56b0b0908c61878230882f159497985a281a71b3c28a830f1a2a034a203c5150aa90ffe08a841687b318444c543c38bfe1b7a1d6c6791c090eae08c84b0875304640ba43a78aaa47c40a043a39946053c4f4439f997a185465f439d88aa123a1b7c68b09990d86608811913710d46050917304990d2e04592d68643016c42d431d8e2631120dac1b505bd05361f7814d0bbd0c16343831c85df19cc58d42d9893a332c02d839505870d942664279a3ae0b3213ac6cd1b9909ce3048aac848f0a444fe422f86fe2e8a0abcc0f01fb0b9c12340c59eae0baa054c0a90d7a03140ca827304ea024423080fd02ae11f435a40fd81521af40ca827304ea118407e815788d21c6a07ec64f0d7a195423082790e3502a60628157032a09cc13a80a9061e063c97181150292147407e833505f6312c3678465046a1a2c21a866d0732124c25d8555090a4bcc303822f190e1fe464b422f9af606a62e285c318a503f60ca827304ea02a4187818f02120c9c68b40c588ca1184036806b0d160312054cc4b015211940368ecd0a4502a62328273032a09d40488d6d06621a9c0af830b031e02a415586bd0fe21af4093803b0a8a32740fe84c3171102a62c3815701b6065413982750662312c2968d6d08c21a3c185818f02be1a9c17682ab058202440b592f30bae15b448085ed0586103c200847d00b634340d481fd1c5604dc35a80fd0a920a642618233005a0e5c1dd80a905b208bc3ab8759258a1d0449181a11e650b667ac8f5d1c863c64163c43d08d502a641080a90dfe1c149698741045e068474842c38d1e333c13cc4cf0bb109d60c588671c3109ce28a8c4a82af0654395809102ae3684976425f806a00e48038b67072d094e62d8692846b1b3c483423185c60d4a10fc31717f908660c58053031108560d7871d104901f6111807c841b149c20184510991082e1848cc9005a3b7a0fdcc1723bd07e60298ef483ef014c05b41f589e6231a0f9c5ed04c6116c692401192e600420f5c60b0612098a0d9c6752309065e2f78ebf043242220c3c58507aa24e20b0c311031105662e38a7a82a31aec3638a86825f15bc1da85a282530b540fe92290ea62aec56f410f8b9e29ea082c4eb0991035635b86c506a1034e367830f06a5032635292f30b8102ee03580ba818713a466540c1823236a425840a38c0a350203ec5f30bc101e630988ec80ef46ac7df405f8c1617b2021c6a1007b19cc48140198d723562008c8611069003e312862b08b617b2003c3ff0c121262002c4271ae9000e00282c100223c0477c8003000e2b0477f820b1e050016001800500223c040018ef9000e003c7848f0304163342007c00701f63c3c0088f01001e3be401e8e390006030c06d81f904ea01ca008cb250005003e00182ef0006030c00380c7007a38e400780a31e1209ac6768f051e1e03540214005953e3c12001c00300fa3c1401e8e39041e01dc7804003800600f403e800701fa00447868efd01923c2c77c8e3900323c0400286f310f648f403c84850182017c78a40798736161c0fa93ac80233be401e8447088a0042002cefd00323c0477c803d1c7201f400380fd1e0a000c0648f0b01b601cc002918b0b0e07aa00cc019125600f471c807d1e0a006400380db001e04a437986fb25a61d9c781863300f23c2203bc07d1e0a000c01e8e3900ee23a203ec01900063be400380db019a031c01e8e3901f63c3c21f807d1e263c0478387871e120eac714401980063be400380db019a031c01e8e390582006478083ab240500661608ef9000e036c01e8e3900323bfc03e8f0f01f63c146c4812880fb0324785843f08823c4c78a859f01a500660648f0b0372080400c8f050b3e01f2064cef9007a10f422584491e1e004678a80111e2501de0dc803d1c72080400c821b1e090066003800f01f60d2c7878f15087a167c78540038006006478080770147249c01e8e39158209ca03cc1ad0469006600c807796a63be400380db007a38e4030853c8033001c06680c70755000e77c800701b600f471c8f0900060064780400380ee3c140018f090087) (q (ReplayFast.packedGroup 6 0x1aec01e8571084200f42b8804709a60d9467281230d1e37c436d849d0d821acc24b800100750a4e8f88146842b0a444b4415186623d1a01ec6bb01fa0c4401e80e781ce27a201ec151042a14840a786bb01fa1a8c02384d30c3a2d5c59c84d916560a4c28e803d0bfa17ec5998381169d187610a86bb01fa04642e4452198ee04645a1421586221aec07e8151008e085428e85210c3a043c651461d8d46053c30e931516ae2ce426c803d0bfa2cac2418b328c3b1da43ea850b0bbf12542e4cc8f0b9e29c2290c6a313d226241d382a71fa6120c2fe89c6874f273c26c89c2842b1aec02384d30d8e153a0a8c6bb01fa0c2446a804709a60c44184830d0d8e1b0435986bb02a2369c2aa82150bbe28dc5878675074e04542e48be5039a0afc3b98520874f011c26986c70d760e9a2efc04709a61b1c35d83a70d8e0c2402386b30d820c4426986bb0aaa0c340a882150b92177a2f7c5c3110d177e51c85cb17cd17262e4868f10be1294627903f0999172636d81230a9729142e9421589a608522a4c5fb0bfa2f020a8c04709a605421f4c143028e0134096427185460a941538548845f0fa419c827106120c34359854b045e0a8c152854992022d62117c30d061209c448a82330a96466c67281150672369c7e9854917521724300822f1741152e18689150a9630b22e9c901065a31722a5c27119ca0454186830906720a9c6d38fd30a92152c1bf85d30b96180451e45d38bfa2ffa2a5c54b0b96174c5fc454b947629022a4c001061a09c467283831c760df446b859e87d30fa4138804709a6196c35d86c7119210868c5855487eb328449c43e984e20ce41868309122a3394119856d0aca369c08a83e91752308415385f31fa50fa633a81150bf61aac3b985c31c190ce61868b1e865b0d942b84271808e09c426986c70d76153a192c14f023217ba191ce3b11490a4e35d86c70a960f4426442718a3a011c1888309061a1aec138829301fa26e45d88c1b182230b40a784d917fa120460385fd00850a4e184851d06220c34149426b829e1254135429396e226e45d88b1f183630441b08495029e142c71387d884e3011c26986c70d761552135c3f5205509565ac8fc11609093e2e7895682af055c58e8c1911121c7210ac68f00d601b426683310659039e2e7896a808f011c073420f962226b408c8bd082972c0c4cd81191715039e35d84ef0d8e1552062cc1b163e30441b0871c808f0c241888339242a13bc10a903b018a0c241888339242a09542a4821509de40c407d824f061a08cc07382c109de3f54798901b008e06b4296900f041a0cc41fd80df208604cc0aa82710e3e04dc699928d25363a247b5822b101a342c1f480932091039e18483110672485410a84ef018a0954798824f2036011c07d852d061a1b1c35d8233065e153c807852707f6037c0aa81371ed601ac0a540c586120c4419c921509de08540628fd5058240dc296830d046640ec135832508423a240738293041e04cc1918724841f40ec82182d7204e083c51588071405108609b900f1f2e03ac080901484d709ac134904305ae409a192c30906220ce490a84ef042a03147ea82c10d8e1aec11985df1d1204dc2a7900f064a3e5c2af90431e621084400874e8bbf0c241888339242a13bc10a80c51faa0b0481b85df20860b5c8138aeb201d177e184831106724854277821506490316277830906220ce490a821520760c3435d80c4867313bc0a8421589de1b1c35d854f09de085419c8f6f09de0ce418886bb0d36051a19cc21509de0c4419c853d1e810ce629684ef0a5208542ef8309061a08cc07286e31e3a33f438f872524e646c494692070e7e1be40d283391ece093c7af8f49035a1d5a19cc309061a08f419c8f491eea48a41978f5f1ea60b04107861c8dc70c4429e45df842a13bc29685df0ece1b8c8d88cfd0ec51d9e27782150e7e49cc67e83110d7639d434d8f1c8dc714b427782150dc6177a3b1cfdb02da06840758f1d04aa3fb2371c759022a085429484ef06221aec0a086e30d360c2418682331ebe1d5e41283311ee91b8e08a81490a5a1b8c7a08155034203ac7b3824f1ebe06b47a446e3822a050418886bb0d37119c241891e8bbf1b8c67e92730e7e177c3ab81371f461a6c07581a08eaf0c4429e8e508d370524188853d02a9177e2ef8137000609547d945df9ca2095476b4215842a13bc29683110d8e1aec11985df0d3605bc23583fb0e7e011401f927319fa1b8e7c481371ce91ad635a89b88d3713bc7ed8cfd0e3e46c494d86f9074e04dc74d880d0aee103c1dd91c510bd08561888309061a08cc27786bb086a339437186db0a5a085409b903b09de14b436d8ce50d7610d410a81370a7a3dbc672813709de14b42efcff519fa49cc39f846b20d5085629e849d0d821acc0a38757042a177a169c0dd0ec50856091849d00da13148c583650ece051c09182d30d36167c8f082148d3700c415a82d5042b1a6c78e8f751ebe08547a9469b8f0e39d47ed803f0d351e1e67e92730e7e11ac839905f042a415a3abc1470a7a1b8c091849d201e3cc406f8757098a462c1b2806d0f0e0b4c00081230d821acc2cf8479209d1e1e24e86c10d661d9e0008f7e8eaf12742efc5df0ae20baa3a7d00f1faa412481b8b7720951d1e24e918c8e43379c0a787c10f92) (ReplayFast.packedGroup 6 0x15c41b2859e82eb22ec45c849d09a6136c6658ba106fe0e0c1ba8ba31752167c30085b1098e2eac24b8b58808f0c2418889ad005200340cd804702cf059c19f86e90f2619046ec41678c6a18f2023c0010d8e134c665830909b6048c00e85d900b6066c014800d0cde1acc023827b1c8e0cfc3c9876b05760afc32282a30fda14942bd816706fe0e0c1ba8bc116c62f8c0bb8cd70b7e28d20b3c05b02cd011e26984db003a17640cd8029001a011c8ea87930e661dac0bd82bf012a071412d416796b6152c5db4047862a12743638ccb061200a4006830d0d821acc0fd804702f602540ba868b1b4e2ef41c18167119e131c2d88b6482eb048c18486c10d662d7423c825a82cf0c2429040478e6a3e4c8e58dff057e2d6c1c1857b16c500a61848b1100520074188830d001a0c2436386c50466011c58b826b16762cd424a814f11221a8c348866f095e1f043e587c90faa1ce440b88090e92142c0ba817907ca104c28e8445012a2cb421b82cd0632059c0cc8f9706c6136443283dd1ca506660cc84d309421c841478de2863312948c684f31fcd0b360cc814f10be1294084918d09a604ec25087211f9e0a3e18c8d3284d700a400e80471676053c449830d162e24a436386c10d661274061812309d204ac135828f0eee1e4c16685d315fa0aa49908a0c859b224c4948a450a8a2d142d88b46851f1dfc3be902b05ea2bf43258dd11e9509ae4498929062a0c5c0fd8afc808f2d0c186800d0052011c0cd833883f704ac24e868f0ae2174c1b286690df6167a023c6a30cde477c0fd87350e721cdc3e287eb0f2e09ac58f833d067e0c5c0238b390e7a2c0a135c4d71bcd00a61888988801b00040068fe9022a00a40349338845f2b945a54029801a2854014800d0b9616fc5a7826f16a100a60068029160505de62e803b0aea240208bc6c70e1501b600f8848801b045436380c3001a0c441868360801b01b408a866f003a1b1c1178aa504d60464006811702ee083c0a78c730b9629920bbc26b022a08bc3638aa5023200340bb85fb14d105de08a806d045e1b1c552826b023200340bb85fb18e505de00e83110d8a05dc0e685ac82ef13cc0bb849303ea172c2df8c8282ef25143b487d5029e38dc285850f0a3a0f942ed919f0bda18ca08bcc790b96299a006c26b023200743638115045e2a94014800d0a922e1a006c22f00da1a8c3638115154a045c43b826b0cde0464006820f029e085c532411784d6045c08c801d0d8e04541178aa500da00a411982cd038a25143b487710ed61f5439b87e70f260e8c2a4819b23aa0cfc18c85390a3a31dc4868a71029e147c2798f4b051e05dc1f984930826143a2a4c01d12522414533826f0b7e31ea29cc19b16810e8e08c8b87143a0c960cd8dfc859b1b14716826b0232045411786c7154a32642f98a6d0b7e3222135c115003a0c44363826b09a6332c4ec84d7139d09ae188822f0052215c42c899b04d61a4c33f89e304de3e1c4ee426f8d821acc71d856518a909ae036822f022a20443b58945038a0c4436284f30282061c5a6422f862208bc08c8630845f1b1c08a80c30622273c036822f03360c44363811501861734192422f803a0c442fc801d0d8e04540618c80841f1a8c00688770d5609ec0e2873904b602540bb406d822a1b1c061830916220c24188806d0232173c4aa406d8612173c51740298d8e0454061802906120c4410740478a3a18dc29c403d822a2674582811901862e92014c30d06220074014803d11161a0434988110f86011c08c8aa91629011e188830d155226ba01ec30d062200a408a86c7007a030c062403d8d8e0c342698ccb0b9e28fa014c2a90d0208cc18b802909421bbc408880f04ae1dfc3ba871f22ca0b34946826f035e1afc1154029861a1a4426982c1022a0bac0a1401d86220c241198047045e245400e803d005201b208dc87b04ad00a635d86c709a6369c08a8ce5198a0e8c135831700520e9c4e7811b0aaa14b42318481138e17f45f783fb115d00a608a8ce504d60c5c154802902321ddc3c9932114e109ae18b84d30d8e1aec4c48b43167209ac28e854e874704546728b57191e04644f4406d803a08bc01e831705522454188806d16ae0aec3b492ab074640aa036c01d045e00f41848da7062219bc035831713122d0c0a7902b0f0a1dfc355879300d90bce17982ce80d70c5c1548ad905761da43b5877525561e4c7fe93210b6e0bca01ec01d0612369c48a803d17e201ac58882a51fa614842e68bbc8a430e0c1bf854880d70074184803d00d5052e293854e80d72f6c5888bd11bfe12546c9403d86120c4408a8ce5041d007601e8309061a0c44023801d00d62da2036c635067501ae35d86c709a61b143518b9313362c0c45a806b029e0a9c98a8fd30ed21dc43ea92ab0e6e0bd43af81790a9e1474285850d092a0f942ed84130e522e745c286db19ca048c2f68379198d01ae08a8ce5029500a6154876b0efe0aec8158115029e3394290401d807a08bc02384d306220c246aa851d003a360c46988b3121e215c48d831704d5007600e830d061200f4197806d00d608bc01488d3116624f418b861880530c3401e82ea803b011c26980690052007401e8311061a1aec711812d028a3af439782ea864b30e44e18b2b064a30f2210c08f04b500f602384d30d8e))) (q (ReplayFast.packedGroup 6 0x34062804713c2055c4ed85b512d1055e0ab865106120c4400680c513561a8c08b888f0ca20c24188800d018a26ac351801d022e19d44eb815710121ee44e9849502ce27147b2817b193227920bdd17f07de14ba0b3c651001a0c4400e80c513ae055c4e983811c4a3d920abc6510622003406289d3092a00744eb81570f9217ec2fe89db138a0e0471284aa82af1dc408b865106120c4400680c513560a9c2fd85f313b6279415c81c51931031600e800d0ca200f408b8047061203145ef86c70d66055c63f8167022a08520b3cc93029e0a9c351892504e205e45ca41579926053c08c8f990ee21cdc13540c5801a194401e81170612066c062816702ae380453c416782ce053c01e819b001a19441848a371c02045c01e80c50232066c15f81c51ce21f2c3cc8739067e1bc40bd4167822e031408c803d03360034328830907521cd48e587c51ce2055e7cc8bd8818b055c06283090ca200345f840c58d661b1c00e80470ca200f40cd800d022e1a8c15381671936246453c817917221a0c0f68317018905e601480c30706045417a8fd282cf045c01e814f0336007400686510cea011c36386b302f2083c5cf894d0052030c1c182f482af00343288c8e818b09e419e403d807a0c3460d403d861a00340628047184e00f42d78c22807b0c340068047007a03146078c27070616e45fd40c5807a0c3435d86e5182100f635d803d09a62074006830d185900f6186831104660c2400684a70d8e1aec01e80fd02ae466a01ec03d094e031201ec99d007a09546ed8de6822f0c3458f86bb06120c4408b86e5003a0c3413786bb02ce03f44ff8a0d141628040cd814f02f1059e35d80fd05220b2c0b38793067e0cec0cd831715f9059e3bf816716762bf40a786bc82cf066c39781fb02ce135459c41fb9646053c0fd42cb96162c240cd872f160e13540b3426f86120c444be80471306045c35d8951052203f44bd83170596158a0fdc97f03362c1c589817915e9045e0068b56808f00343288b57061a00343288c2d001a19441848bf1001a19446518047003a0034328811704de07ec61f83ec83f724a44928c93029e09c40fd8b9484e337fc8e986bc84df045c00e800d0ca2011c184826f17be2f645e7819b04e21e4c19f8291146d09c624a87c3095d09be98a87710e6e09ac0a78ca284d7386c6574117801a19440238119022e323a10ac0c318fd05e618b91d90d79011e1888047001a19444e940478d760c24188800d008e05e435082150e5e26ac42a885304de276c2fd8aed10ed0856188800d042a27042e88968842b1aec07e804683f71b1c36086b304d505e607e898682cf0a4423b85aa808f1aec188800d008e3d5c4c340478d760c341848311001a011c36286511356266418b86750d4208548c2880b0bf6071471689da808f3d5c4db40298ae205d439e400d8b9a00a402382a70d46003400e83110d8e1b04359816702f201ac0fd8271059a0e0c552837f1fa60c6417a884d0c02210a18cc98f0c02265217ac4e50bb20dfc1ba8385024605dc52842cd893a20fc42082cd131909c698a87710e6e0a9c35183ed1fa630f41c185fb192d07ee014800d008e05e498a87710e6e059c13883ed03f509c6006802902ce05e41888e0b008e0a9c3518fd300d6211c42289bb132217ec4e4826f139616fc4ae41fb9c1631da0bcc1670052011c15386a3001a0c341388fd31c1607ec0bc85fb181507ee2fd8bf882f300a40068047262a1da4955801d061a0c4415386a31fa61b1c36086b309ca0e14552837f0bb205e418c83391366305446e814f05ea0c540fd43398c0217d42d888d9180630042b685d282f34c543b887370ed21f5415386a31fa60c4418686811aba17ec4d98c1517fe053c8ef81790a62104c286431996de18045b642cd8ae21cf40cc8365092e3282147c4f302860fa401a84a5021607d46544271861a059c0148047054e1a8c0068fd304e20e0c1c485fd17e509c67058c1082cf00a4023800d003a0c340b3827117ee304c1c18d95181109c60b3801d125200a4023800d04e20b340a78c3b122601ac14742cd805200340238167003a24a418889bd109601ac4c9826f13aa16fc4b04271803a0c44166827113b10b36014800d008e4c543b492ab0d7a059c00e89291876244c147cb8d04de402a138c029001a011c98a8769054e1dc439b87d502ce1a8c00e8fd302f2310c1c1827108261d2464042718052007418883830702189a0b3c01d194a17ec0148047001a36b2023c1670612007402382710b9a2ed2138c3830b862f720b3c029061200740238bd30d420c444d2800d179223ec5d981670bf617f45ee8381177d059e337865c808f0c241888029001a011c138816709ae2f1c4d086a103360a3c5af82a51c8e18d47e9428f84e20c24023800d0052059c26b828f179a16fc517428f8612011c006802906220074138816709ae22fc4608bb30d2209bc51785cb0b41059e188830911f626840cd816684e3011c1848029001a0c347058ba482eb0d946504047861200a4006830d0d8e1b043598047174e1a840ba82711c662d62138c309001a00a435986c10d8e0c340238ba70d4205d431e88bb11720a3c5d5867f1aba09c40618123025606645228575175217d45d6428f8d661b04363830d0612011c45d88b904d7127424b81998186) (q (ReplayFast.packedGroup 6 0xc2c6158155049e25ac1488632873b1a4415f87710f9230ac2568e8e86630004716805d0a5e0b8c35e81d881af01fc34880010e3a0e7406b838106460f44246891d0df634e206bc56512f2075c38e86790002035c243848f08520dec2978d370da20f641988128873b01fc38e839d07021c54303848d1a720ecc48e471d88a2115448e4715873a1a3471683d1070e32d46ce439d890e1834716856500ba10740ec828d067234e41ce40c1942a29c44b580c114711c2e2cf8a4e8df719e43528567189d1bc62798be889ef13dc59c410d8d1a0b7c088814503460432377c2df022222f45a481448dd31a3c7b146e7942225947948a6a8dc714bc48046d78d1e127433f45698ad205ea360c52f00760b2c252882f02251af614e8c1c8177159434686790002313c46280bb1b3904a634682dd02520b8235ac11905dd1a6e26b8a6a8d27050c0a3804d1d751a0e02b818e8cff19ec33686b10971196e09a858886570cac06c46518cd61342322c00d04c5190628b864109720de42cf46418716127a31fcaff0281085612e821504c118f6093813e8c0b1b6c1ca407f8b8601fa0bbc6a502ed01fe34881a70d2201fc13784b380020ecc69f85290a4e036425980811f350d4630283508c6f0dd42cf4635855e0b7a30cc5fd130916b617184ff01a501fe30c85ad0d2209bc1a08d190b9e00041d9876d09e629a449c8e0b171204540fe827100fe0502319c795067518c634f8cb68b5b1a4413785ad0d22069c313c3b30ae118762e785f3151118662e78a7c8c2b173c4b145f98b9e29a22f7c3091f5116a625185a88bb711cc47545d98652152a2e9c5210731172e28985548b7f0c442dac0b30a36062a2d8cc490b96295a1acc6cf06b1034e6d080d30b2516ae31080d8843f16ac5b585ab043e2e822d5cbbd062e2dfa14ac15d05290bce8f38866859f0c44179406980d20b3a166c06905990b2e03482ca84e301a413841ed80d207b217ac06905e90666034819882ef01a40bb447980d211e22cfc0690b3d055e0348156864701a419140d380d2034a12fc06904bd04a603481288a8b01a42a245a980d23dfa2d0c069200116660348ade87ef01a41fb459780d222022bdc0691939158e0348a448aa301a4730454b80d23fc214ac0690529148e03485228a9301a47f0452580d2149229cc0691a190ca60348328824b01a4092447d80d211f2297c06918b914860348fd88a3f01a47cf450d80d22292285c0690e55136e034875a81b301a406c44b380d245b201dc0690075127e034849e89571b7c8e58dff022a3472250c2a11f391266816855088670cec13d88aa87eb361c31f8f8c87e72ecc5dd42f38c2202cc13142a985520c5c34082f31f610fb62698f6487d33e2c02f41a9835231221d4c6a118790e8e33682a180d20a821b1c60b0d910ce60fe8afa80d301a46bd833910e50d863008984867b17dc6f743398b9e252a034c06906720b9c4a5833d127a16fc439433d86721a346d189310b8e21ca19ccebd06723774365872e86730bac034cebd09e601a40a343198cd2197c332866b19e216a215dc499057619143258ce885eb19e43538fa51cc10b3e33d8b49096611e214ec56b037216120b8c04d010505b60b6817102de3e820b6c00302da3cfa137c5ef0dcd094e1cb83930c1a38b2088c069009e06e443a826f010607fc06380cd1ade1a34088859906ca317409482cb13e22202088cd6f037207fc08882e709ea239a088c069009e06e443a826f03fe020c0638d6f053a165c06692e503be0c6434682cf038a044417a822105560ce41298a051651094e1298bbb18621a8c2fe887684a70a8c15c87710ee61f2440c8252867330dc2e78a4a85eb01a402781b910ea09bc0ff8083018e35bc14e8597019a4b940ef837b12e9044617a8069009e06e443a826f03fe020c0638d6f053a165c06692e503be0c6434681d9059e247c09b82d5027a2b7c3368221022234740aa85d10b9a25a218cc37d19290bd60dc826f123e013c04180f903b207fc17a831904660b048348ff30abe3db218cc319077e419218cc04f03b208cc160891f077e3fbc2af8f6885eb09bc167833905ea04e418c42f5859e0bd219cc04f010603e47dc813922690c661df8fb485eb0efc89442cf84de013c04181b903fe031c43a806909a60b3214ec04f1ade06e414e81fe859b1a3c26689390cc619ac165cbc312e909c60fa84a31d0109be0dc8201009e06e403483df000209c41ea829d04de22942cb8875189e198c1b7429d837224740ef427187aa0f7c0dc806904e109e64fd828b148d09c68b4836e821b04346e281de84df013c36b40c98192025a04dc55d0c2a026a135c4330dc1095602f845b1f39085602a81de841f1a8c5f841fb861233320f8c67502321c1a06bc0cb01ae123a0f7c6b5135907b62b985750b3d067633d89b482f70fd48cf4167950a059c6524179833a28540b3c1cb24c9055e14e832e80e7010407280728117022c133927e822f287c51384d71439031636186b70aa9011e0238c650c0a2b9a023c6030c022b3a01ec5fd103d00762ba81c2801b0c4418486c70d6608cc00e800d008e045c01e8651018a26ac42a89e10d460a9c0ab89cd0e2a030c08a93150ed21dd4955817913321a0c18b86bd22ca0b3c7d88cfd03de07c438f928d0be608aa0abc6510622) (ReplayFast.packedGroup 6 0xa5a0fec1191a5a081a062c34101820e0408681fd0cde13fc2e78169084604a435587731e6a07140628e2c884703041a083810b9e05a403f866f12a62874512869f0cb90fd63678554868301fc2e785c314d22a244b18a210c3a046434f82d085ef1b3c241410d821a03041c183410182108c086422f87de1ff2086c10d05ee043411742f796aa173c03f842913fd043608680c107020fd2086c10d07ea173c060807f02d2136c15282f709b213ac53389611922081a275c66f09ae25744f98a5914ee176a26dc1690d2219bc50f8a1b144a254c08b8a1d08e61a7c29b86b50a3a124c26d42f785ee3ef21fac5cf0b8613da154c69f07e907f615480c107020aa40fe8339870603020fec2a9018207f4270814483fb173c2db8339159a0aa4060866f09c213ac0fe86ab0ee6278c7e08a6a89d7030415484e10b6e01fc5cd44e1a5f206c2214c6810d7d0bde34f8a771f5632b2154c0c105520dfc19c84630cde173c2e182f685531a4468c83390b862b8415485cf00fe10a45cc4339818213ac2708383090201fc2db85cf02d204a427d84d914d6259419c8a2289f7173c50a44eb89c2030427585b70b8613ec24e83d106de32ca27dc5c30b9e0aa406084e10902294403f86911a321854534833914411386060807f09c213641c1810c89c3030403f869125f213840d344f78bf221ac30a44e187661a2c18f86530b4e199c3308cf089b713cc79e44d99c7612e60ff845e896713ec31b84b88633195c18c44ad8d461a7c51a4491892a37a2236c3070bb1117e345883688530a947e98963023229a2211c49d03e90aa634f8e950c61030615480c086730a9410342a988460ce41548e3b00020e3c24f837d0e160ce4154800106fa10a42b2838f0d4e174a214c423067215944bc81c505520e242e6807f0852108c19c856512f207147f48e1709a60aa41c78e3b00020df424f807f0d1619ec00083a70d621f1c96e845e88530ea45bd8af516e62d6c2fb887688470aa43b6846d08461734154851116560aa42e683a9085222b2236c5cd07520aa42d883890cde310c4e18ac30bb630ca211c5cd08450676308819c85eb1594345849d0db60df417a445f8d1633c459743f789d219021d3c59f01850bde4fb8a8912c6297434f88ea85530ce42b282a91fd217341d48979038a01fc33785cf1432294c7108f3485533a3c2e68b2b07ee134c19c82f70b9a10a41d3807f0752161c33787ed0dbe1aac3bb91cb0f0a173c1548b7f054a3cd47e981c5022a38b41f9c6c5018a2e0423642a98d222dd45fa804905520fca1d3cb2b075219bc40487c909c2270a17bc3f709b210a419c83a70846117c7f48f2505ed117e26c83a90cde46aa211c07f0ac10bde71685f10d6e1b0c18784d90752134c33786ab0dbe1dcc3c287c51bf204540c4814908460bdc55c4423880e2e0473b42f78d2230d402482f707e50e9e1fb833900fe3fa426c866f074e071421184298be617fc55f4423875207c43558ceb13190e9e26c83a90cde38b42f886df0f8a13841d343f787ee173459581c500fe385c2b043f7867238b42f885cd07520fd2001c11900050e7670b8a1481470fbc05143538b121d4a19cc69104dd04961be81248663009c4f542f986220eb202cc05500b2063a0a2c5cf02890b562e78950827b173c09e424f8b6e093a086c5cf02190b2e25286e8858314543678490851b183c47e424f8be617f463441fd8d3e32ea0ecc49f0e1501fe2e7807e82ab16dc53540d786a6153c26d855480ff035c03f84b30b9a295a0a2c5b7142104fe2e785b70d3629fa09ec5b7148504be2c082ca82531a7c54b407f80fe173c06b410d8b6e1b9c53f40d78b6e2a4a060c5cd121502ee64f89fc80ff01fc05d868d00020ecc6ce81fd0a1a1bec20b8e548177030403f856512f2075c71d8679000202ec26982cd076a0edc01d852f02521bec06b810c8177030403f856512f2075c71d868d0cf2000405d82cd076a0edc01d852f02521bec37780d785ae18a459740bb818201fc2b2897903ae38ec119868d0cf20b0400080d7027a04ec05d86630d4a1ebc3d687b5027e157c66987a3076a0edc128824f11561b0205dc56512f2075c71d86790002313c05d803b05aa15ba06bc0c100fe15944bc81d70c1e035c34686790002168409786630d4a199435882dd027e334c1db91c10b221b6412883b5086e093a09fc4bf082d04be03f8565018225e400081d70c1e38ec33c8c4f017600ec1fb866b06ca04bc66984610e35030603f81550b0601fc0aa860d028a03346ba8aff1fd2181c36286c30be21a341db8d9d0ae2105c72d8cd30ca2124c2518deb1f2204fc16b82fd1b0e030427b81c915ad051603f81550c0e1a340a2836906ca105c669414580fe055435785650cf20004627814504a614bc292414580fe05543038629028903060a0818f09a603020a2c07f00b601441c785650cf20554357868d123a16940a288c50281051615582d5028a18f426985cf0181055603f8e2d00ba05540ec85650d1a0a7419c845f1b39055603f8e2d0aca19e40aa800123e6093e02e852f072604a4623873c82ab01fc7168713000201fc33c85651c5a01741bd852f02521a4419886d107120714346803b1fd20a7419c8d9d0a7e18a44628131051a124c2118cf30d920e7408a83150d22050457f8c6305f2))))) (q (q (q (ReplayFast.packedGroup 6 0x230c13b8065113a194c4508447100a079495181af0bba47cc119834a8ca7009401b80390a71154601c81fe8a9714e404b438d8d4e020c0668acb0ea50c26019854b0a6d0a4e2b3838d0cf20c247ce805f0aa2148457883030ca620cc2c888e10525092614382488e2f34c40134249839209243aa8c6e86a30d445208287156516260eb81d500750cee19d833f0b12066c0f7421381ca01ea108c2110436084c85c42119d9e084475a41cb83961c5c58c81c915651c6e8dd84c88caf017432b455b89de164a0a6c55b0be645bc0a687db0f6e18bc20a42f186120e3417885210b211c5619780968df71b3c37d470d838a051237dc6790df51c1e33a870684b3131426191a880ab015444f884f04b24642070c0e101151c2e27a881a8bab0f1c2ea439780420e5a37dc60d22e118d64b3895512be253c4ad8ddf12a5112686084492191088e111894086a30a4414589f6850b0a141a8453b833614ea04dcca719262c8404d8caa8a1b18d4286416d82da40340b68d8f1f2906d6347852f036918d610086348ddf46a42b746358d1e18d20ecc37d03b11ba648b80d8809b13bc069804c8dcf14440cc46e38d4a181c160400f8ace003a36cc05d00751b2633a8a0e80fb1f8c03e46c18a361e4203ec07d13f91af633986bc8d7f17fc2f989f88d7b19d459c428f86f60e34297404d809a0a3c6de46b58b8e25a20a8c69901a2033c27a80fd0d7614ac1138150892f127424b81988d5315642aa469b85563eb20bdc57302f5072e2bc81ca85271a9414944b3811e09821b1c6a506c5127e24f84b280fb2a4c03e8a388d2704840c44295852a07ea346c0391c791a0e3bd832887ff4c541ff8fba8933064c24c46539f5a095469b83288af7184c6a544f98d4229ea00ec2b100390c4e006831286b3194c13142938ada15ea147c4f905250136277828f0d2601341fa86c706b10b2e01b82ca81af1a948e0809708ba311c35686b1097e1acc3538e5f068a000406b46818ce6284a333c2a5054e285a2f7c28706a10d062f1813e852b0d0441185ef08b60a52332c5c30b9e27da331c9fd151a3ce450a465d8aca25e232bc05704c5049e09386828ca7014c2b7407d80fa2a5a147c2e3051d115e1c7837d08ad0da65a4885e809b0da4277804d028d194624e84e90d1e1f1a179ce31012d030628a80c105e50da6277814285870da41614523870e0ddc2914125871e0492323c1191b263f0231ec6a3147118de345825e8bc7326405143a38d4a0e8a13cc5e304f107060e082008c67023c0638dce8b9711f42e5463191c2132a2f1c2910bc518a62e38ae6820f46a4083461f8b76329a30ec5c714c118562e38a948bf329bc2e38c84818b015406240ef9dee03ba2f1c2871569176e1f283568bb328dc2e38be48ba717fc2fd89f68b6f17fc2fe8ace8173063c05c81888b6311f48d045a98be637d22d3c27b1ddd1556338861e83f307e42aa45a58d461a7c5f640b980ae02e22d0c6a11945164617e833305fa06448de458b8bfe17ec57344018aea100205cc18f0172032c8f342f18ae60bc22c4cbe1183e0c5c5cb458786da17b22b7c9df04b915a6453888310f113461d784d08447221411188d089ef457c27b45618bfa17ec63244018ae612a48d7862a85e31004178455f8bfe17f42fd8ac8809b01348cb455786ca18122a8c40106ad152e1da83188a8b0284645453f86ca46d229bcd630b5200ea27dcd230bd90e66352856d07310e5e01b839689ef30c42398c4089d738c404b923715ba3c9a1e0c3c11d65136e28888fc898f131c2c6858f2259131e860858b21950f0686083c12189003e00785e8895b12a4315800f0ae646ba254c5e90bd6024c150423ba10a3d3411d90aa890744b42c790ca88af158c37144419a7615142bd4429811e3722211c647095d106e0478262839727bc38b81cb153910662b28568880f138c3a343f381ba115a011c031004505560768154858f039416343e98d9e101a1a0c30907d10ce62948c7c85ab19d444a42a98cea1aa20f9c1f30bd10a5e030925a84bf1a9c2a8424f8d0e11020a6c5f70299008e011825e82ab10f438641458d4621da08bc60b167d04367f2854a8183145473b810910cd028e03f85b70b9e043451180a301820a5c0a240a3814603042e7814502aa043403f8691143a289408b82a8828b04342e785c300fe2882051c76d01450436086813f8b9e186a086c339027e03042e78155028a093c08680c100fe12b426c8048849f030409f83810b9e05540a2807f0cde207c3f1810d049e06c426c861300920b5426b8a6d14b208bc53242d594b627d45408a330bc629ca127c5cf018205546ad413f818216dc2e78155028a2a3c34f8383027d05561c08168828b030414b80a30b9e16dc0608a8f0d3e05141c18154828b051415286810cde13fc7de86ab05a21dcc08a84a91e6a45e40e2855712f20fcc2c2413f8d02030409f8381049d04fe09f8f8c852f138434583b3082e1032128c7b91cee025420d40c584a234aa051c0c5028a031416a80c1018a1a4468c838116aa1a7c03f866f0b9e281c26c89eb0146282a103c4ff07e9031608685cf0182031409485c30a2201fc337838314421874544896305a2131c1bf881f1012124c52e87d50f7229d41f7841922dd031606285cf02aa173c2db807f12ca2a3c51182a50d3e) (q (ReplayFast.packedGroup 6 0xf44409403f807e03746d98db7081e10ac05291910e0a43243a08ff882174144004852d08d61cfc939820881f7414408590c5001203ec00a8139218e05ac296812121820ef421e81bb9fc6051e0d080170e7504861ea82668217005409c83dd04cd03ee06f905081e315dc06e82388013048400483bb07b60f741e88eb321823f8c07d90c301e23fec7a687a50a7a46c40be80f681f73acc86090c7021603ea090d0c5028e048412c418388223d320a3d0c500120eec82880ed028e0f548608fe3087a005c39d81a50c720cdc0b8c623216d005e91a887b074a005c95b4147828e0486279800880474ccc41c40098046430400481391d6604848288fe3058e121c8624121804643047598121218a3acc2168f4d083a430c1e380f08243008c048c08b2181002601190c1218e05c47598091081e042c8629051087a0f140aa87bd24ee4af400483a4821710b420e8f4d01e6430a048c02321820f140f180151f220d9c86180f31ff63d343d286e10e8241440b58ff921921c8c24490c48047016c0f18db31b6e33541b28393081e024480f802310be042c7f181210aca358a090c36507360ee46508d05218610e48648cfd0a0a1c7c3c4885d07f1008e0f1805b06ca0e4c66a851b044a04840f1805b19aa0d941c9803b0ac6008c20990c7002a2bfc75983cf05362be45258a4d09ae206c52a402383c636cc6db802303762312048c1e300b633541b283930c1a00546d98db701220424828826d218e12fc09c90c91d6604b40b5851b02fa3d340c1803f097a13041db84790476123c1fd8533218909b600a84d304cf2bfc0a341e389d2078c0a34259a18e14d482841e383c605c600a8170846f00541e581711d65086e80f820999fa3f8a0f1c4e9103612741c181d183ea069a07dc015089e123207bccfd203d03ce1e280f186ba110c704857681b7104454d4015802a0a5a043c43b2185005682880f31d6600fc043821b002a431455386f52536036c207841101e1036e06d80cb0a8602940e88fa681e703dc12c40f18eca430a045d051058e3f8a043d0c9010e0054862853320a1021e86480fb2182022c7a6808700ce0054862843f01b603cc93f80f1041103ce0f18015218a10fc10d80db019a03c43de847b081e104469190c281e3086c95e8576811703ec86090c901e642dc0338015218a10fc06d80f1257a022c85540f181e642dc0338015218a10fc06d90ab011603c493b823681e341440788eb3043600260048aa6846f086c00a90c5087e0e9207dc297219208dc07d81e39d6603dc13390b681f703ec8618015218a10fc10d80db04da1bf43df81e284db086c2bb40fb802a431421f821b01f61ef495e8267216e03cc07b826d1e9903ee10d8015218a036c23d84111e9a03cc07d4237846e0a5e7a680f304b342dc00a8639218908de00a90c5219210fc10d80db010e3f8c03187ab0f7611ec070c40f0822038210dc015218a0f34104ceb301ee03ee31c90b681c3133c861406182e60d1c12b401581f603d407c90b71e9a3acc00a821b05a5005610490cb01f23acc82880f51e9a03ec85b80c71b6636dc95e801507760f3c86383f31f4e08dc03084b523160d9402d859b0b2a094c25e825880c33acc030844901c108de7598237078e430211bc3cf097e431a0e8c16b02de185c80f4131846e42aa00ac01501f2051a00ac29d002a430c2238296802b03ec85b80f51e9a414407c8eb30412432c1f98fa7053a0f5c7f186f50e8a4a6c379887b007e03340638db31b6e0db41cd91b5097a04c457c92b70216005423c84e909de1c2c8428a4b149a29541f882411e520742223c0db01f642dc07c8eb30de601846b5826784ce42aa1f9c6f5253605cc1f990aa853b4304379887b01f23acc03080f51e9a03ec85b829d0886112486185411fc633f4234901e853b4af4070c0e121550a5e25f90c884db15dc7594259969211e2104c2092182112c07d90b704da03e475980f51e9a00fc04380db052e03e475980fb043642da104c0fb216e09b407c8eb301ea3d3401f808720a2036c06680c71b6636dc1e88365236a096425f84bd21923f8c22682970c9a082407f91a90db109661e880cd06ca46d407d90b704da03e475980f51e9a00fc04390511b6636dc14e8fe304b2111c8c390c284b30d9406d80c7052e193410480ff04b21b6214ec0f91d66414486380fb216e09b403080f51e9a021c06d80cb219214c42268d1b02d605bc318901e83ff0a740ff44338cf21b0218bc3170719108e3428694877f1984209860f06f625e41c083bf0ffe10b448f889d0c7222da1dfc6b3077e16f413043bf8cc21964352842307ca470420e93c1119a22dc22d83bf0b4625b44614423812e196c91481a28827347418885b502120244167837b0b110a4e016829287ff3e643b487d50bb61d221f5c19b0f321ce419f85a71ce50d3633a86a30bfa00f435592ab06990e3668e8115262a1dac3c98432857719cc15d434d8ee60ffa1a5c2bd0fea1dc42be87c9084509f633c86e284ef176c28742518fe60454128421d94c22cc40e48ace83cb1f4426f41c78e0a104c222808d01be15340f3819f038e087413e9174835f0fac0d7834d1f1e2a8a0d7ca8b069a2b9a012c0250d4a1a9c01b8039035e4bac2a541af8aa200941c68037007206bc29c8134835f00941c685510fc2) (ReplayFast.packedGroup 6 0x14ac06781dd08f216045a440158b76236a009c4c307660ec4278872f0d761ae435686b707061b3448a841f0b0a0e041ea83870cd2004c64c891510361a1c33c82e71ffe46ec2958deb0d7a1b8417f92d904c6027435f807d103d004e1d783b10a56033c0c986930075002e230862c801341440058017218a03b400990c3088a02340048fa7002a36fc7f140159fc6005c00590c50a6603b400a801b216e008c939873f0e01008e00482571f4d006e0048fa70202002c00b90c50a6603b41418868802f00247d380171fc6095c93991b10e7e1be400d80bf033e0cdc8f88eb3004601ca00dc00b1fc600247d3810100360eec00990c3088a02346a1864d01ca42dc2de8eb2804709fc1d090b6803700247d38fe300363acc02080e500ea046c379401b8046431c1ed80132186006c7a6842d09de121a011c017001600247d3853100de010455392bf1bc9005e004803f1f4d002e00590c9097e01140118055002e014c1e04055a192011400a845319cd014e48f8f4c8047008c864401780123e9c0b98016804712fc8608013218600240118fa6808b12fc8608013218600247d383bb00473fec7f191b304ad004e009800a802f431400b90c700a6008c0228eb3104208cc02a8131216d015600a829a808b005449090c500a60114207862f158a432a022d0c52182005c86380e300123e9c02280a50e121efc0aa905080470ef401190c080a7005c86390c500123e9c0228015218610440298eb300aa0eec57f405580123e9c02290c5218e430c20880531d66005436989212181014e1e580f0802f43140048fa71fc6005c07180450822095c2a980a4802f430c009c01307a60f7c1ed90c11d66022c86240138046005c862841d0026414200bc0911d6613a46798f4d00a60d9c860843d00a20e4c20780091f4e41447f18543002e1bfa029c36708c643040048fa707760ef41e090c700a2119427483931e9a414420785430e063f8a011c4cf081e109c7a68fe300123e9c12b871f2536150c828401b9fc600247d3810100c605cc06f8045011a00546d88db504ae018438f9273236214b494d87190e7e150c08f811d081e129c02883dd072612241ad90c9038e006a009c44f002a004c75983e10915004e0048fa701ca004c37c8741004600fe0b581730a7a3d32011c44f002a123429681a0802703940048fa70082113c00a80750776122a005d0c7047e002602980090016008c860803f0026430c8c38509080500fe01190c100a6431c1de83c500de4312009c03f002a002c1358f4d001214b4221835d1fc641441d280df028e1e943cf816f23621d0480f8133034a185c18d8191217d002e00590c50046430402990c723e23acc1e2800b218a47c4759803f0a7a3d3402d85770de61be443d87d10026129c09681090435004e02990c71a8e0022005c0232182014c863843d077a002c3dd80171fc5002e01190c100aa002c02990c7077a10f423180090a5a004c75980e908f6103c1f18f908027008c8608053218e0ef421e8463001214b47f183f520a2004c07680170e76069414181708017014c86383bd087a00fc00a83672186002c3de80671d662bfc1b990510dc2060c0aa4067801214b40748087030611ea005c053218e0ef40054055a182014c86383bd087a00fc004852d002a01541b3837921861b847a680e301b5015625390c100a6431c1de843d001214b426e87cd0f9e48d43de8ffb2186132422c8a5f1a4a103c7a680e308f5008e02990c7007e0024296802300aa3acc1ea885f094e3f8c03390c5046e13743e6833910f6185c07b40679fc6008c01f885f0012019c7a6905100e236cc6db807b080e10ac8c885290626185c176901f02de1cb202ac023007e002402a90c507a2026442f807b071209ba03dc3d108a20054245405580ce3d3401180e100a6431c1e585770dfa1efc37c874101ba00fc004852d08f610fc8648d9100aa407a033c053218e00fc29e90c500ce3acc07483cb010e1ef495e809f00f642143ff8af880cf016c00a893a804700fc004852d002a03fc7f180671e9a07dc29e90c500464adc39387bf010e2bfc7594087807e14f4862801503ee014c86380090a5a03a41e5808680470eec1ea8eb301d2021c3de92bd00f6008c57c40679fc6042480f80ff001214b495b92730e7e0156235905080a713bc004403f807e3d34828818100a605ac004801500ce10b4090805500df47c47594055a18214b46d98db701ca068439f8741257a0154842809f047a0f1485b90c7069e151a02ac42d1b6636dc4718055216e42ac224859c80cf00fc7a6905102fa407c044816b001214b486280ed03421cfc3a192bd0f7e01bc8608067087a346c07d8eb30782084c04f80870502421406290b681f7431403790c1087a4144004852d02d603b409c90c7077a06ea037c01500de2484759406f807e3d3482880090a5a05ac86280ed03421d0c3df873f257a01bc07d8213013e421404380c515f1021e2078427010e11ea07dc3cd218900fe004816b0a5a03ec7599051007e431408583cb09de431a085c0dd03c500fe085901f02fe414407d8eb301ba00240b5852d002a36cc6db803f218e12d41ed8547085604841c881a1218215e430385830e7e122c05188390fd2115426385d4807f03740b5852d002a00fc09090c1078a078e11485768243))) (q (ReplayFast.packedGroup 6 0x13e35289010ace15d4305868f001a127433d84e9014a03741c281df08360e8a01bc0af01b100be01b802f006a167c08080dd238a0e5c07f804f02760422027c4a5055e00d46cd804e81ff0084017803501fe0efc38940dd894a0abc010802f006a1a3c68f84f30de21e0c1e8810b0222267c697858101ba464c6234111805e00d401082710401042e3fb802f006a00841388009034d040601a802f006e167c0e2810105ce0b8c09d810900120f9c005800d0c22042c9a886448217184410a4109806e008412982ca820307140808108809f013c6544109855e00dc0108035005e167c347878319520ecc1294101855e00bc01b84a5004213cc19081390cf2068c02781b481ff19e4147812e81f71aac7e98773054e0afc51b81c9155d03de2d48f7908263a62078c205032d03b65a48521056902de24e84cd02ea132a05ac0b5016e00343a540eb839a18041a540df81be4062074c2870a89039633886c8804b009466d40e392c616bc4b240e18b8e295a06fc035005e19041cb40dd8cf2313c34782c30075036e188836281ab19bc30c80d38bc6472c79240d183920512062c5ff002902fe28a82f8817717fc6f086de81731adc13140178622005a052c56d02f5027e1738150813719ec26d40078c42001a04cc60b03e502462fe8470811b17dc20a408b8ae6161a044c56d0801021e174850101a5020612082431f5d018635385650cf2183c71d80610c6e14dc155830880fb092c35c86e480f70afc0e283ea80ef17fc56140758cea0f0c0e48e6a80e7157419e40718cea12aa037c06f0c06073c145824d0cea46ac15f817315c501be0e786030eb9019e0e782a715a10196186836280c71444127406180ba161202ad123223a0f1476c4053829e0ffa027c6791db5013616489ff13da073c510404582f22a3446f8ae8808330b4657819b13d100fe2d58fc2804719e4146401b85c6013200cc031003e024c02f81e0802f02c413040158cea01da005c00b1c5e01fc17586650532170c1a88de10b8601fc2e78a210bfe1aac3b986628017002c31489fa80170a6413c81db035e42541758d970b16346471786ab028a002c3cc87610ee6176401381ab049a0afc155831502e60bf418586b513b5002e52385c71845002600985e315323264005800909c23e6a005c5e3002616ec65e40098002002c1c085e31932004c00483dd07aa0e1c1c1837707be04dc69f89390b0a25e435b86c30d8a23945b0818f11ca147409b80170c4a31c400a803f0a5e3b843a688290045005e3458416802b23943128205007d002600584f3030e004c00585e3002a117c65e800919320f543128018802b002c1c0860f11ca020427985e31932004c6c283dd07aa0ddc2bf8015063e102c00b80d50081005e28584c8802b002c1ea83dd19320e0436186b7010213cc2f18013197a006c0df820505ba34fc2858c6b0dd20e7c00b913908e60052020c279212a44147b091070822087200dc50d0405002e088845f009e0f542c1800b01a23754315800d1c0e10a416d84c7127d002e2c1858106ee0e0c1c0801b0222117c0098589001617a4279808107ba0f5405185e91aea044401fcfc7073e32f4662803f08622b1c2018040807f005401f84111ef6163c7aa4041995e1ff46384023997a026c239816d0089002e08883d508be002c57883568017002c69f401b8cf2004c088845f070216042c1801b00820f7c1ea804f004634fc3b285ed0c4a0bac263404187aa32f405180411a7d006e2c085830702044422f8013003501162dd8968804700bc01a82cc80370f540888d3f003604dc01180418eca17b200dc3d507be1e0c32f8d3f094a02041ee8037005e013c088811314be17b40228041003501161f4852708da1a5a020c0a30c4a0e7c00b801508e600fe872858f22a5008e31280090032006e0518cbc8033163424140178c3e2a0a00ac5bb14c1004e278868700261e0c009872f0d6e13c448a80150032044400b40199c5a07042c2401580261a1c1c184f110361cbc35d86b70d9a117c00d8137099224e426680410cd60e04472876500320b9c2f68d790d7a2b346f591bd0d560cbc3cc801503de18d498d89b8802b0cbc6be8c75065e00546be401b802613c448a801789920e041f184530e361232009c01307621cbc35d86b70d0e0e0c36684f10036008c00b831509961ecc8cf8493094a1614020838107aa0e1c566803f25c20b8201fc7290ce637ac40487c902ca12ba011c72f0d6e0ec400d80130e5e1aec35b86cd0d0e245427884cb0f66129402091bd00923b7200bc01307661cbc35d86b70d9a1a1c2788023002e1fdc1ea84cb233e12942c2804119c20a641084023804600fc0e286870706193c39786cd09e2369c35b80130d761ae41c084cb0926129402080b90176045436f91cb0f8a0afc2578b38808310a4191403f80261cbc35b84f10081008e39786cd09e21adc1d883b3003647040098915070600fc00b85e5004501068cf8584802f1cbc366801680471a443fb864f1b4e18941dd8a97004642948a4914719c2023422290d10be6019432786ab0f3201045f7833b01d614c413481e503cd01064ab8a0303e228fa01fc64f1b4e189400b914b152e008e2f9926315423c6c524401b8ace0e0427d40178fee0cba009c3af076213c439786ad0d0e245433c84c30026) (q (ReplayFast.packedGroup 6 0x45dc21787070206009a057c6c51a620dc204cc0990c1e043a04cca57013204742f883a9015e171c624860716f6005455f40af8132044c36286c316aa1e6c3038391060a044a04cca570b8e295c04c82ed0bae1b1436186b70d5e31241d6811e8133295c09285bb17720484057860f013104863068098815f2af408e8b79164e3efc3b787510bae044c13a8c2f015e04844df41258512044a090c4ed0091047e6288b2b177a0924561411d85ca044a08dc0ab01621a6c155832b060609540af82a08227295c2e78c528223072452b410f81c23122085c5fd0e1a326205fc6cf018202fa01bc0370ada0952084c2b12379041e149820a8203046456d401f803e00cc11385910cd2197c12f810d019e0cca07ccc0d05e103ce307856719920d5c19188ee81e30c2c75540d18bfe0342077cfd30c960bba034c37d0b3e15ac034858481db144c1df802281d719e41b440e9a682091c55b40d9839a180407586490c9615f474684ae812317f42398090818f1f540a7827680f311cc03c84b081831a941df82f2815f072407440a5821e328c0528c3d02b2004c64b40a58ba229ea04fc5ff03362b8a04cc5c71891024e34482b28123051416a8803042e18ea044c5150d9e219c24c80c0810b02cc73b405d8ce61aaa02bcb31130e028455140558112017a027c0ab016202cc0ae815f007e013c256403b89da09d201bc60b0d0500be006876d19ca1b6c017838906fa00dc0918c0d0c1e16242b7403789c600dc2018407006f00bc006801909c60e2401a8e3100820df430786db19ca1db424e867b0a52464430b8037194213142b286ef169210a401d403781463f1c7bc800d014a0c045be8c53006e1e743db8c71194632fc1f78090806f384c70783bd1c0500be017861109c600d401b8349083a01541fe91c10991015601b8093005e0de436d8ce50032003424e867b0d4a0154345856d073202140764055805e00dc20e80350692024c271861119ca00341cd81a9079207b413088cb013100de017805500ae14a40478527006d015e2718035093a132c345801080ab0064020802f0c220034288867b086e464420340418d4e1c52017c01905d600bc3b680350032127402b84b520323e0c0638f8506d6010402e809f00aa06a204fc00d013d02966358332813f132429481630b8246f202ac32f16fa015202ec05f0145015688e805522460ef404f9120808300bc25b876d001a19ec02080a50145015e0178057006a3e1202bc0571e6e00bc01a9067015e41a4208805d018e41941de84e920d5031e1b28f82815f00d405790650aae121a057d067006a121c02b8f37006a138c835809f01e63a4a04fc0f9041a122a02ecc490b8630c2017c4e9006a127404f84c9015e0d941db839500ba0d040178cbc815f132429f84ca813f339401a91bb0c7d015e3b68467011e00d427480df134614f402b803b06ca0f240d44085a35215d404c406d801a067401a83ad049d013e01c806c806b006402780350d7212dc70f86e505d501b630585750201013e1c184e504ea12740e84035806a182c1ba838506fe2a940918089020100d6272849d1bf61db41bf803507060e14006856f0d6e1b940d34035806a0dd41c2800d021a013c1c1849d070a19ec3bc868706fe21fc0e28383014603bc3458687197a0e0c3548cb880a31484181403589ca006401a8c6b066a00d4028806d0002048c2728375070a013c00c859f0a42149449c8205038501b61c2876d06fe00340368aa480a312740fa803509ca12742e083750706013c33d849d010a041a01ac03507aa0ecc1c1849d070a0dd4027867b1b8201448d480858d0e069a028c4e50b3e050201ac3d5076600641a08051006a00c4210822d04060ccc3728345107221c201ac01906fe1db40288335070a003401a849f00db1b0c2b74035870a0dd42908035090a0c0a028c34107620ecc31683d5093a00640ca8d1f0d0e0e7c0788a98809f13941bf8019001a1abc3588d67132e0dd43b683a70ade1a9471880970d4e13ac0dc8335026a0f54635402f997216cc6294019805e027c027800d0ae213a439e845d003200a41da80510d5e1ab406b8cdb188e12cc0ca85cb0c090146347849d0cf646a46e18d2f0b31006639e857108ba13a43b6802f013e013c00c868f093a19ec1bf81f5075e041c35686610d62035c66d867f188e07e491b402f813e021424e81d1005e15c4274809f1346406403683650b3e00ec0288140805f13a424e837f0c220b141c5800d0836013c347849d096a13347a58365194200bc06b825c805f127433d802f0881027e027809f12020e0c2748418813f13a435883830cc20e3c1df86ad0c1e013c00c800d093a1b5c71880970052020c77082d7076e3d2c06b8c47096648dc0fc812503aa3f5a041c1a313e2020a042c4e704ea013c347849d0cf6021407e809f05ce0b7c35691e10331021635c80fc809f0ab4006804f0dce031c00d8084809f013c15682af015e033c328404f89d200344cb86c30cad006602782ad055e00640958571009e0aac06c8669071e0e2c672860b001a133c2f3861300ba0e1402b834104ca01f4107856109ee09ec71786ec820317a407fccb10bd9036602782af055a0066305800d0032106c057c32d007500660278669015e303400c40af809e0ab415786a508ae077a052c6d106c5) (ReplayFast.packedGroup 6 0x26a039c0a5010e00b405f84130146070c0d4813f0d3e1e9c039406586be1e0404640218eda0084032808a818303d40e1408b8d160412010c9110826019407a81c300420c2c3538127026a340418c406581ea070c3078e2d03aa13641858327044e148a010c0f50d4e070c010806509b2075c0ea84130aca05cc37b40658cba070a010c6b9064e08c2007c1a70c1e003c052814b004603b40e1802100ca18b406085bb01e5019636781a700ca183c0a581050ace022c28485ec81830c3405f840903520fbc1ac8fca80cb0c341d68065018206a447c400f834e021c0e280ed0c1e008405282bf001e06a405f81c30ede1fec039813e8297149c082847f0819041608981c28117069c076860f0296330c202808b0209052e307800f0c4905060da8151034a009a07ac5bb02d102862ff80888097043c050811e8077021c08c80e68043008401d80e70076012c08c80868097074c2e440218ab604542778515061e06240c98e770d9e052c1f4802106aa06dc0b2834f00960502010ce7707d203d4367851502960c3c0c481930046368419481e50902342401091e683cb39dc48f814083c719c43f741e1838e0734043414d892a053203bc47700ed077e1e78076830b135403b40318ba201da00fc031003d046e303800e806f061401b41078ce20d82047cc0d020d00e6047811a806700cc01c403f830a00fa0eec86f052905c66068292805305c401441cb8b8a01da0beca71145205f450a416782ce072c78d842483b306bc2aa41d196962f840b38144833711bc03b405b8a0e021a01cc03907ed01560cd80548007000c02d41c7800632e2070c00301c10486001812080af000c02b40fb800603ea0e1c003197906be00181ae8383000c11141bf800616820ddc0030b4906e600185b6836b000c10741ab80061b52023c003008d06a6001839e834b000c5be40a78006029a0d1c0031f8d067e0018896833b000c42a419980062eba0cbc00318ad06460018b82830f000c5984183800630120c0c00318bd05fe00189c482db000c4eb416980062a620a9c00315a905460018c2c827f000c638413d80062fc2098c003195d047e0018bc4821f000c557410380062f3a07cc003135503de0018a3681e7000c53040ef80062a8a06cc003130d03560018f7881a71b7c8e580ee8193000c0a98fcd197102fe0018cbe817705240b040a3800603da04dc003173d02260018af2810f000c5ab407f8d4e0aac092406b86220ae40e280b88007173c081807f1452186c2f181c500060e0c53884d70739000e03f806b0112021c0358a85142a04fc08182f700060d02043c0a300d6021c542861b0c7a03b41a080a5038a026c50a866f0cce0ae43b991cb0d5618640b4895b145a014c52c408782d6021a051c0bb00d62a1435381310682285430d809b014a28a406a886301e6028a05dc06b01762a1409f83070d4e1bec1a08a150007298c79d89fd12d60284087831d000629c205dc06b01132a1409f827d0145021e035896b00462a12035c61b0112021c051861b00d60c44209802d150a145463a8a1514c60d3451c406b92d6021c30d84f9014619bc50a8a2901a6043c66e8a7114c6046407c806b1471022608180a3023e04f2043c61b0d220bac5148a15053219bc06989fd01d202ea040cdc30c65017e1418fea80b72f3c6d68b368047008c02f882d00b60e42011c05f0a2a183c011841302a2022405f80ab01620204953848b09de464a040c2e30105017e043816d0a2a13fc103847f0b5a164c051805f00464e2c71d80c909720e7a02fc0870a2a081c17b882d02da028c07b84631a3217e465c86150c3a2a640e680d904a2358202ac05505523eba02ac2451ce61cd439b91cb0f2e0afc040833e802f057c02a805f0bd6005c2b6900281c3038434f8c8f0ce6104c4f485f316ae1aac3b989111f822e7a098c6110a2604c20bec96b0c8e1254052417b948216bc52140ef928a071416740af8d3e03ba00fc0af003d05d6057893280cb02bc03240db815e036a0b9c0af061105c6057849682df02bc1b1416d815e24ba0b2c0af0581056e057827282b302bc1ec4155815e0d0a0a8c0af0469051e057870e827702bc0ad4139815e3ffa09ac0af044104ce057851e826302bc47e412f815e33c2096c0af17a90496057866c809b1c1c168804c82432d5c1538bf0810b0aac105405b815e1b3c1868611010a056c05985bf00b6341c446411f88be181c0ff411d86fa0e3c29741138b7201da088c6750e2d03be2f980ee821f1734087409b83ae0754307809b1ace0762087c38300ed040e2e6807681e3244400540e19532171c65c40af93a219540fa86770cf209ba04cc515015d01de03b89150225024e27e809280ef044c03b82e70e16044a03bc1131af62ff459580e1188603c44e18077021e2dfc15280e101320ea43888e2c80ef17ec2fe80771892104c61940f196fe0a9433a88f5066e02641d4819b013e2b0c07885fb0be617f46248c51186638b414981c5043e1baa078c67507521fb43c9832514ad038662685bb14ad02be35380f081332cac04c8bfd0d861b1435780e118921adc1d68ac3022202bc0708c490c1a30cc33a8f352396186405240af8d861b1435780e118921adc1d68ac305161834619860718a219d42f883a916fe295c0e4811f0bde0aac057864b014a)))) (q (q (ReplayFast.packedGroup 6 0x1cc002860d0d861adc34f800109de172409f854f007a147405287d50921007e0448087000206fc0b4801900e9006e35080a4803300ec2e44015854a026a000c015000200641374001800213a46728019002a127408981c30d160dbc1db84cb0a56032c31f40018712005400084e906fa048c0958115003603540d18087003b0b4404d401b80321064303803e8033139424e8dfb002a0e0c0d3401580fa006400a84e704ea000400d801d0d961444031843502b201b4293832f0049007624e84e7003a0dbc2738275002a006c00e8081024604ac24e8ad30d0e0ed4265801f02661a5a00fc49d0d0e139c2658275002a006c00e8081076a0edc0958ad3000201441978cdb028e14ac06592d9016a096a00ec49d00321a1c273801d00663d8a00ec019002a1a1c27386950d720b6200dc015003603940ed81230256127456980190d0e139c13a8001003a206c34a81370d6e1ae42e984cb099a0b6422e83651b5e340c099832f0c7a31d40b38ea503be428a00ec6870935006e00a801d008a006a00ec4e704ea0a6200dc4e7003604dc40d401b802a076c3438001093a1f7c097809c80331b9401a80150d0e076c273827505321274095837f0abe045400086ad0d721aec1ba8019003604dc6fd801f02720e9c04e801d01ca0434094817b009a0c54198401b89ce206a00cc4e710361b2c3568035002a1a1c0ed84e704ea0a6424e8ad306fe157c00081371bf604e404e80e50c7a31d40bd81d11e36038a00ac68709ce09d400a84230aca1adc35686bb00fa01a42c284291bad00561c1868709ce02da000c093002a13a4000801b0e7a15c422e82e307060e3c0a184b70052033c295401580020e3c00a8123005d0056347849d09d20054000841900fe15c41c4876d0032030c36b84cf0d8604742f6819d0382372a017c68f093a13a400a8001083201fc2b8873d08ba00643b68389017a00bc35280d7158e025c1a98c6315fd00be27480150002106424e868f024a0a8c0df81150712006422b85691fa6067a00ac3830003000435c80fd00020064358868f093a05d400085190d8e005401782ab0e7a00dc17f8162806f13a406e80de805f146434b873c802b000428b80190a32228c00085170032011c28c81c7002a03640178976802b00640d78014805f073c02c40158002145c00c80470a32071c05286a10d8e00540f180ee802b38bc00a87310d42012c08f8f4505c603dc1428198802b011c0a78f1f028a015a000c093002a030c091857106ca04ac00081770376071c01781ca805315c41b28597010600a2017c1c70c4e070c2ac801906fe011c0ec4015803203c2008c0730c0e0012004c0f90232040a003c0a50d86001428d813d027e021c00381c7020e472c70a8168800f146c09f85fd0a2a146405286c3000a0484350805b038a00242e48c2b1ec900160b48037000a026c00b80a1014a1a8400a8086800b0aac18591bd02ba052400285c9014a005c017807306161a9c003843312221b4400880a30086147423e83ed080500460398149014a00142e486730d4200dc2ff85db1d0d001e0a480a5000a172433986a1000e004474385db00e5001e0a480170d4e01240b280bf014a00142e484950ce600dc185842f0306001c0c34005810e001401b81c902d1001601b85ff00e60e2403980170d4e022c0b28519000a1a9c0b280490ace057c1c7837d007d022e05286a1006e0c2c04381510cea3df4355809b05560a2c3cc8aee80e7021c0e38037039e180c02cc0a50d42078a01fc0ff095100e635b80170c12032201bc0170111004600b81b8800f0aac3508110800b005c024830b021200bc00280cd043223dc003854906e60dec0084005802e0c2c0c58037000a02b46914037802e37cc024402f8d4e3cac0b2818d009100860c28f64802f0c2c01b80230a2a3cac01f815d02be005c01080bf00e60ccc01c81fb053e016425080a909de2602010c03f006e008c00b815d0666175c01f801705f600dc011815d0d4e3cac34780210046184405988ab025a16c49df93c0804300dc011802f0042071c01f80a50292023200bc037004600bc7d680a50bbe00dc010803f014a052401181c701161f6405580bf0c16005c1f287490b9102ae33885f51309022e0108087007e0a8c0528149038e19c48e5808b017e0ae421781c5059e04fa045d1cb006e021c151803f00463bcc039c60b1e56013c0f5403f86160c0401b8023007e06540f48332807f16fc01b80230a2a0c2c0c580ab03d23b2401f848b18f900fe01b85150616086401f80231e5646f40ab865f09a100fe251803700463cac1858d9f0162014201bc0a5011604c43508037017e04fc1f78021038e1a8409f86710ff900de01f8021038e022c09f860100e60c2c305830306020a8c18a803700b6021c0a881c5248e06ca01fc08b00e600840ae80e10ada182c01f82550bda02ac202868d03d503860528149011600840e380bf0eda023609f814d0b91022e0ad808b0da21db407080be8117182c35380b30a36056c45586d102aa0772039c1a7004300b420980bf010e1a7c33a80a5004204c4117813e804300b405f869f014a104c05180211e5601cc09f80870cea20243ee808b0292402417a85c8811700b405180a5017e008434f80870cea1aac3cc815102d24c6c18a8985239614546bf81611f02) (q (ReplayFast.packedGroup 5 0x4454b8af71a26118c28e80250149005e001801300061b2c00b842302262a4a00bc4ed0005005600180070d3228a450a86cb149200040be8af7085610742168099008228e41978c75027627f40748299037a363459e401192d6002c300867c801f001c524857903b627f40bc80e90532365c037400b800229c2004c003002600c2003cd7b000500161858fe50c1607ac0278300800700040438011000a002c0048002800b19d400780070d561dcc0028911002a007c0058019057a07140144007802e02242e4869f017e190c005801902d2182c2e381c7000e046a00bc2330022002c33a800f002e00240da80fa802f08cc00f401185da002c00c80028017002c00b813d02d2002c0028023001e05140f084130b9204c409f80910c2603040d880348007003c15d80028017007c044816901a204f2003ce2d038a3872002c5c9000a021c007803b05750016007801d000a05442e4813f0ce6001c044800b0346009c18a8011027a0c2c6904011800e00e2005c005001e172409f80070112004409e808701a205a2003c1ab005e04f40438dad022a05140a88311000e06d402e879900be19cc01e87d5067e063c0c4809502921e2c0d6800b017e4024052400b805e06d4119800702d6175c06d811704561b440e387590a5a1a043a0847503410016043803f0016159c0028609001e3d6c0a2400b80163314002800f006500fe6628005001e00fc019c033010d00fe002803982d2022405f8249010d0016002813c80671a8c06940058072001200ec01d002e007a00ec087003a19d40a08088803b05440d2813d010e001c00e8033071a0642019c311000e0d3200ec311062e0d3409f400f8bf6071c007803f003a14b41c08c2a803b17f409f80a50bf6071c2f980bf014205c409e85c90bf6071c2f980bf0142021c209849501ce031c080400f801e02842fd81c70bfa104c09f400f810e0074023830d0be602fc35285fb038e003c0b886fb00863202007c01d008e17ec0e385f3017e029c2fe8197006605fc0528053001e018408f40478be602fc2fd81c70bfe011a00ec5f3017e17ec0e385ff003a011e0a9808712ee007c01b810e803b0074043404382da00dc5f0403f8bfa04fa00ec5c901ce17ec0e385f3017e007409e803780a6029201ac021014900ce2fe818080530304014865d038d00be00e81c70053171c0b4401d810e000400b80e70b9219f400e85f3017d00760b88085003a00042e4401d802e1a9c253802901ce0074151865f0cd203ac04382eb03f900a62f985fd017e05c409f401d811e068c00b808701ce046400e402587de019200fc087003e00440248675017e) (ReplayFast.packedGroup 4 0x3648a80028017002c50a800d001e2a342fd867c801f001c001800f142a003408c8011150a29240098185003202bc5318a9702e200dc51c400f8006001c3438a15001a04640b584a70cea29240088a8513fa003c0748299013e2a3434e81291a52159c075400d800e000c4b58a150cea292400d80170d76003418589fd004e03f463a4017800625ac0088a15002e2a5c00e8013151a007c4fe804900ce28e200fc003002e2a5c0088a85142a25ac00d85f3003a004c54686750dbe472c00f8a6308e612ec34082bb056e02540358f56803f000c50a80710fee28a200ec011150a005c54b85f30069005e4b5801b142a007400b802d082628e40858a62802f285454685fb002e07140f14017802e05bc0088a85059e298c2398681012a02e200eca1513fa17fc00f801d1519007e00380031492285433a8011150a004c2b3807900ee298c2bd84b0802f007c00b896a803f000c35c872f000e285408c86c70d8600445428a49030a02943508de700aa1f2c4fe877300f500660c2819b07561f9429d401780222a1428d80a514c6005c2fe8020802f000c35c872e802b13d400140118036000c00c801514c6005c54686010d962854008851501b6007602281e28033005c546801514c6285400880190eda29c200cc003002e2a3400a8a63142a))) (q (ReplayFast.packedGroup 2 0x4c0e28045039a329400882911c9a277416785e118ce207c0d982d100621f5418a8007022a003c0018005014a1ae465b80bb2011005e2dd800a802b004c00585c717320026004800a8027004c00a80168033171c65940038846000a00bc81b0005001e00388ce80270b9c0014011800e3092007c5030005) (q (ReplayFast.packedGroup 1 0x2c2e38003001600340048015018a004c652801115d20a444058f7d1c9a0c5400385e113ba00ac68e86dd059d000e005800d0012005c00c80150cea) (ReplayFast.packedGroup 0 0x90002002c2e38b4e8003006c000800b0012000c2e38c868007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40788 : (runProg 6 (evenMask 217) (s40788,get4 s40788 0) p40788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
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
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h15 h28 h30 h46 h52 h56 h63 h64 h75 h76 h80 h84 h85 h87 h90 h98 h107 h109 h120 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s40788 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R Z7280 u75 75),(R u1 Z3 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5074 u84 84) u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1903,Z5603,Z1903,Z1903⟩,⟨(R u62 Z2789 62),(R Z6568 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u76 Z185 76),Z4236,(R Z7489 u85 85),(R u76 Z185 76)⟩,⟨(R u56 Z1189 56),(R Z5174 u84 84),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2067,(R (R Z5773 u63 63) u127 127),Z2067,Z2067⟩,⟨(R u57 Z3022 57),(R Z6769 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4540,(R Z7675 u85 85),(R u1 Z389 1)⟩,⟨(R Z1497 u85 85),(R Z5323 u90 90),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R u76 Z2287 76),(R Z6044 u80 80),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3373,Z6888,Z3373,Z3373⟩⟩,⟨⟨Z695,(R Z4946 u90 90),Z695,Z695⟩,⟨(R u98 Z1750 98),Z5457,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u98 Z2596 98),(R Z6316 u80 80),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3593,(R Z7037 u75 75),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3874,Z7323,(R u65 Z21 65)⟩,⟨Z1027,(R Z5096 u84 84),Z1027,Z1027⟩,⟨Z1954,Z5639,Z1954,Z1954⟩,⟨Z2863,Z6644,Z2863,Z2863⟩⟩,⟨⟨Z267,Z4319,Z7533,Z267⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5204 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2119 121),(R (R (R Z5834 u63 63) u109 109) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6795,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z467 76),Z4656,(R Z7736 u28 28),(R u76 Z467 76)⟩,⟨(R (R Z1577 u15 15) u63 63),(R Z5353 u90 90),(R (R Z1577 u15 15) u63 63),(R (R Z1577 u15 15) u63 63)⟩,⟨(R (R Z2425 u15 15) u63 63),Z6108,(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,⟨Z3425,Z6919,Z3425,Z3425⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z4969,(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1771,Z5509,Z1771,Z1771⟩,⟨Z2659,Z6377,Z2659,Z2659⟩,⟨Z3644,(R Z7077 u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4076,Z7364,(R u1 Z37 1)⟩,⟨Z1088,(R Z5121 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1987 7),Z5691,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),Z6718,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4384,(R Z7590 u28 28),(R u7 Z306 7)⟩,⟨Z1341,Z5256,Z1341,Z1341⟩,⟨(R u107 Z2223 107),Z5902,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 Z3206 126),(R Z6818 u85 85),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R u76 (R Z594 u75 75) 76) u80 80),Z4716,Z7782,(R (R u76 (R Z594 u75 75) 76) u80 80)⟩,⟨Z1633,(R (R Z5395 u90 90) u109 109),Z1633,Z1633⟩,⟨Z2485,(R Z6184 u75 75),Z2485,Z2485⟩,⟨Z3472,(R Z6942 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z853 65),Z5000,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,Z5536,Z1825,Z1825⟩,⟨(R u52 Z2676 52),Z6428,(R u52 Z2676 52),(R u52 Z2676 52)⟩,⟨Z3707,Z7152,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4146 u84 84),(R Z7437 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1126 u85 85),(R Z5146 u84 84),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u71 Z2023 71),(R (R Z5737 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2958 121),Z6743,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4453,Z7620,(R u7 Z337 7)⟩,⟨(R Z1393 u75 75),Z5294,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R Z2268 u12 12),Z6002,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3324,(R Z6845 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z646,(R Z4914 u84 84),Z646,Z646⟩,⟨(R u1 Z1675 1),(R Z5423 u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2524 57),Z6252,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3534,(R Z6982 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R Z915 u90 90),Z5049,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1862,(R (R Z5571 u63 63) u127 127),Z1862,Z1862⟩,⟨Z2741,(R Z6495 u28 28),Z2741,Z2741⟩,⟨Z3756,(R Z7209 u75 75),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R Z7300 u80 80),(R u1 Z7 1)⟩,⟨Z971,(R (R Z5078 u84 84) u90 90),Z971,Z971⟩,⟨(R Z1921 u109 109),Z5610,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u126 Z2806 126),Z6578,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4252 u63 63) u127 127),Z7500,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1196,(R Z5179 u84 84),Z1196,Z1196⟩,⟨Z2078,Z5779,Z2078,Z2078⟩,⟨(R u121 Z3048 121),Z6775,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4576,Z7699,(R u65 Z418 65)⟩,⟨(R u126 Z1535 126),(R Z5330 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2316 u46 46),Z6060,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3380,Z6892,Z3380,Z3380⟩⟩,⟨⟨(R Z701 u80 80),(R (R (R Z4951 u63 63) u90 90) u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u98 Z1755 98),Z5471,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u52 Z2614 52),(R Z6327 u80 80),(R u52 Z2614 52),(R u52 Z2614 52)⟩,⟨Z3609,(R Z7049 u75 75),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3878,Z7329,(R u65 Z25 65)⟩,⟨Z1044,(R (R (R Z5101 u63 63) u84 84) u127 127),Z1044,Z1044⟩,⟨(R u98 Z1961 98),(R (R Z5646 u63 63) u127 127),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R (R (R Z2875 u87 87) u120 120) u127 127),Z6656,(R (R (R Z2875 u87 87) u120 120) u127 127),(R (R (R Z2875 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z271,(R Z4340 u109 109),Z7548,Z271⟩,⟨(R u57 Z1248 57),Z5222,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2140,(R (R Z5846 u63 63) u127 127),Z2140,Z2140⟩,⟨(R u62 Z3181 62),Z6800,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4670 u63 63) u127 127),(R Z7750 u28 28),(R u76 Z479 76)⟩,⟨Z1582,(R Z5361 u90 90),Z1582,Z1582⟩,⟨(R u107 Z2434 107),Z6127,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3441,Z6923,Z3441,Z3441⟩⟩,⟨⟨Z811,Z4975,Z811,Z811⟩,⟨(R Z1789 u43 43),Z5515,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2663 u116 116),Z6392,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3651,Z7100,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4092 u109 109),Z7384,(R u1 Z43 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z5126 u63 63) u84 84) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1995 7),(R (R Z5697 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),Z6722,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4400,(R Z7594 u28 28),(R u71 Z319 71)⟩,⟨Z1360,Z5262,Z1360,Z1360⟩,⟨(R u107 (R Z2237 u75 75) 107),(R Z5964 u75 75),(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩,⟨(R u126 Z3210 126),(R Z6823 u85 85),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z599,(R (R Z4720 u63 63) u127 127),Z7793,Z599⟩,⟨Z1641,(R Z5401 u90 90),Z1641,Z1641⟩,⟨Z2497,(R Z6200 u75 75),Z2497,Z2497⟩,⟨Z3498,Z6955,Z3498,Z3498⟩⟩,⟨⟨Z875,Z5015,Z875,Z875⟩,⟨(R u52 Z1835 52),Z5544,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2680 52),Z6448,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3713,Z7160,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4164 u84 84),(R (R Z7448 u28 28) u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5151 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2035,Z5743,Z2035,Z2035⟩,⟨(R u121 Z2962 121),(R Z6753 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4468 u63 63) u127 127),(R Z7636 u85 85),(R u7 Z341 7)⟩,⟨(R u76 Z1439 76),(R (R Z5302 u63 63) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6007,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3331,Z6864,Z3331,Z3331⟩⟩,⟨⟨(R Z651 u109 109),(R Z4919 u84 84),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5430 u63 63) u127 127),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u121 Z2541 121),Z6269,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3563,(R Z6994 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z922,(R (R Z5056 u63 63) u127 127),Z922,Z922⟩,⟨Z1874,Z5577,Z1874,Z1874⟩,⟨(R Z2767 u85 85),Z6512,(R Z2767 u85 85),(R Z2767 u85 85)⟩,⟨Z3763,(R (R Z7232 u75 75) u85 85),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3859,(R Z7308 u85 85),(R u1 Z13 1)⟩,⟨(R u52 Z977 52),(R (R Z5083 u84 84) u90 90),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1928,(R (R Z5616 u63 63) u127 127),Z1928,Z1928⟩,⟨(R u126 Z2818 126),Z6584,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4287 u90 90),(R Z7506 u85 85),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u56 Z1200 56),(R Z5185 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2082 u120 120),(R Z5819 u109 109),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3071,(R (R Z6781 u80 80) u85 85),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4588 u63 63) u127 127),Z7715,(R u65 Z431 65)⟩,⟨(R u126 Z1546 126),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2386 126),Z6077,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3386,Z6897,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z745 71),Z4956,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1759 98),(R Z5486 u109 109),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2630,(R Z6348 u80 80),Z2630,Z2630⟩,⟨Z3614,Z7061,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3931,(R Z7339 u85 85),(R u65 Z29 65)⟩,⟨Z1049,(R (R Z5107 u84 84) u109 109),Z1049,Z1049⟩,⟨Z1966,Z5661,Z1966,Z1966⟩,⟨(R u56 (R u52 Z2885 52) 56),Z6680,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨Z290,Z4364,(R Z7572 u85 85),Z290⟩,⟨(R u121 Z1279 121),(R (R Z5234 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2162 u34 34) u46 46),Z5855,(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨(R u126 Z3198 126),Z6807,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R (R Z515 u12 12) u15 15) u43 43),(R (R Z4690 u63 63) u127 127),(R Z7755 u28 28),(R (R (R Z515 u12 12) u15 15) u43 43)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5371 u90 90),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2461,Z6144,Z2461,Z2461⟩,⟨Z3447,Z6928,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z825 1),Z4984,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u107 Z1796 107),(R (R Z5520 u63 63) u127 127),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u52 Z2668 52),(R Z6409 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3666,Z7122,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4108,(R (R Z7413 u28 28) u80 80),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1114,(R Z5133 u84 84),Z1114,Z1114⟩,⟨(R u71 Z2010 71),(R (R Z5704 u63 63) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2950 121),Z6727,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4416,Z7604,(R u71 Z326 71)⟩,⟨(R Z1365 u28 28),(R (R Z5267 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z5977,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6832,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z618,(R (R Z4905 u84 84) u90 90),Z7824,Z618⟩,⟨Z1654,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1654,Z1654⟩,⟨(R Z2504 u80 80),(R Z6220 u75 75),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3505,Z6965,Z3505,Z3505⟩⟩,⟨⟨Z885,(R Z5032 u109 109),Z885,Z885⟩,⟨(R u98 Z1845 98),(R (R Z5550 u63 63) u127 127),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u56 (R u52 Z2685 52) 56),(R Z6468 u85 85),(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩,⟨Z3729,(R Z7181 u75 75),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z160,(R Z4184 u84 84),(R Z7455 u80 80),Z160⟩,⟨(R u7 Z1143 7),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2042 56),(R (R Z5752 u63 63) u127 127),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6758 u75 75),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4508,(R (R Z7648 u28 28) u85 85),(R u71 Z361 71)⟩,⟨Z1464,(R (R Z5309 u63 63) u127 127),Z1464,Z1464⟩,⟨(R u107 Z2276 107),Z6020,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3341,Z6870,Z3341,Z3341⟩⟩,⟨⟨Z657,Z4930,Z657,Z657⟩,⟨(R u65 Z1704 65),(R (R Z5442 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z6280,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,(R Z6998 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z935,(R Z5061 u84 84),Z935,Z935⟩,⟨Z1885,(R (R Z5586 u63 63) u127 127),Z1885,Z1885⟩,⟨Z2772,(R Z6536 u28 28),Z2772,Z2772⟩,⟨Z3780,(R (R Z7251 u28 28) u75 75),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3864,Z7314,(R u1 Z17 1)⟩,⟨(R u52 Z986 52),(R Z5090 u84 84),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R (R Z1949 u34 34) u46 46),(R Z5630 u109 109),(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨(R u56 Z2829 56),Z6600,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z261,(R (R (R Z4310 u63 63) u90 90) u127 127),Z7515,Z261⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z5192 u63 63) u84 84) u127 127),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2100 57),(R Z5828 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3120,(R Z6788 u80 80),Z3120,Z3120⟩⟩,⟨⟨Z459,(R Z4644 u109 109),Z7723,Z459⟩,⟨Z1555,(R Z5346 u90 90),Z1555,Z1555⟩,⟨(R u126 Z2393 126),Z6084,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3413,(R (R Z6905 u75 75) u85 85),Z3413,Z3413⟩⟩,⟨⟨Z772,Z4964,Z772,Z772⟩,⟨(R u98 Z1763 98),(R (R Z5498 u63 63) u127 127),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2655,Z6360,Z2655,Z2655⟩,⟨Z3619,(R (R Z7070 u80 80) u85 85),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4056,(R Z7356 u28 28),(R u65 Z33 65)⟩,⟨Z1080,(R (R (R Z5114 u63 63) u84 84) u127 127),Z1080,Z1080⟩,⟨Z1977,(R (R Z5671 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u56 (R u52 Z2897 52) 56),Z6713,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨Z296,Z4370,Z7579,Z296⟩,⟨(R (R Z1310 u28 28) u30 30),Z5248,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2185,(R (R Z5862 u63 63) u127 127),Z2185,Z2185⟩,⟨(R u126 Z3202 126),Z6812,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z587 76),Z4702,(R Z7762 u28 28),(R u76 Z587 76)⟩,⟨Z1614,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1614,Z1614⟩,⟨(R (R Z2478 u46 46) u64 64),Z6168,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3458,(R Z6937 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4990 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,Z5527,Z1814,Z1814⟩,⟨(R u56 (R u52 Z2672 52) 56),Z6416,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩,⟨Z3677,(R Z7132 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4120 u63 63) u127 127),(R (R (R Z7424 u28 28) u80 80) u85 85),(R u65 Z69 65)⟩,⟨Z1121,(R Z5138 u84 84),Z1121,Z1121⟩,⟨(R u71 Z2018 71),(R (R Z5716 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2954 121),Z6737,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4428,Z7615,(R (R u71 Z333 71) u87 87)⟩,⟨Z1376,(R Z5287 u109 109),Z1376,Z1376⟩,⟨Z2256,(R Z5990 u28 28),Z2256,Z2256⟩,⟨Z3320,(R Z6839 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R Z625 u15 15),(R Z4909 u84 84),Z7834,(R Z625 u15 15)⟩,⟨(R Z1658 u80 80),Z5418,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2509 57),Z6240,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3522,(R Z6975 u85 85),Z3522,Z3522⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5041 u63 63) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1851,(R Z5564 u109 109),Z1851,Z1851⟩,⟨Z2723,(R Z6476 u85 85),Z2723,Z2723⟩,⟨Z3737,(R (R Z7196 u75 75) u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4212,(R Z7470 u80 80),(R Z165 u12 12)⟩,⟨(R u7 Z1149 7),(R (R Z5170 u84 84) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2049 56),Z5768,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6765,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4524 u109 109),(R Z7669 u85 85),(R u71 Z367 71)⟩,⟨Z1476,(R Z5317 u90 90),Z1476,Z1476⟩,⟨(R u76 Z2281 76),Z6031,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3355,(R Z6884 u75 75),Z3355,Z3355⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4936 u63 63) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u98 Z1743 98),Z5449,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2560,(R Z6300 u80 80),Z2560,Z2560⟩,⟨Z3575,Z7017,Z3575,Z3575⟩⟩,⟨⟨Z942,(R Z5069 u84 84),Z942,Z942⟩,⟨Z1895,Z5592,Z1895,Z1895⟩,⟨(R u62 Z2781 62),(R Z6547 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3795,(R Z7259 u75 75),Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R Z7294 u80 80),(R u1 Z4 1)⟩,⟨(R Z967 u84 84),(R (R Z5075 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1918 u109 109),Z5604,(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨(R u62 Z2790 62),Z6573,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z190 u84 84),Z4240,Z7490,(R Z190 u84 84)⟩,⟨(R u56 Z1191 56),(R Z5176 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2071,Z5774,Z2071,Z2071⟩,⟨(R u57 Z3033 57),Z6770,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4560 u109 109),(R Z7677 u85 85),(R u1 Z392 1)⟩,⟨(R Z1498 u85 85),(R (R (R Z5326 u63 63) u90 90) u127 127),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u76 Z2288 76),Z6048,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3375,(R Z6889 u85 85),Z3375,Z3375⟩⟩,⟨⟨Z696,(R Z4947 u90 90),Z696,Z696⟩,⟨(R u98 Z1752 98),Z5462,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u98 Z2605 98),(R Z6322 u80 80),(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3595,(R (R Z7038 u75 75) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3875,Z7325,(R u65 Z22 65)⟩,⟨Z1032,(R Z5097 u84 84),Z1032,Z1032⟩,⟨(R u98 Z1955 98),Z5641,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R (R Z2872 u120 120) u127 127),Z6652,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z268,Z4324,Z7535,Z268⟩,⟨Z1235,(R Z5206 u90 90),Z1235,Z1235⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6796 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z470 76),Z4660,(R Z7737 u28 28),(R u76 Z470 76)⟩,⟨(R (R Z1578 u15 15) u63 63),(R (R Z5355 u90 90) u109 109),(R (R Z1578 u15 15) u63 63),(R (R Z1578 u15 15) u63 63)⟩,⟨(R (R (R Z2426 u15 15) u43 43) u63 63),(R Z6112 u80 80),(R (R (R Z2426 u15 15) u43 43) u63 63),(R (R (R Z2426 u15 15) u43 43) u63 63)⟩,⟨Z3427,(R Z6920 u85 85),Z3427,Z3427⟩⟩,⟨⟨(R Z782 u15 15),(R Z4971 u109 109),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1777,Z5510,Z1777,Z1777⟩,⟨(R Z2660 u116 116),Z6379,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3645,(R Z7078 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4080,Z7366,(R u1 Z38 1)⟩,⟨Z1089,(R Z5122 u84 84),Z1089,Z1089⟩,⟨(R u7 Z1990 7),(R (R Z5692 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2943 57),(R Z6719 u85 85),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4390 u109 109),(R Z7591 u28 28),(R u7 Z316 7)⟩,⟨Z1353,(R (R Z5257 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u107 Z2226 107),Z5930,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3207 126),(R (R Z6819 u28 28) u85 85),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R u76 (R Z595 u75 75) 76) u80 80),(R (R Z4717 u63 63) u127 127),Z7783,(R (R u76 (R Z595 u75 75) 76) u80 80)⟩,⟨Z1634,(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),Z1634,Z1634⟩,⟨Z2486,(R (R Z6188 u75 75) u85 85),Z2486,Z2486⟩,⟨Z3475,Z6948,Z3475,Z3475⟩⟩,⟨⟨(R Z859 u85 85),(R (R Z5001 u63 63) u127 127),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R u52 Z1826 52),Z5538,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u56 (R u52 Z2677 52) 56),Z6432,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩,⟨Z3708,Z7153,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4148 u84 84),(R Z7438 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u85 85),(R (R (R Z5147 u63 63) u84 84) u127 127),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨Z2030,Z5739,Z2030,Z2030⟩,⟨(R u121 Z2959 121),(R Z6748 u75 75),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4464,Z7622,(R u7 Z338 7)⟩,⟨(R u76 Z1426 76),(R (R Z5297 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u107 Z2269 107),Z6004,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3325,Z6849,Z3325,Z3325⟩⟩,⟨⟨(R Z647 u109 109),(R Z4915 u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1680 u34 34),Z5425,(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨Z2530,(R Z6256 u28 28),Z2530,Z2530⟩,⟨Z3545,Z6983,Z3545,Z3545⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5050 u63 63) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1869 u116 116),Z5572,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2743,(R Z6496 u28 28),Z2743,Z2743⟩,⟨Z3757,(R (R Z7217 u28 28) u75 75),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3837,(R Z7301 u80 80),(R u1 Z10 1)⟩,⟨Z973,(R (R (R Z5080 u84 84) u90 90) u109 109),Z973,Z973⟩,⟨(R Z1922 u109 109),Z5611,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u126 Z2807 126),Z6579,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4272 u90 90),(R Z7501 u85 85),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u56 Z1197 56),(R Z5181 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2079 u120 120),(R (R Z5782 u63 63) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6778,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4582,Z7712,(R u65 Z421 65)⟩,⟨(R u126 Z1536 126),(R Z5333 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2318 u46 46),(R Z6064 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3382,Z6894,Z3382,Z3382⟩⟩,⟨⟨(R Z702 u80 80),Z4952,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u98 Z1756 98),(R (R Z5472 u63 63) u127 127),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u52 Z2619 52),(R Z6328 u80 80),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3610,Z7055,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3879,(R Z7332 u85 85),(R u65 Z26 65)⟩,⟨Z1046,(R Z5102 u84 84),Z1046,Z1046⟩,⟨(R u98 Z1962 98),(R (R Z5649 u63 63) u127 127),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6660,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z287,Z4344,(R (R Z7568 u28 28) u85 85),Z287⟩,⟨(R u121 Z1274 121),(R Z5227 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2157 u34 34) u46 46),Z5848,(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6802,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),Z4680,(R Z7751 u28 28),(R u76 Z481 76)⟩,⟨Z1591,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1591,Z1591⟩,⟨(R (R Z2451 u109 109) u127 127),Z6128,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3443,Z6925,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z814 1),Z4977,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u43 43),Z5516,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2664 u116 116),Z6400,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3661,Z7101,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4096,Z7394,(R u65 Z62 65)⟩,⟨(R Z1100 u30 30),(R Z5128 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1996 7),Z5700,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),Z6724,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4405,(R Z7596 u28 28),(R u71 Z320 71)⟩,⟨Z1361,Z5263,Z1361,Z1361⟩,⟨(R u107 (R Z2238 u75 75) 107),Z5968,(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,⟨(R u126 Z3302 126),(R Z6825 u85 85),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z605,(R (R Z4730 u63 63) u127 127),Z7795,Z605⟩,⟨Z1643,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1643,Z1643⟩,⟨Z2501,(R Z6208 u75 75),Z2501,Z2501⟩,⟨Z3500,(R Z6959 u85 85),Z3500,Z3500⟩⟩,⟨⟨Z877,Z5016,Z877,Z877⟩,⟨Z1836,Z5545,Z1836,Z1836⟩,⟨(R u52 Z2681 52),(R Z6452 u85 85),(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z3715,Z7162,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4168 u84 84),(R (R Z7449 u28 28) u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5152 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 Z2036 56),(R (R Z5746 u63 63) u127 127),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2963 121),(R (R Z6754 u28 28) u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4492,(R Z7637 u85 85),(R u7 Z342 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5303,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2273 107),Z6008,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3333,Z6865,Z3333,Z3333⟩⟩,⟨⟨Z652,(R (R (R Z4920 u63 63) u84 84) u127 127),Z652,Z652⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5431,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u121 Z2542 121),Z6271,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3564,(R Z6995 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z924,(R (R Z5057 u84 84) u90 90),Z924,Z924⟩,⟨Z1876,(R (R Z5580 u63 63) u127 127),Z1876,Z1876⟩,⟨(R Z2769 u85 85),Z6516,(R Z2769 u85 85),(R Z2769 u85 85)⟩,⟨Z3764,(R Z7242 u75 75),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3860,Z7309,(R u1 Z14 1)⟩,⟨(R u52 Z980 52),(R (R Z5086 u84 84) u90 90),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1934,(R Z5625 u109 109),Z1934,Z1934⟩,⟨Z2825,Z6585,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4288 u90 90),(R Z7508 u85 85),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1203,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1203,Z1203⟩,⟨Z2083,(R Z5821 u109 109),Z2083,Z2083⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6783 u28 28) u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4624 u109 109),Z7718,(R Z436 u75 75)⟩,⟨(R Z1547 u90 90),(R Z5340 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u126 Z2388 126),Z6079,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3388,Z6898,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z746 71),Z4959,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 Z1760 98),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2632,Z6352,Z2632,Z2632⟩,⟨Z3615,Z7062,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3966,Z7346,(R u65 Z30 65)⟩,⟨Z1076,(R Z5108 u84 84),Z1076,Z1076⟩,⟨(R u98 Z1968 98),(R (R Z5662 u63 63) u127 127),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u56 Z2888 56),Z6688,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z293,(R (R Z4366 u63 63) u127 127),(R Z7575 u85 85),Z293⟩,⟨(R u121 Z1280 121),Z5241,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u98 Z2171 98),(R (R Z5856 u63 63) u127 127),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u126 Z3199 126),(R Z6808 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R (R Z518 u12 12) u15 15) u43 43),(R (R Z4691 u63 63) u127 127),(R Z7756 u28 28),(R (R (R Z518 u12 12) u15 15) u43 43)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R (R Z5372 u63 63) u90 90) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2463,Z6148,Z2463,Z2463⟩,⟨Z3452,(R Z6933 u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z827 1),Z4985,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u107 Z1799 107),Z5522,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u52 Z2669 52),(R Z6410 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3668,Z7124,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4114,(R Z7416 u80 80),(R u65 Z66 65)⟩,⟨Z1115,(R Z5134 u84 84),Z1115,Z1115⟩,⟨(R u71 Z2012 71),(R (R Z5707 u63 63) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2951 121),Z6732,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4418 u63 63) u127 127),Z7612,(R u71 Z327 71)⟩,⟨Z1368,Z5273,Z1368,Z1368⟩,⟨Z2242,Z5980,Z2242,Z2242⟩,⟨Z3317,Z6833,Z3317,Z3317⟩⟩,⟨⟨(R Z620 u15 15),(R Z4906 u84 84),Z7826,(R Z620 u15 15)⟩,⟨(R Z1655 u80 80),(R Z5413 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2505 u80 80),(R Z6224 u75 75),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3517,Z6967,Z3517,Z3517⟩⟩,⟨⟨Z887,(R Z5034 u109 109),Z887,Z887⟩,⟨(R u98 Z1846 98),(R Z5559 u109 109),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u52 Z2686 52),(R Z6469 u85 85),(R u52 Z2686 52),(R u52 Z2686 52)⟩,⟨Z3732,(R Z7182 u75 75),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7457 u80 80),(R Z162 u12 12)⟩,⟨(R u7 Z1145 7),(R (R Z5165 u84 84) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2044 56),(R Z5762 u109 109),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6759 u75 75),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4510 u63 63) u127 127),(R Z7654 u85 85),(R u71 Z363 71)⟩,⟨(R Z1469 u30 30),(R (R Z5312 u63 63) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6028,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z3351,Z6871,Z3351,Z3351⟩⟩,⟨⟨Z663,Z4931,Z663,Z663⟩,⟨(R u98 Z1739 98),Z5443,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R u121 Z2550 121),Z6284,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3570,Z7003,Z3570,Z3570⟩⟩,⟨⟨Z938,(R Z5063 u84 84),Z938,Z938⟩,⟨Z1888,Z5587,Z1888,Z1888⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6544 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3782,(R (R Z7252 u28 28) u75 75),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,Z7316,(R u1 Z18 1)⟩,⟨(R u52 Z989 52),(R Z5091 u84 84),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R (R Z1950 u34 34) u46 46),(R (R (R Z5631 u63 63) u109 109) u127 127),(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,⟨(R u56 Z2831 56),Z6632,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z263,(R (R (R Z4312 u63 63) u90 90) u127 127),Z7516,Z263⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5193 u90 90),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2102 57),(R Z5830 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3121 u116 116),(R Z6789 u80 80),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z460,(R (R (R Z4646 u63 63) u109 109) u127 127),Z7727,Z460⟩,⟨Z1558,(R Z5348 u90 90),Z1558,Z1558⟩,⟨(R u126 Z2394 126),Z6092,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3415,(R Z6911 u75 75),Z3415,Z3415⟩⟩,⟨⟨Z774,(R (R Z4965 u63 63) u127 127),Z774,Z774⟩,⟨(R u98 Z1764 98),(R (R Z5502 u63 63) u127 127),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2656,(R Z6364 u28 28),Z2656,Z2656⟩,⟨Z3620,(R Z7073 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4060 u90 90),(R Z7358 u28 28),(R u65 Z34 65)⟩,⟨Z1082,(R Z5115 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1981 7),(R Z5680 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u56 Z2902 56) u64 64),Z6715,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z297,Z4372,Z7581,Z297⟩,⟨(R (R Z1311 u28 28) u30 30),Z5251,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2216 107),(R (R Z5865 u63 63) u127 127),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 Z3203 126),Z6813,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z588 76),Z4704,Z7776,(R u76 Z588 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5390 u90 90) u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6172 u75 75),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3469,(R Z6939 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z845 65),Z4992,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z5530,Z1818,Z1818⟩,⟨(R u56 (R u52 Z2673 52) 56),Z6424,(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩,⟨Z3689,(R Z7133 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4124 u84 84),(R (R Z7427 u80 80) u85 85),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1123 u85 85),(R Z5141 u84 84),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u71 Z2019 71),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),Z6739,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z334,(R Z4440 u109 109),Z7617,Z334⟩,⟨Z1378,(R Z5288 u109 109),Z1378,Z1378⟩,⟨Z2259,(R Z5992 u28 28),Z2259,Z2259⟩,⟨Z3321,(R Z6841 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z626,(R Z4910 u84 84),Z7837,Z626⟩,⟨Z1659,Z5419,Z1659,Z1659⟩,⟨(R u57 Z2512 57),Z6244,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3524,(R Z6976 u85 85),Z3524,Z3524⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5045,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u98 Z1855 98),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2729,(R Z6480 u85 85),Z2729,Z2729⟩,⟨Z3738,(R (R Z7198 u75 75) u80 80),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4221 u109 109),(R Z7474 u80 80),(R Z166 u12 12)⟩,⟨Z1182,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z1182,Z1182⟩,⟨Z2052,Z5769,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6766,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4528,(R Z7672 u85 85),(R u71 Z370 71)⟩,⟨Z1485,(R (R Z5319 u90 90) u109 109),Z1485,Z1485⟩,⟨(R u76 Z2283 76),Z6032,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3357,Z6885,Z3357,Z3357⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4937 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u98 Z1744 98),Z5450,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u52 Z2573 52),(R (R Z6304 u80 80) u85 85),(R u52 Z2573 52),(R u52 Z2573 52)⟩,⟨Z3579,Z7021,Z3579,Z3579⟩⟩,⟨⟨Z943,(R Z5071 u84 84),Z943,Z943⟩,⟨Z1897,Z5596,Z1897,Z1897⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6548 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3801,(R Z7273 u75 75),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R (R Z7295 u80 80) u85 85),(R u1 Z5 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5076 u84 84) u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z1919 u109 109),Z5606,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u62 Z2792 62),Z6576,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z194,Z4248,(R Z7491 u28 28),Z194⟩,⟨Z1193,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1193,Z1193⟩,⟨Z2074,Z5777,Z2074,Z2074⟩,⟨(R u121 Z3046 121),Z6772,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4564,(R Z7691 u28 28),(R u1 Z398 1)⟩,⟨(R Z1499 u85 85),(R Z5327 u90 90),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2310,Z6052,Z2310,Z2310⟩,⟨Z3376,Z6890,Z3376,Z3376⟩⟩,⟨⟨(R Z699 u80 80),(R Z4948 u90 90),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u98 Z1753 98),(R (R Z5463 u63 63) u127 127),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R Z2608 u116 116),(R Z6324 u80 80),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3596,(R Z7046 u75 75),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3876,Z7326,(R u65 Z23 65)⟩,⟨Z1038,(R Z5098 u84 84),Z1038,Z1038⟩,⟨(R u98 Z1956 98),(R (R Z5642 u63 63) u127 127),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R (R (R Z2873 u87 87) u120 120) u127 127),Z6653,(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R (R Z2873 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z269,Z4328,Z7538,Z269⟩,⟨(R u57 Z1239 57),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5842 u63 63) u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6797,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z473,Z4668,(R Z7748 u28 28),Z473⟩,⟨(R (R Z1579 u15 15) u63 63),(R Z5356 u90 90),(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,⟨(R (R (R Z2427 u15 15) u43 43) u63 63),Z6120,(R (R (R Z2427 u15 15) u43 43) u63 63),(R (R (R Z2427 u15 15) u43 43) u63 63)⟩,⟨Z3428,Z6921,Z3428,Z3428⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),Z4972,(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨(R Z1787 u43 43),Z5511,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2661 u116 116),Z6380,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3647,Z7089,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4082,Z7378,(R u1 Z40 1)⟩,⟨Z1092,(R Z5123 u84 84),Z1092,Z1092⟩,⟨(R u7 Z1992 7),Z5693,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2944 57),Z6720,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4392 u109 109),(R Z7592 u28 28),(R (R u7 Z317 7) u15 15)⟩,⟨Z1355,Z5258,Z1355,Z1355⟩,⟨(R u107 Z2232 107),Z5956,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3208 126),(R Z6820 u85 85),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R (R Z4718 u63 63) u127 127),Z7784,(R u76 (R Z596 u75 75) 76)⟩,⟨Z1637,(R Z5397 u90 90),Z1637,Z1637⟩,⟨Z2488,(R Z6192 u75 75),Z2488,Z2488⟩,⟨Z3489,(R Z6949 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z864,Z5010,Z864,Z864⟩,⟨Z1827,Z5540,Z1827,Z1827⟩,⟨(R u56 (R u52 Z2678 52) 56),Z6436,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩,⟨Z3710,Z7155,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4160 u84 84) u109 109),(R (R Z7446 u28 28) u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1128,(R (R Z5149 u84 84) u109 109),Z1128,Z1128⟩,⟨Z2031,Z5741,Z2031,Z2031⟩,⟨(R u121 Z2960 121),(R Z6750 u75 75),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4466 u63 63) u127 127),Z7626,(R u7 Z339 7)⟩,⟨Z1427,Z5299,Z1427,Z1427⟩,⟨(R u107 Z2270 107),Z6005,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3326,Z6850,Z3326,Z3326⟩⟩,⟨⟨(R Z649 u109 109),(R Z4916 u84 84),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5426,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u121 Z2535 121),Z6260,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3547,Z6986,Z3547,Z3547⟩⟩,⟨⟨Z917,Z5052,Z917,Z917⟩,⟨Z1871,Z5575,Z1871,Z1871⟩,⟨Z2757,Z6500,Z2757,Z2757⟩,⟨Z3759,(R Z7221 u75 75),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R Z7302 u80 80),(R u1 Z11 1)⟩,⟨(R u52 Z974 52),(R (R Z5081 u84 84) u90 90),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R Z1923 u109 109),Z5613,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u126 Z2815 126),Z6580,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4276 u90 90),(R Z7503 u85 85),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u56 Z1198 56),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R Z2080 u120 120),(R (R Z5785 u63 63) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z3059 121),(R Z6779 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4585 u63 63) u127 127),Z7713,(R u65 Z422 65)⟩,⟨(R u126 Z1541 126),(R Z5334 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2319 u46 46),Z6068,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3384,Z6895,Z3384,Z3384⟩⟩,⟨⟨Z703,Z4954,Z703,Z703⟩,⟨(R u98 Z1757 98),(R Z5481 u109 109),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u52 Z2620 52),(R Z6332 u80 80),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3611,(R Z7056 u85 85),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,(R (R Z7333 u28 28) u85 85),(R u65 Z27 65)⟩,⟨Z1047,(R Z5104 u84 84),Z1047,Z1047⟩,⟨(R u98 Z1963 98),(R (R Z5652 u63 63) u127 127),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z2877 u87 87) u127 127),Z6664,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨Z288,Z4348,(R Z7569 u85 85),Z288⟩,⟨(R u121 Z1276 121),Z5231,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2159 u46 46),(R (R Z5849 u63 63) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3195 126),Z6805,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z491 u90 90),Z4688,(R Z7753 u28 28),(R Z491 u90 90)⟩,⟨(R Z1600 u87 87),(R Z5366 u90 90),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2454,(R Z6131 u28 28),Z2454,Z2454⟩,⟨Z3445,Z6926,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4978 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1791 u43 43),Z5517,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2665,(R Z6404 u85 85),Z2665,Z2665⟩,⟨Z3663,(R Z7112 u85 85),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4100,(R Z7404 u80 80),(R u65 Z63 65)⟩,⟨(R Z1102 u30 30),(R Z5131 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1997 7),(R (R Z5701 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2948 57),Z6725,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4406,Z7599,(R u71 Z322 71)⟩,⟨(R Z1363 u28 28),Z5264,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 (R Z2239 u75 75) 107),(R Z5972 u80 80),(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩,⟨(R u126 Z3303 126),(R Z6829 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z606,(R (R Z4732 u63 63) u127 127),Z7822,Z606⟩,⟨Z1650,(R Z5406 u90 90),Z1650,Z1650⟩,⟨(R Z2502 u80 80),(R Z6212 u75 75),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3501,(R Z6961 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z879,Z5019,Z879,Z879⟩,⟨(R u52 Z1837 52),Z5546,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u56 (R u52 Z2683 52) 56),(R (R Z6456 u28 28) u85 85),(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩,⟨Z3725,(R (R Z7173 u75 75) u80 80),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4172 u84 84),(R (R Z7450 u28 28) u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5153 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 Z2038 56),Z5748,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2964 121),(R Z6755 u75 75),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4496,(R Z7639 u85 85),(R u7 Z343 7)⟩,⟨Z1447,Z5305,Z1447,Z1447⟩,⟨(R u107 Z2274 107),Z6012,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3335,Z6868,Z3335,Z3335⟩⟩,⟨⟨Z653,(R Z4921 u90 90),Z653,Z653⟩,⟨(R u65 Z1698 65),Z5432,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2544 121),Z6272,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3566,(R Z6996 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z926,(R Z5058 u84 84),Z926,Z926⟩,⟨Z1877,Z5582,Z1877,Z1877⟩,⟨(R Z2770 u85 85),Z6524,(R Z2770 u85 85),(R Z2770 u85 85)⟩,⟨Z3765,(R Z7244 u75 75),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R Z7310 u28 28),(R u1 Z15 1)⟩,⟨Z982,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z982,Z982⟩,⟨(R (R Z1945 u34 34) u46 46),(R Z5626 u109 109),(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨(R u56 Z2826 56),Z6588,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z247,(R Z4300 u90 90),(R Z7512 u28 28),Z247⟩,⟨Z1222,(R Z5188 u84 84),Z1222,Z1222⟩,⟨(R u57 Z2089 57),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3118 u116 116),(R Z6786 u80 80),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z440,(R Z4628 u109 109),Z7719,Z440⟩,⟨Z1553,(R (R Z5344 u90 90) u109 109),Z1553,Z1553⟩,⟨(R u126 Z2390 126),Z6080,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3390,Z6900,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z751 71),Z4960,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1761 98),Z5492,(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2651,(R Z6356 u85 85),Z2651,Z2651⟩,⟨Z3616,Z7063,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4050 u84 84),Z7347,(R u65 Z31 65)⟩,⟨Z1077,(R Z5111 u84 84),Z1077,Z1077⟩,⟨(R u98 Z1969 98),Z5668,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u56 (R u52 Z2891 52) 56),Z6700,(R u56 (R u52 Z2891 52) 56),(R u56 (R u52 Z2891 52) 56)⟩⟩,⟨⟨Z294,(R (R Z4368 u63 63) u127 127),(R Z7577 u85 85),Z294⟩,⟨(R Z1282 u90 90),Z5245,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u98 Z2177 98),Z5858,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u126 Z3200 126),Z6809,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z519 u15 15) u43 43),(R (R Z4692 u63 63) u127 127),(R Z7759 u28 28),(R (R Z519 u15 15) u43 43)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5375 u90 90),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2472,Z6152,Z2472,Z2472⟩,⟨Z3454,(R (R Z6934 u80 80) u85 85),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z828 1),Z4987,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u107 Z1805 107),Z5525,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u52 Z2670 52),(R Z6411 u28 28),(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3670,(R Z7130 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4116,(R Z7417 u80 80),(R u65 Z67 65)⟩,⟨Z1116,(R Z5136 u84 84),Z1116,Z1116⟩,⟨(R u71 Z2013 71),Z5713,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2952 121),(R Z6733 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4420 u63 63) u127 127),Z7613,(R u71 Z329 71)⟩,⟨Z1369,Z5275,Z1369,Z1369⟩,⟨Z2253,(R Z5984 u85 85),Z2253,Z2253⟩,⟨Z3318,Z6834,Z3318,Z3318⟩⟩,⟨⟨(R Z621 u15 15),(R Z4907 u84 84),Z7827,(R Z621 u15 15)⟩,⟨(R Z1656 u80 80),(R (R (R Z5414 u63 63) u90 90) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2506 u80 80),(R Z6232 u75 75),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3519,Z6970,Z3519,Z3519⟩⟩,⟨⟨Z897,Z5037,Z897,Z897⟩,⟨(R u98 Z1848 98),(R Z5561 u109 109),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u52 Z2690 52),(R Z6471 u85 85),(R u52 Z2690 52),(R u52 Z2690 52)⟩,⟨Z3733,(R Z7184 u75 75),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z7468 u80 80),(R Z163 u12 12)⟩,⟨(R u7 Z1146 7),(R (R Z5166 u84 84) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2046 56),(R Z5764 u109 109),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6760 u75 75),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4512 u63 63) u127 127),(R Z7667 u85 85),(R u71 Z364 71)⟩,⟨(R Z1470 u30 30),(R Z5315 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6029,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3352,Z6874,Z3352,Z3352⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4933,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u98 Z1740 98),Z5444,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R u121 Z2551 121),Z6292,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3572,Z7005,Z3572,Z3572⟩⟩,⟨⟨Z940,(R Z5066 u84 84),Z940,Z940⟩,⟨Z1893,Z5588,Z1893,Z1893⟩,⟨(R u62 Z2777 62),(R Z6545 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3783,(R (R Z7253 u28 28) u75 75),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R Z7320 u85 85),(R u65 Z19 65)⟩,⟨Z1024,(R Z5092 u84 84),Z1024,Z1024⟩,⟨(R u98 Z1951 98),Z5636,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2837,Z6636,Z2837,Z2837⟩⟩,⟨⟨Z265,Z4313,Z7518,Z265⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5195 u90 90),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3124,Z6793,Z3124,Z3124⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4648 u63 63) u109 109) u127 127),(R Z7734 u28 28),(R Z461 u12 12)⟩,⟨Z1564,(R Z5350 u90 90),Z1564,Z1564⟩,⟨Z2401,Z6100,Z2401,Z2401⟩,⟨Z3422,(R Z6913 u75 75),Z3422,Z3422⟩⟩,⟨⟨Z778,Z4966,Z778,Z778⟩,⟨Z1765,(R (R Z5505 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2657,Z6368,Z2657,Z2657⟩,⟨Z3627,(R Z7075 u80 80),Z3627,Z3627⟩⟩⟩,⟨⟨⟨Z35,Z4064,(R Z7359 u28 28),Z35⟩,⟨Z1083,(R Z5116 u84 84),Z1083,Z1083⟩,⟨(R u7 Z1984 7),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2938 57),(R Z6716 u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z298,Z4380,Z7582,Z298⟩,⟨(R Z1312 u28 28),Z5253,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2217 107),(R (R Z5868 u63 63) u127 127),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 Z3204 126),Z6814,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4706 u63 63) u127 127),Z7777,(R u76 Z592 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5392 u90 90) u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2481,(R (R Z6176 u75 75) u80 80),Z2481,Z2481⟩,⟨Z3470,(R Z6940 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z847 65),Z4995,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,(R (R Z5531 u63 63) u127 127),Z1823,Z1823⟩,⟨(R u52 Z2674 52),Z6425,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3691,Z7138,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4128 u84 84) u90 90),(R (R Z7428 u80 80) u85 85),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1124 u85 85),(R Z5142 u84 84),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u71 Z2021 71),Z5734,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),Z6741,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4448,Z7618,(R u7 Z335 7)⟩,⟨(R Z1390 u75 75),(R Z5290 u109 109),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R (R Z2264 u12 12) u43 43),Z5996,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3322,(R Z6842 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z628,(R Z4911 u84 84),Z7843,Z628⟩,⟨(R u1 Z1672 1),Z5420,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),(R Z6245 u85 85),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3530,(R Z6977 u85 85),Z3530,Z3530⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5046 u63 63) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u98 Z1857 98),Z5566,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2735,(R Z6484 u85 85),Z2735,Z2735⟩,⟨Z3739,(R (R Z7203 u75 75) u85 85),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4224 u109 109),(R Z7475 u80 80),(R u76 Z178 76)⟩,⟨Z1184,(R Z5172 u84 84),Z1184,Z1184⟩,⟨Z2058,Z5770,Z2058,Z2058⟩,⟨Z3018,(R Z6767 u85 85),Z3018,Z3018⟩⟩,⟨⟨(R Z386 u80 80),Z4532,(R Z7673 u85 85),(R Z386 u80 80)⟩,⟨(R Z1495 u85 85),(R Z5320 u90 90),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u76 Z2284 76),(R Z6036 u75 75),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3359,(R Z6886 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z683,(R Z4938 u90 90),Z683,Z683⟩,⟨(R u98 Z1746 98),Z5452,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R Z2585 u34 34),(R Z6308 u80 80),(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3589,Z7022,Z3589,Z3589⟩⟩,⟨⟨Z958,(R (R (R Z5072 u63 63) u84 84) u127 127),Z958,Z958⟩,⟨Z1898,(R (R Z5597 u63 63) u127 127),Z1898,Z1898⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6552 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3806,(R Z7274 u75 75),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R Z7298 u80 80),(R u1 Z6 1)⟩,⟨(R Z969 u87 87),(R (R Z5077 u84 84) u90 90),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1920,(R (R Z5607 u63 63) u127 127),Z1920,Z1920⟩,⟨(R u126 Z2803 126),Z6577,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4250 u63 63) u127 127),Z7495,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u56 Z1195 56),(R Z5178 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2077 u120 120),(R (R Z5778 u63 63) u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6773,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4568,(R Z7692 u28 28),(R u1 Z405 1)⟩,⟨(R u126 Z1530 126),(R Z5328 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2313,(R Z6056 u85 85),Z2313,Z2313⟩,⟨Z3378,(R Z6891 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z700 u80 80),(R Z4950 u90 90),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u98 Z1754 98),Z5466,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2613,(R Z6325 u80 80),Z2613,Z2613⟩,⟨Z3608,(R Z7047 u75 75),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3877,Z7328,(R u65 Z24 65)⟩,⟨Z1041,(R Z5100 u84 84),Z1041,Z1041⟩,⟨(R u98 Z1957 98),Z5645,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R Z2874 u87 87) u120 120),Z6655,(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩⟩,⟨⟨Z270,Z4332,Z7547,Z270⟩,⟨(R u57 Z1242 57),Z5216,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,Z5845,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6799,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4669 u63 63) u127 127),(R Z7749 u28 28),(R u76 Z477 76)⟩,⟨Z1580,(R Z5358 u90 90),Z1580,Z1580⟩,⟨(R u107 Z2432 107),(R Z6124 u85 85),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3430,(R Z6922 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z784 u12 12),Z4973,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1788,(R Z5513 u109 109),Z1788,Z1788⟩,⟨(R Z2662 u116 116),Z6384,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3649,(R Z7097 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4084,Z7383,(R u1 Z41 1)⟩,⟨Z1095,(R Z5125 u84 84),Z1095,Z1095⟩,⟨(R u7 Z1993 7),Z5696,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),(R Z6721 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4393,(R Z7593 u28 28),(R u71 Z318 71)⟩,⟨Z1358,Z5261,Z1358,Z1358⟩,⟨(R u107 Z2236 107),Z5960,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3209 126),(R Z6822 u85 85),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R u76 (R Z597 u75 75) 76) u80 80),(R (R Z4719 u63 63) u127 127),Z7786,(R (R u76 (R Z597 u75 75) 76) u80 80)⟩,⟨Z1639,(R Z5398 u90 90),Z1639,Z1639⟩,⟨Z2491,(R (R Z6196 u28 28) u75 75),Z2491,Z2491⟩,⟨Z3491,Z6953,Z3491,Z3491⟩⟩,⟨⟨Z869,(R (R Z5011 u63 63) u127 127),Z869,Z869⟩,⟨(R u52 Z1828 52),(R Z5543 u109 109),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u56 (R u52 Z2679 52) 56),Z6440,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩,⟨Z3712,Z7158,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4162 u84 84),(R (R Z7447 u28 28) u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5150 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2032,(R (R Z5742 u63 63) u127 127),Z2032,Z2032⟩,⟨(R u121 Z2961 121),(R Z6751 u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4467 u63 63) u127 127),(R Z7634 u85 85),(R u7 Z340 7)⟩,⟨(R u76 Z1430 76),Z5301,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u107 Z2271 107),Z6006,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3328,Z6863,Z3328,Z3328⟩⟩,⟨⟨(R Z650 u109 109),(R Z4917 u84 84),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5427,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u121 Z2538 121),Z6268,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3550,Z6988,Z3550,Z3550⟩⟩,⟨⟨Z919,(R (R Z5053 u63 63) u127 127),Z919,Z919⟩,⟨Z1873,(R (R Z5576 u63 63) u127 127),Z1873,Z1873⟩,⟨Z2766,Z6508,Z2766,Z2766⟩,⟨Z3762,(R (R (R Z7228 u28 28) u75 75) u85 85),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R Z7303 u80 80),(R u1 Z12 1)⟩,⟨Z976,(R (R Z5082 u84 84) u90 90),Z976,Z976⟩,⟨Z1924,Z5615,Z1924,Z1924⟩,⟨(R u126 Z2816 126),Z6581,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4284 u90 90) u109 109),(R Z7505 u85 85),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1199,(R Z5183 u84 84),Z1199,Z1199⟩,⟨(R Z2081 u120 120),(R (R Z5788 u63 63) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6780 u80 80),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4586 u63 63) u127 127),Z7714,(R u65 Z430 65)⟩,⟨(R u126 Z1542 126),(R Z5338 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2320 u46 46),Z6076,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3385,Z6896,Z3385,Z3385⟩⟩,⟨⟨(R Z704 u80 80),Z4955,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u98 Z1758 98),(R Z5484 u109 109),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u52 Z2623 52),(R Z6340 u80 80),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3613,Z7059,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3907,(R Z7337 u85 85),(R u65 Z28 65)⟩,⟨Z1048,(R Z5105 u84 84),Z1048,Z1048⟩,⟨Z1965,Z5658,Z1965,Z1965⟩,⟨(R u56 (R u52 Z2884 52) 56),Z6672,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨Z289,Z4356,(R Z7571 u85 85),Z289⟩,⟨(R u121 Z1277 121),Z5233,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2161 u34 34) u46 46),(R (R Z5852 u63 63) u127 127),(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨(R u126 Z3197 126),(R Z6806 u85 85),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R Z4689 u63 63) u127 127),(R Z7754 u28 28),(R (R Z514 u12 12) u15 15)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5369 u90 90),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2459,Z6136,Z2459,Z2459⟩,⟨Z3446,Z6927,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z823 1),(R Z4983 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1793 107),Z5519,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u56 (R u52 Z2667 52) 56),Z6408,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,⟨Z3665,Z7121,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4105,(R Z7405 u80 80),(R u65 Z64 65)⟩,⟨Z1113,(R Z5132 u84 84),Z1113,Z1113⟩,⟨(R u71 Z2007 71),Z5703,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2949 121),Z6726,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4408,Z7602,(R u71 Z324 71)⟩,⟨(R Z1364 u28 28),Z5266,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 (R Z2240 u75 75) 107),Z5976,(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩,⟨(R u126 Z3306 126),Z6830,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z609,(R Z4904 u84 84),Z7823,Z609⟩,⟨(R Z1653 u80 80),(R (R (R Z5407 u63 63) u90 90) u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2503 u80 80),(R Z6216 u75 75),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3503,Z6964,Z3503,Z3503⟩⟩,⟨⟨Z882,(R (R Z5020 u63 63) u127 127),Z882,Z882⟩,⟨(R u52 Z1838 52),Z5549,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u56 (R u52 Z2684 52) 56),(R Z6460 u85 85),(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩,⟨Z3727,(R (R Z7178 u28 28) u75 75),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z141,(R Z4176 u84 84),(R Z7454 u80 80),Z141⟩,⟨(R u7 Z1141 7),(R Z5155 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2041,(R (R Z5749 u63 63) u127 127),Z2041,Z2041⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6757 u75 75),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4500,(R (R Z7646 u28 28) u85 85),(R u7 Z344 7)⟩,⟨Z1461,Z5308,Z1461,Z1461⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6016,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3339,Z6869,Z3339,Z3339⟩⟩,⟨⟨Z654,(R Z4929 u109 109),Z654,Z654⟩,⟨(R u65 Z1703 65),Z5437,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),Z6276,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,(R Z6997 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z932,(R Z5060 u84 84),Z932,Z932⟩,⟨Z1879,(R (R Z5583 u63 63) u127 127),Z1879,Z1879⟩,⟨(R Z2771 u85 85),Z6532,(R Z2771 u85 85),(R Z2771 u85 85)⟩,⟨Z3778,(R (R Z7250 u28 28) u75 75),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,Z7313,(R u1 Z16 1)⟩,⟨(R u52 Z983 52),(R Z5088 u84 84),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R Z1948 u46 46),(R Z5628 u109 109),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2828 56),Z6592,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z259,(R Z4308 u90 90),Z7513,Z259⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R (R Z5189 u63 63) u84 84) u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u57 Z2091 57),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3119 u116 116),(R Z6787 u80 80),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z457,(R Z4636 u109 109),Z7720,Z457⟩,⟨Z1554,(R Z5345 u90 90),Z1554,Z1554⟩,⟨(R u126 Z2391 126),Z6083,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3412,(R Z6901 u75 75),Z3412,Z3412⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z4962,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R u98 Z1762 98),(R (R Z5493 u63 63) u127 127),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2652,Z6359,Z2652,Z2652⟩,⟨Z3618,Z7064,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4052 u84 84),Z7349,(R u65 Z32 65)⟩,⟨Z1079,(R Z5113 u84 84),Z1079,Z1079⟩,⟨Z1974,Z5670,Z1974,Z1974⟩,⟨(R u56 Z2894 56),Z6708,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z295,Z4369,(R Z7578 u28 28),Z295⟩,⟨Z1296,(R (R Z5246 u63 63) u127 127),Z1296,Z1296⟩,⟨(R u98 Z2180 98),(R (R Z5859 u63 63) u127 127),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u126 Z3201 126),Z6811,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z586 76),Z4696,(R Z7760 u28 28),(R u76 Z586 76)⟩,⟨Z1606,(R Z5380 u90 90),Z1606,Z1606⟩,⟨(R (R Z2475 u46 46) u64 64),Z6160,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3456,(R (R Z6936 u28 28) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z830 1),Z4989,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u107 Z1808 107),Z5526,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u56 (R u52 Z2671 52) 56),(R Z6412 u28 28),(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩,⟨Z3675,(R Z7131 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4118 u63 63) u127 127),(R Z7419 u80 80),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1118,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1118,Z1118⟩,⟨(R u71 Z2016 71),Z5715,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2953 121),Z6735,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4422,Z7614,(R u71 Z331 71)⟩,⟨Z1372,(R (R Z5276 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2254,Z5988,Z2254,Z2254⟩,⟨Z3319,Z6835,Z3319,Z3319⟩⟩,⟨⟨(R Z623 u15 15),(R Z4908 u84 84),Z7833,(R Z623 u15 15)⟩,⟨(R Z1657 u80 80),(R (R (R Z5417 u63 63) u90 90) u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2507,(R Z6236 u80 80),Z2507,Z2507⟩,⟨Z3521,(R (R Z6972 u28 28) u85 85),Z3521,Z3521⟩⟩,⟨⟨Z909,Z5040,Z909,Z909⟩,⟨Z1849,(R Z5562 u109 109),Z1849,Z1849⟩,⟨Z2719,(R Z6472 u85 85),Z2719,Z2719⟩,⟨Z3735,(R (R Z7195 u75 75) u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z164,(R Z4192 u90 90),(R Z7469 u80 80),Z164⟩,⟨(R u7 Z1148 7),(R (R Z5168 u84 84) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2047 56),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6764 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4516,(R Z7668 u85 85),(R u71 Z366 71)⟩,⟨(R Z1472 u30 30),(R Z5316 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2280,Z6030,Z2280,Z2280⟩,⟨Z3353,Z6877,Z3353,Z3353⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4935,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u98 Z1741 98),Z5447,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2556,(R Z6296 u80 80),Z2556,Z2556⟩,⟨Z3574,Z7016,Z3574,Z3574⟩⟩,⟨⟨Z941,(R Z5067 u84 84),Z941,Z941⟩,⟨Z1894,Z5591,Z1894,Z1894⟩,⟨(R u62 Z2780 62),(R Z6546 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3793,(R (R Z7254 u28 28) u75 75),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R Z7322 u28 28),(R u65 Z20 65)⟩,⟨Z1025,(R Z5095 u84 84),Z1025,Z1025⟩,⟨Z1952,(R (R Z5637 u63 63) u127 127),Z1952,Z1952⟩,⟨(R Z2851 u63 63),Z6638,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z266,Z4316,(R Z7525 u28 28),Z266⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5197 u90 90),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u121 Z2117 121),(R Z5833 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6794 u85 85),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z462 u12 12),Z4652,(R Z7735 u28 28),(R Z462 u12 12)⟩,⟨(R Z1574 u15 15),(R (R (R Z5351 u63 63) u90 90) u127 127),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2403,(R Z6104 u75 75),Z2403,Z2403⟩,⟨Z3424,Z6918,Z3424,Z3424⟩⟩,⟨⟨(R (R Z779 u12 12) u15 15),Z4968,(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨Z1766,(R (R Z5508 u63 63) u127 127),Z1766,Z1766⟩,⟨Z2658,Z6376,Z2658,Z2658⟩,⟨Z3642,(R Z7076 u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4074,Z7363,(R u1 Z36 1)⟩,⟨Z1086,(R Z5117 u84 84),Z1086,Z1086⟩,⟨(R u7 Z1986 7),Z5689,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),Z6717,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4382,(R Z7588 u28 28),(R u7 Z305 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5254,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2220 107),(R (R Z5871 u63 63) u127 127),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 Z3205 126),Z6817,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R u76 (R Z593 u75 75) 76) u80 80),(R (R Z4708 u63 63) u127 127),Z7778,(R (R u76 (R Z593 u75 75) 76) u80 80)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5393 u90 90) u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2482,(R Z6180 u75 75),Z2482,Z2482⟩,⟨Z3471,(R Z6941 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z851 65),Z4997,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u52 Z1824 52),Z5535,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2675 52),Z6427,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3696,Z7139,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z88,(R Z4136 u84 84),(R (R Z7430 u80 80) u85 85),Z88⟩,⟨(R Z1125 u85 85),(R Z5144 u84 84),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u71 Z2022 71),Z5736,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),Z6742,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4452,Z7619,(R u7 Z336 7)⟩,⟨(R Z1391 u75 75),(R (R (R Z5291 u63 63) u109 109) u127 127),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R (R Z2267 u12 12) u43 43),Z6001,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3323,(R Z6843 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z631,(R (R Z4913 u84 84) u109 109),Z631,Z631⟩,⟨(R u1 Z1674 1),Z5421,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2521 57),(R Z6248 u85 85),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3531,(R Z6978 u85 85),Z3531,Z3531⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5047,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u98 Z1859 98),Z5570,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2740,(R Z6492 u85 85),Z2740,Z2740⟩,⟨Z3754,(R Z7204 u75 75),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4232,(R Z7476 u80 80),(R u76 Z182 76)⟩,⟨Z1187,(R Z5173 u84 84),Z1187,Z1187⟩,⟨Z2061,Z5772,Z2061,Z2061⟩,⟨(R u57 Z3020 57),Z6768,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z387,Z4536,(R Z7674 u85 85),Z387⟩,⟨Z1496,(R Z5321 u90 90),Z1496,Z1496⟩,⟨(R u76 Z2286 76),Z6040,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3372,Z6887,Z3372,Z3372⟩⟩,⟨⟨Z684,(R Z4940 u90 90),Z684,Z684⟩,⟨(R u98 Z1749 98),(R (R Z5453 u63 63) u127 127),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u98 Z2592 98),(R (R Z6312 u28 28) u80 80),(R u98 Z2592 98),(R u98 Z2592 98)⟩,⟨Z3591,Z7023,Z3591,Z3591⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5073 u84 84) u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1900,Z5602,Z1900,Z1900⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6560 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3820,(R Z7278 u75 75),Z3820,Z3820⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40788 ok40788)
