import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s37960 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 8191327255104513048646) (lf 57349)) (node (lf 846764701413179532) (lf 8633886960198017777692) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12685107379) (lf 1053958868151468104) (lf 12685107379) (lf 12685107379)) (node (lf 123710025195727) (lf 7231871349203642138632) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1188989884648439812) (lf 1053928083772227612) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12148121765) (lf 1035922479140896812) (lf 12148121765) (lf 12148121765)) (node (lf 11953868501719538221060) (lf 1080989262411497558) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 135805726941351) (lf 6125012663782550487052) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288473609) (lf 1116992772475125814) (lf 3288473609) (lf 3288473609)) (node (lf 24741897609229) (lf 1116991671688151092) (lf 24741897609229) (lf 24741897609229)) (node (lf 13624713357) (lf 1103496267310956556) (lf 13624713357) (lf 13624713357)) (node (lf 7584211025) (lf 828753600967917590) (lf 7584211025) (lf 7584211025))) (node (node (lf 10805764233) (lf 123154631229526) (lf 10805764233) (lf 10805764233)) (node (lf 3959857203) (lf 9150639002936354357302) (lf 3959857203) (lf 3959857203)) (node (lf 48384216547396) (lf 6124949611188743929864) (lf 48384216547396) (lf 48384216547396)) (node (lf 3260675) (lf 7453277329477995986980) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 14966579351) (lf 85767678918684) (lf 14966579351) (lf 14966579351)) (node (lf 12685058205) (lf 1035951066443415624) (lf 12685058205) (lf 12685058205)) (node (lf 53332220182560) (lf 7305703361494888349704) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 80999653353768227677749252) (lf 1035922481355735084) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282290339) (lf 8412724198492798189612) (lf 12282290339) (lf 12282290339)) (node (lf 98531217785703672605851654) (lf 8855473103149164445786) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584129097) (lf 7969732107153134878732) (lf 7584129097) (lf 7584129097))) (node (node (lf 1204243) (lf 105562176553024) (lf 1204243) (lf 1204243)) (node (lf 792728653582860428) (lf 8855473082258443518004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731143) (lf 1103490770692259866) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 7969714100451206758426) (lf 679987) (lf 679987))) (node (node (lf 828750302433935496) (lf 1117012563415990362) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1482805) (lf 8634031091878768312378) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 7231790284410349322248) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211535) (lf 972878685722574886) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483101701) (lf 3211631) (lf 2483101701) (lf 2483101701)) (node (lf 12953329821) (lf 1116978477548617756) (lf 12953329821) (lf 12953329821)) (node (lf 864793395251757214) (lf 1035944469373567060) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 15504023779) (lf 7969876220142187741192) (lf 15504023779) (lf 15504023779))) (node (node (lf 253969) (lf 981883680853491723) (lf 253969) (lf 253969)) (node (lf 12416589961) (lf 9150404814656219037748) (lf 12416589961) (lf 12416589961)) (node (lf 44535120453641) (lf 9150621013826612281444) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857656139978) (lf 7674737324360576057356) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 46732801122323) (lf 9328836680) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433771) (lf 981884780365283382) (lf 1433771) (lf 1433771)) (node (lf 53331750363153) (lf 1103490771497566246) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007221) (lf 8781442897289941483546) (lf 2007221) (lf 2007221))) (node (node (lf 120407060603027) (lf 1035953267949748324) (lf 120407060603027) (lf 120407060603027)) (node (lf 64874877435926) (lf 9150639005135377612858) (lf 64874877435926) (lf 64874877435926)) (node (lf 53332287332425) (lf 7674521149379438624776) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326231) (lf 7969876238833885413418) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221666949) (lf 837755296490422283) (lf 13221666949) (lf 13221666949)) (node (lf 12013838499) (lf 9150395803058917769260) (lf 12013838499) (lf 12013838499)) (node (lf 869298094524989600) (lf 8634112170965712289876) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 125909316706469) (lf 6124985642184786214924) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1302667) (lf 864791188308672523) (lf 1302667) (lf 1302667)) (node (lf 129204361732267) (lf 1026919677798449204) (lf 129204361732267) (lf 129204361732267)) (node (lf 12175256455500754599946) (lf 1103489669972656136) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194347) (lf 8781370836397368541204) (lf 16175194347) (lf 16175194347))) (node (node (lf 14295408773) (lf 981901273039798283) (lf 14295408773) (lf 14295408773)) (node (lf 12953460911) (lf 1035927976699150390) (lf 12953460911) (lf 12953460911)) (node (lf 6107603027) (lf 134704671424600) (lf 6107603027) (lf 6107603027)) (node (lf 136905708437720) (lf 891813892027105312) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 17594132414484) (lf 1080992562758418538) (lf 17594132414484) (lf 17594132414484)) (node (lf 16711622839) (lf 1116998268757917760) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 7305631303900850290696) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227943) (lf 972886383511928902) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548869) (lf 3227975) (lf 548869) (lf 548869)) (node (lf 6375612447) (lf 8043600157037493141532) (lf 6375612447) (lf 6375612447)) (node (lf 12550824107) (lf 123151745466440) (lf 12550824107) (lf 12550824107)) (node (lf 15101321375) (lf 7969741112153366380552) (lf 15101321375) (lf 15101321375))) (node (node (lf 1138699) (lf 1116978478555529244) (lf 1138699) (lf 1138699)) (node (lf 15369412773) (lf 8265096202707324796972) (lf 15369412773) (lf 15369412773)) (node (lf 15369543875) (lf 1117019159478976598) (lf 15369543875) (lf 15369543875)) (node (lf 1108016365720846502) (lf 7305604284502109274124) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5436219409) (lf 954865384912748602) (lf 5436219409) (lf 5436219409)) (node (lf 24741830492172) (lf 8855419039062914973748) (lf 24741830492172) (lf 24741830492172)) (node (lf 13960298636) (lf 1103478675661520916) (lf 13960298636) (lf 13960298636)) (node (lf 62129789599792) (lf 909828289865531414) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 14563860617) (lf 126450683002891) (lf 14563860617) (lf 14563860617)) (node (lf 3959840803) (lf 9150449853951027707962) (lf 3959840803) (lf 3959840803)) (node (lf 119311307530437) (lf 7231754255613330292744) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178761) (lf 972878685588357156) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335431) (lf 3178841) (lf 1335431) (lf 1335431)) (node (lf 53330676293661) (lf 1035913683047874588) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953542831) (lf 1053967664244621384) (lf 12953542831) (lf 12953542831)) (node (lf 123709622460577) (lf 8191147077034557440008) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 9887652997285959254020) (lf 1116987273641295883) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15503646887) (lf 9150620983040286703660) (lf 15503646887) (lf 15503646887)) (node (lf 127007486173379) (lf 8486529217773582450784) (lf 127007486173379) (lf 127007486173379)) (node (lf 1621361844068073544) (lf 828755799320117260) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 5570224147) (lf 954868683447631936) (lf 5570224147) (lf 5570224147)) (node (lf 1433647) (lf 9150666023434607001652) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 1103489671583268896) (lf 14966989007) (lf 14966989007)) (node (lf 2007251) (lf 7305649328194964455450) (lf 2007251) (lf 2007251))) (node (node (lf 972878685320429704) (lf 1026943867054456843) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 3557064724) (lf 1080966172667199546) (lf 3557064724) (lf 3557064724)) (node (lf 52232641372183) (lf 7969660047360073564168) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326223) (lf 7453376409769309945894) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630618117) (lf 3342703) (lf 4630618117) (lf 4630618117)) (node (lf 123708011454621) (lf 9150566931048665137180) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362469408) (lf 8634058127770183745620) (lf 4362469408) (lf 4362469408)) (node (lf 15772475619) (lf 8191246156226359771144) (lf 15772475619) (lf 15772475619))) (node (node (lf 385035) (lf 1026919680415924276) (lf 385035) (lf 385035)) (node (lf 101166211170440) (lf 9150422829054728552500) (lf 101166211170440) (lf 101166211170440)) (node (lf 48933703852101) (lf 9150639029324633423974) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071985919098699946) (lf 828747003763834900) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10182981046450943836164) (lf 123154631229512) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1958063) (lf 1080963973643829302) (lf 1958063) (lf 1958063)) (node (lf 12396716473473078771728) (lf 1103489672254357546) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8121147447) (lf 7305793443383040573466) (lf 8121147447) (lf 8121147447))) (node (node (lf 120409073868947) (lf 1117018060974129252) (lf 120409073868947) (lf 120409073868947)) (node (lf 12282388647) (lf 981890277923422272) (lf 12282388647) (lf 12282388647)) (node (lf 12691792317210438565960) (lf 6125012661583527231496) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3277083) (lf 882806693846089776) (lf 3277083) (lf 3277083)))) (node (node (node (lf 73735) (lf 954848888546885643) (lf 73735) (lf 73735)) (node (lf 15235113123) (lf 8412535047308448284716) (lf 15235113123) (lf 15235113123)) (node (lf 5033746499) (lf 9150666041026793046100) (lf 5033746499) (lf 5033746499)) (node (lf 134155788124324) (lf 7231790286609372577804) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1433735) (lf 954863185621057590) (lf 1433735) (lf 1433735)) (node (lf 102816082649251) (lf 1116991671688036404) (lf 102816082649251) (lf 102816082649251)) (node (lf 13893198019) (lf 1103500665089097736) (lf 13893198019) (lf 13893198019)) (node (lf 132507192058031) (lf 8781442893991406600212) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136283269) (lf 1026937272333533268) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879686289) (lf 8412697182392592056374) (lf 11879686289) (lf 11879686289)) (node (lf 6107586627) (lf 1103500669115629636) (lf 6107586627) (lf 6107586627)) (node (lf 2007229) (lf 1071957877122252832) (lf 2007229) (lf 2007229))) (node (node (lf 88521223397517) (lf 1117024658043895920) (lf 88521223397517) (lf 88521223397517)) (node (lf 1515701) (lf 9150593972437638709312) (lf 1515701) (lf 1515701)) (node (lf 122060489244874) (lf 8781370829800298774536) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162411) (lf 972888582535184458) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 286731) (lf 3162443) (lf 286731) (lf 286731)) (node (lf 10805829787) (lf 9150404801462079504412) (lf 10805829787) (lf 10805829787)) (node (lf 12953559227) (lf 131948912230472) (lf 12953559227) (lf 12953559227)) (node (lf 1843297) (lf 828755799051681800) (lf 1843297) (lf 1843297))) (node (node (lf 614411) (lf 819749699509993516) (lf 614411) (lf 614411)) (node (lf 125906229436549) (lf 981879282807259180) (lf 125906229436549) (lf 125906229436549)) (node (lf 15369543813) (lf 8412724223781565628506) (lf 15369543813) (lf 15369543813)) (node (lf 9076870067985174806694) (lf 828750301761896460) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14026940557) (lf 1026922978950807610) (lf 14026940557) (lf 14026940557)) (node (lf 97318390292621) (lf 8634085131775761973300) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 1103500665894404116) (lf 5436465227) (lf 5436465227)) (node (lf 132507124760752) (lf 7674737329858134196246) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14563942549) (lf 136347495612427) (lf 14563942549) (lf 14563942549)) (node (lf 12148170915) (lf 1008908577555415098) (lf 12148170915) (lf 12148170915)) (node (lf 1098997070630109332) (lf 7969624018563054534664) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3293449) (lf 7305676356389798494246) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3342681) (lf 1597579) (lf 1597579)) (node (lf 10625756967207516225564) (lf 954848888681562140) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1581215) (lf 1080990361923141704) (lf 1581215) (lf 1581215)) (node (lf 1013431976446263456) (lf 909828288926007304) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 11611021453) (lf 864790088797028363) (lf 11611021453) (lf 11611021453)) (node (lf 12416508069) (lf 7822239241346715402292) (lf 12416508069) (lf 12416508069)) (node (lf 126457663250566) (lf 8634112177562782056544) (lf 126457663250566) (lf 126457663250566)) (node (lf 60480320979018) (lf 7969786150348663422988) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 14161191059) (lf 1035933476472012864) (lf 14161191059) (lf 14161191059)) (node (lf 3154468903) (lf 864791188845625398) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 1103478676735262756) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 7453232287984164061210) (lf 2023603) (lf 2023603))) (node (node (lf 50031738724379) (lf 1035951068926492768) (lf 50031738724379) (lf 50031738724379)) (node (lf 9002857885867424759972) (lf 9150566947541339553850) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 4353854988144777773078) (lf 5903633718300100444168) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3277077) (lf 8781559997477323096102) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9463472261) (lf 100064886702087) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454609) (lf 8634103132980131954716) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953559201) (lf 8486511196778003169364) (lf 12953559201) (lf 12953559201)) (node (lf 15772442787) (lf 7969930263337716285448) (lf 15772442787) (lf 15772442787))) (node (node (lf 647199) (lf 1053941277911760948) (lf 647199) (lf 647199)) (node (lf 58827026571307) (lf 8412580087702768582708) (lf 58827026571307) (lf 58827026571307)) (node (lf 48933166948361) (lf 1103463281693196296) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856897071) (lf 7969687075554907602964) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14295408787) (lf 128652189450312) (lf 14295408787) (lf 14295408787)) (node (lf 35737416605713) (lf 8412670160794827784246) (lf 35737416605713) (lf 35737416605713)) (node (lf 132506252353743) (lf 134702523875376) (lf 132506252353743) (lf 132506252353743)) (node (lf 2040055) (lf 828753601639006240) (lf 2040055) (lf 2040055))) (node (node (lf 8043618171440365453450) (lf 1053968765970890854) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16577388695) (lf 1080969471201968192) (lf 16577388695) (lf 16577388695)) (node (lf 16711950553) (lf 7305604282303086018568) (lf 16711950553) (lf 16711950553)) (node (lf 3244321) (lf 7674737344151785357360) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1122439) (lf 981870486713761803) (lf 1122439) (lf 1122439)) (node (lf 55528894275589) (lf 9150422824656682041388) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235326147) (lf 1080983764853276758) (lf 15235326147) (lf 15235326147)) (node (lf 6912794663) (lf 7969660049559096819724) (lf 6912794663) (lf 6912794663))) (node (node (lf 1695919) (lf 981884783653765174) (lf 1695919) (lf 1695919)) (node (lf 6862972516324592599178) (lf 8486457135990288580660) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15772246211) (lf 1103466580496564236) (lf 15772246211) (lf 15772246211)) (node (lf 131407411994831) (lf 7453376399873705295892) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10256632915856606773254) (lf 1053958870097805396) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 132503030833297) (lf 8634085132875273601078) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 1103500669249847366) (lf 14295916691) (lf 14295916691)) (node (lf 2023647) (lf 7674755349754201849888) (lf 2023647) (lf 2023647))) (node (node (lf 103914386186381) (lf 8412490002516081475612) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711688377) (lf 9150620994035402981440) (lf 16711688377) (lf 16711688377)) (node (lf 999919527894007962) (lf 7231862342004387381256) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178801) (lf 1071975470918910040) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548899) (lf 3293515) (lf 548899) (lf 548899)) (node (lf 10671579287) (lf 864776895194464284) (lf 10671579287) (lf 10671579287)) (node (lf 12953559221) (lf 1035947767908483144) (lf 12953559221) (lf 12953559221)) (node (lf 53332287299617) (lf 7969759126551875895304) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1663115) (lf 94567328710700) (lf 1663115) (lf 1663115)) (node (lf 56628540137507) (lf 1116987273641639980) (lf 56628540137507) (lf 56628540137507)) (node (lf 47833655337027) (lf 9150593986731289870426) (lf 47833655337027) (lf 47833655337027)) (node (lf 8121098343) (lf 7674566187574735667212) (lf 8121098343) (lf 8121098343))) (node (node (lf 11879587985) (lf 1080966172666970123) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 8634103146174271488052) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 1103469879971020826) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 7231844337501482516506) (lf 974931) (lf 974931))) (node (node (lf 12416458889) (lf 1026940571136852058) (lf 12416458889) (lf 12416458889)) (node (lf 12282388627) (lf 1080966172667084858) (lf 12282388627) (lf 12282388627)) (node (lf 48934106587207) (lf 5682263782215928414216) (lf 48934106587207) (lf 48934106587207)) (node (lf 3244301) (lf 882806693175001126) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3228009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123705863954589) (lf 9150539909450900865052) (lf 123705863954589) (lf 123705863954589)) (node (lf 1532079) (lf 1117024657037197384) (lf 1532079) (lf 1532079)) (node (lf 7181475939) (lf 1071957875511640072) (lf 7181475939) (lf 7181475939))) (node (node (lf 11611119757) (lf 98965375221812) (lf 11611119757) (lf 11611119757)) (node (lf 12416508041) (lf 8412535051706494795828) (lf 12416508041) (lf 12416508041)) (node (lf 4899528773) (lf 9150639026026098540640) (lf 4899528773) (lf 4899528773)) (node (lf 131407411962059) (lf 909828289194442764) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 12013756563) (lf 1116998270033264704) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 8412580088802280210486) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 1103496268921569316) (lf 1712209) (lf 1712209)) (node (lf 1108019663920054450) (lf 7453250302382673575962) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 85232590957989897410068490) (lf 1117015861950873696) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9002857885867424645268) (lf 8855464078357723643962) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426882133) (lf 828744803935240200) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211543) (lf 8781442906086034505770) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000375941) (lf 810733698323546123) (lf 10000375941) (lf 10000375941)) (node (lf 2885984291) (lf 9150620974244193681436) (lf 2885984291) (lf 2885984291)) (node (lf 106115557171377) (lf 8486529211176512684116) (lf 106115557171377) (lf 106115557171377)) (node (lf 6778806309) (lf 5534689831825006821388) (lf 6778806309) (lf 6778806309))) (node (node (lf 1187975) (lf 1116991672695062580) (lf 1187975) (lf 1187975)) (node (lf 90068884478223274941366282) (lf 954862082686779444) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436416009) (lf 1103473177297993736) (lf 5436416009) (lf 5436416009)) (node (lf 110620845065368920025317422) (lf 7231844334202947633172) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10537312389) (lf 116557292945492) (lf 10537312389) (lf 10537312389)) (node (lf 11216124835161333678096) (lf 9150539923744552026166) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132506252353681) (lf 1103500667773452336) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023607) (lf 7305676353091263610912) (lf 2023607) (lf 2023607))) (node (node (lf 18143888236557) (lf 1117019160485757030) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416639157) (lf 8634031095177303195712) (lf 12416639157) (lf 12416639157)) (node (lf 51683154083914) (lf 6272613635771236352008) (lf 51683154083914) (lf 51683154083914)) (node (lf 3227941) (lf 891820490707484740) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 1026906486276390940) (lf 1122313) (lf 1122313)) (node (lf 12148056227) (lf 94563771940908) (lf 12148056227) (lf 12148056227)) (node (lf 14161633475) (lf 1053965465221333078) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 7305586270103599759372) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 2214731789) (lf 1080963973643681803) (lf 2214731789) (lf 2214731789)) (node (lf 8633913991695749628042) (lf 1026919677798563892) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314768067) (lf 1103478675124649996) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040911055) (lf 6272586621870053474326) (lf 16040911055) (lf 16040911055))) (node (node (lf 819742003734659206) (lf 1117009265149542484) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 132504104607889) (lf 8855464076158700388406) (lf 132504104607889) (lf 132504104607889)) (node (lf 1744981) (lf 5534653800828964536328) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 828755800930730020) (lf 3187075) (lf 3187075))) (node (node (lf 720662262378037388) (lf 810733699665920028) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 3959832618) (lf 981901273039798344) (lf 3959832618) (lf 3959832618)) (node (lf 105784551419033653416149022) (lf 8781388844198808289288) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326257) (lf 8781541999571487998020) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 8781623065464292442182) (lf 90117)) (node (lf 1302559) (lf 8855247889082935050268) (lf 1302559) (lf 1302559)) (node (lf 12685107371) (lf 1080980466318344264) (lf 12685107371) (lf 12685107371)) (node (lf 15101321435) (lf 7305658325498614562824) (lf 15101321435) (lf 15101321435))) (node (node (lf 1188989885118226438) (lf 1053928081825431563) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 11611185285) (lf 1080958476085690412) (lf 11611185285) (lf 11611185285)) (node (lf 11953940559313576148996) (lf 1117018059967332438) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143297191) (lf 6272586616372495335436) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957257) (lf 864793387331960843) (lf 5435957257) (lf 5435957257)) (node (lf 26941055082509) (lf 8412697181293080428596) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027366541) (lf 1103469879568367636) (lf 14027366541) (lf 14027366541)) (node (lf 7584210993) (lf 7305658333195195957270) (lf 7584210993) (lf 7584210993))) (node (node (lf 12416458903) (lf 125353386082390) (lf 12416458903) (lf 12416458903)) (node (lf 3557187619) (lf 9150666024534118629430) (lf 3557187619) (lf 3557187619)) (node (lf 48384216547348) (lf 6272523563778688778248) (lf 48384216547348) (lf 48384216547348)) (node (lf 3293443) (lf 7969786163542802956324) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335429) (lf 3260753) (lf 1335429) (lf 1335429)) (node (lf 1826975) (lf 981870486714122268) (lf 1826975) (lf 1826975)) (node (lf 12684992669) (lf 1080987063388209224) (lf 12684992669) (lf 12684992669)) (node (lf 123710025179345) (lf 7453277314084833198088) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9887580933094851559428) (lf 1080958476085461003) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15503515811) (lf 9150593961442522431532) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821732469624815622) (lf 9150621008329054142554) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121000009) (lf 828753600296828940) (lf 8121000009) (lf 8121000009))) (node (node (lf 1543675923) (lf 105557948629003) (lf 1543675923) (lf 1543675923)) (node (lf 846773498580123788) (lf 9150620987438333214772) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449862223) (lf 1103500666297057306) (lf 7449862223) (lf 7449862223)) (node (lf 64877763379250) (lf 6272631660065350516762) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 972865490509791368) (lf 1117012562409111563) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 3557179428) (lf 9150539925943575281722) (lf 3557179428) (lf 3557179428)) (node (lf 52232641470535) (lf 7305577260705321746440) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244303) (lf 999900283486847014) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630585349) (lf 3244399) (lf 4630585349) (lf 4630585349)) (node (lf 15100813469) (lf 8265123215508996046876) (lf 15100813469) (lf 15100813469)) (node (lf 1581121) (lf 1080980466318360660) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 7453376393276635529224) (lf 15772459235) (lf 15772459235))) (node (node (lf 385041) (lf 981883684142137396) (lf 385041) (lf 385041)) (node (lf 828759099600830600) (lf 837768491569725492) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5973286983) (lf 8855491123045232099428) (lf 5973286983) (lf 5973286983)) (node (lf 130857656139946) (lf 7969885229540465754124) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 46732801187861) (lf 119856096297032) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452267) (lf 1008906378532159542) (lf 16040452267) (lf 16040452267)) (node (lf 12396716473473078771784) (lf 1103512761730449446) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2023543) (lf 891813891624452122) (lf 2023543) (lf 2023543))) (node (node (lf 120409073885339) (lf 1080989263955099748) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416639143) (lf 9150666026733141884986) (lf 12416639143) (lf 12416639143)) (node (lf 66526963769429) (lf 7969669054559328321544) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162395) (lf 7674737340853250474026) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221798021) (lf 864776894657298443) (lf 13221798021) (lf 13221798021)) (node (lf 15235063971) (lf 819749695013699628) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 8855473099850629562452) (lf 1597507) (lf 1597507)) (node (lf 134155788370116) (lf 6272559594774731063308) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1433739) (lf 864791193341919286) (lf 1433739) (lf 1433739)) (node (lf 102815948431523) (lf 1035926877187407924) (lf 102815948431523) (lf 102815948431523)) (node (lf 12175328513094792527882) (lf 1103490769484300296) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132507192090831) (lf 828753600833699860) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14295670933) (lf 981901276328181844) (lf 14295670933) (lf 14295670933)) (node (lf 16174686383) (lf 1080963973643943990) (lf 16174686383) (lf 16174686383)) (node (lf 6107619411) (lf 1103490773510832196) (lf 6107619411) (lf 6107619411)) (node (lf 136905708437688) (lf 909828290536620064) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 17594132414476) (lf 1117021359509012586) (lf 17594132414476) (lf 17594132414476)) (node (lf 16711622839) (lf 8265123235300205346880) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066907) (lf 7453205256490795139080) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260711) (lf 999907981276201030) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 155655) (lf 3260743) (lf 155655) (lf 155655)) (node (lf 2080595991) (lf 8412535038512355262492) (lf 2080595991) (lf 2080595991)) (node (lf 12550824091) (lf 125351037157448) (lf 12550824091) (lf 12550824091)) (node (lf 14967070927) (lf 8191102041038283653128) (lf 14967070927) (lf 14967070927))) (node (node (lf 106507) (lf 1116978477548142603) (lf 106507) (lf 106507)) (node (lf 15369281669) (lf 8634031084182186917932) (lf 15369281669) (lf 15369281669)) (node (lf 125908377182403) (lf 1080992560946430038) (lf 125908377182403) (lf 125908377182403)) (node (lf 1071983720075411622) (lf 7453178237092054122508) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 9731940489) (lf 102263641784378) (lf 9731940489) (lf 9731940489)) (node (lf 26391299260428) (lf 9150566944242804670516) (lf 26391299260428) (lf 26391299260428)) (node (lf 13557596300) (lf 134702523645972) (lf 13557596300) (lf 13557596300)) (node (lf 132507191877809) (lf 999900282413105174) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14564139159) (lf 131950455947350) (lf 14564139159) (lf 14564139159)) (node (lf 3959840787) (lf 954865381221662778) (lf 3959840787) (lf 3959840787)) (node (lf 117112149942421) (lf 7305541231908302716936) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211529) (lf 7674737337554715590692) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597575) (lf 3211609) (lf 1597575) (lf 1597575)) (node (lf 53330676293649) (lf 1053928081825792028) (lf 53330676293649) (lf 53330676293649)) (node (lf 1581243) (lf 1080989262411497544) (lf 1581243) (lf 1581243)) (node (lf 123709958062288) (lf 8781442887394336833544) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 9731940485) (lf 1116987274916986924) (lf 9731940485) (lf 9731940485)) (node (lf 127005875298467) (lf 9150638997438796218412) (lf 127005875298467) (lf 127005875298467)) (node (lf 113263053914246) (lf 8634103170363527299168) (lf 113263053914246) (lf 113263053914246)) (node (lf 1621361844068057160) (lf 7305676342096147333132) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 10134659219) (lf 105562176667712) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 837769591081353270) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 1103490771094913056) (lf 16040730831) (lf 16040730831)) (node (lf 2007219) (lf 6272640667264605274138) (lf 2007219) (lf 2007219))) (node (node (lf 972878685320413320) (lf 1026943869671735392) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 103915996995733) (lf 1116994970223034426) (lf 103915996995733) (lf 103915996995733)) (node (lf 65427317907479) (lf 8191020976244990836744) (lf 65427317907479) (lf 65427317907479)) (node (lf 3178773) (lf 7674737338654227218470) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (node (lf 12953329809) (lf 8412724189696705167388) (lf 12953329809) (lf 12953329809)) (node (lf 4362469408) (lf 8855419056655101018196) (lf 4362469408) (lf 4362469408)) (node (lf 15504007363) (lf 8781541966586139164680) (lf 15504007363) (lf 15504007363))) (node (node (lf 647179) (lf 1035926879402246196) (lf 647179) (lf 647179)) (node (lf 101166882275464) (lf 864790089333997620) (lf 101166882275464) (lf 101166882275464)) (node (lf 5436416069) (lf 9150666050922397696102) (lf 5436416069) (lf 5436416069)) (node (lf 1957999) (lf 7231817312605183361044) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645083369476) (lf 125353654517832) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1450033) (lf 1116992771199664182) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 1103490771766001706) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986798679) (lf 7453376403172240179226) (lf 7986798679) (lf 7986798679))) (node (node (lf 6862900449933387776138) (lf 1117018059967332363) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12282388631) (lf 1008911876090298432) (lf 12282388631) (lf 12282388631)) (node (lf 12691900407449987481672) (lf 6272586614173472079880) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3326235) (lf 891813893100847152) (lf 3326235) (lf 3326235)))) (node (node (node (lf 188423) (lf 954848892238331932) (lf 188423) (lf 188423)) (node (lf 8338730055520019054755) (lf 8633895976193365557292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 1008926169741606998) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 7305577262904345001996) (lf 1892455) (lf 1892455))) (node (node (lf 1695879) (lf 954863185889493046) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 954862082821095476) (lf 129204361715875) (lf 129204361715875)) (node (lf 14698537163) (lf 1103503963624030216) (lf 14698537163) (lf 14698537163)) (node (lf 16175194319) (lf 891813891221798932) (lf 16175194319) (lf 16175194319))) (node (node (lf 7822230220957683957892) (lf 1026937272601968724) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174686381) (lf 8855419040162426601526) (lf 16174686381) (lf 16174686381)) (node (lf 6107586579) (lf 1103503967650562116) (lf 6107586579) (lf 6107586579)) (node (lf 1999036) (lf 7305793446681575456800) (lf 1999036) (lf 1999036))) (node (node (lf 103914654638235) (lf 1117024657037197323) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711622837) (lf 8486529200181396406336) (lf 16711622837) (lf 16711622837)) (node (lf 122060489244826) (lf 6272631650169745866760) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195179) (lf 1071967774337515594) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548875) (lf 3195211) (lf 548875) (lf 548875)) (node (lf 10805829783) (lf 837755297430192156) (lf 10805829783) (lf 10805829783)) (node (lf 12685107381) (lf 136347495612488) (lf 12685107381) (lf 12685107381)) (node (lf 53332690018385) (lf 7305676339897124077576) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1155211) (lf 837764092583575563) (lf 1155211) (lf 1155211)) (node (lf 8412526040113556504708) (lf 1008900880974135340) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182341) (lf 8486511200076538052698) (lf 125908377182341) (lf 125908377182341)) (node (lf 7584145509) (lf 7231844329804901122060) (lf 7584145509) (lf 7584145509))) (node (node (lf 10805715081) (lf 1035930177937129530) (lf 10805715081) (lf 10805715081)) (node (lf 103915460059301) (lf 8855446060660679245876) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465223) (lf 134702523662358) (lf 5436465223) (lf 5436465223)) (node (lf 132507124760752) (lf 7969885235038023893014) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12416360585) (lf 136348770959446) (lf 12416360585) (lf 12416360585)) (node (lf 12148170899) (lf 1026922976333332538) (lf 12148170899) (lf 12148170899)) (node (lf 9002984002601856041108) (lf 8190984947447971807240) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326217) (lf 8781415882289246978086) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3211615) (lf 1335443) (lf 1335443)) (node (lf 10625756967207516225552) (lf 8265096193911231774748) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12550856879) (lf 1117019159478976584) (lf 12550856879) (lf 12550856879)) (node (lf 123709555343520) (lf 936849886690279432) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 95118293049477) (lf 864790093830291508) (lf 95118293049477) (lf 95118293049477)) (node (lf 11208532105) (lf 819754093999734836) (lf 11208532105) (lf 11208532105)) (node (lf 1035941177349128326) (lf 8855473106447699329120) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 60480320978986) (lf 8781442889593360089100) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 10403111059) (lf 1035933474257109003) (lf 10403111059) (lf 10403111059)) (node (lf 7449468971) (lf 7822284278442500816950) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 134702523777060) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 6494019610548032061466) (lf 1859795) (lf 1859795))) (node (node (lf 85231410240267290920763402) (lf 1080987064931844192) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9002857885867424759956) (lf 8634085135074296856634) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 6124994647185017716744) (lf 1777753) (lf 1777753)) (node (lf 3293461) (lf 828759099868315690) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000343173) (lf 123154362793995) (lf 10000343173) (lf 10000343173)) (node (lf 8265006124671624773776) (lf 8855464061865049227292) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12953526449) (lf 8634085149367948017748) (lf 12953526449) (lf 12953526449)) (node (lf 8634112179769926238370) (lf 8191291192222633558024) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 647215) (lf 1053941278180196404) (lf 647215) (lf 647215)) (node (lf 58826892337187) (lf 8633941016587685855284) (lf 58826892337187) (lf 58826892337187)) (node (lf 4899512329) (lf 1103464381204840456) (lf 4899512329) (lf 4899512329)) (node (lf 61030076833839) (lf 8781343814799604269076) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 99516339626131) (lf 131950724382792) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446957) (lf 8486457137089800208438) (lf 62126769446957) (lf 62126769446957)) (node (lf 16175079633) (lf 1103489672657010736) (lf 16175079633) (lf 16175079633)) (node (lf 16712130791) (lf 7305658338692754096160) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043618172539877081226) (lf 1080990363466727526) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076626847213796245654) (lf 1116998268757803072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354476007636) (lf 7674539163777948139528) (lf 136354476007636) (lf 136354476007636)) (node (lf 3277089) (lf 7969885249331675054128) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1237127) (lf 981870490002604060) (lf 1237127) (lf 1237127)) (node (lf 10773132750418740527108) (lf 864785691287486508) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13624729795) (lf 1117012562409111638) (lf 13624729795) (lf 13624729795)) (node (lf 56631493189671) (lf 8191020978444014092300) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 7600842271574581133446) (lf 1008906378532012043) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8633859947400709554314) (lf 8634031088580233429044) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772377291) (lf 1103469879031496716) (lf 15772377291) (lf 15772377291)) (node (lf 131407411994799) (lf 7674737328758622568468) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10256777031044682629126) (lf 1053958870366240852) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953460881) (lf 9150593966940080570422) (lf 12953460881) (lf 12953460881)) (node (lf 14698569923) (lf 1103512763877933126) (lf 14698569923) (lf 14698569923)) (node (lf 1958111) (lf 8781587015776552484896) (lf 1958111) (lf 1958111))) (node (node (lf 88521223348365) (lf 8486276978811053899804) (lf 88521223348365) (lf 88521223348365)) (node (lf 2039993) (lf 9150639008433912496192) (lf 2039993) (lf 2039993)) (node (lf 1826911) (lf 7305649318299359805448) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 7453376426261984362564) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1302683) (lf 8486367050803601473564) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 1080983764853276744) (lf 12953559213) (lf 12953559213)) (node (lf 53332622901328) (lf 8191120055436793167880) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 1155085) (lf 954857688331354156) (lf 1155085) (lf 1155085)) (node (lf 10846928735012479320070) (lf 8265123224305089069100) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 47834058006599) (lf 8486529214475047567450) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584145481) (lf 7969714092754625363980) (lf 7584145481) (lf 7584145481))) (node (node (lf 14027071633) (lf 1080966174479351866) (lf 14027071633) (lf 14027071633)) (node (lf 103915728511117) (lf 8855464075059188760628) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989323) (lf 1103475377529241626) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 7305631313796454940698) (lf 974899) (lf 974899))) (node (node (lf 14563942537) (lf 1035947767908483083) (lf 14563942537) (lf 14563942537)) (node (lf 12550824099) (lf 1116994970222919738) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 5903624711100845686792) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260685) (lf 891813892429758502) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1089541) (lf 3309929) (lf 1089541) (lf 1089541)) (node (lf 15100813471) (lf 1008892084881113116) (lf 15100813471) (lf 15100813471)) (node (lf 1532063) (lf 981901273039814740) (lf 1532063) (lf 1532063)) (node (lf 7181492323) (lf 7305793433487435923464) (lf 7181492323) (lf 7181492323))) (node (node (lf 6346382602072256233604) (lf 954862082686615563) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416589989) (lf 8486322028001467220020) (lf 12416589989) (lf 12416589989)) (node (lf 40136939708425) (lf 9150666047623862812768) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962027) (lf 972878683977744396) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14161240211) (lf 116557292929096) (lf 14161240211) (lf 14161240211)) (node (lf 1450159) (lf 9150449851752004452406) (lf 1450159) (lf 1450159)) (node (lf 53331750412361) (lf 1103500666968145956) (lf 53331750412361) (lf 53331750412361)) (node (lf 2040053) (lf 7674611231267590848538) (lf 2040053) (lf 2040053))) (node (node (lf 102815008792731) (lf 1117015860944044043) (lf 102815008792731) (lf 102815008792731)) (node (lf 1499191) (lf 9150611983537613340730) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 7231799291609604079624) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227927) (lf 891813892698193962) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074117765) (lf 810733704162213916) (lf 11074117765) (lf 11074117765)) (node (lf 2886000675) (lf 9150638988642703196188) (lf 2886000675) (lf 2886000675)) (node (lf 106115557171361) (lf 8634103163766457532500) (lf 106115557171361) (lf 106115557171361)) (node (lf 55531981545509) (lf 5682263784414951669772) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1302673) (lf 1116991671687872523) (lf 1302673) (lf 1302673)) (node (lf 90068884532267570048622602) (lf 98961818452020) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5973286921) (lf 1103475376321282056) (lf 5973286921) (lf 5973286921)) (node (lf 13503521126143398363182) (lf 7305631310497920057364) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12147990677) (lf 116554004594699) (lf 12147990677) (lf 12147990677)) (node (lf 11879702701) (lf 981884780365398070) (lf 11879702701) (lf 11879702701)) (node (lf 1080987069898670224) (lf 134703329247300) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577781943) (lf 7674611234566125731872) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944730714125) (lf 1117019159478976523) (lf 15944730714125) (lf 15944730714125)) (node (lf 136901614297269) (lf 9150539929242110165056) (lf 136901614297269) (lf 136901614297269)) (node (lf 51683154083866) (lf 6493974564656153624584) (lf 51683154083866) (lf 51683154083866)) (node (lf 3309861) (lf 972885284000301124) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1188959098322862084) (lf 1035913685262712860) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15369281699) (lf 981879282807144492) (lf 15369281699) (lf 15369281699)) (node (lf 15235375299) (lf 1080987063388209238) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 8781325796003048243212) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288473613) (lf 1080963975456096310) (lf 3288473613) (lf 3288473613)) (node (lf 1417261) (lf 1035926877187522612) (lf 1417261) (lf 1417261)) (node (lf 8634058124478159274122) (lf 134702523580428) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 828747003898052630) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805764245) (lf 119855827861590) (lf 10805764245) (lf 10805764245)) (node (lf 8855301943827497320592) (lf 9150611981338590085174) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48933972369429) (lf 5682227753418909384712) (lf 48933972369429) (lf 48933972369429)) (node (lf 3195139) (lf 7305676355290286866468) (lf 3195139) (lf 3195139))) (node (node (lf 846764701413228692) (lf 8043591149838238384156) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 3959832602) (lf 1008922871206674504) (lf 3959832602) (lf 3959832602)) (node (lf 12913153249393756454942) (lf 6272640657369000624136) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3350935) (lf 7969930296323065118788) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 155653) (lf 155653)) (node (lf 2214846491) (lf 9150395794262824747036) (lf 2214846491) (lf 2214846491)) (node (lf 12685107355) (lf 1117009263874179144) (lf 12685107355) (lf 12685107355)) (node (lf 123710025195679) (lf 7453232278088559411208) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1122437) (lf 1080949681536499740) (lf 1122437) (lf 1122437)) (node (lf 15369347237) (lf 1116987273641525292) (lf 15369347237) (lf 15369347237)) (node (lf 11953940565910847266820) (lf 1053968763756265558) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 135805189808295) (lf 828747003226963980) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288604689) (lf 864793392365174842) (lf 3288604689) (lf 3288604689)) (node (lf 26391299309604) (lf 8486484157588052852788) (lf 26391299309604) (lf 26391299309604)) (node (lf 13960298692) (lf 1103472078591655956) (lf 13960298692) (lf 13960298692)) (node (lf 62129856716849) (lf 8781442895090918227990) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14563942551) (lf 125353654517846) (lf 14563942551) (lf 14563942551)) (node (lf 3557187603) (lf 864793387868880954) (lf 3557187603) (lf 3557187603)) (node (lf 46734747664404) (lf 6493884492663606050824) (lf 46734747664404) (lf 46734747664404)) (node (lf 3318163) (lf 909828290805055524) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597573) (lf 3293521) (lf 1597573) (lf 1597573)) (node (lf 1318945) (lf 1008892084880998428) (lf 1318945) (lf 1318945)) (node (lf 7084401006900703232156) (lf 1117015860944044104) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 123710025179297) (lf 7674638242969750470664) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 9887652990688889487364) (lf 1116987273641295879) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282355879) (lf 8486529189186280128556) (lf 12282355879) (lf 12282355879)) (node (lf 98531217821735768226848774) (lf 9150639022727563657306) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121098313) (lf 7305658327697637818380) (lf 8121098313) (lf 8121098313))) (node (node (lf 1812111379) (lf 105562444988480) (lf 1812111379) (lf 1812111379)) (node (lf 846771849111306380) (lf 8855491096656953032756) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448523) (lf 1103472079396962336) (lf 14027448523) (lf 14027448523)) (node (lf 2023669) (lf 6493992588950267789338) (lf 2023669) (lf 2023669))) (node (node (lf 972878685320429716) (lf 1117012563684425818) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 3557179412) (lf 1008908577555529786) (lf 3557179412) (lf 3557179412)) (node (lf 52232641470487) (lf 7453151213295266594824) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260687) (lf 1071957877524906022) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 106113677893777) (lf 8634058096983858167836) (lf 106113677893777) (lf 106113677893777)) (node (lf 532528) (lf 1117009263874195540) (lf 532528) (lf 532528)) (node (lf 15369789635) (lf 7674737322161552801800) (lf 15369789635) (lf 15369789635))) (node (node (lf 647185) (lf 1008905281906409524) (lf 647185) (lf 647185)) (node (lf 101166882275492) (lf 8412553066105004310580) (lf 101166882275492) (lf 101166882275492)) (node (lf 48933166964745) (lf 9150639028225121796196) (lf 48933166964745) (lf 48933166964745)) (node (lf 130857655943338) (lf 7305586274501646270484) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 46732801122309) (lf 123151745351687) (lf 46732801122309) (lf 46732801122309)) (node (lf 1433767) (lf 1026920777310076982) (lf 1433767) (lf 1433767)) (node (lf 12396644407632502259728) (lf 1103478677137915946) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147495) (lf 972878684917268506) (lf 8121147495) (lf 8121147495))) (node (node (lf 120407194820755) (lf 1080989262411497483) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416639127) (lf 954868679756546112) (lf 12416639127) (lf 12416639127)) (node (lf 66526426865737) (lf 5903651732698609958920) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195163) (lf 7969885246033140170794) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7231862348606289805445) (lf 85770967253020) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11476983971) (lf 7822239236948668891180) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 9150621005030519259220) (lf 4765294659) (lf 4765294659)) (node (lf 134155788370084) (lf 6493920523659648335884) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1695883) (lf 100064618414134) (lf 1695883) (lf 1695883)) (node (lf 129204227498147) (lf 1053941275965325364) (lf 129204227498147) (lf 129204227498147)) (node (lf 12175328519692063694858) (lf 1103492968507588616) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 132507192090799) (lf 6494019607249497178132) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339626117) (lf 1008922873824018516) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607919) (lf 1116992771199778870) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839151171) (lf 1103492972534120516) (lf 5839151171) (lf 5839151171)) (node (lf 1121531563521802424) (lf 936849888300892192) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 15944663597068) (lf 1117021358502264843) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953526453) (lf 8634058116775067467840) (lf 12953526453) (lf 12953526453)) (node (lf 122610245001371) (lf 7674566185375712411656) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 1071965575314260038) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548871) (lf 3293511) (lf 548871) (lf 548871)) (node (lf 6375596059) (lf 8486322014807327686684) (lf 6375596059) (lf 6375596059)) (node (lf 12550758555) (lf 126450683002952) (lf 12550758555) (lf 12550758555)) (node (lf 14967070879) (lf 8781397851398063046664) (lf 14967070879) (lf 14967070879))) (node (node (lf 221195) (lf 1116978478823964700) (lf 221195) (lf 221195)) (node (lf 125906229502117) (lf 8855392013067104190508) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369674949) (lf 1117021358502264918) (lf 15369674949) (lf 15369674949)) (node (lf 1108012517094375590) (lf 7969687071156861091852) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10805715085) (lf 102263910219834) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292645) (lf 8412724202890844700724) (lf 97318390292645) (lf 97318390292645)) (node (lf 13960249484) (lf 1103489670777962516) (lf 13960249484) (lf 13960249484)) (node (lf 16175186128) (lf 1071957876451164182) (lf 16175186128) (lf 16175186128))) (node (node (lf 10805747849) (lf 131950724382806) (lf 10805747849) (lf 10805747849)) (node (lf 12282405043) (lf 102260353335354) (lf 12282405043) (lf 12282405043)) (node (lf 119311307415701) (lf 7453115184498247565320) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227913) (lf 7969885242734605287460) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204363) (lf 3227993) (lf 1204363) (lf 1204363)) (node (lf 10625612834976808796176) (lf 1080949679992668188) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1581239) (lf 1117018059967332424) (lf 1581239) (lf 1581239)) (node (lf 123709958062240) (lf 882806691161735176) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 95118293082253) (lf 819754091852234763) (lf 95118293082253) (lf 95118293082253)) (node (lf 8486322024707295297670) (lf 9150666019036560490540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035941177349128326) (lf 8855464099248444571744) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925227) (lf 7453250294686092181516) (lf 1925227) (lf 1925227))) (node (node (lf 10403094675) (lf 1008911876090232843) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 8855274924974350483510) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 1103500666699710496) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 828753601236353050) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 1035951068658057312) (lf 1269787) (lf 1269787)) (node (lf 103916265447573) (lf 8634058113476532584506) (lf 103916265447573) (lf 103916265447573)) (node (lf 4353854988144777773126) (lf 8781316786604770230280) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3195157) (lf 7969885243834116915238) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 15100813457) (lf 9150593952646429409308) (lf 15100813457) (lf 15100813457)) (node (lf 12953559225) (lf 9150566961834990714964) (lf 12953559225) (lf 12953559225)) (node (lf 15504007331) (lf 7674755336560062316552) (lf 15504007331) (lf 15504007331))) (node (node (lf 385031) (lf 1035926877187244043) (lf 385031) (lf 385031)) (node (lf 101166882259080) (lf 7822284277342989189172) (lf 101166882259080) (lf 101166882259080)) (node (lf 44535120437257) (lf 9150666053121420951658) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856929895) (lf 7305604288900155785236) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10537312403) (lf 126453166161992) (lf 10537312403) (lf 10537312403)) (node (lf 35737416622125) (lf 954863182332723254) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101206735) (lf 1103496269324222506) (lf 15101206735) (lf 15101206735)) (node (lf 7986798647) (lf 7674737332057157451802) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043492070650799079562) (lf 1117018061242564708) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12282290327) (lf 1026926274868215872) (lf 12282290327) (lf 12282290327)) (node (lf 15101272277) (lf 6493947543058389352456) (lf 15101272277) (lf 15101272277)) (node (lf 3178785) (lf 972878686393663536) (lf 3178785) (lf 3178785)))) (node (node (node (lf 319495) (lf 85770967367708) (lf 319495) (lf 319495)) (node (lf 1351717) (lf 9150404810258172526636) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 1026940568519524438) (lf 13624713411) (lf 13624713411)) (node (lf 7449927751) (lf 7453151215494289850380) (lf 7449927751) (lf 7449927751))) (node (node (lf 1433759) (lf 100061329932299) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 8265096207105371308084) (lf 129205167055019) (lf 129205167055019)) (node (lf 15772278987) (lf 1103512759717183496) (lf 15772278987) (lf 15772278987)) (node (lf 16175194287) (lf 972878684514615316) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237015) (lf 1035944469373550603) (lf 1237015) (lf 1237015)) (node (lf 106114751766673) (lf 9150566945342316298294) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698586323) (lf 1103512763743715396) (lf 14698586323) (lf 14698586323)) (node (lf 16577847519) (lf 7674737335355692335136) (lf 16577847519) (lf 16577847519))) (node (node (lf 86322065875085) (lf 1117024658312331376) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622837) (lf 8855464081656258527296) (lf 16711622837) (lf 16711622837)) (node (lf 122060489179290) (lf 6493992579054663139336) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244331) (lf 972891881070067792) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 286739) (lf 3244363) (lf 286739) (lf 286739)) (node (lf 1319071) (lf 8633913981795782049820) (lf 1319071) (lf 1319071)) (node (lf 12685107373) (lf 1008926169741606984) (lf 12685107373) (lf 12685107373)) (node (lf 53332690018337) (lf 7453250292487068925960) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1269899) (lf 864785695783780396) (lf 1269899) (lf 1269899)) (node (lf 1368103) (lf 1035922479141011500) (lf 1368103) (lf 1368103)) (node (lf 1026937276495052932) (lf 8634085152666482901082) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121016421) (lf 7305631306099873546252) (lf 8121016421) (lf 8121016421))) (node (node (lf 11879456905) (lf 1035930175722176523) (lf 11879456905) (lf 11879456905)) (node (lf 95119232770189) (lf 9150593965840568942644) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 1103489670912180246) (lf 6376005711) (lf 6376005711)) (node (lf 16174940336) (lf 6272613645666841002010) (lf 16174940336) (lf 16174940336))) (node (node (lf 14563844233) (lf 1008926172627337306) (lf 14563844233) (lf 14563844233)) (node (lf 12550856883) (lf 1035930175722291258) (lf 12550856883) (lf 12550856883)) (node (lf 1098995421161226388) (lf 8781280757807751200776) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178765) (lf 828759099599880230) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 10625756967207516209168) (lf 8412670146501176623132) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 12550856863) (lf 1080992560946430024) (lf 12550856863) (lf 12550856863)) (node (lf 1859683) (lf 972878683709308936) (lf 1859683) (lf 1859683))) (node (node (lf 10537246853) (lf 98965106786356) (lf 10537246853) (lf 10537246853)) (node (lf 12416589991) (lf 8043600170231632674868) (lf 12416589991) (lf 12416589991)) (node (lf 44535120453701) (lf 9150621011627589025888) (lf 44535120453701) (lf 44535120453701)) (node (lf 60480320782378) (lf 882806691430170636) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 12013723795) (lf 1080969471201902603) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 864791189785149494) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 1103489671851704356) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 828755800259641370) (lf 1859763) (lf 1859763))) (node (node (lf 85232590831888008332066826) (lf 1080987063388209163) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9002839869819446395028) (lf 9150593969139103825978) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348821) (lf 6272568599774962565128) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326229) (lf 7305703380186586021930) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074084997) (lf 126452897726475) (lf 11074084997) (lf 11074084997)) (node (lf 1335331) (lf 9150611967044938924060) (lf 1335331) (lf 1335331)) (node (lf 12953526433) (lf 8855446078252865290324) (lf 12953526433) (lf 12953526433)) (node (lf 1876069) (lf 8191327221019652587528) (lf 1876069) (lf 1876069))) (node (node (lf 81605370723245044590002182) (lf 1080962874132037643) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58827831877675) (lf 8855301945472603127860) (lf 58827831877675) (lf 58827831877675)) (node (lf 5973352521) (lf 1103469878763061256) (lf 5973352521) (lf 5973352521)) (node (lf 13503521126143666995278) (lf 6272613642368306118676) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 117108525670547) (lf 136348502523976) (lf 117108525670547) (lf 117108525670547)) (node (lf 11215908654132681342992) (lf 8634031089679745056822) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101206673) (lf 1103490772168654896) (lf 15101206673) (lf 15101206673)) (node (lf 16712130743) (lf 7674593220167616217120) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286173) (lf 1080990363735162982) (lf 1286173) (lf 1286173)) (node (lf 106115288719541) (lf 8265096213702441074752) (lf 106115288719541) (lf 106115288719541)) (node (lf 1794139) (lf 7969687068957837836296) (lf 1794139) (lf 1794139)) (node (lf 3326241) (lf 8781541988576371720240) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1368199) (lf 1026906486007955484) (lf 1368199) (lf 1368199)) (node (lf 10773348923200854310916) (lf 9150449846254446313516) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161600707) (lf 1026943867054456918) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 8781316788803793485836) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187857) (lf 1008906381418037302) (lf 1187857) (lf 1187857)) (node (lf 8633913991695816810634) (lf 9150539922645040398388) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129206509461699) (lf 1103472078054785036) (lf 129206509461699) (lf 129206509461699)) (node (lf 16040943823) (lf 7969885233938512265236) (lf 16040943823) (lf 16040943823))) (node (node (lf 84023517546408279781031942) (lf 1080980468130512980) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16174817457) (lf 8486529194683838267446) (lf 16174817457) (lf 16174817457)) (node (lf 14698569875) (lf 1103512764549021776) (lf 14698569875) (lf 14698569875)) (node (lf 16510730462) (lf 828753601907441700) (lf 16510730462) (lf 16510730462))) (node (node (lf 103914654638221) (lf 8633850931400998748188) (lf 103914654638221) (lf 103914654638221)) (node (lf 1531963) (lf 9150666030031676768320) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 7674584199774221926408) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244337) (lf 7674737355146901635140) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 1106053) (lf 1106053)) (node (lf 14966579355) (lf 9150449837458353291292) (lf 14966579355) (lf 14966579355)) (node (lf 12953559197) (lf 1117012562409111624) (lf 12953559197) (lf 12953559197)) (node (lf 53332622901280) (lf 828759097586614280) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 24740957921293) (lf 94567328825388) (lf 24740957921293) (lf 24740957921293)) (node (lf 10847144907794593103878) (lf 8486484153190006341676) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687899719) (lf 8855464095949909688410) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121016393) (lf 8781370831999322030092) (lf 8121016393) (lf 8121016393))) (node (node (lf 14027202705) (lf 1116994970222805003) (lf 14027202705) (lf 14027202705)) (node (lf 103915460010125) (lf 9150611980239078457396) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731147) (lf 134702523695130) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 7453205266386399789082) (lf 811091) (lf 811091))) (node (node (lf 14564139169) (lf 1035947770391609434) (lf 14564139169) (lf 14564139169)) (node (lf 12550824083) (lf 8265096210403906191418) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 6124985639985762959368) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326221) (lf 909828290939273254) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3342697) (lf 872488965) (lf 872488965)) (node (lf 123708011454623) (lf 1035913683047989276) (lf 123708011454623) (lf 123708011454623)) (node (lf 1499311) (lf 1008922871206690900) (lf 1499311) (lf 1499311)) (node (lf 6913024067) (lf 7453367386077380771848) (lf 6913024067) (lf 6913024067))) (node (node (lf 139275) (lf 954862086377865268) (lf 139275) (lf 139275)) (node (lf 11879620745) (lf 8633895980591412068404) (lf 11879620745) (lf 11879620745)) (node (lf 48933703852103) (lf 8634112179761805312100) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411765419) (lf 7305793435686459179020) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7748434236364146507923) (lf 116557561364552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 954863182198407222) (lf 16040468655) (lf 16040468655)) (node (lf 62127843434569) (lf 134702523793446) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007269) (lf 8191120065332397817882) (lf 2007269) (lf 2007269))) (node (node (lf 120407194837147) (lf 1117015862219309152) (lf 120407194837147) (lf 120407194837147)) (node (lf 30239992635415) (lf 8855473085556978401338) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769431) (lf 7305586267904576503816) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277079) (lf 972878685991010346) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221601413) (lf 819740897712504843) (lf 13221601413) (lf 13221601413)) (node (lf 11208532131) (lf 9150666010240467468316) (lf 11208532131) (lf 11208532131)) (node (lf 106115557105825) (lf 8855464092651374805076) (lf 106115557105825) (lf 106115557105825)) (node (lf 6778560549) (lf 5903624713299868942348) (lf 6778560549) (lf 6778560549))) (node (node (lf 1433745) (lf 1116991672963498036) (lf 1433745) (lf 1433745)) (node (lf 90068884532267569981440010) (lf 981883680853655604) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 1103478674856214536) (lf 1663051) (lf 1663051)) (node (lf 13503516619794991923246) (lf 7453205263087864905748) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14295474325) (lf 116557561380948) (lf 14295474325) (lf 14295474325)) (node (lf 106114751783085) (lf 1008906378532274230) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 134703463465030) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 7305703374689027883040) (lf 2039929) (lf 2039929))) (node (node (lf 18143888187405) (lf 1117019160754192486) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526455) (lf 1008911876090413120) (lf 12953526455) (lf 12953526455)) (node (lf 50033282596890) (lf 828750301493461000) (lf 50033282596890) (lf 50033282596890)) (node (lf 3162407) (lf 909835988728627270) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205138888510980100) (lf 1035913683047514123) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125905692565667) (lf 1008900880974020652) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 1117015860944044118) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 5903651734897633214476) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5435957261) (lf 1116992772206690358) (lf 5435957261) (lf 5435957261)) (node (lf 26941055131685) (lf 1053941275965440052) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027415749) (lf 1103489670241091596) (lf 14027415749) (lf 14027415749)) (node (lf 8855513644349823500462) (lf 7305604289999667413014) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10134659209) (lf 119856096297046) (lf 10134659209) (lf 10134659209)) (node (lf 1466419) (lf 8855473083357955145782) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 5903588682303826657288) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227907) (lf 7453250307880231714852) (lf 3227907) (lf 3227907))) (node (node (lf 846764701413228684) (lf 8412526031313100505116) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 3959767066) (lf 1026937269984591944) (lf 3959767066) (lf 3959767066)) (node (lf 12913153249393488019486) (lf 6494001586253917896712) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3178821) (lf 7969903275824812474438) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 286725) (lf 286725)) (node (lf 2214846487) (lf 819740898920677404) (lf 2214846487) (lf 2214846487)) (node (lf 103916399583387) (lf 119852807929928) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101321423) (lf 7674593206973476683784) (lf 15101321423) (lf 15101321423))) (node (node (lf 1187977) (lf 1080949681804935196) (lf 1187977) (lf 1187977)) (node (lf 12148056197) (lf 954857684774584364) (lf 12148056197) (lf 12148056197)) (node (lf 14295802051) (lf 1080990361923141718) (lf 14295802051) (lf 14295802051)) (node (lf 1108016365720846534) (lf 7231817308207136849932) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 5436088337) (lf 102263910105146) (lf 5436088337) (lf 5436088337)) (node (lf 26391299309580) (lf 8634058110177997701172) (lf 26391299309580) (lf 26391299309580)) (node (lf 114362766885004) (lf 1103475377126588436) (lf 114362766885004) (lf 114362766885004)) (node (lf 7583965233) (lf 891813891356016662) (lf 7583965233) (lf 7583965233))) (node (node (lf 12416376969) (lf 126452897726550) (lf 12416376969) (lf 12416376969)) (node (lf 3959873587) (lf 8633941019886220738618) (lf 3959873587) (lf 3959873587)) (node (lf 48384216432660) (lf 828739306377019400) (lf 48384216432660) (lf 48384216432660)) (node (lf 3350935) (lf 936849888569327652) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (node (lf 53330676293663) (lf 1026906483658915868) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953542839) (lf 1035953265466703944) (lf 12953542839) (lf 12953542839)) (node (lf 123710025113761) (lf 7969786148149640167432) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 9887652997286160605194) (lf 1116987274648551468) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 15503581351) (lf 9150611975841031946284) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768159698950) (lf 9150666044325327929434) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621357445350457416) (lf 7453232280287582666764) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 1812127763) (lf 954868679756480523) (lf 1812127763) (lf 1812127763)) (node (lf 846773498580074636) (lf 9150639001836842729524) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448519) (lf 134702523744288) (lf 14027448519) (lf 14027448519)) (node (lf 2007267) (lf 828752501724708890) (lf 2007267) (lf 2007267))) (node (node (lf 972878684649324680) (lf 1026943869403299936) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 29140413874196) (lf 1053944574500323386) (lf 29140413874196) (lf 29140413874196)) (node (lf 47834326425623) (lf 7674512142180183867400) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293455) (lf 7305793449980110340134) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483134469) (lf 3309935) (lf 2483134469) (lf 2483134469)) (node (lf 123705863938193) (lf 8855419025868775440412) (lf 123705863938193) (lf 123705863938193)) (node (lf 532512) (lf 8412697198885266473044) (lf 532512) (lf 532512)) (node (lf 15369789603) (lf 7969885227341442498568) (lf 15369789603) (lf 15369789603))) (node (node (lf 253963) (lf 1026919680147488820) (lf 253963) (lf 253963)) (node (lf 96768164659336) (lf 8633913994989921583156) (lf 96768164659336) (lf 96768164659336)) (node (lf 4899528713) (lf 9150666049822886068324) (lf 4899528713) (lf 4899528713)) (node (lf 129207784521898) (lf 6272586620770541846548) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10182836931262867980292) (lf 123154362794056) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16040452263) (lf 1035927976699035702) (lf 16040452263) (lf 16040452263)) (node (lf 12396716465226540187664) (lf 134702523826218) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8121147479) (lf 999900282681540634) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073901723) (lf 1080989264223535204) (lf 120409073901723) (lf 120409073901723)) (node (lf 101717107859607) (lf 105558888218688) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769417) (lf 6051225685288554807304) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244315) (lf 8781541985277836836906) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1105927) (lf 85771235688476) (lf 1105927) (lf 1105927)) (node (lf 12013887651) (lf 819749695953223724) (lf 12013887651) (lf 12013887651)) (node (lf 5033730115) (lf 9150639019429028773972) (lf 5033730115) (lf 5033730115)) (node (lf 1099004218327990436) (lf 828743704692031500) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1302663) (lf 100064886849590) (lf 1302663) (lf 1302663)) (node (lf 129205167038635) (lf 1080962874132201524) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291233317385788735498) (lf 1103496267042521096) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194343) (lf 7453277320681902964756) (lf 16175194343) (lf 16175194343))) (node (node (lf 117110136348821) (lf 1008922874092453972) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953460909) (lf 8265123229802647207990) (lf 12953460909) (lf 12953460909)) (node (lf 5839151123) (lf 1103496271069052996) (lf 5839151123) (lf 5839151123)) (node (lf 1121531563521802424) (lf 972878685319921696) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88521223397525) (lf 1117021359777448042) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526453) (lf 9150566950839874437184) (lf 12953526453) (lf 12953526453)) (node (lf 120410684874907) (lf 8191075019440519381000) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326247) (lf 936859785516154954) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 155659) (lf 155659)) (node (lf 6375596055) (lf 8633895967397272535068) (lf 6375596055) (lf 6375596055)) (node (lf 846779546229620890) (lf 128649974693960) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1008928926708908190) (lf 6494019600652427411464) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 352267) (lf 810742500255236140) (lf 352267) (lf 352267)) (node (lf 125905692565637) (lf 9150539918246993887276) (lf 125905692565637) (lf 125905692565637)) (node (lf 14295801989) (lf 1117024657037197398) (lf 14295801989) (lf 14295801989)) (node (lf 1108016365720617126) (lf 6272613637970259607564) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11879456909) (lf 1026922976333217803) (lf 11879456909) (lf 11879456909)) (node (lf 103915728511147) (lf 8486511179185817124916) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 1103490770289606676) (lf 1695823) (lf 1695823)) (node (lf 16175186096) (lf 7305793441184017317910) (lf 16175186096) (lf 16175186096))) (node (node (lf 12416458901) (lf 136348502523990) (lf 12416458901) (lf 12416458901)) (node (lf 12550840499) (lf 981886979388538938) (lf 12550840499) (lf 12550840499)) (node (lf 1098997070630109380) (lf 7674476113383164837896) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3260681) (lf 828755801064947750) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335435) (lf 3277145) (lf 1335435) (lf 1335435)) (node (lf 10625756950164884652048) (lf 1116978477548503068) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1581231) (lf 1053968763756265544) (lf 1581231) (lf 1581231)) (node (lf 123709957996704) (lf 891813890416492552) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 10537279629) (lf 837768496066019380) (lf 10537279629) (lf 10537279629)) (node (lf 11879637157) (lf 819754093060210740) (lf 11879637157) (lf 11879637157)) (node (lf 126457193447558) (lf 9150612004428334268512) (lf 126457193447558) (lf 126457193447558)) (node (lf 61030076604459) (lf 7969759128750899150860) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013707411) (lf 1026926274868150283) (lf 12013707411) (lf 12013707411)) (node (lf 7449485359) (lf 9150422830154240180278) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 1103475378200330276) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 7305658335394219212826) (lf 2023635) (lf 2023635))) (node (node (lf 50029859676187) (lf 1035951066443415563) (lf 50029859676187) (lf 50029859676187)) (node (lf 103915996881045) (lf 8855419042361449857082) (lf 103915996881045) (lf 103915996881045)) (node (lf 3468384250458863616022) (lf 5682272789415183171592) (lf 3468384250458863616022) (lf 3468384250458863616022)) (node (lf 3227925) (lf 8781541983078813581350) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 15101075617) (lf 8486529180390187106332) (lf 15101075617) (lf 15101075617)) (node (lf 12953559217) (lf 8412724220483030745172) (lf 12953559217) (lf 12953559217)) (node (lf 15772442819) (lf 7969903241739952013320) (lf 15772442819) (lf 15772442819))) (node (node (lf 385055) (lf 1035926879670681652) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 8043645206227906461748) (lf 1400875) (lf 1400875)) (node (lf 5973286981) (lf 1103458883646619656) (lf 5973286981) (lf 5973286981)) (node (lf 62129856929839) (lf 7453178241490100633620) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12147925139) (lf 128651921014856) (lf 12147925139) (lf 12147925139)) (node (lf 62126769446959) (lf 8265096208204882935862) (lf 62126769446959) (lf 62126769446959)) (node (lf 16174948559) (lf 1103500667370799146) (lf 16174948559) (lf 16174948559)) (node (lf 7986667575) (lf 7305649331493499338784) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618172539944263818) (lf 1053968763756265483) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16577388711) (lf 1035933474257174592) (lf 16577388711) (lf 16577388711)) (node (lf 16711885013) (lf 828747002958528520) (lf 16711885013) (lf 16711885013)) (node (lf 3211553) (lf 7305793455477668479024) (lf 3211553) (lf 3211553)))) (node (node (node (lf 581639) (lf 85771235803164) (lf 581639) (lf 581639)) (node (lf 55528894341157) (lf 837764093523214380) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 1035947767908483158) (lf 14161584323) (lf 14161584323)) (node (lf 7449927719) (lf 7674512144379207122956) (lf 7449927719) (lf 7449927719))) (node (node (lf 1695903) (lf 100064886964278) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 8412670159695316156468) (lf 129205167022243) (lf 129205167022243)) (node (lf 14698504387) (lf 1103463281961631756) (lf 14698504387) (lf 14698504387)) (node (lf 16040943847) (lf 7305793440084505690132) (lf 16040943847) (lf 16040943847))) (node (node (lf 47832447049751) (lf 1035944471856726100) (lf 47832447049751) (lf 47832447049751)) (node (lf 132504104607917) (lf 8412724203990356328502) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916739) (lf 1103496271203270726) (lf 14295916739) (lf 14295916739)) (node (lf 2023663) (lf 7969885240535582031904) (lf 2023663) (lf 2023663))) (node (node (lf 103914386186389) (lf 774704902646890524) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581241) (lf 9150611986836148224064) (lf 1581241) (lf 1581241)) (node (lf 120410617757850) (lf 828752500516749320) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260715) (lf 1071971072872398928) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548883) (lf 3260747) (lf 548883) (lf 548883)) (node (lf 14966595743) (lf 9150422815860589019164) (lf 14966595743) (lf 14966595743)) (node (lf 12685107357) (lf 1026940568519524424) (lf 12685107357) (lf 12685107357)) (node (lf 53332689952801) (lf 7674611221371986198536) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1400971) (lf 94562832187403) (lf 1400971) (lf 1400971)) (node (lf 30239724199971) (lf 1080958476085805100) (lf 30239724199971) (lf 30239724199971)) (node (lf 1630279) (lf 8855446081551400173658) (lf 1630279) (lf 1630279)) (node (lf 6913040457) (lf 7453205258689818394636) (lf 6913040457) (lf 6913040457))) (node (node (lf 14026940553) (lf 1035930178205564986) (lf 14026940553) (lf 14026940553)) (node (lf 103915460059277) (lf 8486529193584326639668) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449747535) (lf 1103490770423824406) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 828750302701420570) (lf 974947) (lf 974947))) (node (node (lf 14564139157) (lf 1026940570868416602) (lf 14564139157) (lf 14564139157)) (node (lf 12282388643) (lf 1053944574500208698) (lf 12282388643) (lf 12282388643)) (node (lf 1098997070629994644) (lf 5534689829625983565832) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3195149) (lf 8781442903887011250214) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597603) (lf 3342687) (lf 1597603) (lf 1597603)) (node (lf 10805829789) (lf 8634031075386093895708) (lf 10805829789) (lf 10805829789)) (node (lf 1532087) (lf 1117021358502264904) (lf 1532087) (lf 1532087)) (node (lf 6913040483) (lf 999900281473581064) (lf 6913040483) (lf 6913040483))) (node (node (lf 11610988677) (lf 98960878764043) (lf 11610988677) (lf 11610988677)) (node (lf 11879637129) (lf 8264961099116549947444) (lf 11879637129) (lf 11879637129)) (node (lf 48933166964805) (lf 8855491120846208843872) (lf 48933166964805) (lf 48933166964805)) (node (lf 58830449360938) (lf 891813890684928012) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 14161207443) (lf 1116998268757737483) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 8043645207327418089526) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 1103490771363348516) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 7305676349792728727578) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957988797898440714) (lf 1080987065200279648) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9002857884217955877012) (lf 8486529196882861523002) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106603593) (lf 6493929528659879837704) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162391) (lf 7969786166841337839658) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221568645) (lf 774704900767711243) (lf 13221568645) (lf 13221568645)) (node (lf 2617548835) (lf 8855473069064303984668) (lf 2617548835) (lf 2617548835)) (node (lf 12953460897) (lf 9150593983432754987092) (lf 12953460897) (lf 12953460897)) (node (lf 6778806341) (lf 8781623031379431981064) (lf 6778806341) (lf 6778806341))) (node (node (lf 1187979) (lf 1080962875944468532) (lf 1187979) (lf 1187979)) (node (lf 90067113590792198824411146) (lf 9150449850652492824628) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933703852041) (lf 1103472077786349576) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503521126143666995246) (lf 828750302298767380) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 117110136283283) (lf 136348770959432) (lf 117110136283283) (lf 117110136283283)) (node (lf 11216124826914795126800) (lf 8855392018564662329398) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16174948497) (lf 1103496269726875696) (lf 16174948497) (lf 16174948497)) (node (lf 2023655) (lf 828755800662294560) (lf 2023655) (lf 2023655))) (node (node (lf 18143888236565) (lf 1117019159478976519) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416639157) (lf 8412670166292385923136) (lf 12416639157) (lf 12416639157)) (node (lf 52232909840411) (lf 6125039683181291503624) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195173) (lf 8781560002974881234992) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1630343) (lf 1026906483658555403) (lf 1630343) (lf 1630343)) (node (lf 11611185315) (lf 954857684640268332) (lf 11611185315) (lf 11611185315)) (node (lf 15235342531) (lf 1035951066443415638) (lf 15235342531) (lf 15235342531)) (node (lf 65427854647335) (lf 5903633720499123699724) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1140957193) (lf 1053942377691824182) (lf 1140957193) (lf 1140957193)) (node (lf 8633913990596238000266) (lf 1008905279020646452) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314800843) (lf 1103475376589717516) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 8191246162823429537812) (lf 16040943791) (lf 16040943791))) (node (node (lf 12282159251) (lf 1117009263874179083) (lf 12282159251) (lf 12282159251)) (node (lf 16174686353) (lf 8634103147273783115830) (lf 16174686353) (lf 16174686353)) (node (lf 981901281160872082) (lf 5460866824533992112136) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3162371) (lf 7305658340891777351716) (lf 3162371) (lf 3162371))) (node (node (lf 103914386137229) (lf 9150359765465805717532) (lf 103914386137229) (lf 103914386137229)) (node (lf 32439015923739) (lf 116554004594760) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690001951) (lf 8191093033839028895752) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309873) (lf 7969885260326791331908) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 1138821) (lf 1138821)) (node (lf 1302679) (lf 954848888547246108) (lf 1302679) (lf 1302679)) (node (lf 12685058221) (lf 1026943867054456904) (lf 12685058221) (lf 12685058221)) (node (lf 53332622835744) (lf 7231916385199915925512) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 24740957888517) (lf 1008900880973791243) (lf 24740957888517) (lf 24740957888517)) (node (lf 10847144912193109417990) (lf 9150566939844758159404) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98530627489893313900199942) (lf 9150612001129799385178) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121098341) (lf 7453223273088327909388) (lf 8121098341) (lf 8121098341))) (node (node (lf 7674638256168252833928) (lf 1116994971498381370) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 846773498580123812) (lf 8634112153373526245428) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6375989319) (lf 1103489671180615706) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 7674566195271317061658) (lf 811059) (lf 811059))) (node (node (lf 14564139145) (lf 1080983766665396314) (lf 14564139145) (lf 14564139145)) (node (lf 6863008549520194945170) (lf 8412670162993851039802) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 65426915254343) (lf 828743704423596040) (lf 65426915254343) (lf 65426915254343)) (node (lf 3162383) (lf 936849888703545382) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409359877) (lf 3162479) (lf 1409359877) (lf 1409359877)) (node (lf 10805813393) (lf 1080949679992782876) (lf 10805813393) (lf 10805813393)) (node (lf 1499295) (lf 1026937269984608340) (lf 1499295) (lf 1499295)) (node (lf 6913024035) (lf 7674728314962298044424) (lf 6913024035) (lf 6913024035))) (node (node (lf 139271) (lf 98965375336500) (lf 139271) (lf 139271)) (node (lf 12416491657) (lf 8855256909476329340980) (lf 12416491657) (lf 12416491657)) (node (lf 5436416071) (lf 8855473108646722584676) (lf 5436416071) (lf 5436416071)) (node (lf 129207851638955) (lf 7453376395475658784780) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1220629) (lf 9060401224) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 100061330079798) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192777) (lf 1103489671985922086) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007253) (lf 8781415875692177211418) (lf 2007253) (lf 2007253))) (node (node (lf 102814874558611) (lf 1035953267681312868) (lf 102814874558611) (lf 102814874558611)) (node (lf 64874877435942) (lf 9150620990736868098106) (lf 64874877435942) (lf 64874877435942)) (node (lf 66526426882121) (lf 7453160220494521352200) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293463) (lf 7305793452179133595690) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074183301) (lf 819740903416971292) (lf 11074183301) (lf 11074183301)) (node (lf 11476967587) (lf 810742495758942252) (lf 11476967587) (lf 11476967587)) (node (lf 106115288670369) (lf 9150611997831264501844) (lf 106115288670369) (lf 106115288670369)) (node (lf 55531914428452) (lf 6051198665889813790732) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1695889) (lf 837769595577647158) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 1008905279020531764) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829979607107) (lf 134702523547656) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192090855) (lf 7969714097152671875092) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12147925125) (lf 981901276059746388) (lf 12147925125) (lf 12147925125)) (node (lf 132503030849709) (lf 1026920777310191670) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167571) (lf 134704134553680) (lf 5839167571) (lf 5839167571)) (node (lf 8121139288) (lf 882806692772347936) (lf 8121139288) (lf 8121139288))) (node (node (lf 144131132739452940) (lf 1080992560946429963) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 1515703) (lf 1035933474257289280) (lf 1515703) (lf 1515703)) (node (lf 423388398255423514) (lf 7231844327605877866504) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3211559) (lf 936857586492899398) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740205138888510980100) (lf 1035913685531148316) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125906229436579) (lf 1026915279751938092) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042054213) (lf 1035953265466703958) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941383) (lf 6051225687487578062860) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 2214731785) (lf 1116992771199516683) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131661) (lf 1080962874132316212) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027415693) (lf 1103490769752735756) (lf 14027415693) (lf 14027415693)) (node (lf 1974385) (lf 7674566193072293806102) (lf 1974385) (lf 1974385))) (node (node (lf 14563860629) (lf 123154362794070) (lf 14563860629) (lf 14563860629)) (node (lf 3691421747) (lf 9150620988537844842550) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 6051162634893771505672) (lf 48933972254741) (lf 48933972254741)) (node (lf 3252619) (lf 7969759141945038684196) (lf 3252619) (lf 3252619))) (node (node (lf 846763051944411276) (lf 8486313007608072929308) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 32438948806682) (lf 1035944469373550664) (lf 32438948806682) (lf 32438948806682)) (node (lf 12913148743045081579550) (lf 828753600028393480) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195205) (lf 7969930297422576746566) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p37960 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbd280cc09720310bde04b82f68b231cfc2c8417980e605e205dc0930175198e39e86628cd31cf433446678e7a199a2cbc73f0b2d164e39f85928b1f1cfc2c745958e7e16521d9c74107650ee63a083b887631d041d847658e761d92809c0952025073604a81cc839702540e541d1812a0742257c077095d12c603b84b0a08f1d04823504388e6410a804c0752011441e1a490f2a1fb1d34391407ba20e01ea875c08d024a075c0d9503d8c9e00e276ec10121d53a5e74b81d903ae39b274bce9703b63b723f7c627207912ce03b84b28f931fbc3e4481b8ff6206a3e1c84d0f851f9600d90fd0fc9455e0918170a2ab025410e9148a2a704b401c515187021c8a8a7c21301e545360bb813ca037025c80d47a5832607ea14ec06d053903563d280d4a297047429380f2a29304748a3c52901e545161b080f2a2870d8c07947b1908a1ec28a0c7050a8d44fe4028788a27b1f14403513b800a44e6034807aa23711a488d50cda19a0352851c331214544de08e879ea23f201c409c84f10251e7e04b833701e501fe03480d50f3e21343c4807f000e429a1b8c37101e5433e034911e9013035486781728f4703543cf87a3109a212c3c48809223f447c24f44fb813213ea89ac075067203ca899c4cd0a8944c63a78722a25f00f4052512d8f1a1fb2895c1010a32445a893c51100d211a4893512980d2449e26084a0a24b040428f8671222d448e40e8546a243043c38a511f801201f23d4c7a901a944760348172a2371abc27350298c2e40a288cc78d1041445e263877f80d21dfa88ac79f01a9168e2d18722a14f429c14e510f80d2443a889c78d0fe9444607f808380d2020a887c04100f5443607f832d216d442e03490c4a1ef01a487b50d98c2e152a85bc06921b220d43f2829b002a001c85b50d980d21e443df90d8a19b433414f51098f761f1a85ec01b01aa42f43bd480190962002407c7fb101d1e863d080d4a05303542a590290f3d441e876822ca20b1e343cc51038ac617d42ed42d7811e0b5a3f7c8450fdd440641387fb0f3943a6049810f063243a287fc24f0c651e163c28826a1fb20d43c1509d81aa427403e47a78f4e035287dc381074943e62a98710a1ef134c021807ea137043484d47ad8f5a213c3c550f587020fea879c52b01e51f7608587dca1e30e041d147e9909a1fa2877c22301e51f8642587e0a1db1f443c6c84b0f1943ae03690ea8fe701ac06a90cf02e91fae3f587f306ad43ae01f807a8f2f213c3cb509fa13e0d5a874c05b0175439e42787eaa19b43343f050dd84921182864c06d21b927ce10281d901aa028c3cf884d0f291f76049805101751e1e4f989ff04de293a3c2c0d50f0e1ea23bcc7dd0fca1de43c28789101a4322872c7a301a91dfe06a879f0f461de43bf878910124326864807ea1c7035425087a321c3212c40450df8fca20d440650dd84b60a7286dc4690b52129a86cc07b000a05c286bc0a106aa43563cb87f3909e1fca869c09921a3149407950cba19603523ddc84b0f75433e3dd90cd90961e8a865c7a5209205c23fbc7850fed432600484a0a137024c0f9909a8f6f21343db50c780d6010407f90c580f6035484ed09d0f11430e42287c8a16742cc3ee50c1841605c285fc84d0fb91f1642787c4900b213440250bd909e1e8285dc7cd045d42e63ee884d0f99073e04a81ce8f7b1ef442287e2a16f05c403d90b58f6e42ce4268788a1631f3c857c84f0f59429604b90a4a083026482050ad8f0a1f92855c6390d6142a6083822ca14f1f9406a87850f4d42961a082f483a702540e950a384b60a6a0e9c13303a542861aa909f81aa1fc484ec84d0f3d426e02c80baa13302540e95071883a41c23b1c7510e760fc43b15097810e06a284ac0af0a19424e057909188fa1432847c1b103c1423609f81a2a1071d04841508b86961112844c5bd0ebd421e2af8582a10b1d2c24e85aca1070e341d950818e761d8a83fc263007141ee209907aa0fb08a4223507b87d241e639f838f02c60eca83bc5570e211d8639d876086cb0de41b280f2a0eb00cc01a8652a0e702bc12381fca0e3091405781fca0df0d04178506d867e0bca835c48d0a0915ae2b0856b0902006c3fe884d0eed41a62798504a0cf1cf42c750658b6e418e2af8580a0c3098412f840ea0bf103c04b825f06820bca189c25f06260bc282ec5332075416e04c852d08e613ea82cd0591ca212fc723505989aa130c722505786ae41563ee884d0fe1414e20a840ea0a3036c06f860ea09f14cc110860ea09b106c3b544ab80ee12aa825c80b209321143de504788260e3c1d8504581ca03ac01c426384c2098c39c504380ee14b425550418a5e13ea81fc53701e540f6294903b842e183a3b3c7530ecd40e62888548a06f03640738252a06b1cec3a88764a067189c818c5290ab540be22e902d82320dea815c8052053213440e50278e820a2433450258a4e12b603b846b09590a4629384aa84ff0a4413f8038a0471ca4810c4230ed5407e394901d883a1daa80dc34305e9406613282f0a02f1ca43b550158d064022809c13b039931568098c5518f716e463d50138b7a170c62150118e921d7a807c56f0ae200e2806c75f0e360e8a805c38707f14026132833f0559401e2fa85630bb12f765ee85bd0b7e2f2a5eecbc70b8e2f72802c3530609) (ReplayFast.packedGroup 6 0x23344d785df011a023c2f581c32461490637686eb01e648ec2ac862e83c7245446689af0aa6078a91fc6ed01e5078e46689af0bbe023404581e2a47b1d1c3af523b848e08e40795239922a23344d785df246f154c919c5cd0c5548ae2d9875ea43b16cc4edc15d0b2126261a983068bbf023404885f30c06266c4c485630bbd24564ed8915133548660a181e483c718bc11281e29a3710143b549cf8b721d7a48ac8cd135e180c68d85e90bd6273c3ba87251229273e46689af0c06346c2f484f3139e02440478d238d961ad268dc8cd135e180c39787750692346c27984eb0df9346e46689af0c061cbc3ba86cb10aa0224048808f0bda346c35a89ce9a371cbc10d877506921ca437a876b01e610142aa91ed048e18ba48ac4f3139e024404786b70e3e1dac90c84051229276e04680910bba158c4c4493385ce1b0a466c855011a022c0479233133648ac49988cd122a48743b587290e7e1cec4b689db0b86487c43e81c319e217ac68d8d1d1a4618343058341241a065c0fd52358c861992466d2350ed6023404783ff243e0e0443e8421119948ae046808f0856245491a876b083248aa91ac08d011e1d049155233a46621f40468091246a1dac39f921312d948d604680910bba0234047872107fe487c48a8411126548ce0468091242625b439f876b011a023c20b923187fa2452917c6e10e1948b61b78710a4572334914c38107fd489e12f82f2a44b02440479214a4470f941dc52218e861d7a90fc08d0116486a90ec08d0116105c43e921b8452078a90cc08d011e0ffa90bc5290ab203ca90ac6390d6d484e2b085dca42301b440690e1215a4394008829ca41f024428e883ea41b024c08680f2a0e341c420e80f3012607f2905c4fb08da14328e2c11b238948263cb8806a40f11a426391f6a40b14cc10890130bc6091c3075203842e046c8a3520180d616a486d904b02e947fe0ee80a0a3fb010c08084d300f947ee32486c0a3f3010c25d91f7894247d689f807ca3e7086409981caa027178c80951f18e0219b436c51ef825a08440f381caa3db072c0e7813b0bd11fae17e82590fd51f963f2829ca3d7010403e503d8ca240f233fc5d50c1d19e633c867f0e7147a619d837aa3cf1d643ba447788ee11d439c51e588420ec2859d0b30539117622e876a83eb07d43b551e38a4e12ca8f0c6eb0ee9477e2fa822ea3bb0e341d851db8a2a20fa8ecc073043e03ca8ebc4590ed5475601e84cd00fa474e88280a2a3a3076c05151cf8dea1dd28e6c6430cc5472e21181fea3931b8436251c78f2a028a8a7c073229d463607b918ca38b189c12941f783ee1daa8e1c223088147062118324a37f0cec1119148a37b088c81f47ed84b20b643f68274a377192436351b98c3215128dbc465093d46d637180f2a36704ac0bc51b1843e01cc88351af806a12aa8d6c22f2357028c8d4c7970f9d469e8958494a34b0f441e58738a34714cc25951a1865a19bc38186d8a07f0d2481f519f8a6612c28cec6430d8d466e3d78798a333020c88c8544a1db43b4117519788d6465629984aaa327149c8c15191877611028c7c6711d7d463601e9138a3171864117518982e641243c0518787020fe28c2c31d0ed5460e23584aaa3030e1c1fd5057865a19bc3819057053945fe0b987b70f5545f62d48174a17720fc85d5123907e448a8bdc57f029145e6111860ea2ef45b422051758d8e190c3288292a2e70fd422051718cd612ca131c263052545be3c6807ca2db0d243ba516b88ca12828b4c34922cf14d407947eb86561fac16c5165903a15128b1c05b021a0c748b0c1f50175457e3db90c0a2bb0fd48adc443088145668a58798a2af1e34041514b8f1a44e2899c46b092944be8969138a25711c42378738a25344e485a90c0a24b0dfc1d147ed8fb21fb286fc29f21af437c25050cd8116435a853c06d214d27ce03690cc8ad703e44f945698ad215aa88ec0912255446e19691248ef301bc3bc50c7840e431a88ac1032265436628a90d8a21b024488d50db8a36436a427c20722ad213603b914a9097081c88e4849840e4432423c51322512116045912e810301a4040407d80d201f20d9c08d03650a6e036829a814b022c05240a9811602a216cc08f05b106d604681b4837302340dc44a380de128a250c06f0941028604580a089c70244271449f80de127a253c06f094d129603784a4853f01b414f417580d605d20b9c06b02e505c6035817089c3024427044e581221392051c08b0145029e04580a685bb023c16e44e78122139a16dc08f05b506de04681b68efb212c3be4839909620e2416c84b10591f6642587d88f5f212c3d7483f909a44523bbc84d0eed20f6426883e9023213440847fb8ff6212241dc7fb107920de3fd883690631fec41848278ff6209a401c7fb100520d641a8846905f20d441d47db906a1f6a3ffc845105d1f4e42287d28ef7213c3bd47d7909e1ffa3c1c84f0fad006e3c1801a8f031e0400d477d8efa006a3bdc77b00351dde3bb801a80f703fc034807aa14701b485150c1824e01ac86050eb840a43aa83cc41320f141b604b906ca0df025c83747678e761d9a189c09706250a4603b8290a067046c81946658e7a19921dac74107690ede3a083b6a02b01d480a42ad80ea0ab217cc09705f10bc604b82f085e7025c17942f5812e)) (q (ReplayFast.packedGroup 6 0x25c1b382810641224614083b8813b02743b1891f1122246c352890691eb42cc03e4891805e038c44888ef0559237e2e3875e91230dd41f7809d11be0b141368891051244944574891813a1d8c48f8891122e23be373925291231a54488409d87de2244941809c813f0fbc941409d9122027c04e88ef25fe2692477c8ab260a22341c381b111de4c044f348ef8132025c8ce89cd0d8e19244ab869713b9224604f8387013a1d8c4488f25134a22ac07280d70132024c00f8097005e23bc4f3919d0d8a273428493130ab6107420c870b111a237414981b104de39fa477d2e11155224604e87631156027c1c38979112223bc97089e691e31d3431d872291df026404b86c70c6a1924391874d13b9224604c80950aba15842f789a490bf4bec4f3485186063aa23b2c099012a17b2367c75321010e263a89080813f0fbc04c8095013e23d41c488f11e4a23ac47786cf0be617b2367c093012a16d42af861d044a160c09f81f910be075c97b4389812602541c49322871704fc940438983624c7447a409f813a24041f7809f260a217c0d8873b1e4e224204fc3ef0132025447885ef0e5e17443b2409d87de4bac98b9319263e3d1442f88f5249e027497f88f0813b23ac0d885612426176c28d81b110a2024c0448097012a4c1c47d931511ee0b5426f8e831df20ffc04e809f041e1c7c1c583890d661dec36787a0a49f1cfc79288f103623c9e04c8093003e025c04a8f351d0a0b5418088f71e4e493c8ba4f57849e06927a2d317263e3d5c993838725e64c5c98c8f57263e4c9c7928995049e3c941f785cd1e8a4ca64be85bf12854c9e39f876b0832216c1c3874921e20e94984875f04da04fc43c85b30b221ccc3325325849e11827abd31726320fbc98f9325264e3d5c4b382d5070e4ca41ff4f5785aa0e1c049809707fe4cac75481d9049e3d5a995c749139e2602993d327262a25ca994c1b125fe258a993d3150e921d7c2e28950a62b026404b919d012600c400f9314a64b21ac3a489cf10dd4c861c39300a633024c04a932126324c943a4875f0b8e219a992c093012a4c8e42f9321883a4c6a98fc41d0126025498dc24103f94c6698c931b11d63c9447881b1263b440c477531ba6324c6c80885bd12b94c6e1c38f2507f606c480885bd12f94c662e190110b861d7c3a388ee9daf0a243324ec99dae3b240ec8e66a62f22443a4875f113a16fc44c5315892a142a989c73f0ed54c461428320a61f106c049809706de0c8a986c37f07494c1620e8093012a4c12985c51d0db620d43d3530984de43c2983c0990126154c28452ff8132025430185ec9dab025c97f930703b2076c76a5307a5fe024c04b8e6303ae3a3a982c24903f94c0e2e1896c9e4b026404a93029e4704fc1d24e7f8126025c04a8e7f1e460bfc79253038ada17ba97cc41f25f14c0616a83fea5ff024c04b80951d063c540ee8ec6a40f146490352fd870e4bca97dc099012e472297cc28106494bde04980951e2e3a140ee8ec8a5eb1d0492752f383620fea978c55b0a114bbe01e807d220a2112976c9630b862652975c02d01c205e2974c5c3202149f620d927ca5cf15842c14f45812602547a28ebb03b23d9a972c6e10e213a6e0ed8e9aa5c718d439152e185aa0fe296fc26704d21ce288fc51908d2129c88f84e6a5bb01b412b8776a5b714742348675094d4b660938808a5af024428d883ea5ab03ec0828d7ca5a7057c1dc52d1843610340e552cf82324b3610a80f2a5970464964c21701e54b1e29a84b0a58b0cdc18692c384be0bc2955c21525554b0610a833b08ae1102618c6a30d3e30c295fc6990d3a1a5461552bd8ac2176a95dc6390cbd3ba695280f3012a103a773c35308893b967738ee90d5e3b928fad1f5093d4ae608d810d1cdd4ade28984c123ea12923f5c6af0fd54ad601e80a2a567175c27052b18d060ab2957d0c30f36028a956c20b024e06ca948c04725214aae19d8440a55344642a352a781ee00f48e281d5014545ee026917aa54b025c1a080f2a5471b0c82d47ad89a215fc3d6807ca543048c0938e5a8f5b1eb40a4480980d62022884c12303b6082c0d9910902e544b689682d6a53f0bfc94ec25b05ad4a6e0318038a533192c3ad8738a52f0db420d929581620c8a16cc32b04b20bf416c52938a4219b425052918606029486ad0d506ad4a3e3828358a51b08640998178a4cf14b4933528b871a10841d95289843610341a08440a50f1034837528581720802941c5d120694a062af85b50b0549fe31b8722a4fb0d9c230527b87e240d293cc15b076549de14083b0a4eb058c1f383b2a4e704b40e5527188fa1602937c7330cc549b623e8586a4d715b42c7526986860c4a933c473096549962af85b70b05498e1378308a4c31cd4333525f8ada164292ec38f081d496e2b68594a4b3022c0478988a4af12342ca525585120ed2929c3750e1d49462e1875ea49f10643b5524d871a0ed2925c48d0ccd49261739052a48f16cc31552458b72160a921c6430d8148e627985e8a463070c2f549af8c8e00e24cdc37508c125b62c189158e321d7a466c6470c8a00e243ec2250a72188242ac56d0bd10dc61af83708bbf10543b541e3922a23344d785df03c61cbc3ba86eb0dda215404485530c5e085412680f283c70234048923912da484c4cd81e310fa) (q (ReplayFast.packedGroup 6 0xc9a6dbc07700ea01cc0388e211bfa389c6ed8db71c46361410385a10122146407c840508063734707833125b13f8e015801d0e7e1cf424a4f0780ee01c472a84c31c9125963478d9b00e225947838623032e38da783cd9b12ca3c1c03884bf27593c1e4b2930b1b3525963478d9b00ee2594311819709b2269e2638fde92cb01dc26381971fc51a3e6cd868f12ca269c9b180711e0e065c716c4b91c59269e9b18077032e4dda4b2c68f098e4e7c9b189b9277603ac06c807700e24da42ad90588d1f4e7c9b189b900ee01c434789a712ca17149cb8e4709a63fda4d3d3831b36269c3478077032e4d129c1cd9b134e4c2e03b8071032e38ba4d3c68f01d6039c03b930b20024e542c7468fa73e4d8c4dc868f134e14e49b189b900ee01c44b285c50ba64e0a347d39f26c626e49dc89650b8a174c9b189b90d1e4eee34e89aca7734e7c9b189b9134f123435189a6a74b1c6c1d2530ba73e4d8c98589b8a707391c77bc4d909b63ffa6cdc07700e2366c6d18ef709b23bca77bcd9b273e3bda985c5bf12fd3bde03880771b463bdc07580d909b63bd431193631372156c6d6c69d26d226b26cdc4c71b3536ae0ec93a49b3701c46d580731b2e367c9cf8dad1b3606746d484bd0b42369c313897e9b5b01c46d58073044a068c6d68623261536b60388dab273e03ac073936310a625fc30785d3093a15b44d685951b5a4c2e9c18da69b5b01cc0388d97040e01d46ce80eb01b2019c2ad86ff0dce13f42818dad1b4a35dc19a80f926154ed633889bf13b14e7e3089363273e4ed29dbc4b91c7d4ed62a0861aa767190433249bf8d3a1a8c4df53b180e20b1a9d7c74126c94eb60cb8e32a75702342b553a98122431a347c0eb01b201dc7ff93690ab51a2e347872d0d154e9e2638eeaa73b136c2638fe0a6ef174c2c6934589a6131c7ec498b81ce009c00e81ef1916104c0b54541a6c601dc038898b273a38bc26b93771fc215047758f078b1a174a2a0d39d00ee262c0388e2f09ae3f849bb8fe300e63c1c29d85410a7e4d8c073813f007e048c9d387890f161e443cb90af0fee4ea475b93ab03424d140ea81490af2174a9d5c07300ee3c1c038813f00ea3e6c06c8067003a3f2c196835705f602ec2808fdd012220fc10581a103d23d0a9d4c07100ee38bc01f813f01ce01cc01480a3108a07540ee81db05f63d847a19287268a3eec17f8fcaa74f01c403b8e2f007e44e29d2c03d27474564051519b83ba466a78dd3a31e36076c74a53a383ba075c744539d89b24e729d0c4f30d814e769b1939d273f171c2dd898ea73b14fc4c5807100ee39249ce80751c0601cc6de853b0a824d8c07580e700ce391c0cb819d1b46378409182072742174c30785d50ada16549cf90cb21ca1e843d488130ff61dcc72586db053242142b2877d09c2011472185011b154e7e03a807700e24e7c70153a180e201dc0398dbd040e048c03a8e0310124e7e19a87731c954e76038807719c602440468e431ba217949c5539b817214329cac56d0c1d4dd612b9356931714fc9ca937500ea01dc4c5849d2733274c3ab87730d1d4e5e9b185d2a72b4dd429c93938ee61c329b4c75726d14e4623484e0a71f19d436d538d84164b629c5c0e7004e073499f909891b315842c048a7914e236413789c8a7134e1c6cd8d7703b236629c3d3871afa076c6e2538783ba075c6bd519b8146466c0a4538580ee01c425f8e2ea70701dc03884bf1b454e061f08388a3ef006400391f6a6ff01dc0398071097e36f29bec07700e212fc6f0537b86fe23c29b8c41726e14de620d836f08c14dde26084cd1fb14dd603b8071097e136472451f988ca47e29b9d3730b6a170449f5373928e16dc4bf4e5780ee01c472b86751c8d4a162119284a6e3070c0fd536f86960b1a9b6c37f0abe44c29b5c12310114da603b80750dce1a3a9b3c4130ed54d96210876aa6c71d449b0c3f321014d7e03b807526bb1904346535b8abe4212867c78f101613048675359865a48429abc32d214d1de63bc829ca6ab1ccc39b826aa6a7119425b849ea6a3095c9a7c33505394d362a2916fa2de20822c9c025005600c401b900f0b254d2e4008814a69314d425953478c921b229a2c11908ae094c31281a6a68704940ed81b48bc7178c84c481989c61b6441a8818a68302ec99fc4170ed54cf62eb81b8a67701ac10787a6a67304340f480baa66f11ec39c533586720c4413282f2a60304dc0bc4c8b83de49ca638c2510aaa18ba5d4c42303fa08040969098947f1d143a387490e862d8c6438a3f18e2180c3ba84370d961bbc5d48c8b0e361c5c1fd86b1035a13742f64a3f8e8a1d1c643874916c61c6c38c843d087e10dc5d493010be6181c3b98a3f0c920fe42ec82cf09ba1b2251fc98d131603cc51f8ba8a60326344c587430eea1be4377930101e54cce2aa9331a47618ba980c71b147f155464585d5147e4c0454b80b11e8b482c2844a3f8aaa17540d88a3f015e482c7a2532f80e601c412781a2a65b06c42ed532b8ea21d82993c4110ed54c8e373931d8eae1dd298cc7190b054a2e1ec928aa62f0854952457d8e3a15f432f52698c86467493486c0a5ef13cc28552eb8c82198a927c63b0d6142ce21180b906453d162aa80af0a113c9e2e6925e9cff37fc7cc84bb1f3523ee7c78f9d0d5e3e9247bc09d0126) (ReplayFast.packedGroup 6 0x7403a8e0301b202344bd8d8b0a02140c05d8e431c8a0c5c18d85111c42369408492d892f7048c022910903b602a40a383f505f60e84212490b8b5601dc038857f1c761704485897b00e201dc6c5813f1bc2080407c884e92f7090c9b9490b80ee01c428184d51c8916ae038807700e616cc09f80e7004e16ac6d58d8b121637440e681e90345242e0388077027e16ac6d58d8b19c6036400e8dad017621b44bd81b10bbe242a762c07100e616cc8464dad80e201dc0398dab1b1616cc09f81a300e201dc67181f49b5701c403b80731b7a048c6d58dd1041645fc6d34dab808a01c403b80731b7a048c0738027039a42640ea81490f561ebc3db879902e6030420680a11b56384a2d5c5b324be25621dec07100ee16ac72283bd09aa391a6d3c04503b605226d1c14913d31ebc3e349d381ce009c4e949d980e201dc0398dbd01ce009c1058dd113a707ac20281ca877b01c403b83bd1c5e17440ce83bd0b5627a44ec862e909f01c403b80731b7a081c07480e700ce274c11787d10f9e1eec3e2884f0776113422083f5080a43ac6e849d380ee01c44e949d980ea01dc4ec869d0d4a4e624f4d3930c5d274e0ee8d8b01ce036403b8071004e00740ea81d7272a02ea4e1c1dd235916ae1de83ad027e16ac2e8855313b21a8c34e86a51386368c4e949d993d21a6c35089d91392368e3ab935e8b5716ac6d0c07100e6068a4f1c045136703e48cd45ab80e201dc0398dbd0c4e18a4724859d1c8d0ef64d980eb01b2156c0388077075a38bc6d08e4700ea380c09f83f30ba64da41de8e4b0cde27644dc89be8b4b1ccc2ca43bd80e201dc71780731b7a36844d980eb01b2156c1f983df26d201d470183bd0ee639221dec5ab0b4a1b841de875f13b10ef634e88fd13c60ef447849b9891a49bc2ca49b380e201dc71783f300e201dc7228e2f1b42391c0ce8de11372185c4d949b9a6c615044d9c9b90d4a36b44d94da18b7616fc9b189b8932f01dc03889879b4e38ec2658e44875b265c1d6807700e2261c7168e2e930f265c4c3807700e236840cb8da29b570bfc1808e21057637ca6d2c32d1b49369e25f93b69b430eb44cb8da1130d36961988e0e9b4301c425c81971b4136768769138932f134c4cb4d99860602926cbc4d91fe9265e03b83ad098e3f644c381971ddd257e2fc88370f810eb64af8987032e36ac1d6899712be261c26380710a3e039c03a807300ce009c6d38d971b3a13f42818da508d219c486d8807102613842ea85d71b32367c0e6819d040136ae25f89968f0b1e142a4499780ee01c44cb8dab1de613646d14dab92be065c4c349a185aa402a4cbc95f130e0eb44cb819700ee3f8c3b5862913423b6a6cfc0e7004e426420b81cc934301c403b8da300e63b1407f820f0c2217cc07384fd0a0639ac01e8dab1d9a10148f681d52359265e4c383ad0be6257c03b819709fa3bc44c58fe30b1217a42e7848d1b3e265c35189a09b3f01dc2eb938b1d99262e1f985d292bf3f8c23e89870b660eb403b8f8d1fa613f46cf8eeb12be262c3b5495f80ee3f742f98f430bda175c2c3895e9b3f3e347e984fd00e23f8c1d685f300e6131c6cf8db91c6216a43b5898b1b9e17b47b74fd380e2261c03b858d274e367a7c6c0711f1a3f4c2638e329fa73e3426093848bfb1f0441b85fc9f1b01c403b8e2f09b23f7a7b7c5d712f53c4e11486209b5703fc6d54987930e116272bc4db1e2536a626d8fd2930f36a41d689871cad3bd6080832d107e20243c4913a9caf131c26d807700ea01cc0338fd31e263eb47e28101041e0cb427e85031ffa3b0c96b803d1c4f1e2489c4da980ee01c49cf8da9130e0eb477a8e27031e130c03b807300e2395a713c07700ea01cc03880671c4e391c6e18e090a3e083c25c86711c8213f42818e4f1b22436c07d93589deb0eb42f98da9031e18b26d4c07700e236a24c3c07700e2261c77a8da99b46130c6d44ef5930e131c03b84db1de9261e1d6845900ee261c9ce85f301d6036415d818f0c5a156c38584c700ee01d40398fc509fa136c7c68f6f1e263eb48018ffd0a460cd49d449878be603ac06c807700e601c49d6818f0c5a156c38589871c8e395e6de8de10b3a18544bf498780ea01dc345807300e2130c6e18e091cae16a44c353ad80ee01c49cfce2f098638d282cc07700e2131c82c4fc589a6136c7fb4f07898e35c42688d6288b311642638f0688b301dc0389058875b0eb4263845892cb096c853468f84de0ea222cc965075a01dc77b868f12ca0eb49cf807700ea189c9d68fe11f5a3dbc6b880ff0ed611647e987730e1e1a2c801866f0e06274a22cc07708b20aec7c6804100ee01d47d680e901b244e43c4878b217e1e0c7e2837b0e16400c33793509f8b095c17d830f04ea3f1434b93b1866243229d6c4db07594e7e03b84db20013c1e03b8ef6875b259403b807120b21a3c4b28f0700e601c431383ad03514e566e884150395388e03a93b0875b259403b8071075a388c9c1ce4726ef12e47204e23875a01dc0388db78986133c71d4d9b99d2130c67143ad9b36009c00e80291fc61dac1d683ef1b6e388c0b5848d052610549bb4e23882e4dda6dbc68f12ca3c1c27e85031fc60fbc3b585530c4e388c6db937781d2039c985c3df088136de07480d9082a0dec6db4e2380ea01c49b74dfd8836)))) (q (q (ReplayFast.packedGroup 6 0x36e409180751bfe337c18e80670a06361c02284fd1c62146423482971bba1dec3dc853b0416262c6e7477b811601d40388dff01d2019c01488130f2e1dec4bd84e304ae38443568def05e60bec18680a501f6387229dc84f00e2019c1d680751bfe01cc6dc8cdf0a06361c18e84fd1c62146423482971bba14ec09181730b4216a471a8e3726c61fbc2e9856d0bde262e4e9876a852f01140458123040e16ac07c87990f2a1eec3be883f052e05c229dc53b075a04fc03980710c52069a427c4c706391f6e3ed827488bf083c1dec5a902e50c7603b83bd08be4d1442783bd075a01dc22f8d5d063a00fc073802709b23f7c31485031d6e03dc89c878b0f2e028c0ea81db206e3d0c99381ca909f0ef403b939d08bf0c741de807708be345c6d48d1713160c741d683bd1a4201dc4274d219a4201dc77b8d9709fa136c08080e700ee01d40338fad1ffa0cb476e84550f121e2c3cb92a71b1640026cbc4db1d85362e10792d69a4301dc0398e569a2f067418e49d9860602824c5c31d077a01dc0ce8fc48f7f0d4c225445f8f7e117a429c4d31b2d117e22f807701d2039c06c819d1dee1dac42982530aa640bc20a930a90a7117c07480e70ed6105c985484f9dee140c7e247bf80ee3f8c29ec4d31ac50c761de83ad00ee0c747b0853d1eba1efc03b884e8f7f01dc01f8e9501ee214c3df879901451efe03b8e9501ee1efa429c0771d2a00fc0ea8f1b004e039c0e583f500ee4b447ac885306020aec7a7485380ea01dc7a9825b066203dc89782d68a7b0eb403b831d00ea3d4c1de80e7004e3b7419687890fd214f40ea88531d2a3c6c96881cb1eb20fd494f4853875a0ef418e80770a7a075403a8f531dba1e443fb832d0202036400e80bb05f6111c1aa484f89b2134c7b685031ed514f603b80751ea63b743c58797020200fc26c8f6d0a7a134c7b5453d80ee140c0518e94863b214c18e44598c2214f218ec84f063a0ef41d680771fbe01cc03b8f11040e048c07f803f08b244e46ce878b0c2242bc0a485791315213e18e83bd075a03fc07380d900ee01d4013801d03aa07740eb88531f563b047a680bb03960bec1fa884f21d20c447c58fc3221e095c198912c909f009c07381cb07ea01dc03a8fab1fa2213c76e87890fd24b4494e8fc290a713641de484f80ee009c196833125a23ed22a0c0e901ce1014220453b875a04fc22dc07300e2068218ec31d040e0ef41d6807300ee03fc01f84d31e1e44e4281878b1cf21e5c2d5431d877a0eb407f803f0a760c7422d85410ed51efe01f914a8a8304fc03b80730e7a3f8c68b8d6319fe080409181dd233611fc43a445b80ee140c3b5873f0e76358c26885d31ae10c761de84d3063a0ef41d680ff007e01dc03a845b1d4a45642d5445b863a0ef41d680ff007e01dc89c87890f161f0c3cb85ab0a823af427e845a8a8301dc2a083f5080e43ac744454181d201d4038802905e20c4c18782c688b703fc01f807700e6019c89c87890f161edc85f87970b5639e475f8eab0246212c26d833112f6432496b856521090c763b480eb01b214ec2ad83bd075a03fc01f807701d201d40398067003a00a428184ff08b644e43c4878b0f6e42fc8578541063a4d0417893451f8a0aec2d984d31e1e3e9c7e78ff31f7e048c425832d25ae43249ad81488a831da407f807701d20364033801d0052388c1b5870b26820bc42a087bf109e483c2698ff2909f134c7fc47bf866a0cc47e3454180ee01d40398f031f523e447bb8faf01220ccc28e90c68a770ef41d680ff007e14ec8a587d08a7718441de83ad01fe039c03b8027045e075429d8f1b039610141d683bd0a76077403b8cff0ed514ee0eb81d500ee039c013850309fe116c29d81cd0a82358c3b5454189fe01dc268876b0e5235c431185e88a7701dc690876a88b703640ea801d0176075c07f803f01ce01dc03a807300ce009c18b831d082a072c7a58f291e6e3d247978efd08ce443c091897b0f150ef603b8071075a03a406c8ce31c5e0ef422d8de10a761efc722854101f204146c58e210ed6475c18d855306f51506308807100ee338c2a047bf8c2201c403b8ce3020e1506427876a8a7701c403b80731b7a0eb471783bd08b63784103812302e61eec3e887bf0fee41243dc89d91c8a041c29e822f03aa077429d8d8a8a7b185c2a0453b820e01c403b80731b7a081c09181730f7e1fdc82480751c060364033801d01760bec29d8e131b4a0c4429f853d1c42214c19680d48a77041c038807700e636f4103812302e61eec3e887b921ce01d470180e7004e023c198825b10120b5c29d83f5045e072c0eb8dd093b301c403b8de101d603642ad86ff13b236ac022804d1b16140c71d4dab8f2e01c403b80731b7a048c03a8e0300ce16ac6c585031c7613fc6d28e431c26119c4bd4da581b2007405d82fb00ea01dc0388e0306223884196810506ad16ae0ee85aa93b342bc3cb807100ee01cc6de8de1024601d4701813f01d2019c00e802903aa4a144858d8b0a0613fc71d8e43009a119c0a3897b01221e041d08e1304ae0bcc6f991cd052525ee047825b0ef5242e02285ab81f2028a22dc07700e2116c0ce8e4688b701c403b85ab0afe38ec4858ec500e201dc671876b00e201dc22d89d912f6274c6e8497b80e201dc0398dbd024605cc3dc90af0f2e) (ReplayFast.packedGroup 6 0x369619f90189b43016c1494d9f85e60d0c19b87129b3b1a2c0f14d978cea1de26c8c71d0bb9363e0e185ec9b13070c2f58737081d3606046808f245135f629b834301e535e60ae85949a2f093c3164d15849218ba4ecc1c31111270e2bf814a8f471e8c001801323e926fe0869160936704043bc49ad8e6e0f4a251c4650945265e8d981aa931714c41a186bd0df91de68fb877892ff017c0b5477b8ef63a6c79049318d421a6c3528cc09257103c186905e92272b845fe8143144d242e34986a10d3e30ca465cc2d257e309a2f1c13b0bc52286038810b207d22262b685ea910b0874939487b8e7244ac436c64d0071213e23384e0908309948364819809e132c32e84828fcb479c22043ed87da42022b5c64f09e21b022a0c25d055914ee188849b80ba02ea1d6c08d024e082c85e431d86fe1c8a033c675269d007618e801d00ce131c03980710986370a033c067003a0c741d684bb0a821daa1d6c01d00ce01c40398cd30ed5019e18e84b90a7606740398071003a0c741d680e900ea019c01484c71b6636c424d8dbb0fca370428184fd1af236fc02281dd0a3211a42d587950f86204427084e30baa1ab46cf8daf024a08142b581b306620fd417c8db48fcb00749bf45f983ba27622a0c0731fc6345224dc0e900e601c4014808f011602346da8d791b5e0c5c20382f0893301144e144598fbe0a7200ec31d075a14ec2fc884f1112116425f801c852f1114119401d833a048c03880670056007424c84950af217342e78297103215047268de5012211a424d80c3020a389415d8df50ce2012c12b87e48937081c23485190122048c038849b1c4a0aec6fa86710096095c96e90a70f560cc40a489bf1c2d126e10384690a32024407580e700e2019c1968d8b093616a440988411ca515060ce84990056007424a85cd0b9e0a5c40c812301d6039c03880670a0636346be80910a3211a42a082071b0a04141968d8b093616a44098d93108319fc270481980ea01c470385031b010a5e00e802b092a15e4091807500e2011414b89b31bad0a5e022809b024603ac06c807100ce0a5c6f28de30ab6146423486ff10da21ec6ed92d51032083c1058de71b8a242c3b98841271e37a243dc07700ea1c2c34593b490db0cb419a8ddb0e1637a224cc19d00ea01c4033849910da381c14b8de490db12647f1847d033a16cc03b807500ce123449588850e16154c3b5868b10da0a5c3388621135921b603a80770d160114045812300e2019c6eb8e0510da38340ee85ab08d219b443d87990f2a108c9b284170efa204445088cb12260e0c97084e2925701142d9812300ea01c44988dd71c0a03e44954931813601c403382971bb6378c96a832d08d220641078de70c464e5a485c07100ce009c3cb897b014637640ea92d09033019c14b80450136022c0918071004e126c3cb897b014637640ea92d1270d0a5e022808b0246081c07c82970b5512660ce812301d6039c03a807100ce12642818d8d1afa3604048851908d2081c2a08d85020a0cb46c5849b0b52204c6c984e10c4619fa2a0c4690a3201c403a85031b0206746be8fe301d201dc014888523ae1bfc38585530ed619c46ca868b135a0cd440c893104521ab4357887b1b06105c17c4499833a01c46f28d8f093238947f180e901ce1dac8eb8d908933081c0388e4d0a32024403a8e071fc6048c0338105065a262c86583bb09321844117823303ae110c3b585411ba512669b1848d0ba511662fc888909fa213c29d819d075a048c18e807500e2019c280899712fe11647038de5040e077407c890b052f1e643cb87bb093605cc0698499052d11661d68045109e17e429d819d01fa4df41038459138525fe427831d00e225fa4cbc071011625fe25f8d8e914f17940e64889909e17e429d819d075a048c18e807500e2019c45389971a2e22244bf820709fe12e47008e1f1b120cb408281dd12161e5c24d431388060c4a444c53b01d2039c444844d0a163646985876901b2007420a93409b17081c082880891130c74427807111121daa690c73f0e76174a68bcd17012201c427f84b91c79345e04580710972362224dc7b909361e824cbc84f132d274e1dd9288937f01c401381d503ae4b446e9498b8fa21f343dd883f0937126c0b948a7909e17e429d831d075a265c0388889110a1c2c03a80770d160fcc1b582bb07d219a403884b9137e229c6f84885833a03ac06c855b0ba22212444c4b919c1221607480e701b201c401391d70ed60dec211831b082a072c9c388890d4a22124bfc0710972377a495c5ab23361464234879510222364270486d8a4214647d8477b83ba075c74645f9863a131c1d685f9063a168429d813f0ef60894436932f088e24aa436c97f0b8e0fcc4c7477b827e36822fcc3ad027e01cc03881a3063a416429d845500e20c7407380d9075a17e4129877b1b22022c02281d5044a33a403a8e09024603a4033802910da39543f785d50ed607ac21184171baa0bc410593431c321f1c861825b0f761e0424c817290db0eb40228123063a16a422f892b0f721e5c05180fb08951dee038850326ed17e609180e700e2009c30886271caa083c28f85a908be1f04121883710da17e42ea81cd1baa076c2eb8d9109fe393a29dc071109e14ec9c28e328a7701c4427831d1c5a0eb40388073109e)) (q (ReplayFast.packedGroup 6 0x74490494f803a253a50ac5cf0b1d1ad639f85de81d7072417184150ada385c01c80b1091e14342ca811d170d03a607486b501d628526c8c13f21f528567878423142903ae35a80e901d531262dc85c318e92e861bf83a681d7108c5d08a14805700ac0754bb9844a111a5d6c5bd187d2e9e2da8c8297430b7c05c8423013214c427d802b08da4e6c20681fd02362c1e11b80f295a708fc0fe4ac58b8a1d7a075c0eb09f5291623d84fa942b1dac505c7250ee91ad60748a0b1c0e28545228f0f1c6a416c16784dd160e48545628d910d6a1adc36686351c022b4c0d88a4e958b31745298f6f177129167878e3520b60b3c26e8b07242a327435a86b70d9a18d47008c9a942b03a45058ac5148a2e841678a1497433c841678bad17422f042b081430b0616e45d34a4581d2282c5228ac4975b06c49144a45975a29146248e3b828643ea703cf0f06820be401b84fb01de153c91687e49b23364435b4ac581d2282c5838ac49c031d5c3484b07958e0be407884fb146f11ec51b4b03866e38ea563c2691eb92b1616784dd1c0e2b1c90a8e01158a2c0c0d889fc958f2b1c5838a011edf06c49094f218ea21dd4787c3410a620be401b84fa94172f645054eef8b7e310a746c5b90b8a303a63cc5c30b7231e270cc5b90b8a304263dc5c318f5340e2c08cb788fa198a5f2c219026607325ecc41516e31cf43b54b258bea187251bc46d0cc5282e7d48f8d01d21054505876b0e4a10ec3ba853109f63f6423685550162143251ad30d1701282e16784dd085628dc5928a0b17b23bbc90a907d1469282e5928a37086e0b3c26e8e8d14152c967b78a37885628dc2158437164a10ec5b885310ede13ec7ec8035004a11e423d846d016205ac7d38cb70a1a046c5f285611c323c3c6818bf297cb2f946818a4496e34c743ba87431e422dc27eec63706393c869288f209fb313ec01592a4964b2c945934fa981d23ea27e9c5611e053f460a185610b093a261b38e889f9f15847e2c6371f7f0dfc87e4fb5855a0b227d4c73b0ea21dd429884fb08f211ec7d44f8d9f5a3e327d8c5bd0b8e2fda7d7c75123c13eb6298854f1f570dac3894f8d86d63e327d4c7511f4d3e360748f8c9f4f102439c4f8d89f600ac16f80991f1a10ec0794f6f89ba3dba7c6c5570e293dbe1678f6e9f1708a430e4b11960e2c448038afc9eef04248914bd99eee2f627a1c55f1e853dde90a8bd69edf485457ccb03161a401c57c4f4f8e761daa187c7250ed503a6074830e9c8f0d0499992a49a47157c9224ad3a42a1ad45dc86cd176d03a604c84ef09d602e46918e47084607fc0fe85eb0aea03a4193825f00be2b4a074c0e9023208dc3cf4e479a4613ac27781c1037a391a4cbc9970351391e05c84231c8e3d3c1934e478132391a7a7c0e906d21e7a074c02901d20be2723c25f05062b4a691c1c3204617aa5c3c05f064d0c3e723830f0bd61ccc2ba8f4f170e348c5d08f6b859e461a5c3c4ef170d3bf63a390889beb16ec8424b87859e026426e8b871c0d0c3e723830f1a4713742f5872f059e348c3ba430f9c8e3d3c18785ea970f3bf47ae8ad385f203a401c430f95a61ccc397872909d613bc5c390170eea0c3c7a9898b1c6a12ac3464bb382864c0a5c3d04d059e2e1c50a907d176528568c38a149767461c5d94b87a30e2e1a569c7290aba13ac5699017062e23441678df5087e4a942aa862b0a1a16cc9384f538aa61c52569d04d15a62bf45008b1104523d4a7aec25f0cc92c96592869f16313d4e2da876b062e188429c90910b013d3e2f58f4d8e52177a7a4c5b924793d0e0a192449e5f018c2864a3798a628dc83e8bd8941748547978eef0b863c3c8088a0a9e5f2dec52a8f2982864c32790cbf31e2341f452d4f0f8b863c0e0a185829dfb124414786669c1313ac04c8e089def29740a18c689de7093c3174ef184da0ea2777d2150d6e313c5258eeb8e3e3b7265bccab19721a7c65b4edd82860e92762c69d19512dc66558cb116e231e431b8e3c9d8718d435b4ec182860ea245ac01d11693afe14286689d7b28bc34f8a2c9d5717042e18c2c9d4b11fc95d4e9b850a1992746c71d0d6d3a2614283269caf16cc0d24e5587de0b2a432c01d10c9394e00e893a9c9f08a429f86209c9b08a40f04e4789d602642068e099c5a3822722c5c70c4138f62af831c9c770d0c3874d03828608a46814e3584ca0cfc17c4e2d81ba036c17c8033039538962e085c30b6a304a710c1430b0d387e10882529c331cf439d8a5114561a8c52d4e1785be071c0794e0986824b4410d802701e5381e577921515e5280e1148a029c071c841d24e018d6e1c7c31c83ff158937d6563900b157937ce2e085c315d137c62af88f09bdf040c9a64de9844205e26f3c0fb2199270e02689c28bf304142fc449981f212626f2c103219d378e084928e9bc3040c95b4ddf841e48026d3c52123e1228604988a09b3304946d34047808e36624bdc06d12f5376e2638fc49bb3083499e4c318d2a30c26ebc0fd0145375619d92ce9ba701148ff4dc581fa47526e1c10721b1370628c910c9b7f01bc86d484f8a22213a6dec21d114d36ee21092788a77043c29d45ab808a16aa6dac10125a936c620c92749b5f0d1c9584dad842e4712422c0f71089178e10e85e286270d041894dab82b64a2a6d4c21d2025) (q (ReplayFast.packedGroup 6 0x2bce0f28e4d07520e94550871f06021ada4fec69513fa4032568c75f201a1d144fed3230f0d21ee01589d910f627f434a932313fd21ee01584dd10f62a2c568487b89ba21ec5459237161921ee2b685eb035a3eb439f809909ba393409f85910b2a16cc247901110f62a2e85588c78d964a5243dc8c715c22ae434e839510f62c5a4b8c5252465234635a802a90eb4c3443a901090f71d6c43d4875827e16cc2c8471d8ada018c02f859480571c7451b802b11a22bcc38e8c5b12e21cec99f8875151609bc80984fb08f211ec58c497180562344991897096332d5439d83950eaa1ce2468c71d146e00ac38e932309ba2bc436588d095e3404c85e440186964562074c563188900ae38e8a370e3a00ac39d87511f5e13ec23c847b0e7210047a7402b8e3a03a4630871d264610dc0158af1163232c46648b811f9e3292658c02b264632c4642c7450e8e3212658cc790ebd2c7e34a8cb096334c8c6628cab20da32f2578cb19164e1a5458f402b8e3a00ac2a980e915e12ce62b08ab78abe31ca015c02b0e3a28da015c43726461374015873b0ea24cfc3ba86cb156e42ac59c81430d624c3431d8b74956f1d443ba86cb0eba4c8c26e90da80572adc38e9013086e4c8c01584dd09f611b485e86cb0dda458485590ed1671458620b933f0e5610ec7748557212943b60a1916124f142f627d846d0056026421c843b01e6155c388810f0a192ade21b9323156d40fe41a880ca007090c3174e8d8cae1c8a723c47f0b0131862a98af18c5e400c11cc02b013213ec9058025021a26fc9a0933901761cac20782391c8d2b160318494956b170446c4a698b862946137900c81d321d4074836b216528de51b901309f528d608680ba941f1c94393868693eb1cc439a868692e3316c630869518cd22062d48e728e3b13bc2758fad252a1bb438e8881087625c421b89f50132394c84689ae940316fc3af49f5813223a4876497188761c7494a86ed09d602644fa897121d927d694a86cb26461374468d0ab249e3162440c71d252a1b2c99184dd15e6493c578471da52a1bb485e84371f5a13ac277809913ea1c744688a011102283c515914314d2296a500c43714a2050c7468a3491a34c8c57288d1163e2804534c389135e10ec07985571569280634e8b268e3b280439e876b252a1b2c85e84372646137438e8a69071210142f587330cca198c27e8ab585761c52534ca69156a493c52c4ab58e921ac431d8a29147a16dc3af4a6994222834503874515891c7694a86cb086e4c8c26e8a5102864c34358871d0c76160c5b085b916fd29460a1873d0ed64cac20285b30bd61ccc936866294034c8c94a86cb09ba1ac431a863b15f62b8c65b906493eb42f421b8ab514d240fc50089f514a24364507503fa52a1b2c85e84dd264642ac59cd24f149d29a655a903f09ba10ac53484371672050c8f34b778b664caa59cc143086e2dda534d2950d9610dc991917f1e9e10142f5855d14d242ac5f5937b167129a621b814321564754534517fa15645fa94ac7750e5e1c94947cd1b0bd545fe0a1917f24f34c345bd503f89d6026481f88d1087210ec876c0f30aae43b281fd32309ba40fc3ae87510eea1b2c86d50ed86ee1c5286dd0ab21b540fe21b9323156e154c31585b3086e4c8c26e903f21da2c7255bcab715d22c7434b8b22956f2adc2e1875f20222aee3a28aba8617112c93c830a935f19a43328491135d49e60ee83a896ab44945aa5275975a313a923c229089549168649124a45b419452052018eb60f4a8ffc26d0cc947de2dc85c5181140de320875b206d47c61bb80f2a17b105c0e190bca1db18e487686b095a702bc56951e79d824c345354ec184de3b028ebc5530c5d47560a183a9074a1c7c35b91c585fa11128d6d281190545fe0a1917f22c1466e1d483a50e4219742c2517f92da154c9235161828625b42e1930d16dd4566112844aa2a7154c315514ba0222aea55bcadf156e450e2e29010a2770ddc8a1512d8eb644b2897c5530e1944b61f09080a21b1d443ba510984de0e8a87ec57b07493a360a18e8d12d943b6365870c94d34c3453450db962e2c7431d87510eea1b2c35850d984de4492867c57f2575433623c9336a19309b49d950bda02e17aa848c13f12d92c0e58182f2946316f4518508d86fe3b82844c34b0e1d41b62e190598e8a1d7a81fd01115721a5455d503785521a3280cc1431b11404e29290038a621c32770c26d07453b4e7698ee103b239d27fec5250a621c427d6c575039217aa5bbd30d16ed380e29c87149b13380c2c24ba7974e32ba5ecc14312d92ad620a80e91b1221d621d8874947716e451d4983a0222ad243ac41501d221d4207872b0bbd21d643a81cd006a3eb427d487597b221d24a7c371129e09f418f49698136486a4a7c371007202dc1914875882a3d3c27580e90132137421d84390bbe1c943ba86cb1ffa253c85588c712d221d44e48f4313053ff61b8929501e53fe6046808b24313fce27e85250b1e15bc2b684fa9fc7037c27d4b2584522c927ecc69f0d462b9a7d4c69f0d4628b27d3c4fb0a4a14327c6c0990b1e164423691529edf1a7c3508c36942b11b450a4f5d8b9e1642790c5cd0b1d3c3e8f7862c9c131cfc810856d0bd61ad47044e178b7a4042703c5c720212e1e00e901111c9255600e89549243) (ReplayFast.packedGroup 6 0x15845f789cd139210dc5bd8ee706fe331c4788ab119810ede5f784170386320c32d9280871732149b18caf082e0e2c64f8c83071e4a04881813f035a417c1db438b871e105c0e1905f19060e2c1db468f84de1a3c867900c9567170c806865d11b1260e528898295631b9c991870f237e1c32532c8110f2928de36586b286fb4a9c1be8a3714ca2ac421b8f49152643645ae4ab1a54e0df451b8af714cb4d8c65c8c7d162a299421b8b7294cb157c31c8bdc946f10dc99b437d94ca0df42e18a37201a09bc8088f49086e299a51bd2a714ca0df421b8ab28cb704fc5dc81fa86fb29949539363082e0df4558865b0b6a323454c826f257615fc1d4465ba6c6105c558843715a22bcc46c86390cb628da579cad10ac2160c09f8af3224a2f741378a9895e72d949a185f5035a2fac30e4ab196022c2c6f985f50c3a4af4940822511fb06b494a437d94ca4a9c9b1843706fa2bcc9b192a714ca0df421b863911fa09bc54c936d14d923f69b181c3086e449448088fd15a61cdc7ae85ee86fb10dc5608b01164e1d3c2af86390e460df45694a65a54e4d8c9a2843715622d341378a871c2e29925a6d00d0b7a44945a64ad383862b4a9a2ca8f15ea09bc21b912516b14d0e5b2910316d94cf6294860ea66f4cdc5765339816a080299bca8921b22d3a7aec1c3082e13bc9858ff297bb0dfc89845ad8bea16b23b0cbdd0ec23d72999c47d0cbd3d760ae8f5c9e473c8c0fd532f8c721c8a985c159016a07fa981c6390d652b4e978841722fe286c2078029068210ec56952f18c1613ac2f652dd8a5e183a96cc531219a13ea8b3c07722cd4b561bf856322610fae1f58388a59f11dc25952b787d2411a958c5370c1d4a9e1c7929f87d236ea94ed0af100d47fe02e81fe9c7b18ec3a68e3c95d747fc8024ab19562385c5755295827e07ea55fd011157d4a3e29c85f30c352bde7a48af6a1fb43f4478527b8be6176293cc5f3264549b602b82c6a49f1d7c38c8580a48f0a2c33452378b8e3142919c025016a12447d351f796e617045a55159852a0dfc3a483be97ab45645ea51e7a3ce2ba458a85c115e9479e8f38df30b8e2b628f3cadf0b8a2bb28acc5c7178943b65a785c516853ec633a93569c4b024c04c80d701ca4bc261ecc3d1c4a3ec48764c3d987a47dc8ac4c3d987a315c2df8bfaa3ab12ac345517f812a00bc50d4ab38b862aca8b0c11b2129456661285b718f943b662285bb1809436e2e7932aa17b14bc298910c95672acc3af509b8c761b343594ab38e921d1c55950138d4a2b8a7facadf0d4a2c4a7f9c39b073a00e27e7c095012607fa7d7c64704d52cd63a4874716693e9e7d3850a9f1b03c43074e4d829242c41174e0985624202661c75b055219043444a018e8e28023b0c72f0b121d82658c13f1de132ae3468689195314d42554c858e7a4cfa630c1ad0bb9316e24692ea97bb173c5ee430b86a60c2a569cad301e52fae11281fa958f2b1c1794b1186a6491a384c3530e112be63208666946f44945c04a15942a1a7c3528c28942b330c3518c3492e3016405d40eb891a198a015c02b246e25c407584dd162228dc075802b12e22854991843715f232346528cc519922e042b18b1f8e9e3f7257ccb1f15f232143af4b1f963e32aa5eec15d0b2d28de4b88a3696ab173c93d4b19827e173c92f4af98b7a171c6074af3955643645c04af186c60b0a075c971005628540754a9d84de2a7250ad01309f611e450a497180561cfc2b6928e81d700ac91b80ea918f1cc48f04239856e1a2a075c239118e2c540758b0b09ba401c58048c781d608e401588c70e7e4cfc2ef8a3709ba4c8c21b897114aa2a9c6578bef19822dec114863b0d6e112c17e912495a32db4545d0d9153d1c5e3ad864d0e7108e638b80eb0056137411c8a3712e22be250dc40f06820bca4ecd011155d1c5e01588c701d6276401580eb0e2e1cfc99f85df146e2b4211cc73f0bbe08e238bc71701d6276626e8971a1561b2c578471781d600ac39f85df0e2d237e26a84cf09863fd238bc02b09ba08e451b9323129e25c436586b10e2e18ec46f8c2692e31dd43a1907d17ba1d7a4a7cca90d3a307a11cc5530c5e25c411c40eb805603ac463c73f264d21ee09f930c81d700ac2b685eb09d613bc4a7887b1f5a0264463895501d5231e24692eb13b213745458a1b118e2962545c48d25d6231c5f84a1b891a15b42ca8a8b027e17ac0d684dd1c9a4bac65a88c78c76231c35849fd8c8e09ec332494f90f600ac4fe89d9091a4bac4a78a190d3a286a4a7c09909d612342b68595027e17ac0e381ad03ca026c2868557252a1bb449080f281d7071c20a80eb129d27f6015856d091a165409f858f0b6627f44ffd3a50ebd27f6015848d25d615b42ca813f13b217ac0d689fd15162bcc72689f90d3a27fa579cb0f0d3a2b7a545c5530c5e426c28649fd805615b42f584eb09de071c7d68099082a382445a894e91a3191c13e866490f72a2c43d84dd26464a5466086cb249d21ee468802b10f62bcc01589d90ada17ac26e886515a227f490a86950b660b3c2c7847d091e4aec7c6826d0f0e0e6c151864d04d52b465138ad10b66171c7f9862b14952bce5798b19151713745454b19979a1a749918bea95e7137454592370ada17ac0d68af3027e16442d9875f20221d14991843716e9))))) (q (q (q (ReplayFast.packedGroup 6 0x3a7e16783011d3d511e2eb8f2c93670cb44d9544585da0b7c1be50d18422025408d90d0a88708440e55141821245023c0c467009e1e0284ec0692139510608483570a8e209c3fc543f807e04940eb80ff036a4fa403e543d841e16749e2543b8a3e4d4aa1cc5130b424d4aa1bc7b9215e052a8a3c11700e2088c8a3433f812e0cfc07954358a3211a424f5433824a08140da426985ea0bc413486c0a86304cc6de47ad807e1eb2228c4510ed545f6107917ca85f119425b857f090150b632186c2a857422c38854298dc21c3aa13c6e10d85509614982c6a847192449952318e5e1dc491845678246159c2d850d78a42095c86b54218362440aa0fc3ef035150762d4884aa8370e1c1df54198dc2490aa0bc36f0e1d251e00e89469d13106c74445f9808a17e26f1c32f1bc5505605c850aa3ef10848fb48a184462282023c0fb008d374e07c8dd2a7a3104c9e850cb80d6432a86bc67521ae019a8fac20727893796266804300f9212e6f284c12092212c00b800523e9504e02a907e86bb0db41ae80f2a2db1d448b65411850a4eca93bc41f24ed503e20f876aa81b16cc319540b84a25002a04c24d247d501e2e68590a47f1bac91f540589d617a2a01c33d25955006218842f01e5345e2e68d16a7ff180c3174ed78c823b5a63ccc791802171c62953fd8d86369434853fb8126026428553f9812a02642f753839bb64e0a9fbc17707a54fd62c388bca7e70d8c3748712a7e31cbc398813ca48f124492353ef8eb60aa465553ed8c8a122c33153cba7962f6a249c493248d4fae0ce819b05914fa63e2878aa7cf1a0439c53e5883a092410053e3832e065416550ed8eb61a325ead0ed17a94f861cc9098a7bf08540fc53dd82ba090c2e6862d03f2178c2c853cb97a616dc5f04fbd871a4a627dbc6e527b21c427d9c6e50d853e0e2af8b009f03122c2b785949eff1b7c3614f7d812a025c2074e9f9d3e3e0417f8f7c90a33ecc4288f789d633ef47e682ff1d753abe04c93ca9d433a847db8eb106023e0a750cea105fa0c0c7574ea19d420bfc7bf534583824d129edc33705e94f6619b833d0d854f5e19b82f0a7ab018c3314dd78092375a9e9c25f05ed4f461c783b2860b0b5418253cf843642629e6c2d524514f2e2368038a7774eec5c885c517394eee2e193baa78b048c0b953b5a76a2982876d0ed0b8e4f129e4c1e903da06aa9c6c5a927192ade0748ab718994f1e0de85eaa78b2cf45a185c316954f0e3ad83970e714f0619c8688a77f00fc03e4de99bd206829dec38125c14eee2e38b8aa7730f4c9dbc1370e714ed656482d5164d4eb625f84d91c5d0ec6332873507614ea60a98038a74f29f42e18a76a73f0e441c98038872f0e5c9cf45c1950a2a8c2e08a8ea74b08840d4539f873200e277ac06d1de94e76807803902aa16429ccc20103fe08dc84c5395817214228fbc15b07712f568fb8b58960f2c1c5e98bdb0b822fa2583cbd50b8a170c5e547a380de1e8a097c12f02621ce211fc23f160d4e3e0fe819103fd4e2e3218e9aa70b48ec07980ad17514d162ba85eaa54f0b9c21180b9050a0c92543c437150d45fe57f85bf15cd1c2629c870889d3142490584e920812a1e8bf8309082e4c4c9538a87268a17142dc8b3f21b22b6a9a2c6a3268a2b62543ca870b8a16e453c4a87950e16fc53b4c3b987617142dc8c06987730ec2df8bf8a2ff0c249c2841722fe4e1e395876aa2ff0df49c38955082e45fc21d8439219d4e1e55e837ca70b2ddc1844abd8b662af29bfd28d03f54df634a869f16414dde34f8a82a6b3070c2f74beb8e0a1e12569caa904de2c8a55ec2430c652a4631586330c0e48ea535c46b095d260e59486a115d123a634b8cca86132bdc9ac83088d1f090c2f9862e86130c24953843711d21a3c535901114a22af2347c437254e2b4c4c18beb2022236423f868f155d260e4c18a90a52b18e470b48e9886e0c249bb8ad3082e45fc21d837d20224cfc21c88e90e4a4a528f8d32323e210e490b51f1a6461b9c3038713087247c29bbc30906fa4d7c34f8308a6e7196c1d8536f81fe01f29afca3f0ebd0c2618493598e564cfa898c63922614d3e3019230a68b436459e5343955a09bc59453339026207a94ac55320e6181c0798f45815e3d12839d2410ee90c26999830895a318e418e4309a52a2b447a78309151e236423f8a84861303a41be841722fe09bc18481ad0376176c2ee85f309ba10e48398955219d41ce31781e90a110c261be841722fe286c2079073087210ec01482cf254a433c184860701361dd4298850895a34a545699343086e2b429a1c37d266f174499553338e4a4cfa94ad295254e3d3c57a88d908fe2ba27a7c4171e9d03a62b080e8a52b2b4c20b92a71e9e2c2a867c5550a9a03ca7aec5b3202121b6325886c9c2f1d2418e47178e2e00e26f9d00f18fb121c2ca4a6ba02229aa63ac8270fa92fae91e901114cd2a4691e8a90975b16f42e18a8696bb0f7c1644b4d84de0ea41d1813f0e3e4ccc2ca437d86fa2bde39f933e8cb709e4143803887170fbc4cd437d86fa321432d838b189e3d2463a4af38e8e1d245af465b871632141be865b086e170c80889c9a47a2d7a32dc65b086e2d4232dcbad20210ede1df8445052a4dba1c5c37d26c6321462f842b190a4d8c1c58b1d195e2a9c66283b7193e) (ReplayFast.packedGroup 6 0xd2c6e48d829b0b038c07084409b070e242228938912b1ac444a8d851b0637346c6936301c600bc156890111ba22ac8468093012e02541628957033e064c0cc8ea103f2130c4468ded9e363a426e6c093012e37326c2c6b1112a360c6c680e3005e0ab4163826d26c637dc4804d8381c6038404984411bfa36ca44ac6b11b0637e46e88d851b6610ac49c889507120ac46bf4d858c820acc3324d838d6219043ab86870d1a1b9c6e88d8305720e244f68ee71155360e35880e301c2110c32087570d0e1b9c6e884411b1a38147044d7f8126025c6c18ded1afe0bf46c24ded85fe0c046f64e098126025c48088dd13da22ac1a98e0f1b0a0c048924e058c821d4c3468e09276537e632087570d1937de89288dc9ba3024c04b931090a33e5c3388fd48d6321443584dcd882a0c8a6e4c42b06ce02726d9c0e301c236ca428c851139a53744ee89570d4227b4373868b056e1c3a6d9c09d08812146995819f071120ce72f865d1cd11b7615988508d631b7435888332702537a419d38113b91b763588dd101c600bc1568099012e20cc6d98dfb1c0a3734706851908d219b419986dd1382274442191c921c2275435084a0906720cc6d9c67126c62772419c02d01c2038c01782ad106605e46d9483381c600bc15688330ee6382a419c0951b92082c04c8e0508d214642d485d70bfe20cc6f5c81309c137366fd86af1c19371e0ec822e9b2b163424a4d93812e3842358ce430d620e244f38099012e38447188d930d5e38e26c9c6b1013238c404a8dcf07121dcc3b28e371349363604b809508264972358c3f30d6135ee6df913d1bb11ac67218dd1139a279c31c8d8d0d961b9c4f686a10d62390c4f38d8d0ee61d944d2866b0126146423484a1100e20343cb90ad1b2a4ec46bd85d71b26382c15882b51bee011c7144d7b812602546e48d7b05620ad46e380471b99365604c8097012a372c70d85d71c95363604980970d160ac415a8321115636346ca86af1b07360c6f583031c1d36566ca8e2b060637e26c6c0990126025c6c68e9f1c29390e3ab864929093746a6d93631ba21d5c3b98e429ba302546e880991c91392e2f689a49c87025c70980991c86392c34386af0c92279aa6dd4db26c6537e4e694dd8d2e255a724c5ed1c922692a6dc9dd07e638baa6cd26723c61422a6bc037006a0e7aa6ac28123ed169624685a52495534e01a857328af17bca2b85e88c0313ac30085e8a9a3025c04c919c84fb191c13e924aa99f107c140831ea20b0c443ee4845a20a2112a66c4ed0d814df69be8b170d322c6aa65c5e520755326040913fa27e50d2a63c2490c5953163cb85aaa98720143fe54c18e7a1cec3a08b1d02862952a5fc1031bc952f601884b2a9771cec39f8741180a2ba4a5cc143145d52de11d82230c5952d6526814318ad525e2ac9496a9671cec39f8c3c974f1d0439d873f23ce1cf42e0826f174e317aa58c057226552be39e873f226552b639e873b0e7e317c63486a1180952ae39e873b0e7e52a662f8c690d263192a53c26d21e1528e39e873f2946529634c869f18b1528e39e873f29433174a4fc69518c5527604c8508988329643498a5c8dd304fc39d873f0e8231045808c4502861ba4520521786921a224c7c3630dda1c3a374c73b131e1cf464189930b661c9c392873f187a304c12186970d4218b431994711912323c10e9217054e1ba43444c418b661cf439d873f0e8231042e28c3d18162b6c34f814318222884121949b8aa618ca620c73d0e7e30fc34f86951886310439f895d12b22ac2a4cd4030e19525e1268632a85f0134a1754958c921b0aa3dc70d28f61c3aa49c6490dde1b0aa48c6cb2605523e0568326a91b1cfc810548b85aa40122f0c4790bc213eaa44c5e10c1d521e37786490eae1a22442c5ef110a17a2a42c6ef0d0d37f61428dfca90712342c754038a6e500aa40c4f31b1d51fe199833106563e5a1aac355221d51f634f8a4ea8f746fc88654798b9a165a726c123040e39329a5c46709c64d2c241546f8b8623627bfc0610b1d3c5e3248f7e9d0b51bc78b8e84a8ef04b409885eaa3bb0f5c8ee54758aa61412a39c6df23f551c63b481faa8df07747424e8183ba075c740546d8e821ce278cc671289d3b7e83782f327a2490c1494d978a42365a768c0f700f93a4e1a182f89a33149c2584cf387ba0aa41624cf199e634640ee8cf099e7076c0eb8cf29d0f3a1c0ed81d71d253a1e74381dd1e313a467488e6a9d9b39c476881d91dbd3a4676d81d91d993a1674881d71d093c5e0ed8f16a8d72734455826f11b946a607c81dd0b5646a411a5469824e05caa33c1270369519620e81fca8c74b7c1785461843610348f64e378bae38da724ce490bae390a03dc44300f5517e2ea81cca2274b7c8374355a2260d52a2ec5a10b91516e2348519094151663af87490e8e2cfaa2bc21d039551562e686329d07023c0468e82a8a71f143e75451866211628c5c1072315513e90884a12373004c00c90a6a07f12f48dc497ba07e1b6222cc97b08b115963dd877d0aca4f12a26c4f30bdd512e30185eaa1df0d1c2a050838dce1a1a813c5110a8d1d561f4902687b70f6c3aa9080a04f0a244fe90270cca0ed42388061029e00e27dec7411f791b8e7fe86e30d8128ee2ab90ee946728ec51943d587aa420aa24c0631d5d)) (q (ReplayFast.packedGroup 6 0xb443ae809300624c1c2848291187a221c43c869d076e24f2443c7330e5e420a43cc3b712dd21ae16888c310f24c1c44792ed10d626644a1869d133a221c9d9486b90d60b42447c2d11b0a21ca443c26d201921e6168885f933e1a944a1438b87160b4442f8873933221ae351894290bf0e2c46182d110be4ca4049809503f221cc3bd85cd132a3bf44be485f812602540fc8873110e258a42dc69d12850e2e049809503f20b4479288790716534442f885b117a234c76a886b10df16e445f486b8132024c97f88c510d622cc78985390a1121ae987888f05aa10ac457485f812602540fc82d110be226c43f90591e4a21ac2dc886e91370b44792889b12de1a7449e489b9e4a221e0a18dc890bf0b449d9826d012602540fc8f251bee37240a18e8507be4494475438b812602540fc8f2505a2217c792887905a2221c1c5814311350e2e16888c90d2a233c1c5889d11650e2e00f802f261e0e2c1ba829319e635fa44ecf25117a4bfc99188c50be6170c7c5488785a2221c79288bd1a4622fa443cf2505a2221c44dc96b0d4624f2443cd232336261243ccf25012602540fc82d111363744443869f119221e40a192ff13564a044c24887812602540fc88d7113a221a44dcf25012602540fc889b11ae221c4ba889d82864bfc4db92811319226ea688f25012602540fc82d101ca038c34c889b0dfa21fc4e8896f119e3b546c986af02863b4a44dcf2505a21a94049809503f225cc6fb889b113a37e4482892902864c3421b88e29bf310ac483489d915e10ac459489b8c823a6c1688f251dce226c7a4889c9bef3c9442fc85f10d525ce16886a5012602540fc88670c823b546fb83811daa53447928e9b1bf20b5476e89729bf33c9476e889a9bef53444698e9b05aa223a6e8c2d112ea1a7c4b5485f9e9221ba1eac3d510bd3736049809725f11dee3bd8ecc9b27026404980951d2e364c78e81dd1d1537261d2872107020dfc1d4826d0cd211f42c28909086e23aa6c9c0990126025474b8ece9b0b12349fd4911827e105c1d283810752245c864891096bb27fc1684a3785a2235c35288b89237024c04b91c0912b007c017889492230b44488869f123523de16886a30d2a253244ac36b0525214e2fa861a9077465c97546dd8e661b1a1edc2d526050ede93893fa875b0dac38742d185a20394183c03109550b46168885307b60c1c36e8852860f0b44429883b07b62774a6f83b705a220ec429844307b622544de8d8d123e0f5c1c69277115601e407080d7012e1954a68828913ce0b348f282d5069637e44468253060e1bfc11483ad098e3d6244ac83b10a64c1c6fc485385a2217c42983eb1271217e6c688f690a7038c1688d8d01c2456a41dc2d107d620ea428c099012e4d1a41dc3b700f20b4441d8d8d0126025c97c8db29077363448f83d7071a0aa493b90ed05960b244558649069609b418289e685a34d8c42982d10dbb10b449c42d38c761b3416a86b285a3214c9b188dd0126025c16882d31bee0dac6e8891e85a7214c1db8079003e00bc169875b05524d741498b5c85a70edc9b188ab05a21bfc429809713ba214432a94d105a620ec4f3834b086e247c16a86dd060e1c2c1d684c709b23f0a428d36305a2007c01789cd28d60a4c42f93631156214c04b8437123e0b547bd866d260520ee9b188ab0886214c32a873d29a2279c169834b056a20ec16a891f1bf6225241dc2d10dfe0edc04b8307075a131c7dd43ad807a1aac768883b0f250b4e9b189dd29a2279c31d82d110a610dc48f82d5146e1c3a168c44310a60edc9b1806900f2039407180d70132024c04b809513da3614455837b06a6364c4ee8693139a53444f386fd0d9a3f5c7ea8fb91e823acc428851908d20b4416980f7007a0eb41e68f049b27007c017875b05524d74a124d85a6c6214c6fb891f11ba024c04b844521e20d2c136832090a74d8c42989391b0a27b446e89010126025c6c9844506a622ac84683209b27422c49c4d85a6c623746c28d93123e24041b588ab20160b544f394d121b227326c9cd8506d637226c2d3631b9a214c6c284151272026404b91c91b253746a5383209b9b214c07180e11b0611046e4d363012e026442991c91272364e98389bd06fa41f4446485387de214c22b8d7f1b0610ac04e4d838126025c191485390a635fe20d841101392ad61f7841d0482214e6e484608d63131c42943b7876e4e043584895872a3df236ecd830cde19b47c846b18d622ad46e88895076e534404b89e713ba22ac36e8d7f123e0b541ef8dcc9aff10dc1db46dd8d622ad46e888ab29a2279c1db8437123e0b5436e8d7f0562364a36ec093012e0ae436e4d839f8e19c47c94ab5956a1ac41db9381112a37e41b588ab13ba53444f38097055e0af46c182d5086e247a55ac6b1076e4e0444a8df90cca19a439993f9156a26926fdd33f1bf52ad623e9307091a26f44ab8ab512f137ee21b84249bf34e044ee89ed0d36255a6fbc097012a0e548294dcd9f1e19c47dd4895876e40dc35843b78d6222541db93b3055e37e21dbcdcd076e36ca6c1ce130ce237ea1dbd363112a37dc6c68dfd0576360c48089dd11ba24e43a6837f076d37f644a8d8301c600bc156838913ba37fc3388e2e9bef372444a4dcd8d62038c0708093012e02547448e9b0e6a414c2204d838582) (q (ReplayFast.packedGroup 6 0x399489b8e629c1733bc6fe8e6f07960f447028e6b0a422654704c3491ce9381623b82909bfb145428b8dfb92de39ca6fcc3c5035537de23982909bc744ac94d43c79cce0f1c72c4dd1840e062472c4dcd9cb237260c48e709b8328dc7328109008201f43c4880512ea39d429b85311ce639b4a1a85a90b3639640c28e709b4f044c95c8d77146e01046b94d938082481a6bfc1791cb122068de8880932b147c4ca8e729ae7040c03e4d438332399a6a0ce6519e70b047334b5d82121c1c2a54a37898212f46bb819b1ce1278617e835693ab0f1c73346d78cda11a43578dc1223e20542d4859b21c239647389293098e06246bb45e18a5e1782204c3c31ccd0c4e20480df06260d04186892b06f61ab437a86ff0dae39d24b2c08f12c9274673192891cb526664db8998938f006403349c19ce2067c73349b782120cd42608d96936313f473449ab80e2045c4cfc2d12379265628c85131cda39bc04c9146930b179482d42f5818219bc9d887e70ff60bd435686af1cda261482d42f58e0619bc19686d680231c0c337832d132a023c04680111cc6396c82b829d081a0d0417d87e705ea1fec35686d8932b0cb403690a70f4e4dd484f825504b620d472f82fb1cc61b64189928720de1ab42048a1a930b080c4c28539133a4ae472e8205041226524cec52d00ee19bc9528e6304b64ec482b90bf05fa1e2472f84fd1cd247f44cccd77131b0afc73349858cde03441018e6f001239ac03b852d131a26149528e6327621f9c4139140932b39cc2f28e5a931b11cc296870309f61ab42a391a1106a20924c2ce6f001239ac296807706961c0c1968295130a396c102820b1cba396408981830595261633780d10bca39cc10782091cb23974099898525a2398c9d887e70ff61b6a4c2c0dd05a208fa47ac003002223d203fc0910a2201fa4c0c5111087410c73646a9810635da2fbc417040100264c08de30cda12fc19787050a2600242fb84a080131c14197866d097e144c00484a50bef203441a86da80131c14197866d0a26002442186da8013006400480130e0a0cbc084898106ae0bec33684bf0a2601bc3c687e1107201f414e86a91aee39841598e5f05fa398c42086ad1b4e1fec41e87a9103a152c11385f70b7a18724c0c66d065e1c1428987f1107a1b6a4bace65065e04242608d971cc225d44bec2b11ccd25d6732866d09821c1428981091cbe010403e8de10f221e4c41788270d523bf42a549739cce061c0c58d77098a39c24b7c7731ce925ae4b581831cb925ae102928d1cb5259e0c38e6692c719d42328521094d257612c82fd04e643d416b4951884602b4100492981e648fc8f085290e21245e1bb8715022e0b32488c36b299d24367428ec892131504166490781fe08b2482cbdb143a050c56b48f7820645bc81348eb8a26186425e854a91cf181c8f041f383e6235a471c0f725dd235e02c816a91a7409c357881f1026138a467c06102d5225644a83249193082c82490c30fa605cc8ef81b49187040c26b916f0a9522fe45f866f0ce235ca45fcd430cda3502459d1010a8d226e02e94ae913312fc26c8ce2911f11b424a483b802e127a26fc21b20a5116609c81ca884f196c1da438b89963ffa1c2c03709290b46213838505a20e2c26f8459129225348368d851279137e983842687170b4434e8427070a53441c585d5012600c46c2930708b226c44b785c711b211f47d344598c821b9c991875710761a1a1c2c01f005e226c45f829305a20e2c213888f0d461a5404c80971166226445c8f1721b209bc4a888e707460ea495d83df05520e0c1c2804d1eea3de47c2833109be116245fcd8d05a2226c44786a3084e03940188097116622644838f1712a20b54981900b0d96239c15491d491370b4444786a31136373445c487982ce21e244dc2d1084e223c34a8093012e0dac6c18321082a09b438786e721e2245a447c2d1129628044c24427884e226c44748878286466a43fcee12765217e15482ca884f5344168842713c21a944a84427884e254c6c2897507160b4434e85c513aa23643208cb6884f221c6c2838b05a21a9434c88c310be21fc4838d8d084e28dc55a88bf129921fe16886a50d32232413682d5060a1c0c359871f25c1217e16886a5110e230c34c80e301ae0dec492835310fe217c182826d11934ecc4a648c385a21a9444c487f85a20e2c51b844b044a1a643528d850126025443f81f9122207f243fd4d101ca038c04c802d003e025c0b588bf0dfa25bc43f81431dc922fe32088670cc624f423e8fd0917b06c49e6488785a2221c4a9869928222532443c2d10d3a1a94a0889d490f310847e7487382b63f3a437c3d9249921ae0ca82cc90bf3634483485b85aa26221c5c2d110b621e4439887907160b444a1869d1dae267242dc2d110be4bfc712438b8132024c016801f012a0e2c09f888710b605ac43581fd0bde105c399887905a222fc43790fb121216e4486486f90de22f245fc2d116ba235c9fa869f08fa198c46448b385a223dc4a5869d1381216e1688f2510e63c941c5813f11863bc479282d12766216c4ce438b8716221e443886a915f026404b86c6913b22742dc85c3130122764ae85bd12cd226e16886a30d4a271a447c2d112a61a7c4a5488790f2025404c85ed012640cc2844879812a02642f7855d1e4a) (ReplayFast.packedGroup 6 0x39b4356830d081a396c1fa80d3024200d42eb8dd90f96206c2738469195239aa186ce61065a39941de802d065203247098d77004e375472e80f31c1a39bc1988e63066a39d406980c3006a00cc67782f920de0db422083990ee61aec3778e73026e4d2472c941d1cd5032673083351cea14c473685351cd611a429b8e73004e383473783311cc60cb473280d3019e03340648329024200cc37a82f305f20c341fa840d1cbe396c12b85d71bb21f1c3e5877d106e01042fd8d770c2e2572706c3351cea0ef42958e0c8d771dbc35d87389ba31dd439686c09b9b083c1048e591aff384472e49c1841238da3fdc66f066a0a743f387fb1d2d00a601983bd1afe19ac01482a31cc100a6014897d04aa00bc1de83351382023c0488e631cda0cdc12f852d1cbe384c6bb829d217e1e2488749c1866a145c4be8255214d00a60178029041e081c7398e5d0a66375240cc0410fc70abc72f47df8a221512259c32d1a8639740828535040e01b43ef866b0966499c8cf846308d639b47398e6925ae1ff440c47df865a041412b829d0fbe42b43eb87e31ce6145499d809110851f8e29a9197095639a42318818830f398412b8e6b00ce1f8c3f390ad2092203c6e881871ce6166c2d48dcc830f061c73789c112fa3984735825700ce1f9c4138d431cba1c044754dd18a420cd433a806d1a86397425384a50026005c74f8e73030e39bc4be84bd0f4e37447384e9f88be39640c484c31ce133ce19e90f293571b2c24b868a867f023c17e909e830f350419f8529022e061c73886232112156a19fc0710a52045c1de82d1030e39c4311923f0ab5061e2948e9f1cd6130c67989ab1cd639d43368e6500e2045c1de82d101e60ca40c3833f05660a9c73183211cbe0bf454041879cd639d433685211a86397473281051cc22634a2782c5040e061c72c496792ce396274fd19508d611cc285497d8206041c4be495d9a863972440c4b5236d0ef64408e65077a33cc6bb4881910239841de8d77131a397c12b834b058a350c72e8105065a01b410180ef01b6067c0c38e711cb23b9410d82231cb639cc046859d21ca257474f851b053a39ac778ce6d0cd6499a772c8811cc20cb407787e1053a19ac3388ed5896239aa1dec3bd01fe085472e4ec98e16156a1decec91cd6131c1de90b501053b268218e6d044639cc0778ec921ee389a764c8811cc201b410187890f6e1f0c96b8331043e086c7648e591cb64a842eb900b03713a7e28f82231ce536be082810112fb39746a18d7691033b543db897d0406087c10d83bd1cb24a847358e9f02e639d44408dae877b080c10f821b0446396495083bd1ce53b563c48ecd1d4203bc08091fd010639a42638ed3a30639aa4bec97d1cbe3a843fc8d7700820eec08091390f121edc764c21f04363b2472c4ecf8b52129274fc2151d3e3972766c7f91aed3a867598e649d3f1fe41118e730a46086c72d808d040603bc6bb80ff1d423a7a764d0c11cb53ace15a8e669d3f4e3474f8e6a9d4303bc06d80e706660cbc7318e65262e087c15a81a09d3f023488580431c4f460c734499da14e1e0e41f80071c4d0bd603b82d101e64a9419483450676398c7308e65011e096c3c1829d02024d5c3f382f50ff613648d08e6f0d5e26747364e97866a143c36d488184ca398c12e8e5f005e00a474b868306ae22047354e97806e4d247448e6a90970ccc73a832b1cca0d5c4254dfd898e034c061832900ea0b442348dfd0cd6402415685411cc600cc72f832b0082399403e8789100a127c7488e590b52212c8de8e729d23087c0bc4dfd8186481c0208e309bc316840b88e71040e067472e49998232453a419c51108ce138a417c2b7001239923fcc2b91ccd1e4626984b308d639a23c1c2d10ce219bc73591691ce91a9e382810906520d141a08e611cc6266472f93b120aa2782340c7051eed0d5e04786831cd601bc07a80df01b6037406b86811aee045c0898e131cde397473285130e0e0cac17e909f06ae1fe44138dd111d639c2340c25904da1a0c735866b01ea0104263807d240e1e243c587911cda1a043c187f71cca0cac17e827506ae20cc38384fd1cdd1a0608e8e6f0d02144c28b8e6b0d0639d2340c1191cba047473780f501b60104335808f19de1a9c7358de1105e0ccc73a867b0d0237f472c8e898b523a163b98e729bfb0f340bc8135276d20be03490c7107e39641028e5b079a4a32353c11d1cde037c02084d91ae619ac13687890f2242fc4178dfd1cc21a0c73a84d90e021a9c8c188329bfb0964198829c909704747378e85022a35dc08e8e6f023239746fe8e6101be0374677884b1cd63a2415683c9079e4b3a425c1191cba04546bb8207011e01a408e8e6f01ea130442585a923d639cc3c4883f066625ba744c03701be12ca742c5110a2639b49338e6a9bfb023c1988dfd218d0d5619582fd06aa457416b4e4b8b5235fa6e0c20f0412396472e81811b8235da724c805081240548048e6b0cd6131c2524e378a2a40a2718ce670562397a715c6ad05f1257603887df0fc6439c3c1904902e6001409392a11cce025415f821b254a397c0798e63067625747324e29931a397a70dc017003205cc3de829c9c2b202c4069049215a05cc00a829c9c2701c408a80f29c17382c7078df91c23060c7334e0f8316399a706c32d0662)))) (q (q (ReplayFast.packedGroup 6 0x3d44be80f31cde14a42928e731bbe39b206ac3131cd601b472c8121004e00b401983bd06ae035407a897d1b5e39bc7328339226a33cc8a482ad0a4a39d473983bb1cda19b46ef40d586ae19e40368e59041602341898e6b0192035473a8e67057235dc33691168cfb14a4311860e81ab02340368e590416032403583570cf20354824812100660d1c15683bb02e119e61898e6b0066148473a834708120ab21abc1ad00da0c4c33c83571cde06b41a2867d00da3964105808d062639ac03580c9004e00b41de852b01e619ec3c4883f12bb147c7424357835a0d1433e866b00da3964105808d062639ac03580c90a260d5c3d48e75101e12fc3bfcecf1d0919f6189806d0d0a19e69f889f50d0e1ccc09e431380da396403580c919de19f4335877f062639843418e750cf2396c046820b12ba1e9c41a8eb31cca1c0c36d495d8cfa0c4c73082a7004e00b41de80f512fa03cc2938e6e8cf304e409d8330862701b472c80350626083c8ca8e72862700d4016806d1cb219e4064867d0cd61dfc49583bb077a399c4ae8e6508a611044268e6f12fa01ac4b28e632512396c04690a70f4e095c41a8e5f062612aa4aec035195236bc3bf80111ce924ae19d83411cca398c6d789648fe31fe4730477f806a143c255477d804e00b48df46d792fa151a33ec035095d19e68d785331ce601b472c850f041e149c737897d024203242968e6d0122432a17ac2f51ce90fde7598e6080db01b4704806d07ee19de19d8e6487ef01b41fb83451cc1168e6d7867526ea38a21fbc0350cfa0fdc6d7801087ef01b407880dd0266396c0648027005a0304068820d040a39cc72e91bd1a860d1473a8d771cc20c3473584c71b2d0c361de82f480db00d41fb806d095639aa036c06d1cea00b401383bd07ee03cc07a830d1cc204cc72d80c90cea148433b8e5d040a168a33bc0f51a864ae4339ca371b2e35da2d1c973289d01b60168027077a0fdc07980f5061a398403681331cb6023409b81350192048401a803319de1dbc3b987391ce608342728e6d0a364b5c2eb80d50f4e1ea43f890c3215a206c6ec83f50b460be47318965214619ac1dd86fd08821bfc221836506b239922d1c6ad0c921b5a272c6b90ef90fde1868e610cf21394731825b0a1e04cc72d808d01920fdc73585330a6a39cc73a820d0cde429a1fbc92b1cde0c34730867909ca398c12d850f00da04cc72d808d019204843bf8e750a6e14c47398e6d041a12fc06a90e5214e430c87086730cee3764a1a83f70b451dfe12d850f0266396c06480670cea1f9c4b2880f041a1dfc73984690a5e39b2495c67909ca398c28780df061a39840998e5b019200b429391b10a5239ac73a8e730cea08344b24679861a39840998e5b026e25f43428e6f1cea149c29485251cd639cc2f88e6d0cea175c33c8d7701fe39740c28e710b3626ac63746799cea350c72e81051cca25f47378527057a061c72f44e589ca399c1e2896a89cb143c1868e6100da04cc72d808d019203543d390e50f52430c85690e1103619e473a84e50a5a14947358e6f0cea271c3bfc50f0942211c25e8dc91aed13960998e5b011a0324287830d1cc201b406a90c30f52206c33c8e7521ca438409080331cda139417c83f51bb239cc2998e6b0cea11a44b984a089cb39b4287808d019201b43d4881b0d5a13942eb8e730a6639ac23484e289cb143c27246798a1e048401985350a6e14c47358e731cda175c6ec84690cf11b5e27384690dad1df62f584fa8daf4d2473546bb8d721db439c4685804e00b41de80f512fa03cc2958e6e8cfb145c2908e6f052239aa186c9d506190d5e290882f1aee1304336877e861b04dc09a803319de0ab41868e6b066319f43428738861b33bc09b813500660ab41b68e750cd604cc72d80c9092e0c343fc8d770d760cc41068e730a5e14a47368e6f06ae25d235dc521024200cc4be8e6f0a4a14a47368e7308d2175c26384a10dae201c73187c51026376433cc4e707ea38aa198ccef06da1fe46bb8e750a4219ac0469116861b33bc09b813500660ab41b68e75004e00b41de80f3061a35dc41781171cdd0c360168027077a03cc07a8cef026e04d401982ad06da39d4290866b0266396c04680c9222e00b401383bd01e608341028e731cba4ae4965897481930ca418683311cea00cc06486790dde0ab233dce6f022e35dc26380828cf3102406443579cd60ab4157866b0472397c6c98d7686630cc4064430d81920c3473a8331865e3a820bac67902e90c360648329024200cc186852b0a6a14dc2988e6f1cd639cc7368331055a0eec25f83571cb216a48be8679a09650d21abc03301920ca419883cd05590cc637c830d81920ca4013802d00660ef4079830d05f2398c1958e6506620d5c718433186ee1bf2186c02d0652009c0648035004200cc6778ff306620c341b6c67b27cd0cc601a83f501920ca40908033026e15d409d8e5909f6396c736830d0cd61a0c7358d7b1d090c3621b82ac8193030c1948121006a0084013802d00660ef47308335065a0cc473a8e651cc6383473780c91baa384c72e8d77061a0fd47f9840d0806396c1b682f312560dc472f87730dfa010473986170cf215d427d8e6d221e4fa46ec467981a633bc33c8e6b098237ba1b6ce61066a39d47428e610662398c19a8e750d7a) (q (ReplayFast.packedGroup 6 0x14b473a8e6d0b4609741328e5f0fd6398a2d1c52d1cda14cc73985351cea0ab41e78ecd06db13641b643cf841e0f1a1b6c06901220cbc287868086af465c26c8e6924ce010c7368eb31cca1c1c47b4313a17e20140338019252505be3218666827703fc6bf40d585a236bc732897d1cde0ef409c884d1cd603fc72e8e5901aa1684738819d1ccd035672c82d11b5e39944be8e6f077a04e44268e6b098e031406080c301aa39cc8a480751cc219c470d8e150941035672c82d11b5e39944be8e6f077a04e44268e6b098e031409d80d51d9e01d43388e608277131c405880f20921e4c22f8005010104e66d7867681ab0ef407a897d1cde0b446d78e6519e639d442680f31cd6149406484691cd90326263929280db082496b4027823a33ca009ccef006a0c4c73580d51cb604e409d80130a1e148428f85191cea39cc73685e50d7613ea009c0d51cb601b472c80c90242009c01683bd002639cc0b7836d0b4639d42ff853701e60d5c73792b922aa39746c58e6486af0db40098e7306ae05bc1e78e61062639ac0368e59019219cc72e82070cf119ce1898e6b079e398451b802d004e168c73a80131ce6500c7328d431aee19c44d945a386da004c739802701aa396c33d8e6522aa39bc1898e6b079e398433a835702de01b472c80c90b46081c72e8d430ce519ee1898e6b079e398433a80131ce60db41ab816f00da39640648027005a168c1038e5d1a86480c6bb89b71cdd0db60b783cf1cc20c4c73583491cea19d419d83411cca398c35393b11cde1f9c40792db12c60db20b7c0131ce605bc4be8daf1cde1df4732416f862639ac0368e590b4239c41e78e61002639cc06a8e5b0242009c016867b040e05bc72e8d430c4a1dcc6bb84a71cea39b433a84690d0a480c7378847101641246f08e668d0b189406e80f1207610bc0e08e1e8cf70f3c73083131cd619ec19d8341069239947318e75011e096c7d8467b8cf617fc3428e748cf70f3c730867b07760c4c7358671079e398406a8e5b00da396403580c9006625948538e6304ae103494392891cbe4b1417d84432142399233dc3131cd60f3c730867b0d7e39d42ff867101920f3c4f98e608d7f0f3c73083131cd6032433a89f30d0b0c4c73583cf1cc219d436580131ce6035472d8035011e02440f18e631cda14bc2f284fb0d7e380233dc3cf1cc2004c73980d51cb60c4c735803501e219ec04780911cc639b41a185e509f639d435f86751c02078a33dc3cf1cc201b472c806b019243943f0867b1cea0d0c8518e628cf70c4c73580c90cea0a7a1e7c345002639cc4b783cf0cf635dc1898e6b1d6625d233dc313105e39aa253c52f29950f3e0098e7306ae035472d83131cd601b472c806b0192009c01683bd1cde480c2948e5d01e6081c08b8d77079e168473886230c1e17947368091107e1e2433d43cf862639ac0368e590192048440487a3012212ec1b6c9b11cd90d5e013802d077a03d44be80f30a5239ba009c0d51cb617cc00983bb00661e0c7308345055a33bc09d813906da4c72009c7831cc20d140368e59041e0c4c73585a901aa396c09d8139019204840198cef22fa1f0440783570fe6023c04880131cc639b4253840d0cd638d415686bf079e1ce21abc3131cd61a1473a866d06ad1e0e3c18e5d0f4e39941898e6b12e639d433a806d1cb20324733899501fe25aa4cac20f0b52168a3c1c7a71cca0cec1898e6b12e639d433a806d1cb2083c2d480d51cb60324013878312fa39bc8688e6d1c2a36fa4b9c7a71cca01b472c820f062639ac2d480c902420cf434288090bff035472d80350066023c0488e630bfe39b24b5c2c11aed24ae35e8e928f5319d42d147a79b5e1e0e0368e59041e0c4c73585a9019219e633885a28bff14c435e82f9039213ea2d1d2112372129a06ac0d50b4639d40368e59011a0c4c73580c9004e00b41de833d0d0a17fc079811d1cde144c9c68e848bff168c73a806d1cb2082c04683131cd601ac064850f0a6214dc29587a91cda39cc737880f0bfd03562d18e7500da3964105808d062639ac03580c91cca36bc3d387a9101e035429885370a5639b47398e6f0bff11a42d484bf093d03567328daf00da396410580c9011a01ac3d387a9106e1e8487387831cce0eec33c85a31cea1dcc739892b1cc60354730825b062639ac0368e590b52082c0648035077a33bc2ff85d50bae39b427d86ad05ba0fd4220844d889a1daa495c3131cd601b472c85a31cea39943b98e730b5236bc10580c9011a01ac3d387a9106e00d42ff85d50bae39b435e84fa8f4f168c73a831312ba39aa3c1ce650cf2035473083131cd601b472c8027005a0ef43c1850f0a26265407992b91aee212472e47839cca36bc2d18e7500da3964105808d062639ac06481211d121fca33cce090b470354730806d1cb2082c1898e6b019219d4290892b062639ac06a8e610cea01b472c8121004e00b41de86790b4603d44be8daf01e639bc73285290a4a399c7398e6d08a645cc6bd45a3862639ac29080d51cc201b472c820b011a01ac06487a7215a25ac73285a300ce1e0c6bb496b80da396406a8e611cce0c4c735852104160324046806b0f4e42b433a82bb26a2397a33cc3131cd6148406a8e610cea01b472c820b011a03241dd89f306af0c4c735806d1cb20484013802d077a) (ReplayFast.packedGroup 6 0x4ae40088d7712ea25ba0b8c009257200a472c820f1ce6082c72d80111aee33bc1ab920506610356004803b05361e243f480291cb2082c72d80071cc204ec09c8e6501ea03740088d7700260ef40b88e6301aa38c20b8d2d1048a4a2206ac25906a900ee0038e61027604e473280291cb2002407a80111aee01a4862803b000a010c02090cb1cd2397c1dd80d4827700a472c800901ea03740088d7700260ef4677808f011a031c001800f1cc6396c89c8265081a4b443c492870f6e05c44a884512321001e0148e59001203d40088d7700d204ec22180070f121e3c0ba87d31cba081c483883f011a0792003c00901ea00446bb91390536000c003417588aa399a09dc13b1cca00a472c8009002235dc0ba8007041e081c7398e5d25720a6c3c9882705ea39ac4db896e85eb00240148e59040e397495c82f50e0e1b5a17ac009005239641038e5d2572083c73980111aee13348cb8e68853700240148e59040e397495c820f1ce603d40088d771bca020c7348a37232e39aa003c13b1cca00a472c800901ea037c0088d7700d220fc87290c51dea1e243f0800701060a7424e866b1da905d60148e59001203d40088d77011e02340638e631cb6274c85b413b8052396400480f5002235dc08c8e5d040e42dc73383bb08a604e4047808d13a104e60148e590012046472e8207023a39bc07a80df002235dc034883f218a1e2402180831cd2130476940d584ba002406e80d901ae00446bb8013055a19ac01c8eaf08d639b488e8e6a80ef189425340299c1e004c1de81790012004401492b91bf100a600983bd02f2002400880291cca04646fc4029802214e4004834b1c22047a004c1391cd60c3400485331b9a39ca004c1391cd600446bb830d0012396409d83bd0416396c04a8077041e39cc8de82f4801305d4737813b027239ac03b80290012398419680111aee004c1de817907760cfc3c490bf21460a6c14f8e63000e19ac04b9267095a03cc7368e690686035473a433f82ea39bc09c8e6b002235dca5f8e26861b05d4737813b027239ac01480091cc20cb40088d771b5e0c347348043099a427447a80911de10c3609c8e6b08d604e473584ab027239ac2968e6d012212bc335830c82eb05d409c8e6b00ee149c1de82d109650ce61038e5c861b04ec01480091cc20cb40088d771b5e01a44ce41759cea04e47358527027600441868d76827704e4735813b1cea1474421413b827639cc09c8e6b00ee267a09dc1391cd601dc1de85150a46146c7378e751cda0d24869413980260ef409d80d10272382c0bc413b802235dc0148daf0012398419686710cf504e601480091cc20cb40088d771b5e04ec33581391cea257433d4139827619ac0088d77005200247308e59027239bc1968daf077a365c29087a9003a25942d48e631ce614a4952413b80520024730832d002235dc6d78069027639d433a852103c6267209dc029001239840088d770ce2078c88d8e84827300a40048e61065a00446bb8daf0982144c338877880130d1403a83bd001239bc8698e6d027604e4735413b801239bc03a83bd0a4e04ea09cc0091cde01d41de81391ce614a409dc2d101e504e60048e6f00ea00a40088d77077a0b44079852b1cea19b41978dcd2239002603a8029069600446bb83bd05a21364079813b0b4639ac0048e75067e14dc29882ad1ce639b41dd83cf078e16a40ba9435000a203c3c98138827700446bb802900260ef419c8e6b0d0614cc2968e751ce639b4154817902760db219cc66b002235dc26c80291b5e002473a85310ced0c4e19589e08277083c72c40298052399209cc4c11ae5035626688f708ce35cc36687891022138a03fc077297a03ca014c3f700520b441de866f0ce239d4735833d22cd00a60088d77005201cc03a80771cb203547308e6b098e399c15d8e5f04ae010403e8789100a42fc189829d1cea034c3bf40298cf239d416883bd0052398403f833b01e500a609c86791cea0b440088d77077a44d40148e6b098e04ec73785251cda11a4064880f0f260abc72f8041010104ee4be813b0fc500a6287833905a2004c1de884d095239bc339803b208a0aac0144673802235dc19c82d1077a213473784d90e0225f49548d72827304e41fb413b802235dc26380410a1e004c1de920700fa39b43c4852f100a39cc2528ecf078e392a09cc6791cea0b440088d77077a0cd403f879f01e6398c09c93b1217e1e2409d8e6b0a4219ea09dc0111aee1e44339407f866a0b440088d77077a03c4287813b0cf639ac42685330a5a39bc7398e6d0e02136403f87fb041a096c72d8e63081a4b1412b8e5e8cf7131c3bc413b802235dc09d80d48cf30b440088d77077a009c19e8e6f01e625f426c85350a6239ac33bce6d224e203c3c9867380221aa20c3c32f21c900466a0898d0ce639d41688071002239bc08b83bd030e149c0798e5f0fe236bc12b905705fa0d04731467385a201c40088e6f022e0ef40c385270965061e0088e6f022e0b4403883bd030e441c73a44b3869203ca0c3c98d1cbe1fe40c340118fe2259c1968daf1a86397410380111cd6144c25f8f188023350c72e82071b5e26047338011057e39d42598e5e8bff144c25a916a867f0d2c73a85371ce601bc4be850f04ba099472f8e6306563704383833e8b4739943838daf0a6a))) (q (ReplayFast.packedGroup 6 0x156a033cff11f123fb47f080671f4135ee38a8509021e126a6bbc2e7285933ce39887350d11126e284849b0a0930c62118a2f084630c452a8cf3147211fc9164c3188462904618874b1aed30c62118cf31472290451785b70abe35ec2c08423145e33cc51c847f186135ee2118cf3147228bc520855f083e281420a8a170702296493f8a5520ca11f497186629aef504452c4d4382f618ca679ccf31a860dac7a94d43884629742118d771a8629526bbc48d1d7d35cea418733249535062dd85630bea4212679ccf3282235042118a5514ba350e3508a2e9a83108c446899a99e7108c52c8d41083e108c6798a049a83108c5208d41084604fc517856d0b2a1a5c2468a549a83293452485630bea37d45174cf3882a43ec50b4cef843a073a637c56103624af42c18615211d30c6a088a54980f17cc7c54b5b8a56156a593c6ef23f523464cd8ae286430a141b586690e1e234491a87150a060c8258dc21522ed2bf601a802502d507860d881e093073f644c148499e663c547958ef91092372a572ca53163631745ec8cc695633ea452947bda3020fe414a87bd276104d609a8e908b5b158c2d64a37895614cc2578ca9263923d60a8816100710cd610283348237046c47a49f5840a50fa33cc3ef0cf123ae08388ea93e713bca694907840e241a4f0c1010105275628c93909097047442548818a2622024e9c61106ad00a608e802893a30fa4a6a49c7a94652aa4dbc03d1da126ce2cd943a9363075ca19460583ce18124d6c08b1d05074e10c81d2935701c4a09499f87324ee24cec0fb2521266e9b48ab092bf11ac23a85949213257c9e247e7a086464c28447e192120b2a19fc5e5067d19d602f907e866b03e46e34295841651a212bc41708464f5a033c0670fce3aea033c29504ae019c3f08675066a148407e899b214d1f9e12b80670fce203c33a85ff1fb626742808fe8933b11a44ce42958cea1b2c14a84971b39267625f90d6933703044108701097e151a4cac21b2549113e227876a931b1794820498186861af4913497d81f643540504847866a211a4bac72f135925ce3bc932292df1c841fd496b8c36176429c84dd0a091feea0b87fb07b1259e30591e092cb06b42f7495d92ba2c9c1f9896512ba4204593496592ba1d445934963a60246cc2c8495d95fa1d1c3af85bf15c924c6821850491ef49ac27e885491eb14ac06a48e9a3ae154c11d824d247e1dd438887250eb20cec22091d70aa6177c01594750a1201740869340919702c4274488580c60e161c2829283c3050c0f04853892a0174284484b8a563b22423c5210cea437a421c60d043617b2417c0f30c161bd42f685e923da1ccc215843725121b2240cc60b239d202609a839e86430c9c19084151d251fee295841b1336046c06a47f9a9321c523f9c0611b291fc61c083a68fd70d14156425b84b651423f1c24b0f4d1eb60ba873328991ea623f85868f4f0dcc23047a3840e08ba3c8c5bb10a51e0e2b684f3110a16520b8c64302ea05bc97b825f00b60c540b8477f8eae181c37c877483a3072c0e8821d0bd11df623b84aa8ef30d148e14717806600dc4d7849482a705940a9886c8daf01748d346bf87ce4f4235dd18b216245ea354c1250f591a9e28d92b28d0b017c02d81fe8cf7035c07082528cf3092c84b442787d2058c2c887370ade15c42134677871a3ef438b467388364c4a0e6c12d0399181609682110399168e23b84ae8a3b1b1c280832480230044498851d0d461a7465f451d9262147466345238c0a4f1a28ec655126223a217bc03705e20bdc1a1856a896713cc8e444ad809203e40ec92af036912a620685e288a70fa48fb440985ce105419243f78ade4fba1ecc36f0e290f3e37291b48793123c2ca43c78832488a1dec38d07b2057c1da435786ae1d1c3a48b5b0e8a31bc6618c6d0d46301a1b6c41f050247721abc7470e8a0db41ab86e718dd0db63528747180d0d5e51f8c9686ab026429792c8867f087496e4339872a4f82198c8e7292e03ca186c38104de4f3416a926303b60e9a17ac741281d0a6e1bf8ee1246909969bf81a0830f0b9c363417589e61b1a0b8c0bb01ba044483482f2827737cc01c41398a16047e08880ba81ab0d2496640d3820a061a01dc21b27bd00a619e870b06f5004e08391da8023232c618890b1871002627691fa800f04e47308eb300260eec09c8e61002235dc06a800701a6002407a8e65023e0cbc195803b1cea398c73590091bfa19ac73691f91361004e09c8e61005239640088d7701aa001c00480f5002605c4732832b0076398c7358265098e020c09d878922be396a0b8c1391cc2001c0148e59001205c4731884b0fc505c609c8e61005239640088d7701aa002407a801304ca04ec72d8819225104ee9688951250d04e67338007066a39d400480d91c1a39bc0088d7701aa397406981391cbe010426c87731ce6185c6f74139800e0cb415d8e6481ab001c00481191cca0cac731832f1cea0cb473080d3005239640088d77007639ac06a87891d12392206ac0090232399401d8e6b000e0cb47308da71c6100ee003832b1cc60cbc73a832d1cc2102480a4007800e0354736803b208639aa06ac51d0a3637ea01dc5210a3e37ea003c0291cb200ec19c803b005239641078e73000e398409d813901aa0f240b88e6b0012) (q (ReplayFast.packedGroup 6 0x244c0f0896d044a5032472c15317262e6c5c288e514de24fc9dd8b9114a239bc561493f9726054c4728a6f171e15842a9893f1cbe29445618b8f0ac240442c08695165611f45ca8505264637cc820493f971e054c370893f1d0a3a2e8088b2a91cb2e3c47293bb172239bc5598ac29cdf4ebc509822918f718742f989598d2a2562472c55305ea2b0c5d48a13028623925d4c0b90486400c3048ba888332b749848a7a87fb17d46054153a6c6054a1f2d04327f9054e1eb815307ca30745cd842d169610645428c2d07fa43644c14419983a2e6c737918087fb10b45a593af25fa28ba1f2c01105a23a4c1f2869f183610644c183fd150609bc216912516910ff634f8c1b05a210b45a48c7b07fa2ac47e98a2c98f71a7c63d9010883310b45a493af25fa28b21f2c3e515c21064731c42d168910661c090111dba3aac5138e8b183d0f962168b45070e0f945c38a7e87cb0f9420c83670502398a749cb930d3e2e6247ec8fd21e93a2e00e842f0862433c00e842f086209243178607230206b48384e6f883606b40d88a2f01724c6a730c9a1186d2ac62dc8c108f7b10b45a043fd81720ff2359c05d137d16be31c8e6e8b0b29ec56e89d114450ff600e82491752036c077940082a7054c1ebcc0317fa1a7c602415382a63a4c60b43058136137428341539ce639842b08e69142a0044745863902a630e41fe8b4b055216bc542835305aa0c14359826d0cba09bc365858515d233cc09f83d7076916be15487570ac20db44c187bd19e61a2c7648497184a0f7c1e98c13187a05b42fa85ae8f7b007416886f90df643c432e8585027e38a411f928487fb0e1c75f92e104da2a14892828115d1054e00e80110eae19ac31c82d10d3e1ef45a482a91d9a260c1b68a8305aa0ff435981b10d96054c5584ecd8ac20e045598723147e308a764c01d12ae1dfc98e85f30c1210f49969385145d3afe1c3900b23024b8416781b1150a28bc6188eb381720c92750c47d0a093a7e2f9932c9cd330b47348e97a47a302a3dec3870e92506c7a487bd078139ce7398b929d27306c34f8c1c9cc3398473980111c86521c3248b270dde4a8c15482cf20163a465a4869f16953a2e5e88e898d3e2f4a742c01d0ad61d6498a8775087a10fc2f990cf0bb21374741c8530a0939d67a48c0c9ce72e6434f8b9a9cc3305c7398c27164e13742b08e610bb139ce95f8c2c82a74a2c0a986889ce350a4733870c9cdf0e1c3a487229cdb0e1c5a54dd1803a1b84386942925f646fc6e84e6b86d650a2734ce651859399e00e8759237e1dd2732c5b91815398e44882cd031a1182730c5f307e1397e2dc8b8c9cbb3d2451043d5882a0f5272dd3d9021e0dea72cce59081a513272cc4f30ee61b1272ad23929021ccc729c4f302ea51842f646b98c061ccc39685e90d723852725c01d0dc250a43868551227539264fc826f144d38de5288a7c9c6b1ce4718c01d207923de30185cd11ee18aa715c01d0c064bfc6ef8e149c5352e46024db1829e36c2711c24d27fd386e37794229c2b180c3ba4db1803a4dca5d6cc19170f1bbc721904323f525669918b9492ab1b8492941cb89e648e42f6901f0aea072a4a3c6030c5924fe5c685b9171524869e3917691cb348c5c643f18dde4c721d8c01d0126235c01c900f046b121c2c74075881a073a038c01d02ca4ea200ec01d00e20fc41c4807080e71194240407192aa08d403a801d00e601c422b941e851b0a341d842358b6600742168b8680eb007403a80711ca908c620e90dc818308d40608230916b144c24f40d9a38a402a00ec0d907be036445a801d11ca24fc8458920916b0fa445a493b884624ea49fd08d1c4524ee05c832690cb030403e445b9d1a160206cc0d90712255400e807300e206a42d9923d127d039e0b384210b2a1cdc1d940d981b20e244aa801d127e24ec91e40d98712255400e80d911ca2eb47ae8e1a81b3116c23e807500e625d479080e701b2256222dc9210712116c11284471241116e4aa807300e2116c0d48db11ca617342c6815d128e3d7c11488649b6316cc8484bad827e058c98688b492b335e4129493b927617142df8958927724fc2dc893a946f0bbc20749ab80c247fa1ead38724910f1e1f7873f1b620f1c70a83d50e6e1cc439a83930b9e2eb432d89ab146e01d4165868d06ea0042713c60b11111f8e1f787e287ab10640b183d49c3701c403981a69c2b058c6d887370b2129fe61492e114fd384636086c70686518a5d6cdb10e6e31f2549cbad152616e45444e0f97861a845cd4a15942a33147b78ccc9b3b36742e04e0da7661252705c46b01be12aa1c5c4b90715382604580911d15116630b84588db7145c19787050db51c663af87190bb63e2c1ab40a58a22151488080a49bfb403c2ca4dfb80de14848714df98e7237d62ba8573007137ce23c8fbc9bcb01148e8454b8a2e1c142a54de18c66085c3154ddf8c5a046c3154dd992fe233c3334dcd98aa32ec64785b518d1372e6348e211651372624e8dec85cb194417286c29b8f01f44db803f000d370620a82e70645224620f88909b7f15d409e4d7d812e35f26d7c59d05291166288810700da4592205c21b081611626d3c02b10a936762e285c314f913de27b882e9b2f145c3404d9595522ab43498aa69b27084c0bc4d8b807e03fc89c4d7f823a) (ReplayFast.packedGroup 6 0x4a14a5d45af885a2d2c1c38c050b5e41345428c130abe1d3c93f8c3325c20fc461b45af8e521c9491c85e90eea25b461b4175987230145e98175184a16bc2f98c3d1826187430d8f8b2502418c1128539145e04fc23e850d20d24a1404d8c3710b62a122d7cc250b5e1c6c5a547ada50a21f49cd471b8eb21dd4365871b15d20bd454287bf045236ac517471ba30e43d416781ad0f5a17b44728c368b5f0e1c8c0900b035a0b3c2f587ad182615748988c3682eb2f4c6028175145e28643a1871b1c560fec2d785b3263116be0a18ae905ea075c3df8a8482eb007430189570b5e2d2c4908a851cc2180c27986b90bda4a240ba49218c06408481187251241286600e8bd312ae28645a587591c2a0d2421f90cf17724ffa50cc3872302402c0d682cf28961eb42ae932f186d25be3a3855f070e116a4acc95912de1d1c608496f92b2300c4b79251184525be558935e92db1b2c472496b94fa0bd456f49598d3e0f62472c4dd2155232e60f8c2d0f7b3bf460545af887a10fc867900287b339a45fe4305a6c62e4c0a98b9b1ce60c1420c93bb07b11066301824f23ad0c165cd8b8b170a0c145c893bb1cde2b0c5d98a13157a294453743058c0625620f0c01d260e154c30483710e221b84465923e82a74d8c0f0830502a62e2c5fe8a7725ea0d969848ad882a707840a98365187a16cc2a990fe87cf4eec5cd436583c210641b281e1060a0f9c97a88e502a6078418283e706ca4bd42b087bd12d616bc2b083870e923a3446c496b93de4c244fc49698e6a0e4448ad06f284d16be2d7932d0dc217cc34a8d9c91cb30b45428ae91c5209bc3f847bd92264b9a1b2c1e106ca106660e90110f790d960a981e1060a0f9c9d783651be630b21b2c36508311fee4cd8c2086cb15841b288d908fa1a5480887fb12d617cc991842d168d1fee2168b4286cb4c1c1b24419a022398a1f3cb9b07b310b47454365803a10743b587250aa6239c68a860906ca1dcc388430583c2054c55e896908320c145fc8b8b17fa301450f89150b5d0c160a981e108322af41b7830507ce305c60e83d9182a1a5460c86e726464a3c38843d98aa60f621f3c7fb145e0f9c7e98ae88ff71fec2b0896905ea23942b089690b5f10b42d748e5885a23923fdc7fb1bc231824b4c01d261e0dbc37087110aae153ca0043e787ce1c622d7d32d0be61a549918b470b5e30ba472ca2b13f24a5450347fb985a289c38c83e717b22b8238cc01d261e1fea182c15303c22e3c5cd83051bc24eea182cb9b0ac20c145c88abd14262e4c63d8583044a050c9bc83e715850c165cd8b931cbe4bd45cb8ac30c7210b470b8b2a83c3054c0f08bf917162ff4602830514ee4c2456c93af143e176c34a8bfe8bb706c499185f312de176a182c15303c22e2c5e28abd143e0c1420ccde118790c165fc81b106090ff630e85f30d2a4c8c5ff4305980a416438c927917fd07860a988e503c210645348c3d060a305c60e8bc9182a25b451143058ac20ff41828bd3143225a49964305956630945178c6f1c520c145744ab38ac21a548088ba91c6e0f6c2f98f8b15660c144fc43dba64636745408c2f0d960f6a71bc6e11b3a17cc7c585d914521374a394d9da6461dd43ac8b4697532894610927926590ff61fe8c1e94d310640f093af1752305c60e8add14f629a460a4ba982a64ebc472841903c22ea48f38d9d261231867558c1e97532ea49d78c611be72ba49848a8498c3158446c847d0d2a31845598e3698c34ebc56f8ae324f225aa5d4c5851859274e46c847d12d516164a590591336309a20cc1e111ca054c20c8585157a274c60e8add182a2ecc51149d3987a274a55ec36b127642cc12f8a3b05f30d0417c4a3b803a108c810836b1b0642cc39387250dc21b8c170871114761dd24e9c56111b2160c23e813f175224fe21180b9282a07fc26e8c608b0b106417d83a1127e30745e48c150b0a170c4b6c2290c3a17cc34a9323183124fe61e83058ac24ebc49f8bd3145e30940d88f1311b214e423e85dd060a486a49fd3af127e28640d892bd12d317cc9918695179d24fe2b093af11b211f434a893f0a7225a49968f130be64c8c6104969944a28a493c861a927f4ebc49f81b1265a17742f984dd2646141c4b48c20927f28a4373942a8833305c6168c1f0b8610645708bb312da289c09f842301720dac0ff83230d1f06b4167922888334ebc1feca2703620ff495e41e191ca054c0f08ec9127e39a44e9868f0831274e2a989d30b6618ac31984e9021a126c75f80ba8d1f154c55e85610aa6160423e850509ba1a3c2ec493f9d924c1c3a093af0ed637cc4df85b3127e307434a899b183126fe2a991530c6613a408689bf09363afe0129040927f4ebc75f81b1127d3b2600e93070aa61b843888ec90c12181c89d4ecd8c924ff2764c6e10c5e1dd43ac92aa9d7f1584517858108fa1a54a3a8a2909ba49ec9914df3982e30b451381b11cca24fe2b0858108fa177426e947483c3054c47282f503c224fc6f089d39be630744e9875e9d0b25745158bd9186d397e2a986e11f55378600e93070aa616cc8a98de10c66181c1b894090e2137ce2b08ba997523f4c517900d0cba16025d4c56115d227e499685f30d2a4c8c571493f8aa602e49ca836b1ffa4b9490541e182a60bd42a988e5182e30b45708ba9144e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e342204e29827637cc2d994591bf32f4c612907d145d0d6e1ad836901e51f9610a87e49be717340a9413b8276377e51581529b3b10b46d98b8a9457107498949db8c0e18242178a2a92d715745ee493d8bea187a3b0c15d0486173449e82008277054c57b81530ec20b446ce896b027639cc465898302a605746fe89db0ada15c46f949db82a6057400889db0b2a465c6fc847d1c86377c70bd2bb142937f634f8c231dfa30426f9c381074637cc6ef4df988464a1405c9033271e0cfc9ca4de189e62c9a4b5c96b1b3a054c00882a9290e28541fb88cb02ba276c1ef859508fa4aec13682c5059204546f091e88b7b16f4605496b82a605744b5872f007615bc399801119560a8c05a87ac846f06ac0d3823702f137d6377901a9be7108c05c939892d704ec008815302ba165423e89db0b6639cc4b589831d2237d41f88df3142937d621180b9271e06b48c04df3a576377c13793769bc7377c8784de1a7d64a126efcddf15d1059e2118eb2807700ec8bb413b82a64a7c1c8839302ce114c143813a87ef1ccc1fb4ddf84de2a126eacc09110e03cc08882009b3b054c5d4d3dd02ba1734121893d8b2e0916281863282eb0dcc5d4415382a616cc995817517fa0914602893d0d2a266c5ff4a79a646182453c4153a6c6054c0ba8c05202210dc59e4b2595b62b7459289f882eb4d8c0ba401d803a37f26bec01d1af9348e00e8df898f700746fa4c61803a377a33ac01d0ce923d600e88f48237007408d4995803a26523fcc01d0ff1303e00e913a884f00742134355803a0d5238bc01d0e2d302600e933090db00744364677803a19da198c01d06610f3e00e83ce980f00748694bfb803a378a5e4c01d2891009e00e802681ab007406a413b803a04ea494c01d12512f1600e93c2919b00744664ba9803a45125cbc01d28f50d7600e835c97170074a004b85803a502a5a1c01d21a11d5600e87549567007491f4ab1803a500a11fc01d047d2a4600e8eae94ff00749ce4a79803a47c2534c01d273d294600e90ce872f00741cb4a2b803a4e1232dc01d0cb5286600e8ff2935f00744d7496f803a4c5a3cfc01d0f3d25b600e92ca92b300749524933803a3ba2490c01d1ba90dc600e837091a300749064887803a48ea42dc01d20e1210e00e9240905f007490147fb803a46f23f9c01d237d09fe00e827e81e700740794039803a00e23d6c01d201d116e34a87fa87af10dc5a143098d2a266c514417582ea054c73487ad187a0c241eb8c12861330f42af84371e922ba45a5837f0e9e116a0bad33702a605d43d687f315d238a418447f39cd205d43d68e5d110e3d2456d47ad82a61c6e3a0936687af404421b8b3e848b09149b183d6848b4d8c1224657871e0fa493b4585977218ba20cd125261a0ff6136813f1276100494243659c6224ca122c419048a0d941fe8c3d02a6157c7a48583027e38a457483e927a110661b28c3d12d50ff673482450abe0d940a98e69187a3d2461283fd275e2ba21fec5810b0611f409f87ad07b72a1486c830486cb054c734817506ca091420984151e9228bc5748ec115090d963b582450e823d24a5d8ae906134c34182c43716950916609869f182105d600e8e6902a6105c99f87290e563df421d8439219e09142d981750612400c05c934f09d1091600e8a9082eb007486782432006181c0799095015e080428484f10fe5054e9b1817502a60914182841912d90c161228bfd02a605d41828365143e30145e2885b07f90d9655e93af06ca29da122c15302ea09141ed92f508320c142c28657145e38ec5744657987a0b4432b458587b64bd4182824515c2244c87d424582a605d41ed901f27f210743b58245157a4bd420c8305187a174c2c28657186e2ba454282d504de353c9e98d3a8caf1a5432b899b1819195e831865711a11616570838114fd0f6e0a981750b0a13dc42d8305187a24841ed8bd31826309461b8a2f0abe3c4c2c085830a7211f4a5d8e290a0a1dac57484dd083e485416a8a8487b71c6c34a882f10860b441ed4843978e2884603895887b71a544b783db0be6266c30e8a2904522f3a417c9490ff51c6e17d82f51d0a18e438d869514d228845d98ada89ef007437092fb09e612cc27b88e910860b841b89077105d24860a981750b0a216c61e8c2d179a307c5138c0b1242157c78985810b06404429c847d027e2d14286871521d221ba42dc01d0c064bfc2a991d7049a08ec91f871106c61f922c2c153060a05d455e93af10b623a42c28df3187a1a5450c8a2b0c722944534c2d111a1294653c8a5115b523462af87470e460e044684a2b9dfa303a50cd23d181116166168c610b0923a637084f309660d04134485b803a4ebc30192ff10b623a21fecbfb045230f41fe496d97f6301477e8bf692d73a5c6164245803a107437092fb0ed61c9439389670eea1b04a0085e506f20914a3284ff0e21256634a901107b513de00e80f101be03bc27b4921985a302c4898d228f7b1ef460f48e5803a1d6421f907290fb29f477e8a7890b71b8470a86b90e5e1d64a139289289516be3a885ae8e3725ac6048a250ba3050c84345af8ba238aa1ecd1ed0bd905d69b1830502a60f644ac8c0502ea16bc2f98603184a30f4609861d0abe08942c1858108fa186c29c9069186e1c6c542842d1cda4b8238dc13f209a) (ReplayFast.packedGroup 6 0x29f462c85cd129929f64a481530d4604ec513869d197a31fc2df894f0eb2239c258855f1e862c5c1b68437154a2edc85282d50b0212e426585531f8529be5378c2694f7057412185cd1752165c31984170a06080253cce7517fd29ce3518ec494df280463f494f929222e44a788b902a6252434e85c714c748f463f4a2785a2289a52fc69d02a5289e3708e70942709a43624a078b9a43fa4fcc73f0ada1ce221ac43d01e510ce219843501e505a63f9870c82af05a40ab49bf88d632a24c1c48f0b22163c24388f4891f15bc3d688f5091e165a4b2c64d12c925ae05780f292cb1ccc32588f50b211b5e28286d70a11255e7bf8590929b0b442a991530ff2526a33ac6750b29252e031926c929304ec492c2a90eb61b9c99188f78d121a2c32591948e3b15b438e48cb844603ca09dc13b11731a8c0a9487da47a2bfa43ac24d01a9055e0ab80388f7b1d7400846778eb60aa41ef87610e820ef433b476187324fda09dc13b1902280461541c1838236fa38ec73f0e3a098a09dc6a5027518d64368d228bb71a940a943bd850e0ef22e7cc1f0d4a32b222dc3ef2649109e36f925287ff39945fe43f7884602e40fe43e5848607ec0e981a487b71bc437980f286f338dc9914153a6c6054a184c60f22ed054e184842b02a630b4184813b1736116c54285db06f230dc16a949124a50de65178b9b085a13dc5a592fd18390cc61bc907682a70c242158309085a109c1ed83090276054c1fb83310b9e1d841c3863521b22b742b683e512ba18e416a86b707fe196626e896487cb0f9434a86588ec32d045578a630ada2d322e7cb8f1656173c561463594be29ec2e7c56d10e9109e184842d084e0f6c198845b0b9e06c48c086348cb32b8c86c8a808c6b2abc9848a628b9f0cc422d83db0612054c2e785db13de43644fc45db82a628ac18445cf9456281a22dc3f706110f9637087570c920f94a3944278612173c0a9873f061241341ed842d14de2b0c86c8b2a87b72e4c184815306622b841ed8c1f1bbe289c2138c170ada10b443a8b44884f508460543f78ce6054a1edc3090276054c39f904d049e345c2e686070c6615646ce43318b9e0c261988309185a054c1fb8ae90d6a0f6a1fbcbd106630c24616815306620fdc5748b9b1bc652346fc43f786620c249d78df88663054c18485cd175237cc5178c1d06622e6c57483d787024bca198c30902a617344ab842686130c241fb88cb124a2f3409d81530e7e17342ef8a730bb62b2c137830d0eb24494598430da96e18d2184c3f70662116c186813b02a60c243b0865920fa29f486c83d68ec3054c09d830915ee27e44f7843721b2281a32cd07d15bd116e3de833187ee04ec0a9845b0bb6196434a85cd296e1d843ab843905a20cc23b0c5cd296e1cfc2ef8a81129a2d3439786348cb322e434a8a7915c5176e2e68d8d084d116e0a983f711ee173422d94b70bb518d621c83308bb7054c4a5813b0e7e177c72583c688b7105c3b043f782760fdc5e689250d2a266c5e743f78c6a0c340a9845b0bb60fdc4a490f104de21f22edc45b0c6a0c340a9813b175217346f986590d2a0fdc4c190f104de29ec2ed8a8087ef1a545618a6f172a43645a683f7165519664fc89ef14263924878445b8c6a054c09d86590613116c184494995be3bf456d4309a91a219c18446598c6a0c3432c41e18c0e078232cc1530b9a37cc09d948d0d2a252432c896b027e43ec4c1cadd0bb62b8a4b5c1530b9a37cc09d94070e5e239c223822503c218b232cc6591729252651486598dce0eb231ac30d15c218d40a98ba90f7918d651387bd17260e0409d81530b9a302c6f98747182e06c42ed85632452309c39182cf0c6a18eca138c28861b0c3432c88cb97963bf45e3465991960c3432c813b08b741f44a4845a91970c3446581530e7e4d9232cc7bd061b054c18689250b7b173421343c7937e1daa186c13b02a617342238225293504ee0a985bd16aa19642de8153078e04ec61c8ae7061a2d241bf90d907462a0c1f7826d06ce4564162430d885a16f209dc1530b7a0f1c32c813b12d628bc574842d1696260c208841b17362a141868693186e30cc6fec6ef0c922c9c3ab83e49307255c3f1842b17162e6c8c081ad0362389c60e496b8d3e196661685bd0cb210ac7494659985a196457085bd02a643ec09f80110f7a0fbc2e6824f1a2e501c30481a507ee258a32cc5bd0b9f054c1e3c163078d16f62e7932b1bfa19645738c39185616f40a98011086e390c74846599bfa39742de85cf02a61a7c4c18437169644949868659027e16444b58c129cbb37f45708c2d0b7a054c0088437168a390e3ab88750e6615bc8ac8caa9bfb16f45e8d07b02a516f62e7932b0b7a2f447448bcc8b7b173c99585bc92a71eb42c845bd8276173c4a98df90b7a173c4a98dfc9197289477e8a208b7b173c09d8953185630b460f85bd1195254e09d81531be639744a98b99145a30447218c1a9cbb054c6f9813b1cba3af434f8b9b12ae304c60e81b10ac64cb48c085f316961d64630cc610ee939760a98df302762e4c4a58a271816305c721c563265a17cc0088c612639232e51388cb183d37ce2b6925f2896180c78748cb84523c4c383844a8b9f173c1c48df3027637e46f98dfd1195173e1ef85ce9c5315b4a2545cf82a6173c7144e378446)) (q (ReplayFast.packedGroup 6 0xe644ec8a630b9e0f9c61a89ff0eba004414489a1256e0702537ca6313b2173c1f3875d00220a24334848d14f10a3620f83e90519298e4ec85cf07ce1d7400886a502761a745be82890cd212348a18c6293b30f9c42f89d902a5293e3a3874916c127664ec8a0385a244bc7a986eb181e182411d91d693b327641f3885f85a21d5692389fd169a0e4c3aa43e790be0f9c0a94155891a05524ecc69d0d46173c09d8b751c0e29ca42fc85f07cf2b0c1f3485f8b9e1a8c34e8a6e87cf173c1f3885f13b22b9c50685cf02a6280c1528a2c9407173c79489fe93b3217c1f389a78642054a42fc3e70b9e1a8c352869d10be32fc63182850b8a19a423e8c630b02157c643485f87ce173c42f869d0d4627644d3832118b1276634e86a306422c5a4d3c3210b8a1a743518bd9149d217e42f869d0d4631641b582851275217e15285c510bd0f9e1f389a70b9e276450685b9181a1a6460849d993b2298c1f349d987ce27263ae8c3c87cf269c2e783e720b22b8a1f3c9a707ce272420b8b7102a527264d385cf027641645a38bff1e5228a24d3c5cf0d4a1a744d385b30b8a171c631894d18a1269e34e85cf0276452c34e86a307ce173c09d89a7082e2dc44e443e787ce27645018a8115b216e456d4a818b9e298c4ff81c115021a641cc8a8318692a066178a83150128b651486991459298e2d9894c9407276450141c183821a645ca49ff82762d1c34c8b4893b30f9c2e786a50d3a27642d985c5129a318a4d3c5cf20221a7409d89a687cf1d744ff8a63274e0f9c63c875d23ce04ec5ea8a8386fe4b82531c9ff140740445014a0d97fe1a646014a038b9e04ec82c8b4693ff173c34e8b5513b31a742e7813b13b2452c34e85cf027640445a9900d249e09b423e866893b31a743518a62939340445ba49a796a62f645064987a822054a2e7c5cf0f4e316c0a9427f8ae209fa2e7c4930f4e1a8c35285cf0b7e316c64045cf8d4a124c9af85ce88a70a2422945cf8b9e316c3d345cf89261a8c2e786a50276381c5bc46b18d62261a4cfd3ad134e38ca42fd0110d4604ec4e447a78f4e3b5c42f89d902762cf456c908d133d2766249885f0d4a04ec5ab8eef2021217e42f87a70512267e9d987a692d74f3c0de860322ed217e4b5885f0b722b6c42f85b90f4e25ac09d9245167d217e4b5813b10be27624b5c96b0276124c35285c5157d25ae2e2885f8f4e217c8064917a48a2b6a42fc26d15f211f492747a782a61a94351849318ba3d24640466197162e143d3449385a2266a245c5bf0b8a30fa224d01116f10e5e0768f8c83832ef434e8b98827704ec43783df03821d6439e82d10926245c136828b04f61eb41cb864509161ce48338d791f0210b42d985cd027e065460b89ff1986217c7fa87730696102c2f58661164a11243528a028cc32b2c3528ad4872f0a2c13d87ad0eb21cf45e583970cc1245e0e0813b11eb123460d44938eb21cf41688493122e4fb44fe8397168a1eb4330c8f502ee1ce409e8661087e10dc92d8d79039d070609d875d05a207043219235239a3a6c4fe86430e7a1d644b5812f07be05dc3b082b3086e41bc0d381a1285a1bd443a85d292d7190c39e8bd0838304ec43781c087331a7434c8a82854b108c5b841c182760e644b5828b050a0f7c3ac873d05a21dac0e0866109122f2c0bb8761025e10dc15981a1085a090c21241c18e7a1dac21f83df0eb20b4433187350c8a23340bb8761054a10b421b8a51084a1414801814d038241024b5c13b073210fc1ef875905a219943998735179e0a942168437079a25ac59080f30c0e1dd4295853120060b445708c610c5e47b40c8813c92d710fc39e82d10ed629445708425048618bc0a681c10c0e25ac2744399933e04ec3ae85d3187a0e645c7826d182f40345734bcf87be0b443b082c9010a23325c7c13b133e1d742e983990cca1cd41ef87590e7a19a4570847d02ee1d84152842d087e10dc5e78c170ed60b442128b2101e6094c9788c8b03492c861b4808705990e661ef875905a22c8448b828b073223340bb8761055e0acc38a811b03510e6648b828b13fa0f7c3ac873d169a0e645c7491796421bac21e83df05a2245c21f80f2933f0b4409d8cad0c821d6439e82a907be267c5e5935d08d6198a656c13b19431d641548c2315f130b602d805f040130a611f8200984f02e48e54c238c824d742358caa96430b443868e670e1d2b9e573869920252b9e573869d164126e69158b308ceb06b49e64155937219a40aa8674984315c45e54c1b85a2199c39986450c8e23d42ca486f877a0b44144886f0cca053c4664c17829a07025fecc7b0bd12f465e58bc917f611bc1ca8e10979f2f3c34c86a518423064a378bfe979f2f3c60d8c2328de300a5e7c69d1966318c65085c711b12f369d98bcb93fa0a2c01c4bc7832218aa5d4c6450c8e055a22ec45d0c5d19d69f6873d05a2198c399872d0ce92e4e0aa8594971f05dc1e982b3025e069a5aac5c5246d2d361688b2a968b1cf416888cd17f6198a598c48d24de520a595c039119a2bfe244866295c30b444d7c669091226ba561c2d114fb4fb424689b90cc6191c47a494f8a5e126a4a4c5570a9e03ca472c3750e2904ee4a7813b0eb2239c4a482d102a61a8c34e8a7d149e23943048aaf981e3d4a53ec1530d46252434e813b129e) (q (ReplayFast.packedGroup 6 0xe262ac60908812fee370871109fe1b025f6c96b28952f1e10d81ce87730bd41dc4a458c1a4f1a27ac4f50dea1b02428d1c30ee91b7e7d38059023e02ec28280df14890ee61dc8289089348d40e043b9877211240e086df10a2266a557d3070eb210fc4738aae96f34c1c2a98759087a10fc47391a70a0a03cc866824d27fe13ea224c13b08912dd629883d8969b05f41644abb806212549fd4915978e18ba2a8c6e125f61dd438687f32851112648a83b903821b841f482870e1a2a849e88449029e15442ac8c1708762562550c6e10e1a09e44748a6f8dc2154c2a7906f284e1cb48bc877493f3154c2e949158772070437083e9208e24540118033182e0b3c0a986a30d3a2edc8058b74922b411c3708915076a057c0a78c1727ae50a248ac735122921e670c8b4c87a721e41e9401d962e0074a3690751bc522e679289f924b641d45fd47ad9c4a1d643d6801d17f6453421f81ce8dbb047c28243b982761c6c0e083b9117216f40b1809701321b74a0348b9a5ea070437988b907fe4bd40e086f311721a7c5378aba94c71cbc8f7944a8de71d5c377864914c51b2697a87570dde192442886f300e21a4401b847320de1b22531c6890de71de41f844f996f21a645ba43b9838211246fe87bc82af15b427c8f2525ea1d5c32489f907220e4c0ab83b928ae196c37949f1855a252a35cc6030d72394a45cc75f0e8a1d245ba87450e921a7c5be4449889210ec6c684390dc225243864687857650a2224c38f253e11222edc64f0eae1bbc23b868688930fa42ed907908921a7c62a8a62889325cc2248447088a0d4c550822913e1176e97a88b90bb62fb250dca1b039a03b41798dec9be7319c5478ba313422d626f6c21b081d223e2a9850d111e126a6f4d2c71a321c3265ec5b714710bde3a083b50e6e1cc439a839107260bdc4578e11007213b40428cbd181e0b0c8048fb30559377e9fd8dde9bcb0a2433287350769378e3a08bfb0769265e9d289969bbf2c5c2ca4ddd9bd218ba6edcbbb05aa2a9a379d0431d9a1bcc2ca8a9100ae0b348178cbf02f206826dfc76518f617aa661cddd19863d7a5d4cc6717522e8a2bec5870afa16026dbc64f05ef0bdc6564db1867a0dea46fc2ed19590e2e46f838b1ff612fc7fb4d9d8d42323a6cbd4a118d135fe14392d286871b1c1a186c087733c9427c83b8942b1abc50a4cc389763d8227cc03509f2515a65fc0ed01b60dea65ec0ed05e23c5c7da49bd9672160a44ec89d12f226f42da89929967083c7a34cad89e21b1a364c64f0d91322e55386a11559321e16a8a169807300c26d84cf09aa38fa640d3831bb636da62ccded271212ec743800718b207647654c7da4ce4d249214c5d824650dc9e24c599db212ec76d4c49806a1252601cc030996134c7284c43a0864b1c9214c1b983637fa61fc58f1b0a1eb261acc350cde19c47f24c359f3619b47d24c2f95221b1a60dcf9b09823e7a1a1c34305e1305e36186c5013238c2601cffb09b239025ffc06109292f567ba8ea306023e3a5e8cfcb1f9212ec70e4bcf8e8236341c78d22978b149c6bf4bbd88ee41143be4ba985aa2a3a5ccca5517762dec97e8c9e972b0cf437e47539fca19c47d243ed8ea60fb25c9cc0f0e2915066c2848d0a8109f62d28d85091a3e047d3805b003a09f405d80df022213ec8354b8f8eb238525c2c43f0efe10f45288e2301e52dbe4368bc496af0a249308b5296ab1734598427f9b0a058c13f428f8b4a123413e828f003901960428064927f4b9c46c813f127d225604b8093112a0c8a48dc91b06e2523c0794b5387d249525a6cc430b7e300a5a3c12504b5122e2b18fbe87ff122c1ff4b45981e1c42071c0d701c60dea247cd8504fa123ca414b2d8c064c7257fc48d24b509fe2468aff11a609fc2ca4b25820e393257fd24b1b0a2ea42d24abfa5fe2afa55cc38f15712a4e2158d9c83c3180c0f0454b81fa3792272c1090a9500be01784e488f71ccc23d4a31820e28c203ac21b00e928ce2a9850c8c8b191457f43cb811a382209ac3cb0269234e2b78c7c8acb097c76f412982521592464c51111a5049e09388c88e2f0cbc6cb44e580461c5a009c209002511ee23d84e49463144c81f478181221e022e0ca930b81170e51985c31461102e39b840b28952c8637c8b8a962f1cdc2b8856f0cb60ed2573ca510c5d21e60be82c2890f1cdc63e8ae681cf21e4038848701cd0ee60ab865b07712b9e1c88157079229a2499c43b087224ca56ac60316364ffa541c2a3150524fe23e893e84cb10741f7824104c92b2e3ab921694df3d24a4f8a6e957f180c3bf931d0df6302255dcc810d2a321a330c77f0cc12ae61f484131b624f42529ca530d3251f2541c2e304d52a063ab8e2a94af4ba455c4a5394ae1a545294a7988360d9c22d4a738a5214ac3ba4a6f98ba16e46404a638ebe1d1c3a48b62949f0dfc5964a4b82762d5c34f8b50827b1ccc39a821f0279071e0e382230bd927660e385ee92e7312493a468b8e922aea2e7c745149d15063998b9311990ece5258c4f16de3ca4586416586ea0b3416583450a8101c60b2828704f201c20b2c42123ca0ee40b28a6880e310840388a6907650f9e99182230dce1d5c4b984410d121a2c9f9864b05210e6612680f2851b017c01c41c18eba173c1f389d900220a344ec8a6f0d32) (ReplayFast.packedGroup 6 0x3ca144d2df05f10a1e59383f10a5e10c4307428193422a6213fc27f16ca1d2c5bf427f8e9a1d3c644427d95fe09f213ccc8d197216d4633426b928e298c7154237995e29541148bee82b71b848e486c10e5a39020abcdad0ff104f630193ff033a18aa09cca4d147216d452040e78bea1762038d1cd0381007600e875700e20e3c2098d8d0e820fa432b8ab9253e35fc9e880370c96176c5e78a1a80e300741f6801d00e22494038838d04d60ee409c80e707d2007415487570ec20ef43a0813d027e055c13c8e530c69055e1c6801d05522d34900413d803a0aa43ab87611dae0a1c92640e7803a15b4792867680e30fa409e826b084204e44398071003a039c8fb815b006a15cc52281790c96174c2778237034a17a42f782b303d2182c5658c28827b039c09c826b07d20ee409e841f24ee22441c88393027e35fc72989f3007104f600e875725ea0a2407382810772007476b8e1d1be6054c23f90651b39039e1f480e70272058c92d847d07720fa44488f2510be007409e8487076a09b44cd8e171c3904f609c83e9003a4bd432482a102ad04e61dc826b003a04f46d5827f124a0c2409f8e4316a630f409c4309827a0fa4926801d05521d5c3b0827f1dae09ac143c279077a36ac1c6836d003a1d5c3a085d302a6469c5de8e25071619dc01c811f08f2142a13fc13d077a36ac1c6826b07d200743a08163249a249413c87ac827b0ee413583e9003a4bd41bc813d04fe2744364845323ee09b470e82871be509fe09e826b07d20ee413f8891027e378a143c15308fe385a13fc3b9027a09ac140885f04fd0a0600e92f50de504f61f480e707d2058c4488db302c6121c0b183e9162e09ac448801d0eae4bd43a083b50e720a1c4368309178e04f48bb860f0a52253a135c01d050209ac1d5d2ff170909ae140801d04d624941e9426b8e82007414082a907d20e34900875b25ea0eac3b083af0efe10f41de8ed7077224e413543d385020fa41b6801d0eb60e343a082a924024bd41d58761075e42943bf843d077a36ac0e98ed7077209ac06b888d1156247c4f389a513da47a40d882d506a63cca135c21f23b22944126863304d618ba1d7c6490dde469470084750aed0eae16885bc85034bd41d5828117da4a7a140c3ab084200743ab83e925ea36ec0ad83e507260a021d5c01d05ea0ee497a8ed70eae0fa41d58a8108162b5497f8e150c0627cc01491770436512c2ba865b10d60ed21d5c3e71bfa2b8470e86a102a50bde377949507e20b8462a42a18eae4c8c37387790d110a2699186e70ef223da140cdf912d607ea135c6230e82469c13590cd0a0909ae82086231d0500761f5801c838b2944284415f92921c520a7c0af0a15007638d93af003904e64de8b56803b0fa4244801d0502107c93b891106d61cd41c882f917f60c9a042c6e125f625245a2401d803a0fa4042838d0eb212243a08163027227cc4b3876b075e07140a7815f087e2aec607803905420f4a09cc489010a00745138163214a1d040e2814f02be04e41d7876a82731d641c687411576469c1358039219a04e436b426b806e0a8436f826a838b21bc042401d87d202141c6875909121d049268de504f20a1c00e88e913e622e43298abb1a45007604283e9249a0a1c13c84891bca1d641c68741178e071400e82890ba6469c0a985a30716047c7d390cd0a150a261c6874116f100766f28759071a0ee497a874102a6168c557801d0126264c44689dd0cf637220e2c6e10ea90216042813f0772122417b88e90756071461e82891be6054c3d48e1c810b0ee41d581c509120bdc47483e91bca37cc70e89f30ba630f40a9808508fe09b414393d3092a3f042be8ba8810b4bd41da87370e620e449fc89670fd629a404281ab05862bc44b68b1a85ef0bdc09f83ab077207146f142f7838a0eac24483e9077237944b4827f9be60ee459c8b99187a391c0a941c589120fa43a0827f02c6234c6ef82f711d23c9424383b504f2196c45c81c509fa1dc442a41c59e4a1c34375876d111207145c942f787d212240b18ddf08fa09fc1d582f71b660ee424383b504da38247288bba85ef0bdc37082790eab29bc38643ab89120fa43a08553260e1dac2de87550756180c20593ff122a0ed4126828722c6223a1d5d3070eaa16f43a0876b0aa61f9448a83ab0c12181c60787110dc21db496c86d68fcb154c97a896910a651d451987dd0fca00d40128a351bb91f9682084fb23ae03c437587e490a74c1c3aa85bd0e821dac2a98853006a11b428487dd0d663772429c49510a60a1c82084fb118e0ed2244c741281e1222729c99312f222748434489891221bc0084e5194aa327c6419421195d392e23f81529bc72d4c6f18e43947229049408a4c9bc72d5c6f18c6f036246045b94de398e64a0464c4b57988a3134a108c5696a72e8c5d5928117692b8652e8bc317064bf4653448980220a261448489029e2b82244cb5316ae0e441c984890922378a720d0a50682214271fc99f02a538de6228c65093a301200ec38d249a09e414482870039214637088509bb7376c6624e1d9c3a2dea711c5310ee938766628bbb13422a9a550cc8918ca16d465a4969912225a455083b49c331b1c36086f725850c2606d80df06112fb630193450e6e1cc45f64e098cbe4aec31b8cc89bf3189458d4de39b66)))) (q (q (ReplayFast.packedGroup 6 0x30415b8c34818319b471c406784460dd41f780c90ee611a424b808303aa110ca2d880b101a1f4c85680c1019e0994854820700ce03146dc40678c320adc15e83b500ce1c040c48f0c84cb38cc7f782b7057a3e7c9a88f86819f0eec06790a91c663fbc15b88471f3d033e1dd80cf040e0a7c13282b7076a3e943808f9e84cb36e41e68dfe845b14cc48b40c992820fbc1b983751fce0ed416887010ff63faa041c223010601e421680c5a3660992041c22300f2250412083ef03aa0d9c0d08083018a03fc07b810314423dc474c809303da05d478f85330a6e3db47b984690192201c3e28813255a138c1fa86ad0d5e4f6c7ad408384820fbc03c81a1044625040ea837301061e243c588050f2e08b4287809503da05d43fd8acb0a663d8c95a8adb1d29143e11680830f161e5c3c48941048207541b383610a1e1dcc30e8ae1120e2b52570d2b51cf9241e56587c300d2082c956920f07ea0ccc13492b51d1d187612083ef1ec5143e11680830f26209c12083ef00f206a42d98223128217cc1b9809302ea1fec2878533120e3dc430e8544920f0fbc12080830f12204440283751ec23da4234945b09c61b341da422d81061e3c3e983ef03aa110c1168907040a3bec041878f0fa6075422189070f161e5c3c4880504820fbc03c81a1044625041b9809503da05d43fd85331e124ad473d8e7915b711a40644ad5a56a39da565d2b51d392ae63808546944303fc0818efe928302642978917844605d2447c17d03f5216e04a80e581ca216a404c0270a6e18ba3adc88f14c11b9620e8b708d2312440b79232876b4d8c61c869102760ed45a44691881230ac9b18c39091a01c21dad363187221e480843958c860ed40b742a9872a0aa49b181c118250aa63488c11055230349b1869918251a463708409181650b432186911d36102460586e524691a462048c0b12822e5ca168d77246a1a4412b8a208d23304c2048c0b239a12348978bf7187a2f621cac01d15b50aa60a9801d15b61a443ad86410e7a0aa49f790ed184611dc57c839504da43c45c64691967e007448b45c3868a1a421b6c77f06d904e62e1813884c309844044aaf869e1112541c06f012214648724a6f8a12141405a849494c7024ca4e425784ae1b9420b8b7114c6090c616425784be095c4c782f084af29bca22825694d34d248f1870c84af105c12f809714d2252412b81bb0d0a298a537c37d27a5095e5b88257285129a612f922f1b3d1b9612f82f1258a4f4c372870e94c7097c00e8292949f293c5c18413149e2e0c33b8abd11d1247e33b84f3282a247a527c4f3164e2dfc522c69b169524f63498b7a830f492439a81868ab3156449e4a27827e118250dc3ef24f927f6137801d158127ce41d9333109d276e06e80db088120ee28891148a3f1edc40285a90a3e20ec22f49d3808601f4a5f80ff1ea9274631294430bd525a63be8e0512d127060108c48937b414481849939d6e361c25d8eb492d73e6c28f8fa292d314cc3174967859e426a4a7cc330b6e319249cc73b204124ce0ae848d28f124969338d1914d6141248fc64302de13cc70c49158b6a17d447e491193fa491c59542ab855631ea484c05b146923f62b089d281d7190c07548f78c8219149f748df92921432464ca910a11231e2ae813f280d22e652d814318cd2246632814314b1223e547814313ed21ce06f84ed0a9a126a437c26f291521b659486931645047e02d811e8fcf410c3f3850a90d74d542c746dd8dba142a42fc2a9240115660eb910289d3156405784e890a7530c0394309887e0c223f2c01f15751a46078834909561a423d4d3f90c0203ca325c72f0e66192a37cd003048629ec9838417267e1be433d87a90e4e1b2405787e4908b446404147f9892a2ffc99c47e584460f3a3d6c0b51e5d1ea6284850d040213c45ff47798526097c8ba476189e200e23aac9ab092919de20b90170ced1c6639786008df306fc0a681fa8dcf182ca0246e389da14ac28246df86aa388a106c20d19663bea106c20b041a3c2a36bc60b0df24c72364c56b0d860bbc01c43db87b60aca33dc159267119de279935885671b0c36094450565196e27981bd0bd9195e1b383d28ca7092498294c7128e10ac4ed43d3883a0fbc1e9464f91fa43ea326c431085e2e2c494872d0dc5192e72094268c6b0a84a6644f782860e9a244c6a3081319540a940b7882a0b9c20480b7016212240498a191bda24cc15084ed0d89104e37084f708264e822edcc71171516f6279818708271ccc209457d8702293a2bac43f0eb20a843ba84358c0e10d217bce1b05ed13e609d84f88ae70fbc38c45658e0a510228ec48d187d107e326841e89eb193c27a44ad8c9e237a23dc53108f512263278cac846b15bc11a448786821592094c06b025111e690e8c3c88c33f3c6144263803a098a1d8c0590761114e08389c08843119c464441f87362a0a209ce591ca90fb610284ac87d70cbc5f543e9a9ae43320d1c0f3049a068a1f3ca9117f9029607e80a487cb157c8a843d3848211821dec12f1bb10ee6370942c876b1054173851c875f182411d862e872721148c64391847609341e741a78356364c0d3438f841e24221c6c8cd1a450e2e377942c86f35344150436d887e10d2184c43d14a10be60a98c8123c6300c0a942b389da03ca150c6f70dea) (q (ReplayFast.packedGroup 6 0x43844098797008e3e7423494350d4e13842d48f2d0baa3c0420681d2808f03d406e86bd008e3dd412f922712560bec2068075014d0a367d2828d1f2a045405243cd8cae1b9a146c08b00de0f547cf8657065e1c14272845310423d443c681130799000e087810b059500061ea8f9f1f46145400080031f3a0a34751810b021e37fc7ca868f10421e3428086b4851b3e8c1ea8f9f0a2a195c14687990f3a1e34413868f1f2a04541e6428d9f4600040018f9d08e6035c0068dff022a044c7ca8f51065e0cac7d28f8f0d7a416c02385ab1eea3b8ca3b825f05191b9e3c689b680eb0764796400387aa3e7c28a86570006208440f878d10261e5c03a8f95021e04541e68ea280eb0f547cf832b1f1e1b9c75180751c163e6203ac84f1bae17542eb81d500ea3cb2373c657021627846ff46b5a97e3e62001c65707aa3e7c07a854480030f547cf8fa30a2a195c0008ea30216043c0868f9516ba37fc7a883d51f3e195c07a8069104220743c68013000601f2347c65707aa2d747cf400187aa3e7c7d185150cae03d404580011e0201ac107883f22c900061ea8f9f1f46145432b80f501be037406b80011ea2044c4cc8dff1f2a00f403e8793104e2d72052cdff001b00f41ea8f9f0a2a195c6f7400181160f547cf8fa30a2a195c06e868f1022004c0348001001a37fc08a8f9520863e7405284e305f60c0c17f86ad1eea489c7c7468f8cae0f547cf80f522c9143e771850f1f39195e1ea8f9f01be195c26591831f31195e1ea8f9f097e3e6a30ec7a10b73081c2bac1891e0115666ff84c71f35143e0ea81d91e5a04b445344199b7a3cb21fec8e3008e0bec17f8f7513023e3a1eac117023a0b2a1e6c9b71bfd0eb66d9899a86e7252428441ff8d1e07fa1b0c1c307a90d461368448869b303c0af429f96e23a6c396832126c2105414288f50cd248d4a08801d053e07040678c31038a1a6c11685b718d10c1e2dc85c505510a7e00e847d0382033c61881c50d36372a132c5b726b508b65d58c451c762c020e2c41518622ba46028e3b173506be77b8b2881cb0de437e40e18ed60c6c0e240cf81c2033c39e82650bbe2efa067c0cf01ca3194660801d164622446c4847f1865039607082650d6a2efa070c0cf01c20074591889104ca2efc986843716fd03864ee822d01ca2fc455480e106a60d441a6801d1646033c52c89d703c62b4c1d183a90e3e04fc32f847d24b632246519479196a401c2ac91030a22132c0d7912281c303942228bf0819f03840728bf1019e332c7738aa881c3039400e8b2304ca2efc5f8843708322dfa067c265177e033c6428cc0819f09945df933f003a2c8c1328bbf082e033c21b8b7f06fe10e437089dd0e4a1c9c3ba94270d8214bc206823f1e45033e1328bbf0876033c57b8c65082e2774664837d01c21c941b584391252037c48d8c3304da3a92070c265267e2efa067c0e101ca2fc40678ccb1dce2aa40a6c447088a08941a59285196224ea067c265177e105c0a68b710aa61be4067426584ca0c1c14f42398472111a14fc0e517e2296414f8a5906c22dfc00e8b23230206b40d88ca30c06222471d8c6486c303941328373029a32d41b08a5920fa2fc21b9c36114b20dcc00e8b2307023b741d28c65027e09f4008437386c2296400e8b23070203945f889dd20fa32d42ba8edd18ca09342e6894707ae328a1b0c265060f03945f8801d16460bc61c090f107fa0e9214fd07d1969099600e8b2304ca330456990f084cb099455480e5053e2fc2132caa9003a2c8c1c083f513ba2444019898f05e20ee4132429f9dce332a132d2e1199108e6112864e829b0eb40a68c6504ca296411c801d086e2c8c7948b7e84cb08e44ee87730876210a11ccbbf0472108c9d78b230486193a11cc14d18ca29640708e3b177d053639f85df177e0074591902114b243d40d681b11c52328a072c0e508562efa072c01d1646053452c80e5085a2dfc1c3841b26263b74632414d8dca0a7c52c814d194606c400e90f516450536072814d0ce631920a6c0e101ca053420d842d16fe08e4187881904ca4c3214fc65701c9099607289dd027e09044a88b8a847315e444880e514f232242af85791542160a0a6ccc9198218e42168b7f070e08e40a68c650abe322211cc27f0e45053633980e581ca27740a6822d94fa3302072cc89003a2c8c0728c651122157c4a78582829b2aa400e8b23085a43645bf40e5955203842168b7f0dca436466040e1803a2c8a067cc85150e3302064ca1102862d62062c6b90c061ca43b487250bd6385410d83490f5229440588e2d27fe046419140838a52232a03fc86d1639019e3b9806706c20dd41f7807f047203240628083085603bc84c85e30dcd020e1b089410482020c01a841d16e228ac53740c5818a0af4120841d111e033c0ca81fa819f09040d2814d206a26bc00840c986c2245c062c241012a0384072407f856e0d841b983ef0482107429982230ee601fa033c0670a660c1c116406787de0d8412080670106267a033c24106c2019c041c22310b61fca033c06704820fbc1ba8f65076a1c043b98f6880cf020c1f78067018a38bc98f822c818b019c1ba83b50ee60adc12083ef083a0dcc1b080c50a66088c03fc07f02ea33cc04a8ab5111e217a062cfdf0e023f92033c08307de1dcc03380c1892e) (ReplayFast.packedGroup 6 0x12f40b98821103a1e340018f9d0a023a8c4db8dff02fa06347808f510b42081c00b4173805a3e6c02c8fa1097a144c039861102e637fc081854482e700b47cd80591f4206345188f5082c7007457e400380b23e8425e80730c2243843c694350b42000c7808dff02f626dc7a8883d1d4500b602c8fa108d600b46ff817d1e02195c8c98f9f02571354154402d805a464c7cf402d82563a8c01680f580b23e8426b89b70f26209c3c787d30f161e5c07b800500e618442a285150a2e14447d18fa51f3a36f404c83fd1e5a3e5419a80f51ea104ae00285031f3e00b402c8fa103be2cc426a8152805b11ac03080591f4200140398001006600b4090812b025a3c04796820b02c63a8c4b885030cae05cc3e0882703ee37fc0c689830c621254a0891a283ef140c7cf80591f4201cc308810309ae00f20b1c46b02563c040968f2d0416048402c8fa100e6184432b81730f7641243e8878f066a3d440c68dff09b626da02cc1630fce00040398005032a37fc69e897103ee3dd402080591f3e18a431184ff0ed63d447d18f9d06360c5c07f82090a3602447ca8f8f0656442a02cc1630a7201642c6893080b314e40b1893103ee01640b1846b1c1a29aa0fbc001000a25c40f7cd3d2309058e03981951bfe18447cd81631f3e306c28981030a8a0f5441041639f3601cc0ca8dff0c463e8c0bf82cb1e01012603986111019001600281f6807b14043ef4005800a3cb40f78d3d0ed500160248f51000a37fc01e80f700e6075430891ab0669012600280491f32075403981e71e5a20dc105815d0c4e18a47d18fa11b5e1ee43e294670bae13f47ce415d9bfe3e7c01e84d910bd001603980491f3211dc0ca8fa103aa18440be818d1e0205747a887a30fa21eec0028f9b08d6058c32b850e800b05f478081d500e6184423b818d1ea21e8c3e787970fa21eec10381951f4216840b9800501450126039804908ef03e4436404980e601247d085e31e0206540ea86111bfe37147cf86291ea211dc3d145e38092216a23bc6db0fa101264478f01009211dc09acf2d00e6184426889b70f1e1f4c19a817b1ea101264478f0103aa04d47cd84b70092217c23bc17d1bfd04d60f38f51012a223c780812b009207540398611000234f4051879b0fa608bc1048fa30a664a3409a83d10866056496784770bc62dba447c0730092075430880a30f361f4c3d1886d84863d4242fc9b701ee474a42dc17f1f4107de7518d3d03ed214e095801d11ad211e19480f2908b1ab42714843810237fa24fc5031d45005e40287b7093e005c0b947df8fbe3e7241ec1070a023e742889198906f05ec7804819820e2112406d4bf0f26209c88a4713831a37fa37cc07903510f568ab8dfe80eb0b44000882115060ca4079853700ea3e92039c3d500e51b6e3c690f680e701cc81a8c3d1f410f560399396859716a426382a883bf0074467416380c244cc04a812d119a11ac0b181ed179a53620b1c061226600746ec4073827e15e41658f9f00e63e840b18f9b0db63c0426a86f91bfe0f54235871302ba06a451282250cae172441487ff0f6e1e3c14a89b703bd195e2ce86568e27058c7cd83d508d60b2c7cf80731f42184c32bd1951f450f5637c8dff05963e7c0398fa102c63e6c7cc926b07aa52fc3c988271076195a37cc2cb1f3e01cc7d084d5031a1be47d08f9f1ea2186481a8c25091207048e68c1e8df30b2c7cf80731f42058c7cd84d5031a3d4430c846b0df20af481a8c250912112460f46f99f3e3e5438383b5095614d438946db80e63e841658f9f09aa01cc7d082cb1f3e058c7cd86f91f46184c0ae90430db51be68cb926b209d1b6e7ce8fa310aa30545f2944682c701cc7d082cb1f3e12f409f82a90b3616847d18f0102c605ec11091b31ea2186456f843721f62e4235ac8810092214a347c6191ea10f5630c86131ea241747d1407385963e7c2c68f9907aa15e40ca8dff008652fc3c587d700e612047cd84670caf410c7ce43d5899a06546ff42cb85960f547cd91931a7a163c39787371c090f5616582351f42195c7cc926b07a9114e26284528caf12341658fa10986054a287c2951e59114e89f89b6859706441658f5087ab0a447cd84b7055216842cd8f011f46088499e43cd8b420aa2165c579032a16346ff8f9909a603fc021807d0f161f5c03984811f36118c148428d8f161f5c039411592420b2a089c0fd1166028a086c1851e0103d628b85151f4a2ac47d140d7906e1f5411740a7840e04d478040a593ea3cb2006c01d02d5000e2d0817d1e01000600081151f2a195c1ea8f9f0e0e1c541da4001814a3a8c1ea8f9f00063e6c289800101be037406b8dff014e3d444b6800d1f29029e7518dff007a0f547cf85130cae03d41e68799102a20842a2861120a2175407a80db0b56028c4ea850e814b195c085810d1bfe3d4488883d51f3e0004001810f1f2a1e2441e87731f4a30d436d40478e0e3e7a001c04700063a8a023c001232e011a03ac5171571011e1ea809b0a19003632b83d51f3e03d44db87072551000600083d51f3e3e8c30b8f510226046416540019f4600047cd80031d4600347a8811301490036045806f07aa3e7c28a865701ea0824006845321ca0f346ff81150e0e3e52006c28d07aa3e7c28a8657001a37fc08a8f9506563e3c3478821103e))) (q (ReplayFast.packedGroup 6 0xcbc381897c81430a346ff82bd1f2a02847d287030e1e0ed2050c28d1bfe0af47ca80fb00063b8c02291c705a2028400a852b00020d2410d80f28143028414281528143000c7718f2d024a1f0c00a852b051a37fc15e8f9501f60074031826d008a000469e84fd01461e643d788391b3215e408980a10709044e0018ee3008a3cb409287990f5e051c3cd87d3002a00042ad8611066a3d44819818121e208340d940a18caa0b4437f86ab0ed6070493483cf07ea080c0d9401582ba00540018ee30226048c78081cd1f3e0af47ca8707076a062426a8fa0802b000c771811302463c040e68f9f013600047ba82c9002a0bec5ea83031f2a0cdc1bd844300063b8c0c481811f423d4430c91a8802b0b247ba80031dc6044c0918f01002a07347cf80fd008a02843cc87d9105a09cc13a814103123e8426a83b50d3e060434785ca82270b2c8218f9f1f36144c0ef8fa105960f3407e80031dc6011400080a302261e643ce90e10f5e209c0a485451462184c2da8f511f4612941aa8707186a0cf47ca43cd897a0c5e8218f9a8597026c28441df9f3e03f40018ee3008a077c9d18dfe83bf16cc0ef847d1f3e000c771819b1ea2062478082cb062e3e6a1d8c06b00063b8c022800127560c6e19488ca862f03f402280a313c61e643dd91f50b4e1602165c1df03363d440c48f01040e3e7c0018ee3232e3e8c30b849883bf3e7c7cc84cb1f3e3e640018ee3008a026c0ef8f9b2086141a0efcdd70f32200487081df08ca07ce2ff8693090507360e68fa10dfe3e7c0018ee3008a07cc7ce851109aa044a0f9d04303e50a360018ee3008a217a0f9c1cd1f421bfc7cf80031dc601147cd84bd0a26044a0efc51303bd07360ae86ff1f3e03f40018ee3008a07347cd90431f3a144405187950f3a2044413854903e6066c8cb8f510c2e3e8a0f9c61120863e747cf8f99109e17540f98fa30c2e07de0cd8f5083e714cc8bc41df896a044a0e6cf9f097e3e7c28986ff00063b8c0228112836b2f942fb81d28353000c77181dd008a3c04091820702fa06a43d781490af216ac24c87950c2216d44088fa10ba6440c4ea8f9b0d9e34620d4c0031dc61e642d5417d80063b8c8fa94c50f7104d626e84fd09fe04d47cc8ea30f321e6c3cb808b01f21eec3e981a91e5a37dc0be41a980063b8c092833507da401c14a857482fb05f410e85e50cf906368fa8f0082fb3e6c03780031dc600047d1896b041201243d093c506523c0410c8c0682f7000c6c58ee282c7000c77181d7024a3e848bd812c826b000c77184ff026316ac75140d38002301c069833b1f29034e0018ee3024a08143e381b50baa000460383491f4a0d040698f9b08e6416c951864923c5034e102808d00de1484069412d89fa3e6207ac2250006395a070cdf71f3501ce09185a90bfa117a02cc9b3253a45ea029c001012e1fec7d180031dc6046c2958f51132a04141048f2d03ae175c1179453136100b67cf80171f3612fc154802d0092181c7d140498b3616a42ba8fa0805b3e7c28984bf005a11b47ce847105a20004941861100921bfc38087071f4a3e5419e82bd01e608ec7a8810700a63a6c91a8db116422e52029c4bf0a26004433585452056516a024c02d08da0b443088f9f076a25347a985430a12066c1b58c0f10461f747a882030fa60754083822e805b015c3088f9f092a195401680490a860ed44108f5310720af422486aa80930b440008f9f0e021c1c7d28f95067a0ebc079402d85a23e7c0008d3d01e203bc01683b50e021c1c7d28f950a6214dc22e80e106f500b607782d10e1a25347a9819b1011005e498846b14d61dfc255400da97e446441d400380e601640068f011a86005c7cd85270956005c7cd800300b2001423a858f02c5003600b8f9b00063e6402c8fa1001a00d40968f2d005a01246ff804310861e243db8657052901260068049002e3e6c0398059031a18c429991ae8093003401a801705223e6a016c0031f3201642678fa0801b000c7cc80591f42133c0b680171f36000c02c800500e634f4006802d1bfe014c00e816b0b1e1cbc39b8e050c6214cc3be402d80b21be2006c0031f3201640028073000234f40068fa3042e189c7cf818d1bfe03d40248ea30a2e25c47d282f5230a35f40f9886b076100360068f2d00b23e8403986110b3a36bc3e0904910621e3c2e485790e26001400089b71d4625c417a88d6801b00347d180591f421674154400d82da000c02c8005043a36f46d481cd1f3a163c2ea802d0352014c006402d80063e6403986110c4e06347cf89f31bfd005e0018f9900b23e8400280730c2212dc00b85790b1e04c40168f010b42517441488050f6e147ca1a82951f4610647ce402d802e000c02c85791f323e8425b817b1ea205f46ff804301fe0a3403e4017800a005c751802d10a63c02016c0591f42000c7cc84b70799005e02c8fa100063e6425b81f70006026c28580591f42000c7cc84b7000a05f46ff89b70f1220144d98fa3286204d2001c0591f4200140398611000200b47cd80031f3e140c75180171f3a077c1658dff136e114c3c7859b0b421f4c7d18f010a52189c1108f51132e0cd47968095086649ca165c1df005a3e6c02c8fa102fa07de1e68f0083bf00b47cd805902e7130c7d04017800613f47cf4003805a3e6c02c8fa10a26) (q (ReplayFast.packedGroup 6 0x14600c8fa300e63a8c26e80f702c500660398ea300063b8c7d085011f3215fc02684ff1f3e132400c800b1e5a04940288f7501a245ec3da88030cba1212068c0031dc63dd47d08f990afe165c33490350cba317c5cf81c1036241a4623405180e63a8c0f780031dc63e840398ea30a023e6427f8f9f0b2e002c79681250002014405d81d522f603443d987b11ea21fdc3c78355297e0ca46ff80d3057a3e540848707088e0d62069c00300e63a8c28085971f320004771800b1e5a049427f8f9f00a202ec0ea8fa122f60134264857f0f6a200c242865d1ee901460018ee31f4215fc02684c900a2016c6ff8f75297e1e2c3eb90af090a270c1378a7681a3000c7718fa100163cb4092917b0f5e081435d8f9f01a6088407a401980e63a8c7d080031dc6034400c857f001d03460398ea300063b8c026800e80330fd40018ee300163cb40398ea301c23d4406887c70f1a1ebc007800106aa00640018ee300163cb409280731d463e848bd81d502ba37fca5f816389fe3e7a0aec09900a21f7416f84ef1432414a068c21700020d5400c85d507ea000c771800b1e5a04940398ea31f4202640dc81b701a2082c0ea8f010ff60cec2148fa51f2a13fc0c082531f3e37fc3088705118500661fa800b1e5a01cc7518fa100063b8c00085011f3201342bf80e11ea20d5400c905b09fe3e6c7cf942f0ffa200c4028793287252fc7808147830237fa070c12503ae368c87540198d5a000c7718fa100e63a8c2808f990afe01349e883f500163cb4092809900020ca41768f8f003205243d587e902ba0b6c12a825905f61fec7ba942d1b4100660018ee300163cb40eb8f5100e63a8c0ea809909e2006439a8a1927b2014402d82c28033492419d89090fba0b0a005c0731d463e8404c800101c23e7c0058fa30a5e0874079850106523e64264801903aa36f401080bb05f61fec19d8fa51f2a145c2b2401981c23e7c7d080731d46002c7d1852f0bca14047cc84c900063b8c2bf804d043a000404c80f3028e3c04091917b0f561ed43f48805100650e47cd8985090200640ae8cef03d23d4430c8b2482bb1ab419483f505da0b747c7414780163e8c0398ea328624f240398ea300163e8ca1881e91ea217940e981330a5e14047cc821d0002026407980e11f3e3e840288147131a0bb43fd8c16828f13240018ee30afe0134231847309023e6c4008821146102fe1508364801703847cf80731d463e840018ee30c2602fc0a381e91ea20824083822f0fa21eeca1e8f010432002c007c5011f31002e0838613041208bc3ea88270fa21ebc3e6809909ba000c7718001099245ec6e1800b001e05744238012828f02fc0398ea301c23e7c7d080031dc614047cc85970afe132450f40bf80e63a8c0708f9f1f42184c28a80031dc614047cc804d0afe132405f854510422004416812d890a12242e540bf81c23e7c7d080731d46075426e80f70a023e6426480031dc601343ee86130a2a06b405f80bd020e04247a88f9503020c448748f011f1e3dd42ce8259071e15a42ee40f79bfe040c0a340e180e613fc75140739f42000c771809b008a01cc7a880f903ba038400a8fa301ee3cb427e8f990afe04b47808e4d0c220cfa096c5e5036903de0398f5101c23e8c0018ee303ba00547d080f50442034c3d7816280e73e840018ee300e637fc07b81b31e5a076c354812d002906ce03984dd03663e8c2f287ef09ba01cc0d98fa30bca410c7cd852f1f3e00540ea9431207607347804073a086077c7cc84fd00e5077e7cd8fa103023c042d080031dc615fc25b86b51f3611940018ee30afe01bc11280450116000409185a103be3e8c10b820d26a6128c0688c3518ba46246be83831f1e09641d1420d8afe202c3ff861f0b91077ea1e904b136501ce7cd8fa100063b8c7cf801503aa076c79681811e0207342538fa30c2601ca0e6c0031dc634f430880731f46179468d8cee80e7144c107807281c3000c7718fa101f208240ee8615002a08bc27e87d11f3243844d980e0836737fc07b8147828e3e720aecf9d0a621c047d241479f42051c7cf86131bfe135c28a80031dc600fc9a640a580063b8c1098219014a3d420a3cfa11bfe051c0018ee3007e000469e84ff09fa3a8c7cc84d110be07540ee81db1ea23cb42288e1e828f3e840018ee31bfe00fc30884fd0aa63e64268857f00fa0ed43c5878f0fae1ffc242869f0b95044e0a38dff02260b220a3c61105f6005404d80031dc600040ae8bd5058a0cdc2a9837b0886093c0a3415d802a057402b82fb057a3e5417f8f8f000613f4243415d8c220bec00a815d057a3e5417f8f8f1302014c7ce415d8a56184417d809b00063b8c0008bd5058a1e7c014823b0886051e8d48f508227005405080fb898e02a68c98f9a8147028c7ba83031f2a026c5ea8015000600042a9833705f613f41bd801d27ca3924921842b27b5028e0018ee3008a02847ba8fa501463e5400a809b01522f5419b82fb1eea34f407d82fb003a392491a8ac68153000c771804501423dd47d280a31f2a005469e80a906d60d8c08989ef066603ec7c740a9802a000c771804501423dd47d280a31f2a2f1427e8f9b186a3e74a2d92090151044e00a8f7500063b8c0228d3d06d60d8c4f780fb1f1e054c32a87ed09fa23ea07dc76b082e13f413440a38606) (ReplayFast.packedGroup 6 0xca411780f30a56149c7d28f9b08d250d4a2d85f50da6139a03ac03d00163e740d4849e807b005c7d0800d00163e740018ee3024a175c4fa89b11bfe1f1c3dd81891e02117c0544017801e00341048615002e08bc07c849e802f1f3c3cb8503044a000c2d98ee3001a003c30a81a51d46374c00b81f9012a086405080031dc6374c0078f75014617e40138f94802f044c512400f80063b8c0ee849e801b3e8c007800b1f3a003428c8f9b0a223e7c00b8fa100063b8c8cb8f990afe00b4110919f05221d9c01a8593180a04ec0bc402d800608940d240179f42465c2678f98801b003c11280030356000c771800f1f42005c7cc857f1f4600040068fa511421fec751809513c60494796400d802e3e8c1118001001a14a44ac800f1f1e002c7ce86af0d96000c7718fa11f3215fc26785970d8a300200bcfa304460004006852912b23e3c0078fa100163e748cb8f9b08d20b4426187fb0fe63e9447d947f186a3e54949870312f500360078fa100163e740018ee31f3e020c08386191d46005c6ff803f001a135c9b78f990f26209c01e4017801e3e847cf80011f46020c75180930ff63e9400b81070c3200b47cd800b1f3a11a4380929321c22084475402d8002024c3fd8fa50446002c7ce853300ea03cc4ac832906763e3c7ca84e50e0a209421088351f321b642359170802f3e8426484bd1f32465c7cd400f9f46003c7cd8017005a12fc7cf407580160004450822312b223ea016c0171f46003c7cd802d09723e62016cfa30a52005c0058f9d001e3e6c28c85b300063b8c2818ea30b561e643d787bb005a062478081a923ea169c1d883b71b3100b62638dfe802f3e8c0018ee3002e00b46ff803f01fe01f43c5879700ea140c098407580063b8c7d1802d1bfe00fc07f807d0f26209c3c4800f1f363e7c0418ea300ee3c04103822300e901de7d1801701063a8c02e80931f3e0aa40078f9b00163e7428c846900063b8c0168dff007e03fc03e8789100a12843a58793104e01bc2d980911a7a088403a8205014e3cb4099928d07a244ac01c82550ace1dda03ac09300163e7428c8469100a12840378091000220fc19480f30a6e3e943688546805b005c000805700ee020c751802d00ea075405d80c1853e054a016c5cd005901d603b80831d463e7c08385b900f2002c7ce800f1f3614640378225012203f4796821d020a14dc7d281091f2a0304a2d90e100e904261978680820b024c083800b1f3a11a428c806f0122000430780f30baa0ca46f587a081fb3e7c00080790016041424d8109114203f2084c987145104160d68f9f00f2002c7ce84690122000c9ca81fb082e22847d280fd1bf60ca419982691f1d03f60058f9d00de02447d280c10e2e3e52041c0031dc6077400a4077802e0624780800b1f3a003c7cd8519044a000c77185290a063a8c0ee81a9076206b40fc8866802f002c7ce800f1f3611a428c8f9900ee128407e8109002e03fc0828f951096030200bc10900163e740078f9b0a3211a47cc80170f16000c771804d00de0244000807d1bfe16e43d08329021a024c041410d8016142a084c00b1f3a003c7cd851908d23e6400b881f0f1601dc250806f044a02447cf89d3020e409c6ff861d0dfe19ac0018ee3009a002c7ce83290da23e9429b86fd0d5a054c32a934a81fb002c07bc6230a0901de0058f9d001e3e6c2348807002f1f5c0018ee3009a005a039c7d7002f1024241400fa33e14cc255800300e6234c00b800e80e714cc31184ab233e257c007c6cf0ba5002e82180771d4601cc7a880031dc6077400a800f1f32013400581351bfe39fc42f407780ee0c5a070c0691e02034e0c48dfe80ef000c77180731ea203847968205011a01dc06984ff1f3e003c7cc809900020c6c25a851308ca01bc083804d107e439489187fd21c207ca070cd3d01c203d60f8876a81c3034c000809900ee087407985e5087233ba03bc4ff1f3e003c7cc84b50a2601cc7a881071f46185c2a288211032438403b8dfe81a713fc7cf800f1f3212d428980731ea2041c0018ee30a5e13ac7d180d30412185c117854503aa075c40e8f2d0a3e2f9478040d3862e003c7cc87d10f1a52fc6ff90e11f4601de024888080e701cc75184ff00ed03462ea84fa80ef02647cf807701a23e6c296811481a3002c0868513001603440078f9900ee37fca5f87890f6e1e3408180690002117c7d18625067e0d547968329011a082c87240d180063b8c091810c80ef066c0054073801e002c0cd8073208639fa039c0030016003c77180731e5a076c0cd8dff1f32013442f4073801e3e6400580031dc60614780812300ee3e8c8218f9b12d6014622f85a90f82203c25c91b68033117c2d487c1101e46da007c00b00063b8c2808ea320863e6c27e8f9f002a03f40ee81db1ea23cb40cd8dff1836371c3c481851e02147c03b8fa2801701cc751800f00a207540058f2d00323e8c0018ee3024a01cc7518fa1009a15fc8bd87b5100620c427f8f9f0992184c096405181a201cc751805100323e8c0058f2d1f42000c77184ff0a02165c7cf8f990992184c2bf80d30b92172c2ce875d002e3c0409c818103ae3d42069c0031dc604944158829215e1edc8bd943d03ae3c040c08f5081a301cc75180191f463e840018ee31f36166c27f85011f3e3e6444094c3285d))))) (q (q (q (ReplayFast.packedGroup 6 0x3c09b80031dc600fc0ea800d1ea2002c7ce8f9b08d201bc04880151d46024c0f480171e5a3e7c0928103005a01f47cc878908de1ddc12a803880633e8481a8478803318fc1c18722802f10f44174015801a3d440058f9d1f3611a428c8001002a26dc29487ef0f1225bc2ea8773102223ec2734013801a3d440c0800f9f3600347a88f01001e004c2d0819b1f41004e0078f0100163e747cd8013286a00347a8819b02e5004e0018ee30246002c7ce84690a32000469e88071016204c82484e308be0a543568fa31e5a02543fd88fb095210343b88288801f3c047cd800b1f3a000c7718dff007e004c2ac800f2869004e0098dff1e023e6c2d485a11f463e84263800d1ea2189410b80031dc600fc0058f9d1f3611a428c80191f3e040c03e87890f262014408882728b6275427180170a8d00667cd800d1ea2002c7ce87ef0baa140c4ea8ea30dce2052009c0031dc637fc01f8f010246002c7ce8f9b0a3200347a88f991cfe00640098fa30b423e84312802d1f3e1fbc2ea89d5102a1e34040402d801a3d4410b800b1f3a1464a5f81030f121e4c8fc8811104e20cc4279027002f1b342ea92b11f49004e02691b7001f202c40790490f2621949e2400d801e00347cf86170be60894009806b00d23c046ff81891f4218c426a8944802700340078f9f0c2e041c0058f9d0a36082404880031dc600b422c801321ca1e8485d87850f9a1eec87381d503ae08cc79680171f36012460d8f0100a64daa00bc00f002e3e647cf846b007a3c040188fa50e0a111201ec001001e020c75180171f32017405d82fb012604cc8f9803907ea103412a82d71f1d00b600780831d46005c7cc800d1f3e185c083800b1f3a146c104802d1e0200f402489bf1f4a0cbc1998f951f1e011c29d86ff03aa152463a822e8093003c7cf8f9b0092306c25e80748093002c7ce84690f1a43840078f9f020e000c77188b500a64efc6ff403d801e020c75180171f320174049800d1f3e185c08382090be6002c7ce80031dc600043e88821045e08cc81c81d503ae0d3c05d8f2d1f2a0c4418c813317ca0f9c9aa85e8805b003c0068f9f0c2e041c104802d1f2a00f437f80471f4a00c43dd87d1052d00c60018ee30246005c7cc80310019011e194800f01063a8c0008d3d06663e3c188844f06f500f60018ee30246005c7cc800f01063a8c0068f9f0c2e041c0058f9d0a3608242a48821104a208c3dd88350fa6117c1178f9b03aa460c535853b0a6a19ac7d288fb0da900b60018ee30246005c7cc800d001e3e7c30b810700163e7428d820901220fac7d2802d0a9220843dd803188be26fc7cd402d801e011a00bc00f00163a82007c02d002e0034104800b1f3a000c7718051001e3a8c07c85ab09321e643ca85f50f7601b48fa80e0801f00b400b800f001a08240058f9d00063b8c0248f9b00622a0c03b87bb0079012602c804880ef005c0018ee3001e3e64026800d0412002c7ce8031150643843c680a080a301240058f9d001e3e6423380031dc6003428d80771d4601647cd8deb00a1028603e943500a637fa02cc00b000234f402c407788ce16ac53284e080b30a4423a8025006a1dac0f881d10bbe02ea028c01700163e74006851b0412024403780310f4101260058f9d001e3e64233800d00063b8c79685d713621f2c40d86a6807b39fc0c48049031900c6016800f1f32002c7ce800d0a36000c77180ff1bfe0624780812300a100b60058f9d001e3e6400680031dc63e840188f2d005a00f426782a8807b08642f9800b1a7a166c9468f9b0a4e0a442588475253217a419c4031824a075c2eb917b13d226c200bc00f1f3200342f9800b1f3a000c77180010652005c01e8dff00a63e6c2938291096200c423a80f300b23e8401685930ece15fc10c8f2d0be2175c61d8c4c80b300f46ff80170002014c7cd82910652149c01880f300b2086c7964059807a37fc00681891e02030c0058f9d001e3e6423380031dc6075c09388170d4d014e024800c807b003c7cc84d3001e01e419480031f3200341128001007a3e6c2938291006203cc02981a0807b000c771804d018601f43c4832900163e7428d8001092e47e428f866b1e0200f47ca8053186a14ac38580e502a5014e0058f9d0432511c0524017801e3e6400b8dff09a60aa200bc0171e0200f47ca8329001e3e640018ee300a604947968095043221347cd82a9096e01d2029c0171e0200f47ca82bd1eea0334061800f1f320034104800b1f3a000c771800100a63e3c19982591f4a1e048d8884b0fa6025404986111d0208ba029c0171e0200f47ca8329001e3e6400680031dc6025c10f884d1f36014c02c807583123e82029c0031dc607540ee91051d4500f6000832b065e3e3c7d280972361005e066832900163e740078f9908ce000c771804d001a146c1048091024647d48c487b91026005c6ff817d1d46014c7ca832b007a3e3c162831504ae1f72029c25500163e7415e8f7504b23e3c188884505e500f60058f9d00020cac1978f8f1f4a014c29586110ab5005e824878f02f5003e0078f01001a005c0be849e802f16a4054400f801e005c07d8dfe802f02a40c48fa10986003e00780171f4200f4796809500ea0864069800b1f3a003428d820900063b8c0008069007e03fc03e87890f1e2014408806d0fa6) (ReplayFast.packedGroup 6 0x1cbc00586df001d017e301800328ee01d402f8083163609ac39789d08107180c041872f0bd2512c050862b014b10e45a140a18322000a041c003032238aa001c00300bf2e3c3018437087e4bfc1218b7510e9000e126805f25fe180c00180d5023614d4315813d033638fa001c21500ea3854397944b2512020c1a284391c2a1cbca2586030bd2499c396910d00be3c9c12194430142066436181c10006033a051c4250ed5028601a80a10c5213f417c40a182a6270435840839c2a1cbc3d4405f80ea280c02f811923d22dc420a92c080bf01d4301805f0bda17a4108872f22ee10145b8405f80ea180c0418e150e5e1cb4a2580a100be2d0c09e87e080bf090c00e843900be2dc2050c19b0c56025e27e86628107280c29880830dfa093411d837881070a7c005872f28961cb439883471406262c00e807525fe180c2778b7103d610947d68097010613f45e58666812f2424359866681074bfc301850d09220f9c13d8fae80eb180c638807480ff1a6434e83b480eb01fc03a8a928103180c35c91d70df901fe03f854d27fd01fe36b80ef01e2180c216842b04920f64292862b08aa115c0cd87e080ef0704067407580ea4bfc03b407580ea106c30192ff0ca634540de842f00fa37541ae8197046101f638c8a7280ef10ac062904c80eb106c80b944a80e707543018c3120460c3c300852300162944604406f810629b202fc29f0849016e00e8ae880ab4f54332402b81922b0200bc01700de007c0e184170cee00aa00fc413003d00ae3b5872b20bd007e01580770bc201bc00b871b00ea00844c6807d00fe4c9c040871d04c6017c02d806300aa4d8400f8a330a1a14e40ab85f32086174c61e8c810ef601ca03ec25f160501de015801700ea007c6bd854f00ed00ae03780170e3601d4010802b1b4e35ec562811f0a1501d603a87651f5a244203ac06f04f60a2c03a82d118f501d69fc8911039217bc275822300e901be037873d0cca19a492387330e6a1cb432393f9071a07247d685ef09d613f41118b9280df01bc259806f002e01f404b898f087635ec4a4801f803e3c9455d4097838601fc99f408393fa2dea040c771005501fe3b4872b081d01f638d802b09d6026403bc60d00eb263c1a6406f80de13cc03a84070bca1dac3a0802a80eb005c03784f316060ba404b80750c1a25249c940758bd600ac394936680e7186c512406f80de100c3b5406f812e1ca44ec806f00e61422037c72913b2025c037807388722522037c72926b2005c890849a802f10540378017038e2dc417a889506d601cc193831f01620b7c6be89490e2101ce00b841516e20bd444a81c700de01cc16f831506e501ce1b58415112a0c8c05887fb0e1d005e03784150bca13ac00b876b082a1cac1b58223081e2564058855700e5005e03784ef09d6179404c8415073a088c207895906e20b7c058832711be2dc400b406f80de3d342f44073882a0c8c193850d05c62f22037c5bd003a00aa035c251047a10bc3bf80f280bb0dd438a870f08620d243b78117125101665278b6c80a724f45c14037885e00da028c2850729012648f8170808f09f424685cd02c208d4247803f9f4e02ec7f186dc807b45fc43e403989fa473201bc64107164b0c33240318ac224fa016c423017207fc0b34021806e00941494019a6fa01fa00bd3131589005663c827880274d8c00e8aed00322d3c00b8a89002a008470d8c510026313c846839480432e7400e8aed18ae1224627835121e1006609d8c56802f4d8c00e8aed002e315c0e08b4f21b20a6c6274017802e10dc5ce4017802e314c00c90f104da09bc91a8c4e8033007457640178d5a4e0400ac1c118ad004e34a936318ad003e0058886801b10f48bb400b86923852001c00d0cde1d4a000c00300023e6400684d31bfd000e0018ee3001a37fc01f808100163e740008f9908ce000c771800d1bfe00fc039878a8003000423584ab195229ac000853326390036000800d1ea2004c7cf80151f42003c23581811e02195c095400f801e005600681f6802700347a8819b0002464c007c00f00063b8c7d08f990afe40d4267801d0b2e30140e091cd0912244a007c0031dc63e847cc857f00163e74233804d001a3d440ea81811e02048c0a487b51006133c2404001801a3d4400781811f3637fc26380031dc600fc000800b1f3a53247cd4001801a3d4400782131f36000c0008013002a3e842cd8fa30042094c00b8f9f0a521fbc92f9035113a2e2a00bcf9b002a3e84007800d1ea206046ff84c500063b8c01f82130b32167c0058f9d08d2146403780910206005c03e85b50f121e2c40290af28b600b40bc81210eee00640a5402d9f3600547d0800f001a3d440098021030237fc26280031dc600fc081807d0f121e2c3cb88110b363e8c0168f990002084c1298d3d02ee00c4751805d209a28d2018c00d1ea2003c1098f9b00163e740018ee30a963cb4a2f89d480433e6c00a8fa10b363e8c0068f51001e002c7ce85190c22189c7cf84bd028e005e0018ee3007e37ba00ac00d1ea206140074013801a3d440078185002637fc0ea800d1ea23e6c0018fa1098a166c7d180310042069c121801f001a3d447cd8015002e3a8c7cf805d005a3e62018cf9b1f42166c7d180131bfe00347a882431f363e84262800d1ea2003c10980312602)) (q (ReplayFast.packedGroup 6 0x22e04680cb003a436c045408d8122023405e80d7243e227a05ec0d7003a02f4063810300bd031e06583f301ae024406a80c721b64cac84090d9002616cc3968e21196e26a206ad21f0121031e9c088f2812302f4048885d2702032a048c0bd003a21640468857224a0244047826d04de21dc91a86651d86220a046c0cb21b60074063808d012203d4460921301a903d607a80d7018e3fe44b08115002503d606380bd011a0244438921310d1022e05e8107011a022c43181091161035e99b80ca818f031c05e8107003a000c42c88b1243e017a063c0c7020e023404580d701ea240c20a93130213486449340f581ae487c06580f501ae000c9868f291632004a07ac0c7000603d4002843711e503d606b80c7020e03d490f890281eb035c0838437243e238206bc0bd0196031c430873b0bbd031e05e80c7003a360442c40c7818e00740018d8100bd031e90f80c681ab007445d40c7820e007406340cb8236041c49b80bd1116023404581e5243e04fc4dd8f2712ee486408640bd817a035445480cb020e24dc045808f1312280c4f540d5817a035406b836101ea279206bc0bd01ad03d605e81d5186248945b889ca81af035c4d140d5817a035448e40d7817a0462065c0bd019623fc06a84371239035605e801d1b02236a065c0bd021a02f406588a9017a024404780d513ca485415289ca81ab02f46c0891d254e272c70d81e314761a4c4f540cb817a0234047810905f60df405e912521b209b491a89ca817b041c99b8f4f0179031e6c088b0817b24e439d81d5017a032c0638089011a023c00e875101ea42f4093812b221a45b423d812d135a3cf408789db07d2035478a813109fe13ec79d85d50c2e035c2fd4131935a023404786e109fe396c79d8f330c2e24b444f83531369043e21f810e825b1af4852410f811203cc1dd808d011e26b479a88d10216043c1e283c3109104ae046808f024e24e407a812b135a04b427f8f3b0ee63cfc11190bd003a022405780f3018a0cec21e8f330e0a228c4ef88d50afa4b8448c412d81ea24e4093812b0ee6023c0468f3f0d860234047864903c6499c3368f36825742f43a8873b04465224889412781ea1d4449c873b024e429435e910d0952444a093c0f5025a0cfc045808f22da086c095844081eb1cec09380f512720234048808f1e7242941a08a13012202340478f39127241bc1338da51e6237d40f187510e76023404885a30ce23d2a096c73b01e9049e0458091011e3ab41e58127251104ae1f18ea8824f0f8475c4121a4920e7421d80be823f0074458411b9346046604680910bba158c4c84115811a0244909900712b5044e048808b231e3a9a086c01d11b50426914891c820f00743b188db0856360448e41058a0a143405a80fe8207487c42c40ff81321d8207ed0f1174503ee685876a81f3165c02b8952807f123c499803e81cb09342aa9454807f08d413e848d02c249ac01f40e1803a025a069cc4114a903366cb94a52951031655980f306761c42061d0f503ae43ea05cd3ed14fd02c622290f1069609b47b5831e8153005c47440a79b0a0a3a051c5cf04fd028613b841e812f00f459440098de20022041c9c1185d02061a8912480fb529c91a405d80ba059202fc05f161a01d458986a115bd01d6462807513362c3a02fc075161e504402f407580be4d8c58a8699038239ac589405f80be4d8c58a405f80fa070402f89551fe9017e0e08075161e017c0408643161e1b841dc84370ad6402463e86650d0e30d202fc05f084a2dc2040c6991625017e0408b1300fa070432183b904ae017c0b7924b08fa493c009407d80ea01f4587408180ea1a64587407d8d2a2c3203ac0751fe900de215803680eb23144cd40738dde15aa02fc5b30eba35cc8f3403b8ada496c97b878303da5132007d33f0e4e0aca005c26f061500165c89363176a28045d2400380062a042e6860300060fc40e08003165a1bec3bf92ff000a512c10d800a800b16bc03a800500062cb4301877f0eae4bfc394803b001e177c80b8c3110ea0eac9ff9177043617b427f890c801f000c59686fb0efe4bfc007843b00172944005400f8e52003c00e8075014500ee394800f081600142d7801d00062cb437d860315021d5c03a92ff033a04f40cf896914a210ec10d85ed09fe13f43b58425038a3164618400f800a000c3ab92ff0efe003c9b88abf00ea180c02f830909fe00ea02fc00325fe2afc3018b2d0df601ca002c01d0006180c540875700ea4bfca3b800500fa21542f685e9043602046c79177032e05fc0ac805e8103233c4bf8af880fb000c540819127fe13f497580058c06000c59686fb15024bfc0c893ff000a01ce03e85ec800b000c540819127fe054c0cb819525fe01d430183f1038216bc00e8b2d0df619ac308904309fe13f404087290bce294421d876b0406020c0ea807302b200a46df82550546330c5e880051b6a0cb411790b90539020e0e0842505f630c4661899303b20e4c6e7408180062cb437d92ff289601f610d8a5080bf0aac4ba400b90ea4ffa001c08300064ffc03e8603001603b402f86fd0cb6020202fc00300bd002e041876f25fe000c9ff800b14a1020e0018603221a020c8eb80108107000c3018e150e5e17a4396809727fd017e30191d680074bfc301800300be091c0f3944b0bda) (q (ReplayFast.packedGroup 6 0x1a6c60240178296031c3a8872d0e4a05540098c6901fa005c3b58c5f1746055c9848a8e82af1d44392904d186241f405141558296052409687510e5a0554646906308fa198c7258cc482ab031c097814b0ea21d5c067812d0e5a1c941bf88f10abe323c00b8bab02aa4084140415582aa157c831847d0cc6160c0a981430d2e29520aaca410552388423e847f0cc6320a097c14b0baa031c3a8812d0eb22d6402c87510eae033c31d875916ca157c3a1812f2462454459740fd81fa19920a5c751156e031c3ab80cf0eb205540ab815d02be05640a5415f956e3efc5b241598ea21d5c067815502ae0574096875902b22db42fa88fd16b1057631b863b198905660638751156e0dfc3a1872282af1d4455b812d0e5a055c6818c0482af1d4455b8757019e04b4396869b02ae1994331927101f9055e65d8c8f1a82329a0aac7510eae033c096815502ae174c6218113191e329c1da8cbb093a1cb42fa900709ba023c800415782aa1d4455b80c70eae033c3ac81571706323c58f8cc682af055c3a88ab7025a1cb437081530d8213740ae81591c8e32ba0aece47190505668038e47193d055e3a88757019e004c6228c4d1a82054a0aac751156e031c3ab80cf025a1d643a1815516b20dfc0ab927f18bd055e0098c45189a17d437f85d3180a38dc621853f200226f47ff41558dfe1d4455b80c70eae033c3ac874302aa2d947ee8c8302ae3ca452041578ea20a9437280f517c105563a88757019e055448a869b018105563ab8751019e1a6c612414b97ba2dca0a4c72d0e5e4e843b69238818f1d4400e8af5160204b43968149018e2c720a4c01d0ea21d5c067869715d104e664688b92501016602c8b80825f2d942e88a10825b1d4461e405d85d6305a022c05d053e0704216842b00ba112402e827b1b6e0174a68812f184201743218e1909da5344022814b0bb5011602e873d0272190c145906f006e1b9400e810d0fd638643ae8443025a174c0a4850108a2113c22680011d620112097c12f029701748378773285904be09c805d0e7a190c00e8739073e04bc92b82611c3213b4a68875d171631c42e986788293473402e4147885e10c43b88ae6827301740e0842b085e1dbca1692c3089104264b9875e80bb04e43ae801100ba106c00e889506de0424218815e80bb10ac0a3842d013a04e41f7805c828f1ef409cc139085637f40e0413994f204e414381c0827b1dfc2aa8b8a82730b4409c842b03820fbc30584f3027a092c5c5413da4fa10bc3b98a1280cf019c1e941398856070421881ca826f0fbc4cd805c826b1d2c1f241338e1e05a43ba41318bc21dd2096c5b30a3a30f2095c05f02761a2c3af85c715c504a6095812918fd04ae24480cf024e04ac49c8a3c825704b463b812b20fa2f7a096c489266e033a093c12918fe049c00e8afb152a09bc9c0912516c104ae3b18127819e049c2448c7e824f033c00e812715f504a600e936315f6033c093c13b01022d82051c075014604ec5ed40a3a70201d603a80a3166600740408acc81472f5c2448075a6c62f6a00fc1130236070400e8a031586033c00f8b5915822e0431d80a316ca157c843915100560df4597401f803e049c23e86630e5a0454334826d003a044c0e08a03224a01d44ae8ad711ba2c042af88f1070e2b241be843b140a303c7018f12803f2b0c00e81130382280c57a8a8f18ce0dfc47893bd156e2e8c1be801e824f2b0c08981c1140604ac2c38e21024e0df4096812920c63232096d063153104ae00e811303823e0c2c04129a0c64ef45d5412786fe29046f888b8823f0dfc47893bd0ac22ec208dc2d1087e1d6408a843d0699046608981c0822b1bac539870c82271b84a0c86430cc613f4386410f8b8e004a07ec01d0c8a25e41368af51336263c6028a69021e252421d80fc821f1c5415e82bb133d043639e83bc80e301c4094401b80e2006a07acc8f1dce2a62065ca9d1609030606080cb01e90426376835f0e1d032e0a983b50196280c4a18c15133630643a2815524a22fe2065c01d1406250c56e8c151446266c5d98c1917f21d144dc40c18182032a07ad3631839032e9b180cb01ea041e5f38ee7153d040e8ac948681eb1bfc0e0807f1759035e13688f481ab1b940a940cb8196054c9b18c1d085a02045a040cb803a2b72063c55f1a0502f6348854124950246048830106063512048cd2f05fe34c2022cfcd1ece3bb475d832d008a07746f3408f8eda1b02045c003195d022609f802c80e3022c09d80910116023c04486990d4a078c0388e1b112d01c603892590113022447c808b140623cc77e88ec8113022c04481e30d3a054c05e801d116d02f6040808a8113022c04780910112007470d803d1146436404089c4811302244cd408f80e2023c222809100e2022c1a5942912320d4c34f88932716243a047c08f201600746c088ac811b13b437186c080e3023404480711336078a038c07114be022a046c0bd011601c424489c480e302f4038801d11aa022c09d8449211a23e2038c08d0116239492980c7038204ec038842709fa409428181e321de044a063c449011502f604586a502a6022c34c81e32822023404581c10d3200dc0f1408d811604ec08f88e101160234040892e811b022c046869f126902460e0808a811b022c09d808b11c2280c4968e071245) (ReplayFast.packedGroup 6 0xbc671402780b61cf439387250e761cfc3f380271ac6134c2678ce31ae20adc2e9868d14660042049c05b098e026c02d873d0e7e12e425f80931ace339c017c9c1005e015c464409380b6130c25c849701361cf439387250ed21cec39f8741004e338469a8d69056e174c0ca86290d1a34fc68682011a5219c40ee8786804f047419b80650e4e1cfc01784fd05e61b040138b8b0051020e04d805b0e7a1c9c392873b0e7e024c4e087e7012a131c0178099056e015c3468083152200440e08509019e1c2c45f409999b60c0466b40938136016c04987e70972025669b83011a95024e69a83011a91019639f873d0fc9009e07780df01e21c9c0138064811b1cfc007407f8996356a03eccbf01c61c9c392811d004e4f041bd4065980e1b02030c0c3088d016e9b180610382016a030c15300b603ac007405b80b601841da8065145e01fc5e98153054a3b9c5424065811a30dc0a9807d00c902360a98065070207543568edd180a0e9409f827c80cb2e6c182806100fe0ed45e98065150a2c44612837f1dba30142e68153224a09b46b9406582a60dfc76e8c0500ca30942e6848e80cb105403f8bd300c20ed411483a304da112c1ca834b186e5044032831e80ff4bd457480d5145e01fc6028143261a10b45a5407fa5ea2ba40a9842d169601ce06b9124805b0e041d290f1027e09b4016406592ce033a030c05b02a601844d38a8516e2044c20b8c37277a2e6a030c11b169628bc0a98f2915863012018c031001e4d8c6334031a6c600744ae800f1172296c80c865d0751003e0e08009001e1e9c07e8039003a04ec2a8803109120eca018c75d0062294c5d980cc8063122452b8aee801f48d4136801d0f4e044c07e875d187a40340878699025500260e08061246a00240188417024e070407e800f00e61d543248e25082e026421d83da801f018409d81c10062105c00480fd024e01fc02280652616105c04c8e25012602341ce843b081e02540074099815e45840fe409585421af40a7408d9c4a38c436486f70119024e1cd8a36811b3894718808d0126156c082406580c204ec0e081270062002407e8e25246a01fc20b80451356125401789c109ea12b42b58093055a0dec16382c5047e1e92030c0310012105c830807f003a1a1464282928013025401881c30276049c03f84170382011404c869100ca10e401287f900c202d481680a500121182052c02313e101960e18099082e019433d4099816a105c03187ad185a02942854095824e00c40e08c85012a06fc718875d0d921bbc0084093815e03fc15685090052045c163407f83820b9c20b8093064a37041b4828300fe061c04c812080ff0b9c20b8093064a0a0c6e08369012a01fa049c093015a02cc090807f837e06ec05f403181fa04ec244803115e60422018c0310382190c15284f31c321122018c07f054a01fc093813b0912031c3af8749149600c45b4407f81fa272409d81c1024e37f403f901113fe1a945be4127838200e42a8406583d21814032410fa01a00f2081c5c5021d03f609d80fd0292040c0e0804505ee0a943de41038206049c09d81c1008a1bcc0a488790251049e08181270276070402281490de604b2093c12f0206273c09d81c1008a1a643798126825f04ec02287470e922cd47738a66820704ec0a480fd190a040c097869f003a00f47a48b6321b22a5a097c0fd02763214579812e820704ec0e0801d02aa2d44577875d0292040c066415582920074525869f007a4364546414b94a23024317853103ea14220a4c03911ce070497d814a810b10f421f8003010a13a207ec13b029212243ae81c1262a03f4439814b003a0ffc0a986a515c9052e370855321f20ebc1bb80c48293280c0a48a3f10f21d7a0a4c1c116e2011407e801d084a052420194928293280c00e86a502922b640408b3c82931a6451689ff1e522b8a00dc63f0c7a1f6c00d41479ba2070207ec13b0072070407e86e103c21dd207ec29f003a01143ae81c105ee03f40668a531e524df207ec29f091201140e082f709f100e607e80170eae00e45018307025301fc91e8128825f0ffc3af4039802e04bc0a494d1028e1db437a86f7007205543174039825e05240a580392339052e097814702920a7c5b8872d0d7a48d42018e18828f052409792430072052400b829f025e534450187510296323c54c8ee7028e2f820a5c12f0e5a1b0c1a0812f0292490c27694d1002e052c0aac23b0731052e09781492486137400b875100062adc3ab80cf01fa18bc2f982650bb203020a4c12f002e1cb40a486e10d82154c2768fb7075e02120a4c7510eae0042097c1c1002e280c001801d0ea21d643ab80cf156e04bc666809726f62e0a097c7510eae033c097801d0d362ba2097c7510eae033c3ac8a45002e1d5c0018751156e033c34d812e828f093c0a3412f86fe23c461b40fd802e000c00e87510eb21d5c09780cf189a2bd46228b5901fa319c31d92d481fb03f43a8812f0eb22d6400e829b15e904be00b8a030eae04b6506807f0d4a318a07ec017000600743a887590eae1d0c07e80cf156e2bd45ac8fdd18bd03f63a1875f018f12241ff4017802e04b491040178ea21d5c063814b029204bc00b80fd02aa1d443ab80cf02ae1a6c15441578ea21d5c71e80ce82ab033c34d8c3681fb005c3a88757019e)))) (q (q (ReplayFast.packedGroup 6 0x154c61e84c71ae1010e048805b0082026426d80428133464c03e4095a96634ea049c00f1889020e2db86e880831cec39f8ceb0106334c0488ce90b3a1ba46688c3d008218b2048c07d0e7e00bc39d89f88107337c39d873f0316060c674862d187901fe6b18d670982338203ec02f00f7009438a402f805e016a03bd1ad18bd01060c78cde805f010401282c70e7a1cfc03b807b19c200bc6738ac508d612fc671407b805e025403bc02f09b201dc04c8d6680ef00bc26c80af0e7a1cfc0208025129644ca031c73d0e761cfca608c5e809f226c3f3404180c600bc012873d0e761d040208d5700320234027807700f609bc17e8cc71a9a0d4c80483dd17dd01ee0128063009e0ac43b4807f01060c7a027c02f1abe0106031807d00f61cf439d874100320234067804107be44940274041811a1cec39e8741003209bc66383ef1dce010203dc07d00c601ec041c3df201101ee03d802500c61da418f807f8e7a1cec0468d9480fb01ec01282cc80831cf439d874100822fba03dc063004a0ac403d8d510e0e1cec04687410e7a0064136873b086e43c45e1407b84ba1fac031c02500c633740178d5709b2016a031c02f00f6018c38187071aea1a0c01780351add018e03d802f00c501de69c82b11abd018e39e873f00b6026426384d91ade359c89986831136018c6ba8d0100ee34e203dc02f0e7a1cfc673870700b6026425f8ce119c6226c8998683199e018c6768cd700ef0cbc4ce402f80ee00bc012873d0e4e1cec02d8011058e020c03f84fd0a0601f43608683015a01ec6cd4083899e134c674407f99c2136c6b4407d804a1da4193873d0e760704420807e80ef00bc012805b058e01dc03e80b280ff01b4645407d8e7a1cec00886830a4e1c943f381110ab6188c3ba407b804a131c1c98d55060634da03bc73d0e7e140c032802f004a1cec16682c700220a9c02d82d1032e464c05685d30c2229441018077093233542638d2a80ef343c2638cd080db00940488cf919ea0bf467b40698c46174a032c73b0e7e18a42e9405380b61cfc0818ba6808309bc56b402f805e010415887250e4e018ca57868d011a1cec06788bf0e821cf402984fd0ef21b1c17083150a5611f44e387410e7a1cec00c87692032362451380d280a7010403194af005e0ac439d87250e4e1a3404680cf117e14ac1a486fc809f1cf439d80528083016c05980410a4e00bc02d80250e7a1da439d873f09a60044267804f056219ac6748cd90316334c9f1819d19a23354091820700ca156c088800f040252b423f94c080cb013439e87410c2232a4231802104b6126466d8315199d01060178ce10082013e39e87270e4a1cec00882b10d11010615880251aa634fc196805b09b635a4034810127c606746868d291b161dcc3c48d6b208601b46b2402f805e337c6ad8063295e357401ac4c700b500be66f802989a6016a013c00f0eb5009639e8741004e01dc0178ca9004a1f9c01482c906320082014c041004a016c01780270a6a460c67084cf19d2026438587e7023a01dc66c8ca908c64b1c33582bb032e0fbc0c58cd719a236c4669804f0622048c12d8cda804b009c0178ca908c6009401a853523064b1c335904300ee0cf4032872b0ed21cfc3a082bd0582384c03d8029109650543f3816b0622137c0018bc71ab600046a38d331a3a03ec0278b4680f70b046af8027005e0b0429a918300fe016a017c077004e010439e87270e4a1cec34680110e1601ec6718d6f057a024c017407b804e1cf439d80110e16010402d84bf014a339a03bc04100ed009e020802700ef0adc15a8cde804f01dc39e873b004e37a4008402780ee009c02d873d0e76004445f836b019e1a8c55240778e4e1c943448a0f0e4e410c3608041056e0abc6768cd70fce0704020904319ca1cf439d889b266a338466d865d0d5e3312020c05b09a601dc82187e71136141414880350e5201eca0a80650a4e0d6c395831109be074418c80410e7e00943a0816b08c62494335807d1a92343468f8683024a096c69f407b80ee410c3f3889b0a0a0a4404d873d0e82008403d407d80ee1f9c44d90431aca141404d873d0e4e1cec3608d6d00fa0abc99a807b1a920dac50a407d80ee249439387250d1101e66ad850319f501de02d8077004e016c26c84c71ade140c1c98cfe80ef01e4059402780b61cf439387250e7e1d0417d802700420af456282af195612bc059402785f6009c0418077016a464c68c807b19c2016c39d873f099e33a42e9855300fa0fbc66f407b816a0a440128d192326016c02084d30e7e1cec02d84db0086174c3148623023a33f46948d6b0176154c10481d500f601f2021c4d31ad1010602180411a6902d603b805b015a140c059c0b30a7a338a059c4b9098e3382056ccff098e333a03bc2b7058200a403b84ff19f501de39287270d1a1cf439d80110e1622fc360807680530b0415b80650e4e1c943b48d190d1200a4330884a810702b404180a58582357a041c0ad004e020c02d80a519ce02be2638d6e815b009c041805b0126029444c409381260296821889b0a09024e1608d5d097e016a041c05b0e7a1cfc680808319fa1f9c2848cff08da130424a8057199d020e265805a804f020c04d82fb0126009c3f3802e8133134c04ac4cb19cd00be02d873d0e7e35bc26584d91ac6) (q (ReplayFast.packedGroup 6 0x1d62c58bfe80e74d8c5f08073000f04ec0034073801e2f82036c00300110006000814a80d3000471a406580024072031c001209901760008e1080af0004810405580024cfa029c001264d013e000876a809b000439c4045998a2c7452a8bbb117a2a9a021c05f140a2b24a108b00805328443a78a40800f2b0c02d86a300b6001c014403f8dc21dd2014ca0116bd00269b18008804b1a6c02d4009807e03043518029004a00fc0048ac302762da2014c029004a00fc0048ac303824bec02180451336326a022c043004a00a401f8009291a007424980cb224a2c12021c03f0d3a0302014c029038200fa014c03f091200fc01480c1140231b2014c03f008600a409d8b6a805300a401f4043807e190c02a94d1004a002405e827b004a00fc80885b30171010604490fa807f030401f8ca7004a1a8464f82a50dca041a01fc001004a4cfc55e811b003a2c2c5d88381153e03049708ca5075a044c0678697193d00d61d780c501ba13a40428850804b009402680c0804b010c01a8025007e2694010403f8082010c01a804516da0dfc5248025194a3b74626803f193e31cc3a7930d118e2b4201fc025006a010c5248041008a2db41bf8edd189a173401f4045806a010c4d2802501820114026c035008631cc5248041189a2adc2db8f02808b1d6421f85cd01ca10d46304043a66e0092020c01d004a00d499b8b0a807b11fc02d4035801e00f45aa8024804700042ef876b078e526c1c88022804b4d8c012803517c62f9c012805b0b8e404409d8b36806b00d464c805b06ae1d7c2df8c6a806b00d483e8a48806b00f408c8034807b04ec003848916d100d600e8035008200f45848a47175e4d8c6538bb3189643c4136804309123272021cd910b4900f601e802501821a949b18be6807b010401e80c126c61a94524403d8452030429f8045007a2ddc31040418086324424480408087007402f8035000a0e0464b8a430086324c0268a9b05a63b7464a80eb002501369b1828508923262021c01d00be010c5b3912d02763262021c08100834d8c64c4035a6c600d4012804103822f9c64c8ca7018200f672785bb18e500d600e8041086e010c5b58ca7006a00f2021c025003a010c5678be7166e2f8c5d9800700e601d2021c0c100862d9c5b68229008b14fc72240438182011402180070d42327a022c01d0d4a2c2a021c081193208a402887bf153d010621b801d13f628249b18a49006b0204003402f8002177a012c42d008a4d8c0178c9f16da00745858a8b0ce601149b1801d004a2c2a017d363008a00bc54f801d16162db45248ac3189a050c215837f074e09b49d99235019e047c652402fa6c60114524801d161600bc09f8143014e3132017d363008a2db400e930d161500a6352805a804b29245b68f291899008e328803300460b943648424804317344c186510066008ca5b80e50c6a0a8402e80f2800f001c34e805a800f07045c382d109121ef40a386e1026650a4917872d023a1494a13879f059e402c21d8bb680030084003800100521cf439387250e76004415c8688800f016c003802509863572012c05b000e013c2678d5a800f0004014873d0e4e1c9439d80070042004434482b91ac10086000802e800f001c0008a0f004a1c3c39e873b0021001e0038d21232e410c07b400794160006000802900b6067c0c980071a22130c2678d0f009e3432003c001005200d40128769000e0c9c18f810b033e00840468041008652cc31694b71af9010e39f873b0e7a317c0128d3b295a197438a85031ad101060008029006a00943b48007064e0fbc1ef810b063e360c0c9819f0042016c046873d0e761cfc39480831a5a1fec944862d0bd651c411b8ab71c8d00d615f8028800f00a40008193033e008402d808d004a1cf439d873f000e00d45538a8f08fe01040418d691916140c38a40419a0a3444686824500a500d601080290002064c3b480070fba07ec1f783df004a00d46828d0905fa4a246834035804200a400081930ed2001c3ee81fb07de0f7c0cf805b011a0104021803500a5010e0128d5905fa4a246a7404180b634ec04a80358dd2526c2db94ac800f00a40008193033e008402d808d0ed21cec39f8201006a01b400380411a4a33d469d81dd197a1ba2020c769005200040c9802104020234031819f006a1cec3a0826f07be0fbc502928919e1001e0128d051a120c0c003403580b61cec39f8741151e1d6c68885b715310086000819900510006000873b00b61cfc01a8d5d0986008201ac0010e76016c39f804f1ab6133c010c5d31ac10006014873d0e7e00046af805b099612fc6ad94b11ab9000639f873d0052045c29580350fca016c30887270e4a1da439d80110002356c03c8057295e357434684c3068e3584079819500ca080c07d84991a4d000639d80350e7a0044335802900b600943b487410972133c6ae8d610d06065400082c501f6062402682910fce344c2318021062a048c12d8d46806b154c03d402f804a1c3a014c07d005200bc39d873f0aa630f2014c029012233a2014c041006a00a404891971ad100d602d80410e761cfc01a8f070086133425d80691add010e02d8f070e7e010439d806900fd00d6012873d0e7e1d0401a8d5500fa140c67f839305f60c0c4428d36808300bc39d873f00fa010402d80910086) (ReplayFast.packedGroup 6 0x1612022c02f018e06b4031804500be01b40549181087e0312022c081019608a4022405b8a7e016a080c49d00b503f62dd805a81db1a8402d40b38baa15da054c5d5039d00262f5800880eb17b4004404f89e60022024c46f00e90036076800c807722bc36440198166013c04b80a9001200ec06f91e70186418c23e8049003102a604b805f0152016a059c04f05f637f2054c53f0f22037a01dcde10076033c24680898d26008a027c0c70006013c216807193420312027c0971dce032a00fd3b3019d005e00b811b003d00fe0448022802f280c01f8751002e2b0c01184930112033a01fc03f022a1c54531843b181d00fe21d8439129200fc00e8321082a225201fc43725f6280c00e837d007e4d8c01180b302064364080403f803a4d8c5618103020203e479480fc803f4d8c00f800300e202a400f800325f61b8401f83750662193201fc01f000648bc038801f0006056c00e84fd009e1094038801f0006192c5018d79007221441cb803e80e3007c7358002803f04cc00f809d026d007e099812d003e008c093838100e2442404d4071825a049c00e801f004604cc24980cf0c76280c37f8085016a02e43a683810256049418e90f1088a111c14c82710456089c1e0900b062601c43fa4127803a04cc094401f825a04cc00e801f024e031200fcac30926033c31d801d070204ec3a693bd0272007a09dd3bd013504e605e81250af61c8a096c133003a124c06780c7014a02b41bf812d00462b0c00f90fd014104ce02d84930642008c34b80ce825f0e041bf80a4825b4364052412b815a0e041df809a8253031406381279342020a092c083261a026a091cfc5019d004e00980a320fa00c2022c4470195001e00380448243001ca5a4023800e008a021c007008500a6003802880b3001c02c40f5800e03d2015c007005501be003806e8193001c064411f800e06ba067c007019d0476003822c8233001c9da4117800e4f2a089c0072685043e0038ef68217001c5d44109800e383a083c00718610416003890481d3001c0744103800e2372080c007120103f6003888c81f7001c45240f9800e25e207bc00713d903c60038c8e81d7001c5b240e3800e2eaa06fc007160103760038b8881b3001c5f440d7800e2fd206ac0071499034e0038a5c819b001c4fb40cb800e2b5a063c007159103160038ac08187001c57a40c1800e2cea05fc00716b102f60038a8e8177001c55640b9800e2a8a05ac00714e902ce00388aa815f001c65d40ad800e29c2053c007178502960038b2e8143001c5d1409b800e29b204cc007170502560038a1c8123001c50b408d800e2a62041c00714c102060038a0480f7001c5204047800e2842018c007147100560038c68800700c4003801d12ba00540018083197100c656180308007001c018800300f62fcc00a801d12ba10b45c0837f008e001c040801d12ba005452d84f718cd02060038015006200744ae826d00b6323447a8c6711724992018c007003a2574011808104de00c4555408b827a281a040c00700f62fcc040842b1781022634b805a81030074878895c8063001c00e895d002a296c011803100f62fcc4f3841b085a2e041bf87e3085e10ac21880f317820fec0d681b11c4e002203dc081086e001c00e895d002a296c5c0807b1e52319a041c13918cd01ee003808300f632e2042c00706fe44240114083800e2e040418023191a1d3c00180090ac600744ae837f0102279c1d2927f027e033c86c877f15561734a038439014252dc98080f90345020e00a801d12ba21ec13e4081800e01ec65c8007002a296c0018009178206c400e90f512b901ee0038f11002b001c041807b010a279c04083211586266c00a801e8103001c0428bf3003a257402a8bc10702008c88480808107001c0428bf3003a257402a8082810b001c02a8bc1003a25743728057011101ee003807b010a1b945f94085800e021403dc00700aa2f0400e895d00f602265559309004501ee003801d12ba01545e0807b084608e45f94085854a280c5558ee71999020e0038bc1199a3b9c040c44715560894211864e801f15b40044007800e003a03ec5e9001101de3bf843d087e000c1b68a511e8901163ad8ba9276a050c64388b8806b16dc02d4023808a273403e80030046090c02b8a7b007201dc02a855311ce00d48eb4077954e011403b8bee804701145f78a550046020c5dd802f154e01dc03e8a55003a2c7400180090046020c5dd8c5f028600e44e6830d00ff16cc973402380fa000c0048c830ac617340118bbb14aa01145f78bb90006002474f862c804701f400185cd139a260c00e804517de00bc0118077154d01f6022807d046e01142238bee80ef3b9c6634045808a019452a404588562eec0418077011600242158caf03aa018c00e89cd0042011203bc42b1776007458e8063154e0204663807700b614fc64194210b76002430d856d0be648e403f4083803a2c7471d8c5e8103255447785730856376c5dd8aa7003a2c74067842d16f6320c3a58cc50c76122c8a893210d6e00242ae865880ff331433a888880fb007458e8055177601945f78381088a43c4223822507f2193c17e8423154d01ee1248a1a80f303648784077954e007458e8cc700ee295402a8bbb00f23b9c5f74079883a0904327407798be007458e814300ed))) (q (ReplayFast.packedGroup 6 0xe8405e802725020232003c0070be6006400980e90bb24cb426e80cd00130e048c392e1059e000c8dd919d01b5001e006801900260e0487a801500460a7c00381b1019a4b8400180370049001e00c90f5035a461c30883f50742010c0048003000e042c2ae93bd0b82160a00ac00d230e0b3c00f8367001a4a5c20d80390026360c00a401f8032003487a81ad085a0fd400f800307e2010c06780e91f8a00aa00fc019007243d40d691870eea1b2c1fa83a10d5a4ef485580070216033426e8c6f00e90066009800d083a00e4372805500ae10b4011809d00ce1f8c00ac0451215004e00b801900aa004c0578015001a03c4940813f0d7e047a00cc0e1014e005403b80a7003200b407040198032008c053801d0037025c08990f080331b940064013803a00340098053014d004e0238096801b005c00c800d01c2043c87d930d014e10dc04c400d801a0e8400c8013020a43ec06e843700e1004e00c801b00263b9c06640138026007c00d8019020e003405880908037004c006801b0286406423e83a904da05bc01e802280370034009801b006209b405b80bd04de48d40114031803600348928437017d007e70d805101b5006e006801900620184050400d8252007400c800c8027006c00c801d001a000c0098639004618ec067871f10fd004e00c801f0026006400f803100da03a40498bdd017e10dc1eb80a0803f007c390855f074a00640a1807a803f006400f814300f62f74064843700fe02441368135019e328401a8023007a160200fc019003e021c03d401f803a4c34043811d086e03aa00dc01d0032032c04a80a31dd6006c0518073003a032c2af8bdd086e030200dc01d0032032c08290fb01b9006602a804b003a006406380dd029a3b9c0564019802e006c02b801d000300640008022803743c4025801f04da006c02080bd04de008c47b8025804a033a00dc017005a09b4025801b016a09bc01193b3019e0b4c001816f08fa0164583906301e9006e0258ee7009643ec0a08145005a006c0768022803703ec13686552766033c00d81350119012e00b801d012e0154053802d002e007404b90f1002e007400a801f04da044c011804b1b9a19a423e906301e1012e07b843f01e200d418490030c0e10f4831909301e5007e02a808300b6005c00f80d70096008c17883a1024d012e04c80d7054a01e405d401f8106016c00f80a3017e0bc405e900b21b2042c14d8022803f016c041801f009600b405a404b80b6007c0608085003e020c02d812f0096000c037826d02de11f402c8b0720c601ca037c05b21e2020a02cc06d022e2362025c02d25c202d200fc05b010604bc02c85610096022c00f89a111e2033c92280230c722f74046401f81360b54802826d05f60b4c00f806e8097158402d8003009602241679229035a0294016809b00de190c57540a58fe2401409f8c2701350226878826d02ce48d4037404b80064494805930d155e3b9c02582cf0fda524c091405980b6020c044805923024494805930d088a111c4d887c905b10226041805b0112033c0528023054a1904922809b05aa2baa052c05b010618e4045886f01364db4046408b85e2016a044c2d30c7604d404682a50111020e02d801701ba029c052844506960d4c056908d1275016e02d8055003a031a02dc01d019603148c081ad20160b3c02d83f7080242ca02dc05b01950206095928101c501fe878812b075101de71d80d28033005c00e801880e34c34060406b8046044c08d809680cb18dc32f8693022501762ae80e7001d01165908774806741f406b40198caa020c1fa81030032011402e8033019501760458010808b030c32a808307ea040c00c806d0066032c0148011027a01ac03f863280670114041400181060fd400c8097020600cc2f9812d00721dd4365834901be019400080cb0e120eba019c033019e316c04183f5003200cc0678b7100da040c074813309ba2c9c0018119214a0174212807700e10176320875700da0fd4081813d0dca03bc1d78081021a02a40d88ec68067020c1fa8019012e04b401980030232426a019c06d01d200e41fa8db70c8604cc26e834300ba00cc05941338bb201b2096c08307ea2d5400c412b8122050c05040f581ea01ca094c01d0195049e04c80970226449207cc693015d036606c900700e5036e4858022813f038c043c035210d011e01490fa8057011c1eb80a48053093c04f8065027e0fbc53c80db00da1584015814300f610b401a802901f217cc3038a93010e06840b685b081f329e4094402b803a049c032842b0102031c216802b25fa01b2077c065024e0074216802b00da02040d88a792642009a06dc0ef024e03e453c80db02ea181c09440ef803a049c06180650062116c20880a107ae01b206dc0ef01b62e2a094cef318e2153454941279a2e18241f7813f085a17344b18f56824b18e432f80ed0225046e5d08098822b02bc80380f0807f00fc06740fd8a5219fa06fc00d0196037c2a68c7102062e2a06fc00d1de6032a006c00d00b7020c00b80459dce025a021c04f00e90036031800d0102017c06580df008617cc07e8f8a808701140068017012e032c040805f0452010c004800f23ce016c3104043805e010a006c02f018e0204081806d14f206c406580df0ac64cb42f99181018a1d6421f800d14a2) (q (ReplayFast.packedGroup 4 0x16b2002c72d009e023c002400f80021d5c067872f003a005c2c7847d00c9002e001872f0025000e0118001002a003c2b780030b9a16240058019002e0004007801b0eea088c07e850480371414285811116b5002e3998055002e002407a801b0016137428586c10a0a02ac37a855a801700040078009003a005c02e80d9022a017c05c800b01a9006e02a8001002e002407a85710e6600ec36e86ef09ba033c02e80f88007000400a8733002e000c457898305de524c00840038002005c00e80230006006c2cb847d0249006e000801500aa0584024856f001e1b7400cc0d10a6204c200ac017003a000401180150b2208d42c7895702a211f400c8125000500661688a1900d1005600b801d00aa000401185cd0026389400a88d30b2a0f2450c847d009a192403280ce802b16340a8816100d21b741cd80fe8027000400b801d0046000c092847d0b2a04fc21b80ed00d50026000800918b610ac00b8063001b0074011810901da006a004c001158600fa003cac300010016027800f00f90006004800500261bfc00e8001000e031a004c06300190016002800788560032002c007001200140508019010100260068029000e10ac04f80a0800f0e0400383a5003200340148120800f00340318013000e00541c092e10012013c00140158032) (ReplayFast.packedGroup 2 0xc1f9800080070e24000c007002e004400080570006005c0064001800a000407285cd046a0b443bf85cd296e1d5c4b285c301e5001600b802301da0024057803301a5000e01780090002005c01180030e5a1d0c3ab80cf001622bc010800f0b66001407a80f90202)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37960 : (runProg 6 (evenMask 217) (s37960,get4 s37960 0) p37960).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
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
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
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
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h58 h61 h64 h76 h84 h95 h100 h102 h107 h110 h116 h118 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u31 := (R u95 Z1553 95)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37960 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,Z7827,(R u1 Z3 1)⟩,⟨(R Z704 u110 110),Z4948,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u95 Z1474 95),(R Z5668 u100 100),(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨Z2429,Z6810,Z2429,Z2429⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z4106,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z901 84),(R Z5253 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1734 u38 38),(R Z5804 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2657,Z6919,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z340 7),Z4364,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1082,(R Z5388 u107 107),Z1082,Z1082⟩,⟨(R u102 Z1957 102),Z6082,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u52 Z2884 52),(R Z7217 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4596 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u57 Z1242 57),Z5504,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6718,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3323,Z7516,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z749 71),(R (R Z4993 u100 100) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1545 126),(R Z5688 u100 100),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6832,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z268,Z4234,Z268,Z268⟩,⟨(R u84 Z945 84),Z5292,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1788,Z5829,Z1788,Z1788⟩,⟨(R u52 Z2678 52),Z6955,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z387,(R Z4422 u100 100),Z387,Z387⟩,⟨(R Z1125 u118 118),Z5409,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1996 7),Z6266,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),Z7303,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z593 76),Z4642,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1288,Z5547,Z1288,Z1288⟩,⟨Z2198,Z6740,Z2198,Z2198⟩,⟨Z3384,(R Z7593 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3820,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u76 Z796 76),(R Z5027 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u95 Z1600 95),(R Z5756 u107 107),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u121 Z2535 121),Z6859,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4283,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1013 84),Z5325,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1825,Z5855,Z1825,Z1825⟩,⟨(R (R Z2766 u118 118) u125 125),Z7017,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z450,(R (R Z4480 u100 100) u107 107),Z450,Z450⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5446 u100 100),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2048,Z6422,Z2048,Z2048⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7352,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z632,Z4676,Z632,Z632⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),Z5582,(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,⟨Z2253,Z6759,Z2253,Z2253⟩,⟨Z3430,Z7663,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4067,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z845 65),Z5206,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1658 u128 128),Z5779,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2596,Z6888,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z324 71),Z4319,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1053,(R Z5357 u100 100),Z1053,Z1053⟩,⟨(R Z1893 u38 38),Z5998,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2853 127),Z7081,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u76 Z481 76),Z4559,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u84 Z1213 84),(R Z5476 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2089 57),(R Z6554 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7446 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4712,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1429 84),(R Z5623 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2332,Z6786,Z2332,Z2332⟩,⟨Z3501,(R Z7750 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z714 7),Z4958,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u95 Z1484 95),(R (R Z5673 u100 100) u107 107),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u127 Z2437 127),Z6814,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨Z194,Z4114,Z194,Z194⟩,⟨(R u84 Z905 84),Z5270,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1744 102),(R Z5809 u107 107),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2661 u116 116),Z6925,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4384,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5394,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z6126,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7251 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4603 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u57 Z1253 57),Z5519,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2164,Z6723,Z2164,Z2164⟩,⟨Z3351,(R Z7527 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3725,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z774,(R Z4997 u100 100),Z774,Z774⟩,⟨(R u95 Z1581 95),(R Z5694 u100 100),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2498,Z6836,Z2498,Z2498⟩⟩,⟨⟨(R Z272 u38 38),Z4247,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u84 Z952 84),Z5305,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1803,Z5838,Z1803,Z1803⟩,⟨(R u52 (R Z2691 u20 20) 52),(R Z6972 u28 28),(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨(R u1 Z402 1),Z4432,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1129,Z5415,Z1129,Z1129⟩,⟨(R u71 Z2012 71),Z6318,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2952 121),Z7313,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z597 76),Z4651,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5556 u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2207,Z6744,Z2207,Z2207⟩,⟨Z3390,Z7612,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z800,Z5034,Z800,Z800⟩,⟨(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),Z5764,(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160)⟩,⟨(R u121 Z2544 121),Z6866,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4292,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5338,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1829,Z5864,Z1829,Z1829⟩,⟨(R Z2771 u125 125),(R Z7058 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4488 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5451 u100 100),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R Z2054 u38 38),Z6462,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u57 Z3022 57),Z7370,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z644,Z4686,Z644,Z644⟩,⟨(R u95 Z1378 95),(R Z5590 u100 100),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R Z2264 u12 12),Z6766,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3446,(R Z7689 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4083,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z856 65),Z5216,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1672 1),Z5786,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6893,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z328 71),Z4330,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1060,(R Z5361 u100 100),Z1060,Z1060⟩,⟨(R u102 Z1898 102),Z6014,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2858,Z7127,Z2858,Z2858⟩⟩,⟨⟨Z486,Z4566,Z486,Z486⟩,⟨(R u84 Z1220 84),Z5482,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2100 57),Z6614,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3206 126),(R Z7452 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z680,Z4722,Z680,Z680⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5636,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6792,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3517,(R Z7755 u28 28),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3661,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z733 71),Z4964,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1530 126),(R (R Z5677 u100 100) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2454,(R Z6819 u28 28),Z2454,Z2454⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4196,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z910,(R Z5277 u107 107),Z910,Z910⟩,⟨(R u102 Z1757 102),Z5817,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2665,(R Z6936 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z364 71),Z4400,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1105,Z5399,Z1105,Z1105⟩,⟨(R u7 Z1981 7),Z6154,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7273,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4615 u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u121 Z1270 121),(R Z5525 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2185 u110 110),Z6727,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3357,Z7571,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3732,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z781 u12 12),(R Z5012 u107 107),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z5699 u100 100),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R Z2505 u128 128),(R Z6842 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u102 Z289 102),Z4263,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z998 84),Z5317,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5843,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6988,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z422 65),Z4450,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1141 7),(R Z5431 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),Z6358,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z7326,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z609,Z4656,Z609,Z609⟩,⟨Z1336,Z5564,Z1336,Z1336⟩,⟨(R Z2212 u171 171),Z6749,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3417,Z7622,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3914,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z804,Z5043,Z804,Z804⟩,⟨(R u95 Z1635 95),Z5769,(R u95 Z1635 95),(R u95 Z1635 95)⟩,⟨(R u121 Z2551 121),Z6874,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4298,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1027,Z5346,Z1027,Z1027⟩,⟨Z1833,Z5958,Z1833,Z1833⟩,⟨Z2832,Z7064,Z2832,Z2832⟩⟩,⟨⟨(R u76 Z470 76),(R Z4500 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1196,Z5467,Z1196,Z1196⟩,⟨Z2064,(R Z6494 u28 28),Z2064,Z2064⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7413 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z650,Z4696,Z650,Z650⟩,⟨(R u95 Z1386 95),(R Z5595 u100 100),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u76 Z2287 76),Z6772,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3471,Z7713,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4091,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z884,Z5233,Z884,Z884⟩,⟨(R u65 Z1695 65),(R Z5793 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2623 52),Z6897,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u71 Z332 71),Z4340,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1070,Z5377,Z1070,Z1070⟩,⟨(R u102 Z1903 102),Z6038,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2863,Z7152,Z2863,Z2863⟩⟩,⟨⟨(R Z514 u12 12),Z4574,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1224,Z5490,Z1224,Z1224⟩,⟨(R u121 Z2119 121),Z6638,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R u95 Z3256 95) 127),Z7474,(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩,⟨⟨Z686,Z4931,Z686,Z686⟩,⟨(R u84 Z1438 84),Z5645,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2347 u125 125),Z6798,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3545,(R Z7765 u28 28),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3668,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z742 71),(R Z4979 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1539 126),(R Z5682 u100 100),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2472,Z6825,Z2472,Z2472⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4208 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z932,(R Z5283 u107 107),Z932,Z932⟩,⟨Z1767,Z5821,Z1767,Z1767⟩,⟨(R u52 Z2671 52),Z6941,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z368 71),Z4411,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1114,Z5404,Z1114,Z1114⟩,⟨(R u7 Z1990 7),Z6234,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),Z7299,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z589 76),Z4628,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u121 Z1277 121),(R Z5529 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2191,Z6732,Z2191,Z2191⟩,⟨Z3375,(R Z7589 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3795,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z788,Z5019,Z788,Z788⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z5705 u100 100),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u57 Z2512 57),(R Z6847 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4268 u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u84 Z1004 84),Z5321,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u52 Z1821 52),Z5848,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2757,(R Z6995 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z430 65),Z4464,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1161 71),Z5437,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,Z6382,Z2030,Z2030⟩,⟨(R (R u121 Z2964 121) u125 125),Z7337,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z625,Z4666,Z625,Z625⟩,⟨Z1340,Z5574,Z1340,Z1340⟩,⟨Z2245,(R Z6754 u28 28),Z2245,Z2245⟩,⟨Z3424,Z7642,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4059,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z817 1),Z5049,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1643,Z5774,Z1643,Z1643⟩,⟨(R u52 Z2564 52),Z6884,(R u52 Z2564 52),(R u52 Z2564 52)⟩⟩,⟨⟨(R u71 Z319 71),Z4306,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1046,(R Z5353 u100 100),Z1046,Z1046⟩,⟨(R u52 Z1837 52),Z5978,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2848,Z7074,Z2848,Z2848⟩⟩,⟨⟨(R u76 Z477 76),(R Z4554 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1207 u20 20),Z5471,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2076,Z6518,Z2076,Z2076⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7427,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z654,Z4702,Z654,Z654⟩,⟨(R u76 Z1423 76),Z5613,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6781,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3491,(R Z7741 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z4100,Z141,Z141⟩,⟨(R u84 Z892 84),(R (R Z5249 u100 100) u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1703 65),(R Z5798 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,Z6910,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z336 7),Z4359,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1075,(R Z5384 u107 107),Z1075,Z1075⟩,⟨Z1914,Z6058,Z1914,Z1914⟩,⟨(R u127 Z2868 127),Z7176,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z545 u107 107),Z4584,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1228,Z5496,Z1228,Z1228⟩,⟨Z2136,Z6714,Z2136,Z2136⟩,⟨Z3318,(R Z7502 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z700 u110 110),(R Z4940 u100 100),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R Z5664 u100 100),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,⟨Z2423,Z6805,Z2423,Z2423⟩,⟨Z3551,Z7802,Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,Z7829,(R u1 Z4 1)⟩,⟨Z705,Z4949,Z705,Z705⟩,⟨(R u95 Z1475 95),(R Z5669 u100 100),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u127 Z2430 127),Z6811,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z4107,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z902 84),(R Z5255 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1735 u38 38),(R Z5805 u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2658,Z6920,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z341 7),Z4371,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1088,Z5391,Z1088,Z1088⟩,⟨(R u102 Z1963 102),Z6110,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u52 Z2885 52),Z7220,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4598 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u57 Z1244 57),Z5506,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6719,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3325,Z7518,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3692,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u95 (R u71 Z751 71) 95),(R Z4994 u100 100),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u126 Z1546 126),(R Z5690 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2485,Z6833,Z2485,Z2485⟩⟩,⟨⟨(R Z269 u38 38),Z4243,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z947 84),Z5296,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1789,Z5830,Z1789,Z1789⟩,⟨(R u52 Z2680 52),(R Z6961 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4423 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1126 u118 118),Z5410,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1997 7),Z6278,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7308,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u76 Z594 76),Z4643,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5549,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2200,Z6741,Z2200,Z2200⟩,⟨Z3385,(R Z7594 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3821,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u76 Z797 76),Z5029,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1606,(R Z5758 u107 107),Z1606,Z1606⟩,⟨(R u121 Z2538 121),Z6863,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4284,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1017 84),(R Z5328 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u52 Z1826 52),Z5857,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7018,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z459,(R Z4484 u100 100),Z459,Z459⟩,⟨(R u71 Z1171 71),(R Z5447 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2051 u38 38),Z6446,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z3018,(R Z7355 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z635,Z4682,Z635,Z635⟩,⟨(R u95 Z1372 95),Z5584,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2254,Z6760,Z2254,Z2254⟩,⟨Z3441,Z7668,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4071,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z847 65),(R Z5210 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1659,Z5780,Z1659,Z1659⟩,⟨(R (R Z2607 u116 116) u118 118),Z6889,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z325 71),Z4320,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1054,(R Z5358 u100 100),Z1054,Z1054⟩,⟨(R Z1894 u38 38),Z6002,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2854,(R Z7097 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u76 Z482 76),Z4560,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u84 Z1215 84),(R Z5478 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2095 57),Z6602,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7447 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4714,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1430 76),Z5625,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2334,Z6787,Z2334,Z2334⟩,⟨Z3503,(R Z7751 u28 28),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z716 7),Z4960,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u95 Z1485 95),(R (R Z5674 u100 100) u107 107),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u127 Z2441 127),Z6815,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4115,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z906 84),Z5273,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1746,(R Z5811 u107 107),Z1746,Z1746⟩,⟨(R Z2662 u116 116),Z6926,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4386 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5395,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z6130 u28 28),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨Z2914,(R Z7254 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u76 Z582 76),(R Z4610 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u57 Z1254 57),(R Z5522 u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2171,Z6724,Z2171,Z2171⟩,⟨Z3352,Z7547,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3726,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z778,(R Z4998 u100 100),Z778,Z778⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z5695 u100 100),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6838,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R u102 Z286 102),Z4248,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z958,Z5308,Z958,Z958⟩,⟨(R (R Z1813 u100 100) u107 107),Z5839,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u52 (R Z2692 u20 20) 52),Z6975,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4434 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1132 7),(R Z5419 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),Z6322,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2953 121),Z7320,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z598 76),Z4652,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1320,(R Z5557 u107 107),Z1320,Z1320⟩,⟨Z2208,Z6745,Z2208,Z2208⟩,⟨Z3412,Z7613,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u76 Z801 76),Z5036,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5765,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2547 121),Z6868,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4294,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5340 u100 100),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u52 Z1830 52),Z5866,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2825,Z7060,Z2825,Z2825⟩⟩,⟨⟨(R Z464 u12 12),(R Z4492 u100 100),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1182,(R Z5452 u100 100),Z1182,Z1182⟩,⟨Z2055,Z6466,Z2055,Z2055⟩,⟨(R u57 Z3032 57),Z7377,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z646,Z4687,Z646,Z646⟩,⟨(R u95 Z1379 95),(R Z5591 u100 100),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R Z2268 u12 12),Z6767,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3449,(R Z7690 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4084,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z859,Z5218,Z859,Z859⟩,⟨(R u65 Z1689 65),(R Z5789 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6894,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z329 71),Z4332,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1062,(R Z5373 u107 107),Z1062,Z1062⟩,⟨(R u102 Z1899 102),Z6018,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2859 127),(R Z7130 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z491,Z4568,Z491,Z491⟩,⟨(R u84 Z1221 84),Z5485,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2102 57),Z6618,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),Z7461,(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z681,Z4723,Z681,Z681⟩,⟨(R u84 Z1435 84),Z5638,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6794,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3519,(R Z7758 u28 28),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3663,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z736 71),(R Z4967 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1533 126),(R (R Z5678 u100 100) u107 107),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2459,Z6822,Z2459,Z2459⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4199,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z915,(R Z5278 u107 107),Z915,Z915⟩,⟨Z1758,Z5818,Z1758,Z1758⟩,⟨(R u52 Z2667 52),Z6938,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z365 71),Z4402,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1107,Z5400,Z1107,Z1107⟩,⟨(R u7 Z1984 7),(R Z6194 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7274,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4616 u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u121 Z1271 121),(R Z5526 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2186,Z6728,Z2186,Z2186⟩,⟨Z3359,Z7577,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3752,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z783 u12 12),Z5014,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u95 Z1590 95),(R Z5700 u100 100),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6843 u28 28),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨Z290,Z4264,Z290,Z290⟩,⟨(R u84 Z999 84),(R Z5318 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1817 u107 107),Z5844,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6991,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z424 65),Z4451,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1145 7),Z5433,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),(R Z6362 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),Z7332,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z620,Z4662,Z620,Z620⟩,⟨Z1337,Z5568,Z1337,Z1337⟩,⟨Z2242,Z6751,Z2242,Z2242⟩,⟨Z3418,(R Z7633 u28 28),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3947,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z808,Z5044,Z808,Z808⟩,⟨(R u95 Z1637 95),Z5770,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨Z2556,Z6875,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z316 7),Z4300,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1030,Z5348,Z1030,Z1030⟩,⟨(R u52 Z1834 52),Z5962,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2838,Z7067,Z2838,Z2838⟩⟩,⟨⟨Z472,(R Z4504 u100 100),Z472,Z472⟩,⟨Z1197,Z5468,Z1197,Z1197⟩,⟨(R u102 Z2070 102),Z6502,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z3046 121),Z7416,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z651,Z4698,Z651,Z651⟩,⟨Z1391,(R Z5596 u100 100),Z1391,Z1391⟩,⟨(R (R Z2289 u100 100) u107 107),Z6774,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3472,Z7714,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4092,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z885 u20 20),(R Z5235 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1698 65),(R Z5794 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2629,Z6898,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z333 71),Z4343,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1072,Z5378,Z1072,Z1072⟩,⟨(R u102 Z1905 102),Z6042,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2864,Z7153,Z2864,Z2864⟩⟩,⟨⟨(R Z515 u12 12),Z4576,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u84 Z1225 84),Z5492,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2126 121),Z6650,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7482,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨Z689,Z4932,Z689,Z689⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5648,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2401,Z6799,Z2401,Z2401⟩,⟨Z3546,Z7797,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u95 (R u71 Z745 71) 95),Z4986,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u126 Z1541 126),(R Z5684 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6826,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z247,Z4216,Z247,Z247⟩,⟨(R Z938 u20 20),Z5285,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1770,Z5823,Z1770,Z1770⟩,⟨(R u52 Z2672 52),Z6942,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u71 Z369 71),Z4412,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1116,Z5405,Z1116,Z1116⟩,⟨(R u7 Z1992 7),Z6246,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),Z7300,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z590 76),Z4631,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u121 Z1279 121),(R Z5530 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,Z6733,Z2194,Z2194⟩,⟨Z3376,(R Z7590 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z35,Z3799,Z35,Z35⟩,⟨(R u76 Z791 76),(R Z5022 u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z5753 u107 107),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u57 Z2518 57),Z6856,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z294,Z4275,Z294,Z294⟩,⟨(R u84 Z1007 84),Z5322,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1822,Z5850,Z1822,Z1822⟩,⟨Z2758,(R Z6997 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z431 65),(R Z4474 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5441,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2035,Z6386,Z2035,Z2035⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7338,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z628,Z4667,Z628,Z628⟩,⟨Z1341,Z5575,Z1341,Z1341⟩,⟨Z2247,Z6756,Z2247,Z2247⟩,⟨Z3425,(R Z7645 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4060,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z823 1),Z5052,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1644,Z5775,Z1644,Z1644⟩,⟨Z2570,Z6885,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z320 71),Z4307,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1047,(R (R Z5354 u100 100) u107 107),Z1047,Z1047⟩,⟨(R u52 Z1838 52),Z5982,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R Z2850 u63 63),Z7075,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4555 u107 107),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u84 Z1209 84),(R Z5473 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2081 u100 100),(R Z6538 u28 28),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z3059 121),Z7429,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z657,Z4703,Z657,Z657⟩,⟨Z1424,Z5615,Z1424,Z1424⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6782,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3495,(R Z7744 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4102,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z894 84),(R Z5250 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1704 65),(R Z5799 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,Z6916,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z337 7),Z4360,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1076,(R Z5385 u107 107),Z1076,Z1076⟩,⟨Z1923,(R Z6062 u28 28),Z1923,Z1923⟩,⟨(R u127 Z2869 127),(R Z7178 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4590 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1232,Z5497,Z1232,Z1232⟩,⟨Z2140,Z6715,Z2140,Z2140⟩,⟨Z3319,Z7505,Z3319,Z3319⟩⟩,⟨⟨(R Z701 u110 110),Z4944,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R Z5665 u100 100),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R Z2425 u63 63),Z6806,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3613,Z7808,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z707 7),Z4950,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u95 Z1476 95),(R Z5670 u100 100),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨Z2431,Z6812,Z2431,Z2431⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z4110,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z903 84),(R Z5256 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1738 u38 38),(R Z5807 u107 107),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2659,(R Z6922 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z342 7),Z4372,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5392,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z6114,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨Z2888,Z7247,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z579 76),(R Z4600 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u57 Z1245 57),(R Z5509 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6720,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3326,(R Z7525 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3694,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z758,(R Z4995 u100 100),Z758,Z758⟩,⟨Z1547,(R Z5691 u100 100),Z1547,Z1547⟩,⟨Z2487,Z6834,Z2487,Z2487⟩⟩,⟨⟨(R Z270 u38 38),Z4245,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z948 84),Z5298,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1790,Z5833,Z1790,Z1790⟩,⟨(R u52 Z2683 52),Z6964,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4424 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1127 u118 118),Z5412,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2007 71),Z6294,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2949 121),Z7309,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z595 76),Z4644,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5552 u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2202,Z6742,Z2202,Z2202⟩,⟨Z3386,(R Z7596 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z798,Z5032,Z798,Z798⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z5759 u107 107),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R u121 Z2541 121),Z6864,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4288,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5334,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1827,Z5858,Z1827,Z1827⟩,⟨(R (R Z2769 u118 118) u125 125),Z7046,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z460,(R Z4485 u100 100),Z460,Z460⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5448 u100 100),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R Z2052 u38 38),Z6450,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3020 57),(R Z7358 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z638,Z4683,Z638,Z638⟩,⟨(R u95 Z1373 95),(R Z5588 u100 100),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2256,Z6764,Z2256,Z2256⟩,⟨Z3443,Z7669,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z87,(R Z4074 u100 100),Z87,Z87⟩,⟨(R u65 Z849 65),Z5212,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),Z5781,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6890,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4322 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1056,(R Z5359 u100 100),Z1056,Z1056⟩,⟨(R Z1895 u38 38),Z6006,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2855,Z7107,Z2855,Z2855⟩⟩,⟨⟨Z483,Z4562,Z483,Z483⟩,⟨Z1217,(R Z5479 u107 107),Z1217,Z1217⟩,⟨(R u57 Z2097 57),Z6606,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3120 u128 128),(R Z7448 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4715,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1431 84),Z5628,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2336,Z6788,Z2336,Z2336⟩,⟨Z3505,(R Z7753 u28 28),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3649,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z720 7),Z4961,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u95 Z1487 95),(R (R Z5675 u100 100) u107 107),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u127 Z2443 127),Z6817,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4116,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z908,Z5274,Z908,Z908⟩,⟨(R u102 Z1755 102),(R Z5812 u107 107),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2663 u116 116),Z6928,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4388 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1103,Z5397,Z1103,Z1103⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z6138,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z7256 u28 28),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4612 u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u121 Z1265 121),(R (R Z5523 u100 100) u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2177,Z6725,Z2177,Z2177⟩,⟨Z3353,Z7548,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3727,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z779 u12 12),(R Z4999 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u127 (R u95 Z1586 95) 127),(R Z5696 u100 100),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6840 u28 28),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨Z287,Z4255,Z287,Z287⟩,⟨Z969,Z5310,Z969,Z969⟩,⟨(R Z1814 u100 100),Z5840,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2719,Z6976,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z418 65),Z4443,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1135 7),Z5428,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),Z6334,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),(R Z7322 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z599,Z4654,Z599,Z599⟩,⟨Z1326,Z5562,Z1326,Z1326⟩,⟨(R Z2210 u171 171),Z6747,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3413,Z7614,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u76 Z802 76),Z5040,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u95 Z1633 95),Z5766,(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨(R u121 Z2548 121),Z6869,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4295,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5342,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1831,Z5869,Z1831,Z1831⟩,⟨Z2826,Z7061,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z467 76),(R Z4496 u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1184,(R Z5464 u107 107),Z1184,Z1184⟩,⟨(R u102 Z2058 102),Z6474,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 Z3033 57),Z7378,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z647,Z4688,Z647,Z647⟩,⟨(R u95 Z1384 95),(R Z5592 u100 100),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u76 Z2281 76),Z6768,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3469,(R Z7693 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4086 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z864,Z5220,Z864,Z864⟩,⟨(R u65 Z1692 65),(R Z5790 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2619 52),Z6895,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4335 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1064,Z5375,Z1064,Z1064⟩,⟨(R u102 Z1900 102),Z6026,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2860 127),(R Z7133 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z493,Z4571,Z493,Z493⟩,⟨Z1222,Z5486,Z1222,Z1222⟩,⟨(R u121 Z2115 121),Z6626,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 Z3254 127),Z7469,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z683,Z4724,Z683,Z683⟩,⟨(R u76 Z1436 76),Z5640,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6795,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3521,(R Z7759 u28 28),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3665,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u95 (R u71 Z739 71) 95),Z4975,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u126 Z1535 126),(R Z5680 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2461,Z6823,Z2461,Z2461⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4204,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z917,(R Z5280 u107 107),Z917,Z917⟩,⟨(R Z1762 u100 100),Z5819,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u52 Z2668 52),Z6939,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z366 71),Z4403,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1108,Z5401,Z1108,Z1108⟩,⟨(R u7 Z1986 7),Z6202,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7295,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z587 76),Z4624,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u121 Z1274 121),(R Z5527 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2187 u110 110),Z6730,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3372,(R Z7578 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z784 u12 12),Z5015,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u95 Z1591 95),(R Z5702 u100 100),(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨Z2507,(R Z6844 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u102 Z291 102),(R Z4266 u100 100),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u84 Z1001 84),Z5319,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1819,Z5845,Z1819,Z1819⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6993 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z427 65),Z4459,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1148 7),(R Z5434 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z6370,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),(R Z7333 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z621,Z4663,Z621,Z621⟩,⟨Z1338,Z5570,Z1338,Z1338⟩,⟨Z2243,Z6752,Z2243,Z2243⟩,⟨Z3420,Z7636,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3955,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z811,Z5045,Z811,Z811⟩,⟨(R u95 Z1638 95),Z5771,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2560,Z6878,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z317 7),Z4303,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1032,Z5349,Z1032,Z1032⟩,⟨(R u52 Z1835 52),Z5970,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R Z2846 u63 63),Z7070,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨Z473,(R Z4506 u100 100),Z473,Z473⟩,⟨(R Z1203 u20 20),Z5469,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u102 Z2071 102),Z6506,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z3048 121),Z7418,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z652,Z4700,Z652,Z652⟩,⟨Z1421,Z5610,Z1421,Z1421⟩,⟨Z2295,Z6775,Z2295,Z2295⟩,⟨Z3475,Z7717,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4098,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z887 u20 20),Z5245,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1700 65),(R Z5796 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,Z6900,Z2632,Z2632⟩⟩,⟨⟨Z334,Z4344,Z334,Z334⟩,⟨Z1073,Z5380,Z1073,Z1073⟩,⟨Z1909,Z6046,Z1909,Z1909⟩,⟨(R u127 Z2865 127),Z7154,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z519,Z4580,Z519,Z519⟩,⟨(R u84 Z1226 84),Z5494,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2128 121),Z6686,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7491 u28 28),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z692,Z4933,Z692,Z692⟩,⟨Z1447,Z5650,Z1447,Z1447⟩,⟨Z2402,Z6801,Z2402,Z2402⟩,⟨Z3547,Z7798,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z746 71),Z4989,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1542 126),(R Z5685 u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6829 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z261,(R Z4220 u107 107),Z261,Z261⟩,⟨(R Z940 u20 20),Z5287,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1773,Z5825,Z1773,Z1773⟩,⟨(R u52 Z2674 52),Z6945,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u71 Z370 71),Z4415,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1119,Z5406,Z1119,Z1119⟩,⟨(R u7 Z1993 7),(R Z6254 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z7301,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z591 76),Z4632,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u121 Z1280 121),Z5544,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,Z6735,Z2196,Z2196⟩,⟨Z3380,(R Z7591 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z794,(R Z5024 u107 107),Z794,Z794⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z5754 u107 107),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u57 Z2521 57),Z6857,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4276,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1008 84),Z5323,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1823,Z5853,Z1823,Z1823⟩,⟨Z2761,Z7009,Z2761,Z2761⟩⟩,⟨⟨Z436,(R Z4476 u100 100),Z436,Z436⟩,⟨(R u71 Z1165 71),(R Z5444 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2036,(R Z6410 u28 28),Z2036,Z2036⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7340,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z629,Z4668,Z629,Z629⟩,⟨Z1355,Z5578,Z1355,Z1355⟩,⟨Z2248,Z6757,Z2248,Z2248⟩,⟨Z3427,(R Z7648 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4063,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z840 65),Z5054,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1646,Z5776,Z1646,Z1646⟩,⟨(R u52 Z2576 52),Z6886,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u71 Z321 71),Z4308,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1049,(R Z5355 u100 100),Z1049,Z1049⟩,⟨Z1871,Z5986,Z1871,Z1871⟩,⟨(R Z2851 u63 63),Z7076,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4556 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1210,(R Z5474 u107 107),Z1210,Z1210⟩,⟨Z2083,(R Z6542 u28 28),Z2083,Z2083⟩,⟨Z3071,Z7437,Z3071,Z3071⟩⟩,⟨⟨Z663,Z4704,Z663,Z663⟩,⟨(R u84 Z1425 84),(R Z5618 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6783 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3498,(R Z7748 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4103,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z897,(R Z5251 u100 100),Z897,Z897⟩,⟨Z1712,(R Z5800 u107 107),Z1712,Z1712⟩,⟨Z2655,Z6917,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z338 7),Z4362,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1077,(R Z5386 u107 107),Z1077,Z1077⟩,⟨(R u102 Z1951 102),Z6070,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2874,Z7181,Z2874,Z2874⟩⟩,⟨⟨(R u76 Z574 76),(R Z4592 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1235,Z5500,Z1235,Z1235⟩,⟨Z2145,Z6716,Z2145,Z2145⟩,⟨Z3321,Z7506,Z3321,Z3321⟩⟩,⟨⟨(R Z702 u110 110),Z4946,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R Z5666 u100 100),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R Z2426 u63 63),Z6807,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3632,Z7819,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z710 7),(R Z4954 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1481,(R (R Z5672 u100 100) u107 107),Z1481,Z1481⟩,⟨(R u127 Z2435 127),Z6813,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4112,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z904 84),(R Z5268 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1743 102),(R Z5808 u107 107),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2660 u116 116),Z6924,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4376 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5393,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6122,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u52 Z2897 52),(R Z7250 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4602 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u57 Z1248 57),Z5517,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6721 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3328,(R Z7526 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z768,(R Z4996 u100 100),Z768,Z768⟩,⟨(R u95 Z1580 95),(R Z5693 u100 100),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨Z2489,Z6835,Z2489,Z2489⟩⟩,⟨⟨(R Z271 u38 38),Z4246,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u84 Z950 84),Z5301,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1791,Z5835,Z1791,Z1791⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6965,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u1 Z398 1),Z4431,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1128 u118 118),Z5413,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2010 71),(R Z6310 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2951 121),(R Z7310 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z596 76),Z4650,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5555 u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2204,Z6743,Z2204,Z2204⟩,⟨Z3388,Z7605,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z799,Z5033,Z799,Z799⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z5762,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R u121 Z2542 121),Z6865,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4290,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5336,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u52 Z1828 52),Z5860,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7056,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4486 u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u71 Z1174 71),(R Z5449 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2053 u38 38),(R Z6454 u28 28),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z3021 57),(R Z7359 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z641,Z4684,Z641,Z641⟩,⟨Z1375,(R (R Z5589 u100 100) u107 107),Z1375,Z1375⟩,⟨Z2259,Z6765,Z2259,Z2259⟩,⟨Z3445,Z7672,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z88,(R Z4076 u100 100),Z88,Z88⟩,⟨(R u65 Z854 65),(R Z5213 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1666 1),Z5784,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2611 u118 118),(R Z6891 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4324 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1058,(R Z5360 u100 100),Z1058,Z1058⟩,⟨Z1897,Z6010,Z1897,Z1897⟩,⟨(R u127 Z2856 127),Z7122,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z485,Z4564,Z485,Z485⟩,⟨(R u84 Z1219 84),Z5481,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2099 57),Z6610,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3121 u116 116),(R Z7449 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z679,Z4716,Z679,Z679⟩,⟨(R u76 Z1432 76),Z5630,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2339,Z6790,Z2339,Z2339⟩,⟨Z3506,(R Z7754 u28 28),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z723 7),Z4962,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1498 u125 125),(R (R Z5676 u100 100) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2449 u107 107),Z6818,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4192,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z909,Z5275,Z909,Z909⟩,⟨(R u102 Z1756 102),(R Z5814 u107 107),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2664 u116 116),Z6934,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4399,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1104,Z5398,Z1104,Z1104⟩,⟨Z1977,Z6142,Z1977,Z1977⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7265,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4614 u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u121 Z1268 121),(R Z5524 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2183 u110 110),Z6726,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3355,(R Z7568 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z780 u12 12),(R Z5000 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z5698 u100 100),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6841 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u102 Z288 102),Z4260,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u84 Z997 84),(R Z5315 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5841,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2735,Z6978,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z421 65),Z4447,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1139 7),Z5429,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),Z6354,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),Z7325,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z603,Z4655,Z603,Z603⟩,⟨Z1331,Z5563,Z1331,Z1331⟩,⟨(R Z2211 u171 171),Z6748,(R Z2211 u171 171),(R Z2211 u171 171)⟩,⟨Z3415,Z7617,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u76 Z803 76),Z5042,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u95 Z1634 95),Z5768,(R u95 Z1634 95),(R u95 Z1634 95)⟩,⟨(R u121 Z2550 121),Z6870,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4296,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1023,Z5344,Z1023,Z1023⟩,⟨(R u52 Z1832 52),Z5954,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2829,Z7062,Z2829,Z2829⟩⟩,⟨⟨(R u76 Z469 76),(R Z4498 u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1191,Z5466,Z1191,Z1191⟩,⟨(R u102 Z2059 102),Z6478,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u57 Z3034 57),Z7404,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z649,Z4695,Z649,Z649⟩,⟨(R u95 Z1385 95),(R Z5593 u100 100),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R u76 Z2284 76),(R Z6769 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3470,Z7705,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4088 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,(R Z5223 u100 100),Z882,Z882⟩,⟨(R u65 Z1694 65),(R Z5791 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2620 52),Z6896,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4336 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1067,Z5376,Z1067,Z1067⟩,⟨(R u102 Z1902 102),Z6030,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u127 Z2862 127),Z7145,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z512,Z4572,Z512,Z512⟩,⟨Z1223,Z5488,Z1223,Z1223⟩,⟨(R u121 Z2117 121),Z6634,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u95 Z3255 95) 127),Z7470,(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩⟩,⟨⟨Z684,(R Z4925 u100 100),Z684,Z684⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5641,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6796 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3522,(R Z7762 u28 28),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3666,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z740 71),Z4977,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1536 126),(R Z5681 u100 100),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2463,Z6824,Z2463,Z2463⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4207 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z928,(R Z5282 u107 107),Z928,Z928⟩,⟨Z1765,Z5820,Z1765,Z1765⟩,⟨(R u52 Z2669 52),Z6940,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 Z367 71),Z4404,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1110,Z5403,Z1110,Z1110⟩,⟨(R u7 Z1987 7),Z6206,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),(R Z7297 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z588 76),Z4626,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u121 Z1276 121),(R Z5528 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2188 u110 110),Z6731,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3373,Z7587,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3757,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z785 76),Z5017,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5703 u100 100),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u57 Z2509 57),(R Z6845 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4267 u100 100),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z1002 84),Z5320,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1820,Z5847,Z1820,Z1820⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6994 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z428 65),Z4463,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1158 71),Z5435,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),Z6374,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),Z7336,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z624,Z4664,Z624,Z624⟩,⟨Z1339,Z5572,Z1339,Z1339⟩,⟨Z2244,Z6753,Z2244,Z2244⟩,⟨Z3422,Z7639,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4055,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z814 1),Z5048,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u95 Z1640 95),Z5772,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u52 Z2563 52),Z6880,(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨(R u71 Z318 71),Z4304,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1044,Z5350,Z1044,Z1044⟩,⟨Z1836,Z5974,Z1836,Z1836⟩,⟨(R Z2847 u63 63),(R Z7072 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z476,(R Z4508 u100 100),Z476,Z476⟩,⟨(R Z1205 u20 20),Z5470,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u102 Z2072 102),Z6514,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7424 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z653,Z4701,Z653,Z653⟩,⟨(R u84 Z1422 84),Z5611,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2310,Z6780,Z2310,Z2310⟩,⟨Z3489,Z7722,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4099,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z891 84),(R Z5248 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1701 65),(R Z5797 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2633,Z6902,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z335 7),Z4356,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1074,(R Z5383 u107 107),Z1074,Z1074⟩,⟨Z1911,Z6054,Z1911,Z1911⟩,⟨(R u127 Z2866 127),Z7155,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u76 Z522 76),Z4583,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 Z1227 84),Z5495,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2131 u107 107),Z6713,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3317,Z7494,Z3317,Z3317⟩⟩,⟨⟨Z695,Z4935,Z695,Z695⟩,⟨Z1464,(R (R Z5663 u100 100) u107 107),Z1464,Z1464⟩,⟨Z2408,Z6803,Z2408,Z2408⟩,⟨Z3550,Z7799,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u95 (R u71 Z748 71) 95),(R Z4992 u100 100),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u126 Z1544 126),(R Z5687 u100 100),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6831,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z264,Z4227,Z264,Z264⟩,⟨(R Z942 u20 20),Z5290,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1787,Z5826,Z1787,Z1787⟩,⟨(R u52 Z2677 52),Z6953,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z386,Z4416,Z386,Z386⟩,⟨(R Z1124 u118 118),Z5408,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1995 7),Z6262,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),Z7302,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z592 76),Z4640,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1282,Z5545,Z1282,Z1282⟩,⟨Z2197,(R Z6738 u28 28),Z2197,Z2197⟩,⟨Z3382,(R Z7592 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3818,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u76 Z795 76),(R Z5026 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5755 u107 107),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R u57 Z2522 57),Z6858,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4280 u107 107),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z1010 84),Z5324,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u52 Z1824 52),Z5854,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2764,Z7016,Z2764,Z2764⟩⟩,⟨⟨Z440,(R (R Z4478 u100 100) u107 107),Z440,Z440⟩,⟨(R u71 Z1167 71),(R (R Z5445 u100 100) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2047,Z6418,Z2047,Z2047⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7342,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z631,Z4674,Z631,Z631⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),Z5579,(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,⟨Z2250,Z6758,Z2250,Z2250⟩,⟨Z3428,Z7660,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4064,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z843 65),(R Z5196 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1649,Z5777,Z1649,Z1649⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6887,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z322 71),Z4316,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1051,(R Z5356 u100 100),Z1051,Z1051⟩,⟨Z1888,(R Z5990 u28 28),Z1888,Z1888⟩,⟨Z2852,Z7078,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z480 76),Z4558,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1212,(R Z5475 u107 107),Z1212,Z1212⟩,⟨(R u57 Z2086 57),(R Z6550 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7445 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4711,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5620 u107 107),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R (R Z2321 u61 61) u173 173),Z6785,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3500,(R Z7749 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4104,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z899,(R Z5252 u100 100),Z899,Z899⟩,⟨Z1726,(R Z5802 u107 107),Z1726,Z1726⟩,⟨Z2656,Z6918,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z339 7),Z4363,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1079,(R Z5387 u107 107),Z1079,Z1079⟩,⟨(R u102 Z1954 102),Z6074,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2878,Z7197,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z576 76),(R Z4594 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u57 Z1239 57),Z5501,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,Z6717,Z2151,Z2151⟩,⟨Z3322,Z7508,Z3322,Z3322⟩⟩,⟨⟨(R Z703 u110 110),Z4947,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5667 u100 100),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2427 u63 63),(R Z6808 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3633,Z7823,Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37960 ok37960)
