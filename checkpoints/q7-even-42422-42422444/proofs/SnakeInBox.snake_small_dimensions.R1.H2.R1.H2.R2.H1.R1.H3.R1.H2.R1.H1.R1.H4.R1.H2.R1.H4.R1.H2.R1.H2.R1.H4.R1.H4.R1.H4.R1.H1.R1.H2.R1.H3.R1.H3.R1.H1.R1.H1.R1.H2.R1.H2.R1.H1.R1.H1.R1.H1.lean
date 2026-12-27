import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s38991 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008905281637974068) (lf 155653) (lf 155653)) (node (lf 88521357631641) (lf 7822230229749414133804) (lf 88521357631641) (lf 88521357631641)) (node (lf 4228259873) (lf 1117024663345496176) (lf 4228259873) (lf 4228259873)) (node (lf 57181383196708) (lf 134704670769240) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 352267) (lf 6641602569237720039448) (lf 352267) (lf 352267)) (node (lf 100616656707747) (lf 7822257255745224917044) (lf 100616656707747) (lf 100616656707747)) (node (lf 1613961) (lf 1130484879725854732) (lf 1613961) (lf 1613961)) (node (lf 7449960495) (lf 972865486348091414) (lf 7449960495) (lf 7449960495))) (node (node (lf 10403094675) (lf 1116976278525394968) (lf 10403094675) (lf 10403094675)) (node (lf 26941055082509) (lf 9150503894947532996662) (lf 26941055082509) (lf 26941055082509)) (node (lf 1974477) (lf 138004682096662) (lf 1974477) (lf 1974477)) (node (lf 1153058410315284696) (lf 8781505959779352690736) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 972865490711117960) (lf 6715425583125804515368) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1482805) (lf 1026938376475672652) (lf 1482805) (lf 1482805)) (node (lf 16711950553) (lf 1130511269750145062) (lf 16711950553) (lf 16711950553)) (lf 3244315))) (node (node (node (lf 1335443) (lf 1008922873824018516) (lf 1335443) (lf 1335443)) (node (lf 6644097059) (lf 837764094731173932) (lf 6644097059) (lf 6644097059)) (node (lf 15235342531) (lf 8486529217773582450784) (lf 15235342531) (lf 15235342531)) (node (lf 65428391780391) (lf 74773770190856) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 918828892453732493) (lf 810731501850624024) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 22542605918217) (lf 8412670159695316156468) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813212455107) (lf 1130512367516958732) (lf 113813212455107) (lf 113813212455107)) (node (lf 17248952559) (lf 999917870841004054) (lf 17248952559) (lf 17248952559))) (node (node (lf 117108525670547) (lf 6715371533333206204444) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 1035927976699183158) (lf 3288719399) (lf 3288719399)) (node (lf 14430134419) (lf 134700510019610) (lf 14430134419) (lf 14430134419)) (node (lf 7986733119) (lf 8781623061066245931070) (lf 7986733119) (lf 7986733119))) (node (node (lf 102815008792731) (lf 8264961092519480180776) (lf 102815008792731) (lf 102815008792731)) (node (lf 12752183462) (lf 1117004865827848268) (lf 12752183462) (lf 12752183462)) (node (lf 14832804045) (lf 1130512369530224682) (lf 14832804045) (lf 14832804045)) (lf 3326251))) (node (node (node (lf 10000343173) (lf 136347495645191) (lf 10000343173) (lf 10000343173)) (node (lf 88253503491431971867082756) (lf 1117010366875762732) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840311491) (lf 1080990361923174502) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498665) (lf 7969786148149640167432) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1433745) (lf 8855256894083166552088) (lf 1433745) (lf 1433745)) (node (lf 57727649128457) (lf 1080962874132348980) (lf 57727649128457) (lf 57727649128457)) (node (lf 112713566560397) (lf 1103473178103300116) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056439) (lf 8781623044573571514400) (lf 2056439) (lf 2056439))) (node (node (lf 7822230220957683957892) (lf 819740900128636956) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226791) (lf 1080963973644107830) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406084) (lf 1130514567882424352) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3260675)) (node (node (lf 88521223397517) (lf 8412670153098246389800) (lf 88521223397517) (lf 88521223397517)) (node (lf 335897) (lf 1008922871877861460) (lf 335897) (lf 335897)) (node (lf 122609909481630) (lf 1130534360165761072) (lf 122609909481630) (lf 122609909481630)) (lf 3318163))) (node (node (node (lf 1630343) (lf 8486204919017992585240) (lf 1630343) (lf 1630343)) (node (lf 125905692565637) (lf 8855473077860397006892) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736546106338197510) (lf 1103478674856214536) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 60480320782378) (lf 720652913172807692) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 9731940489) (lf 8486457120597125791768) (lf 9731940489) (lf 9731940489)) (node (lf 90067113590792198824411146) (lf 9150666023434607001652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695943) (lf 134701180551190) (lf 1695943) (lf 1695943)) (node (lf 974903) (lf 8191210143922015158310) (lf 974903) (lf 974903))) (node (node (lf 48929945346057) (lf 8486529180390187106332) (lf 48929945346057) (lf 48929945346057)) (node (lf 132503030849709) (lf 1008908578226700346) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769369) (lf 1103490771363348516) (lf 66526963769369) (lf 66526963769369)) (lf 3211535)) (node (node (lf 6375596059) (lf 1116985074618417192) (lf 6375596059) (lf 6375596059)) (node (lf 1564735) (lf 131955757547610) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 1103512763743715396) (lf 6913040483) (lf 6913040483)) (lf 1008889888475185176)))) (node (node (node (node (lf 286731) (lf 1116991672695062580) (lf 286731) (lf 286731)) (node (lf 123705863938201) (lf 8486313016404165951532) (lf 123705863938201) (lf 123705863938201)) (node (lf 4765294659) (lf 1080987063388209242) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820260004) (lf 1130534363252768862) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 42334217805837) (lf 774702704831594520) (lf 42334217805837) (lf 42334217805837)) (node (lf 127005875314855) (lf 837768493851426868) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 1130491476795719692) (lf 1663051) (lf 1663051)) (node (lf 131957436235982) (lf 972868784883023894) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1220629) (lf 8855446045267516456984) (lf 1220629) (lf 1220629)) (node (lf 26391299260428) (lf 8486457137089800208438) (lf 26391299260428) (lf 26391299260428)) (node (lf 16174915729) (lf 1130493676758532122) (lf 16174915729) (lf 16174915729)) (node (lf 2105595) (lf 8781650074967428808752) (lf 2105595) (lf 2105595))) (node (node (lf 972865490711117960) (lf 810740297943646248) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 29140413874196) (lf 1117010369023246412) (lf 29140413874196) (lf 29140413874196)) (node (lf 9150593986187843240088) (lf 1130514568285077542) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3195173))) (node (node (node (lf 1089541) (lf 123159664713824) (lf 1089541) (lf 1089541)) (node (lf 11476967587) (lf 8486421102795223040044) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 1035951066711900256) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 7010483398720960593928) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385041) (lf 810731502924365848) (lf 385041) (lf 385041)) (node (lf 57727649128487) (lf 9150539922645040398388) (lf 57727649128487) (lf 57727649128487)) (node (lf 13691871426) (lf 1103503963892465676) (lf 13691871426) (lf 13691871426)) (node (lf 1153054011731837104) (lf 720660609754202138) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 117108525703317) (lf 963864888726618140) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 8412724203990356328502) (lf 4228243499) (lf 4228243499)) (node (lf 46734814781461) (lf 1130493677161185312) (lf 46734814781461) (lf 46734814781461)) (node (lf 7919616062) (lf 1071964470836527172) (lf 7919616062) (lf 7919616062))) (node (node (lf 86871888846994) (lf 8855256902879259574312) (lf 86871888846994) (lf 86871888846994)) (node (lf 135252682399910) (lf 1026938377012543572) (lf 135252682399910) (lf 135252682399910)) (node (lf 1826911) (lf 1130525563669954602) (lf 1826911) (lf 1826911)) (lf 3195205))) (node (node (node (lf 11074117765) (lf 123154362876000) (lf 11074117765) (lf 11074117765)) (node (lf 125905424130211) (lf 94565114265644) (lf 125905424130211) (lf 125905424130211)) (node (lf 15369674949) (lf 1130480481410842632) (lf 15369674949) (lf 15369674949)) (node (lf 66528037642341) (lf 8191210127429340741640) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695879) (lf 9150422813661565763608) (lf 1695879) (lf 1695879)) (node (lf 97318121824393) (lf 1008905279691817012) (lf 97318121824393) (lf 97318121824393)) (node (lf 14832738445) (lf 1103486372243030036) (lf 14832738445) (lf 14832738445)) (node (lf 2056403) (lf 6494001601647080685604) (lf 2056403) (lf 2056403))) (node (node (lf 10256632912558071889926) (lf 819740901202378780) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 62125695688749) (lf 8486421110491804434490) (lf 62125695688749) (lf 62125695688749)) (node (lf 9003002018649834291348) (lf 134700912672800) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3350935)) (node (node (lf 121506572181645) (lf 9150539916047970631720) (lf 121506572181645) (lf 121506572181645)) (node (lf 1531963) (lf 1026937270387376212) (lf 1531963) (lf 1531963)) (node (lf 53332622901280) (lf 1130514569895690302) (lf 53332622901280) (lf 53332622901280)) (lf 3211631))) (node (node (node (lf 9740061023700435124228) (lf 6641584554839210524696) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8412490009117514285188) (lf 9150666019036560490540) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503843527) (lf 1103489669972656136) (lf 15503843527) (lf 15503843527)) (node (lf 16175177901) (lf 720657306387398676) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715081) (lf 117657945456664) (lf 10805715081) (lf 10805715081)) (node (lf 102816082665643) (lf 8264979114614571089974) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 138000118136854) (lf 14966972619) (lf 14966972619)) (node (lf 16712130743) (lf 8781559997477323096102) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677893641) (lf 9150620974244193681436) (lf 1677893641) (lf 1677893641)) (node (lf 132503030833297) (lf 9150611983537613340730) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441764505) (lf 1103500666968145956) (lf 119311441764505) (lf 119311441764505)) (lf 3326223)) (node (node (lf 10805829787) (lf 9150593959243499175976) (lf 10805829787) (lf 10805829787)) (node (lf 4228309039) (lf 123159664476256) (lf 4228309039) (lf 4228309039)) (node (lf 15504023779) (lf 134703462809670) (lf 15504023779) (lf 15504023779)) (lf 819740903148535836)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035927978913873974) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008894837821505680) (lf 7822239236948668891180) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5570650179) (lf 1080989262411497562) (lf 5570650179) (lf 5570650179)) (node (lf 1892455) (lf 666607513118081032) (lf 1892455) (lf 1892455))) (node (node (lf 95118293082253) (lf 774702705905336344) (lf 95118293082253) (lf 95118293082253)) (node (lf 6715398561535624495238) (lf 918833286070501428) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 58829040083011) (lf 1130494775330652172) (lf 58829040083011) (lf 58829040083011)) (node (lf 1080995317645164718) (lf 891809487940616214) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 46732801187861) (lf 8855464059666025971736) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318390243469) (lf 117659958722614) (lf 97318390243469) (lf 97318390243469)) (node (lf 16175079569) (lf 1130500273828397082) (lf 16175079569) (lf 16175079569)) (node (lf 2105581) (lf 8781532989073698357310) (lf 2105581) (lf 2105581))) (node (node (lf 50031738724379) (lf 810740299017388072) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499191) (lf 1008918473831350348) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 134701315325990) (lf 50033349713947) (lf 50033349713947)) (lf 3260711))) (node (node (node (lf 4630585349) (lf 14362402922) (lf 4630585349) (lf 4630585349)) (node (lf 15235113123) (lf 8412670155297269645356) (lf 15235113123) (lf 15235113123)) (node (lf 46734412128261) (lf 1117015860944126048) (lf 46734412128261) (lf 46734412128261)) (node (lf 1108016365720846534) (lf 6125057697579801018376) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 647179) (lf 7527091320773662916632) (lf 647179) (lf 647179)) (node (lf 3288670245) (lf 1035945574119817268) (lf 3288670245) (lf 3288670245)) (node (lf 5167988804) (lf 1103512759985618956) (lf 5167988804) (lf 5167988804)) (node (lf 811091) (lf 7010528447911373914144) (lf 811091) (lf 811091))) (node (node (lf 99516339626117) (lf 963869286773194780) (lf 99516339626117) (lf 99516339626117)) (node (lf 7449600047) (lf 9150593966940080570422) (lf 7449600047) (lf 7449600047)) (node (lf 46734747664404) (lf 1130496975696117792) (lf 46734747664404) (lf 46734747664404)) (node (lf 17248952545) (lf 8191327257303536304202) (lf 17248952545) (lf 17248952545))) (node (node (lf 1286173) (lf 9150422822457658785832) (lf 1286173) (lf 1286173)) (node (lf 450585) (lf 1117010369560117332) (lf 450585) (lf 450585)) (node (lf 6376087631) (lf 1103489672657010736) (lf 6376087631) (lf 6376087631)) (lf 3260743))) (node (node (node (lf 13221798021) (lf 126452897759334) (lf 13221798021) (lf 13221798021)) (node (lf 99517413531813) (lf 1008900881645305900) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747289221) (lf 1130488177992351752) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282196226605860044900) (lf 720652908340887564) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 927837191354318982) (lf 8412634115505134338072) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 792726454291169416) (lf 1026919678201331764) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1695823) (lf 1130514567077117972) (lf 1695823) (lf 1695823)) (node (lf 2007269) (lf 8781442902787499622436) (lf 2007269) (lf 2007269))) (node (node (lf 18143619768341) (lf 837755298638151708) (lf 18143619768341) (lf 18143619768341)) (node (lf 62125695672361) (lf 9150539925943575281722) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108007568621101266) (lf 1103473179177041956) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3260681)) (node (node (lf 990879889489035404) (lf 1035945573314510888) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 34088820293674) (lf 9150621005030519259220) (lf 34088820293674) (lf 34088820293674)) (node (lf 123710025179297) (lf 134702925938750) (lf 123710025179297) (lf 123710025179297)) (lf 3252619))) (node (node (node (lf 11342520453) (lf 963862689434894360) (lf 11342520453) (lf 11342520453)) (node (lf 1368103) (lf 963870387895451700) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 1103500665089097736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080994217999302828) (lf 720660604922314774) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1319057) (lf 117657945587736) (lf 1319057) (lf 1319057)) (node (lf 95669055742114) (lf 9150422830154240180278) (lf 95669055742114) (lf 95669055742114)) (node (lf 16040845519) (lf 138001863180310) (lf 16040845519) (lf 16040845519)) (node (lf 1117028512710705334) (lf 7305766430581369323562) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 48930482233353) (lf 963864889531924520) (lf 48930482233353) (lf 48930482233353)) (node (lf 8855234388183685070992) (lf 1080966172667363386) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16711885015) (lf 137999715991588) (lf 16711885015) (lf 16711885015)) (lf 3162391)) (node (node (lf 14966579355) (lf 1035920280386322472) (lf 14966579355) (lf 14966579355)) (node (lf 105015911309471) (lf 125358687731812) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504007331) (lf 1130522267282505802) (lf 15504007331) (lf 15504007331)) (lf 92368037298216)))) (node (node (node (node (lf 1597573) (lf 102263641948218) (lf 1597573) (lf 1597573)) (node (lf 2617548835) (lf 8412535047308448284716) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 1117019159478976602) (lf 14161584323) (lf 14161584323)) (node (lf 65427989127239) (lf 720650709317632008) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 112711552966797) (lf 6862999526919656341528) (lf 112711552966797) (lf 112711552966797)) (node (lf 8486322024707295297670) (lf 8855355988668131672116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 1103486371706159116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584202856) (lf 891817184522125334) (lf 7584202856) (lf 7584202856))) (node (node (lf 86321931657363) (lf 9150620972045170425880) (lf 86321931657363) (lf 86321931657363)) (node (lf 1062944631225090188) (lf 117659958853686) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430150867) (lf 1130512368456482842) (lf 14430150867) (lf 14430150867)) (node (lf 1941725) (lf 8781541996272953114686) (lf 1941725) (lf 1941725))) (node (node (lf 85232590831888008332066826) (lf 7527091329569755938856) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638307680295) (lf 9150611993433217990732) (lf 34638307680295) (lf 34638307680295)) (node (lf 50033282596890) (lf 1130500274902138922) (lf 50033282596890) (lf 50033282596890)) (lf 3195179))) (node (node (node (lf 2483200005) (lf 126450683035659) (lf 2483200005) (lf 2483200005)) (node (lf 29140078370853) (lf 1008923975818674220) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758931139) (lf 9150621013826612281444) (lf 13758931139) (lf 13758931139)) (node (lf 1108016365720617126) (lf 6494001586253917896712) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 647215) (lf 8264961083723387158552) (lf 647215) (lf 647215)) (node (lf 7046766629) (lf 1008905279020679220) (lf 7046766629) (lf 7046766629)) (node (lf 13758980293) (lf 1130488178797658132) (lf 13758980293) (lf 13758980293)) (node (lf 2023669) (lf 7969849211738563002400) (lf 2023669) (lf 2023669))) (node (node (lf 6641530511650192507012) (lf 9150395794262824747036) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 9150611981338590085174) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 1130511269347491872) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 1071975465952804952) (lf 3195139) (lf 3195139))) (node (node (lf 18143888187405) (lf 8486421100596199784488) (lf 18143888187405) (lf 18143888187405)) (node (lf 434201) (lf 1080980466318393428) (lf 434201) (lf 434201)) (node (lf 123160269340878) (lf 1103500667773452336) (lf 123160269340878) (lf 123160269340878)) (lf 3195211))) (node (node (node (lf 319495) (lf 6198808653873847435288) (lf 319495) (lf 319495)) (node (lf 125906229469349) (lf 1026915280154820652) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 1130493675550572552) (lf 1630279) (lf 1630279)) (node (lf 61030076604459) (lf 6493947545257412608012) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473613) (lf 963886878691065880) (lf 3288473613) (lf 3288473613)) (node (lf 1400875) (lf 8855473082258443518004) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 1130534358286712852) (lf 6375989319) (lf 6375989319)) (node (lf 991351) (lf 792724800862027814) (lf 991351) (lf 991351))) (node (node (lf 18143619768329) (lf 1035945572509204508) (lf 18143619768329) (lf 18143619768329)) (node (lf 62125695639569) (lf 1117010367815286842) (lf 62125695639569) (lf 62125695639569)) (node (lf 1777753) (lf 1130500274499485732) (lf 1777753) (lf 1777753)) (lf 3244301)) (node (node (lf 4228128799) (lf 1008898681950912552) (lf 4228128799) (lf 4228128799)) (node (lf 137451705688234) (lf 123159664394330) (lf 137451705688234) (lf 137451705688234)) (node (lf 141302345441441) (lf 1103500669115629636) (lf 141302345441441) (lf 141302345441441)) (lf 810731504870522904))) (node (node (node (lf 11342651529) (lf 8486258962213521129496) (lf 11342651529) (lf 11342651529)) (node (lf 88859811084653856798556166) (lf 8486322028001467220020) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1777863) (lf 137997836943368) (lf 1777863) (lf 1777863)) (node (lf 7584211047) (lf 792721498568917014) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812111379) (lf 1026904284635807768) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 8265060179407863906358) (lf 1417261) (lf 1417261)) (node (lf 1843407) (lf 138003205521430) (lf 1843407) (lf 1843407)) (node (lf 8121032793) (lf 8781559999676346351658) (lf 8121032793) (lf 8121032793))) (node (node (lf 119307817394325) (lf 8486276985408123666472) (lf 119307817394325) (lf 119307817394325)) (node (lf 3691421747) (lf 8486457149184428113996) (lf 3691421747) (lf 3691421747)) (node (lf 123709622493337) (lf 1130496976098770982) (lf 123709622493337) (lf 123709622493337)) (lf 3293463)) (node (node (lf 2214830105) (lf 1116985074618548264) (lf 2214830105) (lf 2214830105)) (node (lf 105015575691422) (lf 1080990368768327782) (lf 105015575691422) (lf 105015575691422)) (node (lf 57731139018789) (lf 138002266128458) (lf 57731139018789) (lf 57731139018789)) (lf 819754097288069172))))) (node (node (node (node (node (lf 286725) (lf 1035926879402246196) (lf 286725) (lf 286725)) (node (lf 123705863954589) (lf 810742496966901804) (lf 123705863954589) (lf 123705863954589)) (node (lf 401441) (lf 1026943867054456922) (lf 401441) (lf 401441)) (node (lf 130307497681093) (lf 1130534362850115672) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 614411) (lf 6715389545532692463640) (lf 614411) (lf 614411)) (node (lf 127004935774371) (lf 837768492777685044) (lf 127004935774371) (lf 127004935774371)) (node (lf 14564237449) (lf 137998104707084) (lf 14564237449) (lf 14564237449)) (node (lf 110620845065368920025317422) (lf 999887084514967574) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161191059) (lf 8412724187497681911832) (lf 14161191059) (lf 14161191059)) (node (lf 26391299309604) (lf 963886880704331830) (lf 26391299309604) (lf 26391299309604)) (node (lf 1679505) (lf 1103469879971020826) (lf 1679505) (lf 1679505)) (node (lf 136905708437720) (lf 7969885249331675054128) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 118757994471572) (lf 7527082322370501181480) (lf 118757994471572) (lf 118757994471572)) (node (lf 3557187621) (lf 1035945575730430028) (lf 3557187621) (lf 3557187621)) (node (lf 15101272217) (lf 1103490771497566246) (lf 15101272217) (lf 15101272217)) (lf 3277083))) (node (node (node (lf 1597587) (lf 1117009263874179079) (lf 1597587) (lf 1597587)) (node (lf 3422904355) (lf 8412553061706957799468) (lf 3422904355) (lf 3422904355)) (node (lf 14161633475) (lf 1026943867457142880) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 5903651732698609958920) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 918828892453707908) (lf 8264952076524132401176) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 57727112241189) (lf 8486457135990288580660) (lf 57727112241189) (lf 57727112241189)) (node (lf 113263389532354) (lf 1103492968776024076) (lf 113263389532354) (lf 113263389532354)) (node (lf 16175194289) (lf 130849266532374) (lf 16175194289) (lf 16175194289))) (node (node (lf 117110136283283) (lf 8264898035527627112476) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 100062672404534) (lf 4228259887) (lf 4228259887)) (node (lf 963886882651390098) (lf 137999044902938) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 7449862207) (lf 999903577860980798) (lf 7449862207) (lf 7449862207))) (node (node (lf 102814874558611) (lf 8412535045109425029160) (lf 102814874558611) (lf 102814874558611)) (node (lf 135252682399910) (lf 9150666036628746534988) (lf 135252682399910) (lf 135252682399910)) (node (lf 14832803997) (lf 1103492970789290026) (lf 14832803997) (lf 14832803997)) (lf 3178801))) (node (node (node (lf 11074084997) (lf 136348502523994) (lf 11074084997) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 1008900880974168108) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377182403) (lf 1117019159479009382) (lf 125908377182403) (lf 125908377182403)) (node (lf 66528037642343) (lf 792708308187611144) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695889) (lf 9150404799263056248856) (lf 1695889) (lf 1695889)) (node (lf 7046766601) (lf 1116991671688183860) (lf 7046766601) (lf 7046766601)) (node (lf 130305886871693) (lf 1130494775867523092) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023651) (lf 999887085186564128) (lf 2023651) (lf 2023651))) (node (node (lf 7822230220957885309060) (lf 8264961085922410414108) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452263) (lf 1116992771199942710) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406036) (lf 1103500666699710496) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3285391)) (node (node (lf 86322065875085) (lf 8486457129393218813992) (lf 86322065875085) (lf 86322065875085)) (node (lf 991273) (lf 8855446078252865290324) (lf 991273) (lf 991273)) (node (lf 1843297) (lf 1103489673596534846) (lf 1843297) (lf 1843297)) (lf 3211625))) (node (node (node (lf 1122313) (lf 8855139800492854706200) (lf 1122313) (lf 1122313)) (node (lf 125906229436549) (lf 9150620983040286703660) (lf 125906229436549) (lf 125906229436549)) (node (lf 14430036163) (lf 1130500272620437512) (lf 14430036163) (lf 14430036163)) (node (lf 58830449360938) (lf 8781442889593360089100) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 10805715085) (lf 954846691000483864) (lf 10805715085) (lf 10805715085)) (node (lf 90068884478223274941366282) (lf 7527109351664846848054) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1827023) (lf 137999715434518) (lf 1827023) (lf 1827023)) (node (lf 7986798647) (lf 855775195645329446) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972893719) (lf 1026906484061798428) (lf 5972893719) (lf 5972893719)) (node (lf 132503030849705) (lf 8486529196882861523002) (lf 132503030849705) (lf 132503030849705)) (node (lf 123709622509781) (lf 1130512369127571492) (lf 123709622509781) (lf 123709622509781)) (lf 3244303)) (node (node (lf 4228112407) (lf 8412724196293774934056) (lf 4228112407) (lf 4228112407)) (node (lf 4228341815) (lf 136353804124250) (lf 4228341815) (lf 4228341815)) (node (lf 7181475939) (lf 1130534361507938372) (lf 7181475939) (lf 7181475939)) (lf 1026904286984699928)))) (node (node (node (node (lf 286739) (lf 837769590141796359) (lf 286739) (lf 286739)) (node (lf 123705863938193) (lf 810742498040643628) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033730115) (lf 1117015860944044122) (lf 5033730115) (lf 5033730115)) (node (lf 1099004218327990436) (lf 134706147213416) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 80999653353768227677749252) (lf 8264916047727113371672) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 100617059360931) (lf 9150422829054728552500) (lf 100617059360931) (lf 100617059360931)) (node (lf 50033081294923) (lf 1103472078054785036) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957436235950) (lf 999890383049900054) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 46732801122323) (lf 9150593950447406153752) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318390292645) (lf 954863183674900534) (lf 97318390292645) (lf 97318390292645)) (node (lf 1974497) (lf 1130494776270176282) (lf 1974497) (lf 1974497)) (node (lf 2056429) (lf 1071953475720249392) (lf 2056429) (lf 2056429))) (node (node (lf 1269787) (lf 8264952085320225423400) (lf 1269787) (lf 1269787)) (node (lf 16376045732) (lf 1080976068271882316) (lf 16376045732) (lf 16376045732)) (node (lf 52232909905995) (lf 1103500667102363686) (lf 52232909905995) (lf 52232909905995)) (lf 3162407))) (node (node (node (lf 872488965) (lf 125358687969380) (lf 872488965) (lf 872488965)) (node (lf 15235063971) (lf 9150503889449974857772) (lf 15235063971) (lf 15235063971)) (node (lf 46734412128323) (lf 8855473106447699329120) (lf 46734412128323) (lf 46734412128323)) (node (lf 135805726941351) (lf 7969714090555602108424) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647185) (lf 8855247886883911794712) (lf 647185) (lf 647185)) (node (lf 2751782921) (lf 117659824504884) (lf 2751782921) (lf 2751782921)) (node (lf 13826089154) (lf 1130525561656688652) (lf 13826089154) (lf 13826089154)) (node (lf 974947) (lf 8191210137324945391642) (lf 974947) (lf 974947))) (node (node (lf 99516071190661) (lf 774704903854850076) (lf 99516071190661) (lf 99516071190661)) (node (lf 7449468971) (lf 8486511180285328752694) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 1103473178908606496) (lf 48933972254741) (lf 48933972254741)) (node (lf 7382745150) (lf 8191327255104513048646) (lf 7382745150) (lf 7382745150))) (node (node (lf 102265185861787) (lf 9150404808059149271080) (lf 102265185861787) (lf 102265185861787)) (node (lf 450613) (lf 1035945576267300948) (lf 450613) (lf 450613)) (node (lf 6510338139) (lf 138000118644778) (lf 6510338139) (lf 6510338139)) (lf 3162439))) (node (node (node (lf 13221601413) (lf 1080987064931844192) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499043) (lf 1080958476085837868) (lf 99517413499043) (lf 99517413499043)) (node (lf 14295801989) (lf 1130484879457419272) (lf 14295801989) (lf 14295801989)) (node (lf 62129454227497) (lf 8191327221019652587528) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1433759) (lf 7822338305145354944536) (lf 1433759) (lf 1433759)) (node (lf 97318121808009) (lf 8855446060660679245876) (lf 97318121808009) (lf 97318121808009)) (node (lf 15906480269) (lf 1130507970007253012) (lf 15906480269) (lf 15906480269)) (node (lf 1859795) (lf 747687705076613156) (lf 1859795) (lf 1859795))) (node (node (lf 10256632915856673923078) (lf 8855256896282189807644) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 3288719401) (lf 918836585679126586) (lf 3288719401) (lf 3288719401)) (node (lf 122610110881991) (lf 137999447556128) (lf 122610110881991) (lf 122610110881991)) (lf 3178761)) (node (node (lf 990879889489084564) (lf 117659019198504) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 34638576115739) (lf 9150611997831264501844) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510329888) (lf 1103500668712976446) (lf 6510329888) (lf 6510329888)) (lf 3285391))) (node (node (node (lf 9740061028098481635332) (lf 6715371531134182948888) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8412526037914533249156) (lf 6863008549512073887796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503909063) (lf 1130511267736879112) (lf 15503909063) (lf 15503909063)) (node (lf 15906676941) (lf 7969687075554907602964) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456905) (lf 1008923974476496920) (lf 11879456905) (lf 11879456905)) (node (lf 102815948431523) (lf 8412553067204515938358) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714443) (lf 138000520839190) (lf 16040714443) (lf 16040714443)) (node (lf 16577781975) (lf 8191327237512327004198) (lf 16577781975) (lf 16577781975))) (node (node (lf 48929945329673) (lf 1116978477548781596) (lf 48929945329673) (lf 48929945329673)) (node (lf 132503030800529) (lf 1035930175990972474) (lf 132503030800529) (lf 132503030800529)) (node (lf 15101272279) (lf 1103503965503078436) (lf 15101272279) (lf 15101272279)) (lf 3178773)) (node (node (lf 12819112095) (lf 8486529186987256873000) (lf 12819112095) (lf 12819112095)) (node (lf 516151) (lf 1080987070233444448) (lf 516151) (lf 516151)) (node (lf 15369789635) (lf 138001997692998) (lf 15369789635) (lf 15369789635)) (lf 810740300963545128)))) (node (node (node (node (lf 1106053) (lf 1116992772206690358) (lf 1106053) (lf 1106053)) (node (lf 1008894837821472912) (lf 963870387358580780) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 6644392003) (lf 1117018059967332442) (lf 6644392003) (lf 6644392003)) (node (lf 57731273482279) (lf 5903624711100845686792) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 112710479126669) (lf 8855211858086892765208) (lf 112710479126669) (lf 112710479126669)) (node (lf 8486285992611741450374) (lf 8265060178308352278580) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 58829979623499) (lf 1103475376589717516) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407076245678) (lf 96764002959382) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 83417800140907063963435012) (lf 9150611964845915668504) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 792728653582860428) (lf 1008923976489762870) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069697327248) (lf 1130507970409906202) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 2105565) (lf 7453376422963449479230) (lf 2105565) (lf 2105565))) (node (node (lf 50031738740763) (lf 8855247895680004816936) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309031) (lf 8855446073854818779212) (lf 4228309031) (lf 4228309031)) (node (lf 51683154083914) (lf 137999850209318) (lf 51683154083914) (lf 51683154083914)) (lf 3309863))) (node (node (node (lf 1409392645) (lf 136353804247160) (lf 1409392645) (lf 1409392645)) (node (lf 1017906985415508131) (lf 8855392013067104190508) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 55531042021381) (lf 9150666047623862812768) (lf 55531042021381) (lf 55531042021381)) (node (lf 1108016365720846502) (lf 6493992579054663139336) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 253959) (lf 7822239225953552613400) (lf 253959) (lf 253959)) (node (lf 26940786647049) (lf 117659824635956) (lf 26940786647049) (lf 26940786647049)) (node (lf 5167988748) (lf 1130534357749841932) (lf 5167988748) (lf 5167988748)) (node (lf 811059) (lf 7969786161343779700768) (lf 811059) (lf 811059))) (node (node (lf 117108525670533) (lf 8264952078723155656732) (lf 117108525670533) (lf 117108525670533)) (node (lf 11879702699) (lf 8486529194683838267446) (lf 11879702699) (lf 11879702699)) (node (lf 48384216432660) (lf 1130500274231050272) (lf 48384216432660) (lf 48384216432660)) (node (lf 141303889133792) (lf 8781650089261079969866) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 18143888236565) (lf 7822338313941447966760) (lf 18143888236565) (lf 18143888236565)) (node (lf 991287) (lf 1008922871206723668) (lf 991287) (lf 991287)) (node (lf 6376087583) (lf 1130511270421233712) (lf 6376087583) (lf 6376087583)) (lf 3293511))) (node (node (node (lf 7231862348606289805445) (lf 1117019160485757030) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119098552453) (lf 8855446056262632734764) (lf 95119098552453) (lf 95119098552453)) (node (lf 125907840311429) (lf 1103469878763061256) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282196222757368004648) (lf 792710503452557324) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1187857) (lf 8486421091800106762264) (lf 1187857) (lf 1187857)) (node (lf 92919873962120) (lf 8855464075059188760628) (lf 92919873962120) (lf 92919873962120)) (node (lf 5302214727) (lf 1103503964429336596) (lf 5302214727) (lf 5302214727)) (node (lf 2007253) (lf 7969903257133114802212) (lf 2007253) (lf 2007253))) (node (node (lf 13745439023113) (lf 837755299711893532) (lf 13745439023113) (lf 13745439023113)) (node (lf 7583703085) (lf 117660227158074) (lf 7583703085) (lf 7583703085)) (node (lf 1108004270019068102) (lf 1130494776941264932) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3293449)) (node (node (lf 1302559) (lf 117659019329576) (lf 1302559) (lf 1302559)) (node (lf 34088820293658) (lf 1080980466318524500) (lf 34088820293658) (lf 34088820293658)) (node (lf 15101321377) (lf 138001460822078) (lf 15101321377) (lf 15101321377)) (lf 3187075))) (node (node (node (lf 92919001391241) (lf 756688306322079768) (lf 92919001391241) (lf 92919001391241)) (node (lf 30239321546787) (lf 819754094268170292) (lf 30239321546787) (lf 30239321546787)) (node (lf 1630405) (lf 1130522262853320712) (lf 1630405) (lf 1630405)) (node (lf 1957999) (lf 855768595756695574) (lf 1957999) (lf 1957999))) (node (node (lf 1450129) (lf 1080981568514555928) (lf 1450129) (lf 1450129)) (node (lf 102266259734699) (lf 7822338321638029361206) (lf 102266259734699) (lf 102266259734699)) (node (lf 1695949) (lf 138001997414422) (lf 1695949) (lf 1695949)) (node (lf 2039929) (lf 7969849217236121141290) (lf 2039929) (lf 2039929))) (node (node (lf 5972959257) (lf 774711500924616744) (lf 5972959257) (lf 5972959257)) (node (lf 1080961229026328720) (lf 1116994970223198266) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564384921) (lf 1103512761596231716) (lf 14564384921) (lf 14564384921)) (lf 3211543)) (node (node (lf 14966841503) (lf 8855473075661373751336) (lf 14966841503) (lf 14966841503)) (node (lf 105015844192430) (lf 1080989269256700004) (lf 105015844192430) (lf 105015844192430)) (node (lf 1035953273856082082) (lf 1103503968053215306) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 1116985075625295912)))) (node (node (node (node (lf 1204359) (lf 1008918475777507404) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 8486322023603420708908) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 131948912394330) (lf 15235326147) (lf 15235326147)) (node (lf 65427989127207) (lf 792708304429301768) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 774704907479523460) (lf 7527082313574408159256) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1384489) (lf 9150503893848021368884) (lf 1384489) (lf 1384489)) (node (lf 99740291179273090748661770) (lf 1130507969470382092) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129789796400) (lf 972881979022753814) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 99516071190675) (lf 1080947480969691160) (lf 99516071190675) (lf 99516071190675)) (node (lf 1062946280693858444) (lf 1080981570527821878) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916739) (lf 1130514567479771162) (lf 14295916739) (lf 14295916739)) (node (lf 1153058959936815324) (lf 7969903271426765963326) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 85232590957989897477251082) (lf 7822239234749645635624) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638307581975) (lf 1035940071595622476) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305045) (lf 1130507971483648042) (lf 15101305045) (lf 15101305045)) (lf 3244331))) (node (node (node (lf 4630683653) (lf 7114276871) (lf 4630683653) (lf 4630683653)) (node (lf 55528357437477) (lf 1026938374328188972) (lf 55528357437477) (lf 55528357437477)) (node (lf 14295802051) (lf 1080989262411546724) (lf 14295802051) (lf 14295802051)) (node (lf 9076870067985174806694) (lf 8191102041038283653128) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81605370723245044590002182) (lf 8412535036313332006936) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 57727112224777) (lf 1026919677798596660) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832738507) (lf 1103469879568367636) (lf 14832738507) (lf 14832738507)) (node (lf 2056437) (lf 8191210140623480274976) (lf 2056437) (lf 2056437))) (node (node (lf 7822122132367603810436) (lf 6863008536317934354460) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 1035927976967716918) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237781) (lf 1103490771094913056) (lf 121510599237781) (lf 121510599237781)) (node (lf 3219847) (lf 1071978764487688286) (lf 3219847) (lf 3219847))) (node (node (lf 17594132414484) (lf 9150503887250951602216) (lf 17594132414484) (lf 17594132414484)) (node (lf 991285) (lf 1117009263874228308) (lf 991285) (lf 991285)) (node (lf 123160269340830) (lf 1130522265537675312) (lf 123160269340830) (lf 123160269340830)) (lf 3244363))) (node (node (node (lf 581639) (lf 6641530511643681980440) (lf 581639) (lf 581639)) (node (lf 125905424130181) (lf 8855464070661142249516) (lf 125905424130181) (lf 125905424130181)) (node (lf 1468216364241534982) (lf 1103473177297993736) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 58830516477995) (lf 7969687071156861091852) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 2214731785) (lf 954846689926742040) (lf 2214731785) (lf 2214731785)) (node (lf 32438747504683) (lf 9150620987438333214772) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731143) (lf 137999044263958) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 8781442903887011250214) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214797335) (lf 1117010365802020892) (lf 2214797335) (lf 2214797335)) (node (lf 7583703057) (lf 1035930175722438714) (lf 7583703057) (lf 7583703057)) (node (lf 66526963769429) (lf 1103486373316771876) (lf 66526963769429) (lf 66526963769429)) (lf 3260685)) (node (node (lf 6375612447) (lf 1035920280117788712) (lf 6375612447) (lf 6375612447)) (node (lf 137451705688218) (lf 125358687682650) (lf 137451705688218) (lf 137451705688218)) (node (lf 17248821409) (lf 1103503967650562116) (lf 17248821409) (lf 17248821409)) (lf 819738704125280280))) (node (node (node (lf 6198790635083801870468) (lf 756688307395821592) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88859811120682653817520134) (lf 819754095341912116) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630345) (lf 1103512759717183496) (lf 1630345) (lf 1630345)) (node (lf 7449960551) (lf 855771894291628054) (lf 7449960551) (lf 7449960551))) (node (node (lf 1812127763) (lf 1035911484024766488) (lf 1812127763) (lf 1812127763)) (node (lf 26941055131685) (lf 8412634131997808754742) (lf 26941055131685) (lf 26941055131685)) (node (lf 1974479) (lf 138003608223766) (lf 1974479) (lf 1974479)) (node (lf 66528373178456) (lf 8191327239711350259754) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 119307280490633) (lf 774711501998358568) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959857203) (lf 8855392030659290234956) (lf 3959857203) (lf 3959857203)) (node (lf 16711885013) (lf 1130500274633703462) (lf 16711885013) (lf 16711885013)) (lf 3326231)) (node (node (lf 6509830173) (lf 9150666016837537234984) (lf 6509830173) (lf 6509830173)) (node (lf 860289795624386718) (lf 1117019165787357286) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 57181383442500) (lf 1103512764146368586) (lf 57181383442500) (lf 57181383442500)) (lf 918833289090400308))))) (node (node (node (node (node (lf 548869) (lf 98965107064884) (lf 548869) (lf 548869)) (node (lf 123705863954585) (lf 8264952087519248678956) (lf 123705863954585) (lf 123705863954585)) (node (lf 4161142816) (lf 1035951066443415642) (lf 4161142816) (lf 4161142816)) (node (lf 130307497435301) (lf 134705073422430) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1155085) (lf 6862963498122637312024) (lf 1155085) (lf 1155085)) (node (lf 100617059377319) (lf 8412553066105004310580) (lf 100617059377319) (lf 100617059377319)) (node (lf 1777801) (lf 1130488178260787212) (lf 1777801) (lf 1777801)) (node (lf 132507192058063) (lf 87967909806102) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14161240211) (lf 8486511163792654336024) (lf 14161240211) (lf 14161240211)) (node (lf 26391299309580) (lf 8265096208204882935862) (lf 26391299309580) (lf 26391299309580)) (node (lf 16175079629) (lf 1130491477735243802) (lf 16175079629) (lf 16175079629)) (node (lf 140754200461528) (lf 8781560002974881234992) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 118757524668552) (lf 7822230227550390878248) (lf 118757524668552) (lf 118757524668552)) (node (lf 3557187605) (lf 117661435248716) (lf 3557187605) (lf 3557187605)) (node (lf 136904298930329) (lf 1130512369261789222) (lf 136904298930329) (lf 136904298930329)) (lf 3178785))) (node (node (node (lf 1597603) (lf 1117009264881107028) (lf 1597603) (lf 1597603)) (node (lf 6644129827) (lf 837764095804915756) (lf 6644129827) (lf 6644129827)) (node (lf 15235375299) (lf 8855464099248444571744) (lf 15235375299) (lf 15235375299)) (node (lf 4353927054535982596134) (lf 7969687068957837836296) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 139271) (lf 8412526029114077249560) (lf 139271) (lf 139271)) (node (lf 3288670247) (lf 954862084163272756) (lf 3288670247) (lf 3288670247)) (node (lf 113263389532354) (lf 1130514566540247052) (lf 113263389532354) (lf 113263389532354)) (node (lf 16175177905) (lf 7010483408616565243930) (lf 16175177905) (lf 16175177905))) (node (node (lf 86321931657349) (lf 8412471988117571960860) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449485359) (lf 1080963973643976758) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 1130534358689366042) (lf 1744981) (lf 1744981)) (node (lf 7919747166) (lf 8781650082664010203198) (lf 7919747166) (lf 7919747166))) (node (node (lf 102815008776339) (lf 8486322021404397453352) (lf 102815008776339) (lf 102815008776339)) (node (lf 16510337207) (lf 117661971988564) (lf 16510337207) (lf 16510337207)) (node (lf 14832738461) (lf 1130514568553513002) (lf 14832738461) (lf 14832738461)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 136347495645195) (lf 13221568645) (lf 13221568645)) (node (lf 95119098552483) (lf 1026915279752085548) (lf 95119098552483) (lf 95119098552483)) (node (lf 14295867589) (lf 9150666050922397696102) (lf 14295867589) (lf 14295867589)) (node (lf 62129454243881) (lf 8781442887394336833544) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1302663) (lf 963872585039691800) (lf 1302663) (lf 1302663)) (node (lf 97318121824421) (lf 8412724202890844700724) (lf 97318121824421) (lf 97318121824421)) (node (lf 15906480325) (lf 1130496974890811412) (lf 15906480325) (lf 15906480325)) (node (lf 2023635) (lf 8781650066171335786528) (lf 2023635) (lf 2023635))) (node (node (lf 84022336846697872777953286) (lf 8412535038512355262492) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040583343) (lf 9150666024534118629430) (lf 16040583343) (lf 16040583343)) (node (lf 9002984002601856041108) (lf 1130522264463933472) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293443)) (node (node (lf 88521223348365) (lf 954855487093506088) (lf 88521223348365) (lf 88521223348365)) (node (lf 991257) (lf 9150593983432754987092) (lf 991257) (lf 991257)) (node (lf 53332690018337) (lf 1130511271360757822) (lf 53332690018337) (lf 53332690018337)) (lf 3228009))) (node (node (node (lf 79790579942186610048679940) (lf 9150287705672744402968) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6641602578041397330052) (lf 1080958476085968940) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503777987) (lf 1103486371437723656) (lf 15503777987) (lf 15503777987)) (node (lf 16175177957) (lf 7305766414088694906892) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456909) (lf 8855392002071987912728) (lf 11879456909) (lf 11879456909)) (node (lf 90068884532267570048622602) (lf 963872587052957750) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1958095) (lf 137999849668630) (lf 1958095) (lf 1958095)) (node (lf 16712130791) (lf 8781505954281794551846) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619751945) (lf 8855464061865049227292) (lf 18143619751945) (lf 18143619751945)) (node (lf 97318390276241) (lf 1026922976736215098) (lf 97318390276241) (lf 97318390276241)) (node (lf 14564384981) (lf 1103492970386636836) (lf 14564384981) (lf 14564384981)) (lf 3260687)) (node (node (lf 6375596055) (lf 1008898682622050344) (lf 6375596055) (lf 6375596055)) (node (lf 4228341807) (lf 1026943874704900192) (lf 4228341807) (lf 4228341807)) (node (lf 7181492323) (lf 1130514570432561222) (lf 7181492323) (lf 7181492323)) (lf 1035911486239457304)))) (node (node (node (node (lf 548883) (lf 117659959091254) (lf 548883) (lf 548883)) (node (lf 123705863905425) (lf 9150395803058917769260) (lf 123705863905425) (lf 123705863905425)) (node (lf 5033746499) (lf 1035953265466703962) (lf 5033746499) (lf 5033746499)) (node (lf 9003074083391570215076) (lf 138004682096744) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000833945388945089052676) (lf 8412490000317058220056) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127005875298467) (lf 7822338320538517733428) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829174317131) (lf 1130493675819008012) (lf 58829174317131) (lf 58829174317131)) (node (lf 1080995317645164718) (lf 91266444738582) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 46731190542357) (lf 8486529178191163850776) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318390292621) (lf 8855392018564662329398) (lf 97318390292621) (lf 97318390292621)) (node (lf 1843345) (lf 1103475377529241626) (lf 1843345) (lf 1843345)) (node (lf 2056413) (lf 7969876249829001691198) (lf 2056413) (lf 2056413))) (node (node (lf 32437539397651) (lf 8412526037910170271784) (lf 32437539397651) (lf 32437539397651)) (node (lf 16376045716) (lf 1117004865827717196) (lf 16376045716) (lf 16376045716)) (node (lf 52232909905947) (lf 1130522264866586662) (lf 52232909905947) (lf 52232909905947)) (lf 3211559))) (node (node (node (lf 1409359877) (lf 126458199597158) (lf 1409359877) (lf 1409359877)) (node (lf 11476983971) (lf 963886880033243180) (lf 11476983971) (lf 11476983971)) (node (lf 55531042021443) (lf 9150621011627589025888) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143297191) (lf 8191075019440519381000) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 253963) (lf 9150395792063801491480) (lf 253963) (lf 253963)) (node (lf 7046766631) (lf 1008923976355545140) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 134699570495500) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 8191327230915257237530) (lf 974931) (lf 974931))) (node (node (lf 117108257235077) (lf 6715425576528734748700) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228243495) (lf 1008906379203444790) (lf 4228243495) (lf 4228243495)) (node (lf 48384216547396) (lf 1130494776672829472) (lf 48384216547396) (lf 48384216547396)) (node (lf 17249018097) (lf 999907975907491910) (lf 17249018097) (lf 17249018097))) (node (node (lf 102265051635858) (lf 8486340035802906968104) (lf 102265051635858) (lf 102265051635858)) (node (lf 8120623157) (lf 117661972119636) (lf 8120623157) (lf 8120623157)) (node (lf 6510338127) (lf 1130534359763107882) (lf 6510338127) (lf 6510338127)) (lf 3211591))) (node (node (node (lf 11074183301) (lf 1117015861950873696) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565667) (lf 1116987273641672748) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543813) (lf 134699301388296) (lf 15369543813) (lf 15369543813)) (node (lf 66527500738601) (lf 1071931485487693832) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1695903) (lf 963882480644489240) (lf 1695903) (lf 1695903)) (node (lf 792726454291169416) (lf 9150593965840568942644) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 121509793800333) (lf 1103489670777962516) (lf 121509793800333) (lf 121509793800333)) (node (lf 1126035163149254866) (lf 7969759141945038684196) (lf 1126035163149254866) (lf 1126035163149254866))) (node (node (lf 10256632915856606773254) (lf 9150404801462079504412) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3288703017) (lf 9150503897146556252218) (lf 3288703017) (lf 3288703017)) (node (lf 9076798002144061571270) (lf 1103512761327796256) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211529)) (node (node (lf 990879889489084556) (lf 1008923975550238760) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 34638576050203) (lf 1035944469642133588) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510280736) (lf 1130522266477199422) (lf 6510280736) (lf 6510280736)) (lf 3309935))) (node (node (node (lf 9740061028098951421958) (lf 7527028270378879615000) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8412526040113556504708) (lf 7527091336166825705524) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044291) (lf 1130512367248523272) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906676909) (lf 7969714097152671875092) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187977) (lf 1026938372986011672) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 8486340043499488362550) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972615) (lf 138001460477974) (lf 14966972615) (lf 14966972615)) (node (lf 16577781943) (lf 999890383721447462) (lf 16577781943) (lf 16577781943))) (node (node (lf 5972893717) (lf 9150666010240467468316) (lf 5972893717) (lf 5972893717)) (node (lf 797232803100295312) (lf 8855473085556978401338) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 136904298930391) (lf 1130525563267301412) (lf 136904298930391) (lf 136904298930391)) (lf 3195157)) (node (node (lf 14966595743) (lf 8855464068462118993960) (lf 14966595743) (lf 14966595743)) (node (lf 4228341815) (lf 1117015867252473952) (lf 4228341815) (lf 4228341815)) (node (lf 15369789603) (lf 1103512763877933126) (lf 15369789603) (lf 15369789603)) (lf 819747500218302504)))) (node (node (node (node (lf 1204357) (lf 102263641817146) (lf 1204357) (lf 1204357)) (node (lf 1008894837687255184) (lf 819749696221659180) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 13356277955) (lf 126450951569498) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 7969660047360073564168) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 95118293049477) (lf 9150359763266782461976) (lf 95118293049477) (lf 95118293049477)) (node (lf 8486322021408760414342) (lf 8412634130898297126964) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 58829979639883) (lf 1130496974353940492) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 1071953475719790614) (lf 1974385) (lf 1974385))) (node (node (lf 83418980840614172431630340) (lf 1035911484293300248) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1062946280693907620) (lf 1026938374999277622) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 1103489671180615706) (lf 1728595) (lf 1728595)) (node (lf 2007277) (lf 7969885257028256448574) (lf 2007277) (lf 2007277))) (node (node (lf 50031738707987) (lf 9150395800859894513704) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228309015) (lf 9150593979034708475980) (lf 4228309015) (lf 4228309015)) (node (lf 51683154083866) (lf 1103512761730449446) (lf 51683154083866) (lf 51683154083866)) (lf 3326247))) (node (node (node (lf 2483134469) (lf 123154362794074) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 9150539918246993887276) (lf 1351717) (lf 1351717)) (node (lf 11953868503918561476612) (lf 1035953265735155812) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1071983720075411622) (lf 738665112659066888) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 385055) (lf 963870386016403480) (lf 385055) (lf 385055)) (node (lf 57727649128485) (lf 1080981570393604148) (lf 57727649128485) (lf 57727649128485)) (node (lf 42336164282380) (lf 137998641578004) (lf 42336164282380) (lf 42336164282380)) (node (lf 679987) (lf 792721502327144480) (lf 679987) (lf 679987))) (node (node (lf 117110136348821) (lf 8412526031313100505116) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 1026920777712959542) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530437) (lf 1130507970812559392) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162371) (lf 999917871512141912) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236557) (lf 8265060171711282511912) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120623145) (lf 1026937269984641108) (lf 8120623145) (lf 8120623145)) (node (lf 123710025162959) (lf 1130512369932877872) (lf 123710025162959) (lf 123710025162959)) (lf 3342663))) (node (node (node (lf 73735) (lf 136348502524010) (lf 73735) (lf 73735)) (node (lf 125905692598437) (lf 9150593961442522431532) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377182341) (lf 1130491476527284232) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282196226605860044840) (lf 1071933684510277644) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1140957193) (lf 8855355973274968883224) (lf 1140957193) (lf 1140957193)) (node (lf 96768366002312) (lf 9150611980239078457396) (lf 96768366002312) (lf 96768366002312)) (node (lf 6375989323) (lf 1130525562193559572) (lf 6375989323) (lf 6375989323)) (node (lf 2007221) (lf 8781623046772594769956) (lf 2007221) (lf 2007221))) (node (node (lf 1677910037) (lf 9150422815860589019164) (lf 1677910037) (lf 1677910037)) (node (lf 62125695672337) (lf 1008923976758198330) (lf 62125695672337) (lf 62125695672337)) (node (lf 1108007568621101254) (lf 1103475378200330276) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3178765)) (node (node (lf 2214846491) (lf 1080981569588297768) (lf 2214846491) (lf 2214846491)) (node (lf 34088820228122) (lf 1117009263874359380) (lf 34088820228122) (lf 34088820228122)) (node (lf 15101304993) (lf 1130534361105285182) (lf 15101304993) (lf 15101304993)) (lf 3219847))) (node (node (node (lf 10268844169) (lf 8264898033328603856920) (lf 10268844169) (lf 10268844169)) (node (lf 56628540153895) (lf 8264961099116549947444) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564253893) (lf 1130525561388253192) (lf 14564253893) (lf 14564253893)) (node (lf 62129856929895) (lf 1071941381091704854) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1204243) (lf 1117010365533585432) (lf 1204243) (lf 1204243)) (node (lf 102266125508770) (lf 963882482657755190) (lf 102266125508770) (lf 102266125508770)) (node (lf 15101190349) (lf 138002265882646) (lf 15101190349) (lf 15101190349)) (node (lf 8121147497) (lf 8191210146121038413866) (lf 8121147497) (lf 8121147497))) (node (node (lf 5972893705) (lf 8264916056523206393896) (lf 5972893705) (lf 5972893705)) (node (lf 1080961229026295952) (lf 9150666026733141884986) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 136903762043033) (lf 1130534359360454692) (lf 136903762043033) (lf 136903762043033)) (lf 3227927)) (node (node (lf 999903581619609754) (lf 9150620980841263448104) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 105015844192414) (lf 1117018066275729508) (lf 105015844192414) (lf 105015844192414)) (node (lf 1876069) (lf 1130525565817438282) (lf 1876069) (lf 1876069)) (lf 94567060422700)))) (node (node (node (node (lf 1335431) (lf 1035940071326973963) (lf 1335431) (lf 1335431)) (node (lf 2886000675) (lf 819749697295401004) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 136347495776346) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 855758700152012808) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918820095555379332) (lf 7822230218754297856024) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 26940786663461) (lf 963886880570114100) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385855918090) (lf 1103489670241091596) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584202800) (lf 999903577189629974) (lf 7584202800) (lf 7584202800))) (node (node (lf 117108257235091) (lf 1116976278525526040) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 1117010367546851382) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1130522264061280282) (lf 14295916691) (lf 14295916691)) (node (lf 7986864223) (lf 8191327250706466537534) (lf 7986864223) (lf 7986864223))) (node (node (lf 85232590957989897410068490) (lf 963870387090145320) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 65425170161703) (lf 8855473095452583051340) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101305037) (lf 1103489672254357546) (lf 15101305037) (lf 15101305037)) (lf 3260715))) (node (node (node (lf 4630814725) (lf 9060565082) (lf 4630814725) (lf 4630814725)) (node (lf 55528894308389) (lf 117659287765036) (lf 55528894308389) (lf 55528894308389)) (node (lf 15369543875) (lf 1117018059967381604) (lf 15369543875) (lf 15369543875)) (node (lf 62129454243941) (lf 747672311913824264) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187975) (lf 8486322012608304431128) (lf 1187975) (lf 1187975)) (node (lf 3288670217) (lf 1035926877187555380) (lf 3288670217) (lf 3288670217)) (node (lf 15906480331) (lf 1130491477332590612) (lf 15906480331) (lf 15906480331)) (node (lf 2007267) (lf 855771897110446112) (lf 2007267) (lf 2007267))) (node (node (lf 7822230220957885309074) (lf 7527091322972686172188) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819226795) (lf 8855473083357955145782) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 1130512368859136032) (lf 119311307415701) (lf 119311307415701)) (lf 3227907)) (node (node (lf 17594132365324) (lf 963886879764807720) (lf 17594132365324) (lf 17594132365324)) (node (lf 8120606761) (lf 8412724220483030745172) (lf 8120606761) (lf 8120606761)) (node (lf 123160269275294) (lf 1130525564072607792) (lf 123160269275294) (lf 123160269275294)) (lf 3260747))) (node (node (node (lf 1122439) (lf 963856092365029400) (lf 1122439) (lf 1122439)) (node (lf 99517413499013) (lf 9150611975841031946284) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736546106338197510) (lf 1130494775062216712) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 60480320979018) (lf 7969714092754625363980) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 3288473609) (lf 8265096191712208519192) (lf 3288473609) (lf 3288473609)) (node (lf 58827026571307) (lf 1080962874132480052) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449862223) (lf 134700912082966) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 7305766428382346068006) (lf 8121147447) (lf 8121147447))) (node (node (lf 48930482233367) (lf 8412724189696705167388) (lf 48930482233367) (lf 48930482233367)) (node (lf 91882494582086001678942224) (lf 102261695660090) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332287332377) (lf 1130507971080994852) (lf 53332287332377) (lf 53332287332377)) (lf 3293453)) (node (node (lf 2080595991) (lf 92366091010088) (lf 2080595991) (lf 2080595991)) (node (lf 1126004372998013082) (lf 126458199326810) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9445746397716005191840) (lf 1130525565414785092) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 117657945825304))) (node (node (node (lf 106507) (lf 8855193843688383250456) (lf 106507) (lf 106507)) (node (lf 88859811120685952419553286) (lf 8855256909476329340980) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564253833) (lf 1130534357481406472) (lf 14564253833) (lf 14564253833)) (node (lf 61030076833871) (lf 882793492458504214) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3422773267) (lf 83569997987864) (lf 3422773267) (lf 3422773267)) (node (lf 26941055131661) (lf 8486421108292781178934) (lf 26941055131661) (lf 26941055131661)) (node (lf 16175079631) (lf 16442523670) (lf 16175079631) (lf 16175079631)) (node (lf 1153058410315284696) (lf 7969849220534656024624) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 119307817394313) (lf 8855211866882985787432) (lf 119307817394313) (lf 119307817394313)) (node (lf 3959873587) (lf 9150539935839179931724) (lf 3959873587) (lf 3959873587)) (node (lf 14564368537) (lf 1130507971215212582) (lf 14564368537) (lf 14564368537)) (lf 3162395)) (node (node (lf 6509830169) (lf 6715425585324827770924) (lf 6509830169) (lf 6509830169)) (node (lf 516145) (lf 131955757547626) (lf 516145) (lf 516145)) (node (lf 57181383442468) (lf 1130534361910591562) (lf 57181383442468) (lf 57181383442468)) (lf 117659824873524))))) (node (node (node (node (node (lf 548871) (lf 1080962875676033076) (lf 548871) (lf 548871)) (node (lf 88521223381137) (lf 8412526040109193527340) (lf 88521223381137) (lf 88521223381137)) (node (lf 1597507) (lf 123152416637018) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260036) (lf 138003608305758) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 24740152582149) (lf 963864888458182680) (lf 24740152582149) (lf 24740152582149)) (node (lf 127005338443943) (lf 8486340042399976734772) (lf 127005338443943) (lf 127005338443943)) (node (lf 118760544960648) (lf 1103469879031496716) (lf 118760544960648) (lf 118760544960648)) (node (lf 132507192058031) (lf 1071944679626637334) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 115459056894099) (lf 1008889886529028120) (lf 115459056894099) (lf 115459056894099)) (node (lf 24741830492172) (lf 8412670160794827784246) (lf 24741830492172) (lf 24741830492172)) (node (lf 15101173905) (lf 1103472078994309146) (lf 15101173905) (lf 15101173905)) (node (lf 2056379) (lf 8191327243009885143088) (lf 2056379) (lf 2056379))) (node (node (lf 118757994471560) (lf 963869287578501160) (lf 118757994471560) (lf 118757994471560)) (node (lf 3557072917) (lf 1080981572004216908) (lf 3557072917) (lf 3557072917)) (node (lf 16711884953) (lf 1103492970520854566) (lf 16711884953) (lf 16711884953)) (lf 3178789))) (node (node (node (lf 873787397950718084) (lf 14362402906) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11208532131) (lf 963882481986666540) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 9150612004428334268512) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526567) (lf 6493974564656153624584) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 253969) (lf 8486313005409049673752) (lf 253969) (lf 253969)) (node (lf 26940786663433) (lf 8855392017465150701620) (lf 26940786663433) (lf 26940786663433)) (node (lf 13826097355) (lf 1103500665357533196) (lf 13826097355) (lf 13826097355)) (node (lf 17248952497) (lf 7969714100451206758426) (lf 17248952497) (lf 17248952497))) (node (node (lf 99516339658901) (lf 9150341751067296202780) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 1116992771199811638) (lf 3154468903) (lf 3154468903)) (node (lf 48933972369429) (lf 1103472079396962336) (lf 48933972369429) (lf 48933972369429)) (node (lf 7919747134) (lf 1071961172301643838) (lf 7919747134) (lf 7919747134))) (node (node (lf 837756402579759250) (lf 819747498272145448) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16510279846) (lf 1008923978503028820) (lf 16510279846) (lf 16510279846)) (node (lf 1008927826794610844) (lf 1130522265135022122) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3178821))) (node (node (node (lf 10000375941) (lf 1035951066443415563) (lf 10000375941) (lf 10000375941)) (node (lf 99517145063587) (lf 1035922479141044268) (lf 99517145063587) (lf 99517145063587)) (node (lf 15369609413) (lf 1117024657037197418) (lf 15369609413) (lf 15369609413)) (node (lf 66527500754985) (lf 7969849198544423469064) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1433735) (lf 8412553050711841521688) (lf 1433735) (lf 1433735)) (node (lf 92919941079177) (lf 8486511179185817124916) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758931085) (lf 1130500273425743892) (lf 13758931085) (lf 13758931085)) (node (lf 2056419) (lf 1071944679627227168) (lf 2056419) (lf 2056419))) (node (node (lf 10256524826167014998022) (lf 8486322014807327686684) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1450033) (lf 918836584605384762) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 1130525562998865952) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3318163)) (node (node (lf 121506840682645) (lf 8855392010868080934952) (lf 121506840682645) (lf 121506840682645)) (node (lf 8120508441) (lf 8486529211176512684116) (lf 8120508441) (lf 8120508441)) (node (lf 6510329944) (lf 1130512370872401982) (lf 6510329944) (lf 6510329944)) (lf 3309929))) (node (node (node (lf 9739988966106397196292) (lf 6346436649659320827928) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526040113757855906) (lf 1116987273641803820) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14430101703) (lf 1130507969201946632) (lf 14430101703) (lf 14430101703)) (node (lf 16175177933) (lf 8191327223218675843084) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187981) (lf 9150539907251877609496) (lf 1187981) (lf 1187981)) (node (lf 90068884532267569981440010) (lf 837769592289312822) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 134701583253526) (lf 13893198023) (lf 13893198023)) (node (lf 16712130775) (lf 8191246172719034187814) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214797333) (lf 8855473069064303984668) (lf 2214797333) (lf 2214797333)) (node (lf 132503030833321) (lf 8855464078357723643962) (lf 132503030833321) (lf 132503030833321)) (node (lf 136903762043093) (lf 1130514568150859812) (lf 136903762043093) (lf 136903762043093)) (lf 3293455)) (node (node (lf 6375858207) (lf 8855446054063609479208) (lf 6375858207) (lf 6375858207)) (node (lf 516155) (lf 1035951073959657568) (lf 516155) (lf 516155)) (node (lf 7181459491) (lf 1130525565549002822) (lf 7181459491) (lf 7181459491)) (lf 1116976279532273688)))) (node (node (node (node (lf 548899) (lf 1008906381149601846) (lf 548899) (lf 548899)) (node (lf 1008894837821505688) (lf 7527091331768779194412) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 5570617411) (lf 125351439925338) (lf 5570617411) (lf 5570617411)) (node (lf 1099008066820014244) (lf 7969624018563054534664) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 81000834017446539126980612) (lf 8486276976612030644248) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127005875364007) (lf 963882482523537460) (lf 127005875364007) (lf 127005875364007)) (node (lf 50032947060803) (lf 1103473177566429196) (lf 50032947060803) (lf 50032947060803)) (node (lf 131957436039342) (lf 855777391849848854) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 46732801155093) (lf 1026904285038542872) (lf 46732801155093) (lf 46732801155093)) (node (lf 95119232770189) (lf 9150539923744552026166) (lf 95119232770189) (lf 95119232770189)) (node (lf 1974417) (lf 1130496975293464602) (lf 1974417) (lf 1974417)) (node (lf 2105589) (lf 8191237178713918963774) (lf 2105589) (lf 2105589))) (node (node (lf 50029725442067) (lf 8486313014205142695976) (lf 50029725442067) (lf 50029725442067)) (node (lf 134152566636692) (lf 8486511192379956658252) (lf 134152566636692) (lf 134152566636692)) (node (lf 52232909840411) (lf 1130525563401519142) (lf 52232909840411) (lf 52232909840411)) (lf 3227943))) (node (node (node (lf 2483101701) (lf 126458199326731) (lf 2483101701) (lf 2483101701)) (node (lf 15235080355) (lf 8265096202707324796972) (lf 15235080355) (lf 15235080355)) (node (lf 55531042086981) (lf 1080987063388291168) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 720650714149552136) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385035) (lf 6863008534118911098904) (lf 385035) (lf 385035)) (node (lf 57727112241161) (lf 1026938374865059892) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 137998105378828) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 8191102054232423186464) (lf 974899) (lf 974899))) (node (node (lf 117110136316053) (lf 7822230220953321111580) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468967) (lf 8855446061760190873654) (lf 7449468967) (lf 7449468967)) (node (lf 48384216547348) (lf 1103475377931894816) (lf 48384216547348) (lf 48384216547348)) (node (lf 17249018081) (lf 8781650087062056714310) (lf 17249018081) (lf 17249018081))) (node (node (lf 102265185853586) (lf 837761896781660200) (lf 102265185853586) (lf 102265185853586)) (node (lf 450601) (lf 1080981572541087828) (lf 450601) (lf 450601)) (node (lf 6510338079) (lf 1130507971886301232) (lf 6510338079) (lf 6510338079)) (lf 3227975))) (node (node (node (lf 13221666949) (lf 1117018060974129252) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436579) (lf 8412724198492798189612) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377247941) (lf 137997836271624) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642281) (lf 7969660049559096819724) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1695919) (lf 8265060162915189489688) (lf 1695919) (lf 1695919)) (node (lf 96768366002340) (lf 8486529193584326639668) (lf 96768366002340) (lf 96768366002340)) (node (lf 8707854107422429315212) (lf 1130512368053829652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2040053) (lf 792723701350400036) (lf 2040053) (lf 2040053))) (node (node (lf 1253401) (lf 7527109337371195686940) (lf 1253401) (lf 1253401)) (node (lf 26941055115281) (lf 963886880972767290) (lf 26941055115281) (lf 26941055115281)) (node (lf 999917878962176198) (lf 1130534359092019232) (lf 999917878962176198) (lf 999917878962176198)) (lf 3227913)) (node (node (lf 990878240020267148) (lf 1026938374059753512) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 32439015923739) (lf 8855473099850629562452) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321433) (lf 1130525565012131902) (lf 15101321433) (lf 15101321433)) (lf 3342703))) (node (node (node (lf 10268778629) (lf 7822176175558769311768) (lf 10268778629) (lf 10268778629)) (node (lf 8412526040113757855876) (lf 7822239241346715402292) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023109831) (lf 1130514566271811592) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906480301) (lf 1071938082557460500) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879587985) (lf 1035945572240769048) (lf 11879587985) (lf 11879587985)) (node (lf 837765199746654370) (lf 837769593363054646) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16040714439) (lf 134703328296982) (lf 16040714439) (lf 16040714439)) (node (lf 16577650871) (lf 8781650069469870669862) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214797321) (lf 6715389554328785485864) (lf 2214797321) (lf 2214797321)) (node (lf 1080961229026328744) (lf 9150620990736868098106) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123709622509721) (lf 134701181108260) (lf 123709622509721) (lf 123709622509721)) (lf 3227925)) (node (node (lf 12819095707) (lf 9150611973642008690728) (lf 12819095707) (lf 12819095707)) (node (lf 105015911309487) (lf 1035953272982913124) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504007363) (lf 1130534361642156102) (lf 15504007363) (lf 15504007363)) (lf 117659019567144)))) (node (node (node (node (lf 1335429) (lf 102261695397895) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 8264961094718503436332) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 1080990361923141722) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 693629111150755848) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112710479093893) (lf 6715425574329711493144) (lf 112710479093893) (lf 112710479093893)) (node (lf 8486322024707362447494) (lf 8486421107193269551156) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 58829979607107) (lf 1130500272888872972) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856913457) (lf 882809985133166614) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 83418980840616371454885892) (lf 8855473066865280729112) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1062946280693907596) (lf 1035945574254034998) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 1130511268944838682) (lf 6107603027) (lf 6107603027)) (node (lf 2007261) (lf 891817186803892286) (lf 2007261) (lf 2007261))) (node (node (lf 85231410240267290920763402) (lf 6863008542915004121128) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3691307031) (lf 8855464088253328293964) (lf 3691307031) (lf 3691307031)) (node (lf 51683154018330) (lf 1130534359494672422) (lf 51683154018330) (lf 51683154018330)) (lf 3162411))) (node (node (node (lf 4630618117) (lf 126452897726554) (lf 4630618117) (lf 4630618117)) (node (lf 55528088969251) (lf 117659287633964) (lf 55528088969251) (lf 55528088969251)) (node (lf 11953940561512599404548) (lf 8855473108646722584676) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1108012517094375590) (lf 8781388844198808289288) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 647199) (lf 819738701105381400) (lf 647199) (lf 647199)) (node (lf 2751766537) (lf 1117010367412633652) (lf 2751766537) (lf 2751766537)) (node (lf 5167939596) (lf 1103466581033435156) (lf 5167939596) (lf 5167939596)) (node (lf 64877763379250) (lf 8781442900588476366880) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 117110136283269) (lf 8486313007608072929308) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819243183) (lf 8855464076158700388406) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530389) (lf 1103489671583268896) (lf 119311307530389) (lf 119311307530389)) (node (lf 3187075) (lf 8781650096957661364312) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 8412634124301227360296) (lf 15944730714125) (lf 15944730714125)) (node (lf 434217) (lf 116555346821204) (lf 434217) (lf 434217)) (node (lf 123710025162911) (lf 1130514568956166192) (lf 123710025162911) (lf 123710025162911)) (lf 3162443))) (node (node (node (lf 188423) (lf 1117024658043895920) (lf 188423) (lf 188423)) (node (lf 99517145063557) (lf 8486529189186280128556) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670172895966150788) (lf 1103472077786349576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076801099) (lf 6272586616372495335436) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 2214731789) (lf 9150503878454858579992) (lf 2214731789) (lf 2214731789)) (node (lf 96768365985928) (lf 1035926877456089140) (lf 96768365985928) (lf 96768365985928)) (node (lf 7449731147) (lf 1103512760522489876) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 1071946878650482724) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346069) (lf 1026938373254447132) (lf 48929945346069) (lf 48929945346069)) (node (lf 7583703081) (lf 1080981570796257338) (lf 7583703081) (lf 7583703081)) (node (lf 1108007568553951430) (lf 1130496975964553252) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3195149)) (node (node (lf 2214846487) (lf 1117010366607327272) (lf 2214846487) (lf 2214846487)) (node (lf 105015911211163) (lf 9150666041026793046100) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272225) (lf 1130514570298343492) (lf 15101272225) (lf 15101272225)) (lf 756688309341978648))) (node (node (node (lf 11342585993) (lf 8412471985918548705304) (lf 11342585993) (lf 11342585993)) (node (lf 88858040197222780681601030) (lf 8412535051706494795828) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13356277897) (lf 134699302060040) (lf 13356277897) (lf 13356277897)) (node (lf 7584211051) (lf 765699900402040854) (lf 7584211051) (lf 7584211051))) (node (node (lf 1543675923) (lf 1008889885857890328) (lf 1543675923) (lf 1543675923)) (node (lf 102266259726498) (lf 918834385582129206) (lf 102266259726498) (lf 102266259726498)) (node (lf 16174932173) (lf 134704670638102) (lf 16174932173) (lf 16174932173)) (node (lf 8121147481) (lf 8781505956480817807402) (lf 8121147481) (lf 8121147481))) (node (node (lf 88520954912905) (lf 8412490009113151242280) (lf 88520954912905) (lf 88520954912905)) (node (lf 1080961228892078224) (lf 8265096220299510841420) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 15101272277) (lf 1103475378334548006) (lf 15101272277) (lf 15101272277)) (lf 3277079)) (node (node (lf 1318945) (lf 1080956277062713384) (lf 1318945) (lf 1318945)) (node (lf 105015844126878) (lf 126458199359590) (lf 105015844126878) (lf 105015844126878)) (node (lf 57731139264581) (lf 134703731245130) (lf 57731139264581) (lf 57731139264581)) (lf 1008900883591462956)))) (node (node (node (node (lf 1597575) (lf 117661972357204) (lf 1597575) (lf 1597575)) (node (lf 3422871587) (lf 9150404810258172526636) (lf 3422871587) (lf 3422871587)) (node (lf 14161600707) (lf 1117024657037197402) (lf 14161600707) (lf 14161600707)) (node (lf 61029808365607) (lf 972852292208476168) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 918828891648401540) (lf 963869286504759320) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 2751782949) (lf 8265096207105371308084) (lf 2751782949) (lf 2751782949)) (node (lf 99740291233317385788735498) (lf 1103490769752735756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584153648) (lf 104460584468502) (lf 7584153648) (lf 7584153648))) (node (node (lf 99516339626131) (lf 9150666008041444212760) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 1008906378532306998) (lf 3288719403) (lf 3288719403)) (node (lf 14430134467) (lf 1130525562596212762) (lf 14430134467) (lf 14430134467)) (node (lf 7986864191) (lf 972881980096708670) (lf 7986864191) (lf 7986864191))) (node (node (lf 87421711769747) (lf 819747497198403624) (lf 87421711769747) (lf 87421711769747)) (node (lf 135802505322663) (lf 9150621000632472748108) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101304989) (lf 1130511270018580522) (lf 15101304989) (lf 15101304989)) (lf 3309867))) (node (node (node (lf 9463472261) (lf 131950455947354) (lf 9463472261) (lf 9463472261)) (node (lf 55528894341157) (lf 1080981569856733228) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 9150666049822886068324) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755045) (lf 7305703361494888349704) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302673) (lf 819738702179123224) (lf 1302673) (lf 1302673)) (node (lf 7046832169) (lf 98963160776756) (lf 7046832169) (lf 7046832169)) (node (lf 13758980237) (lf 1130493676355878932) (lf 13758980237) (lf 13758980237)) (node (lf 2007251) (lf 891800694129475616) (lf 2007251) (lf 2007251))) (node (node (lf 7822230218758660702340) (lf 7822239228152575868956) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040452267) (lf 9150620988537844842550) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 1103492970118201376) (lf 121510330671253) (lf 121510330671253)) (lf 3252619)) (node (node (lf 88521223397525) (lf 8265096200508301541416) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120606745) (lf 8486511196778003169364) (lf 8120606745) (lf 8120606745)) (node (lf 1008928926440472734) (lf 138000521297968) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3293515))) (node (node (node (lf 1368199) (lf 8412417942723020161048) (lf 1368199) (lf 1368199)) (node (lf 125906229502117) (lf 1035922479409578028) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468229558850871302) (lf 1130496974085505032) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 60480320978986) (lf 8191075021639542636556) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 3288604689) (lf 8412670144302153367576) (lf 3288604689) (lf 3288604689)) (node (lf 58827831877675) (lf 1116991671688314932) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695947) (lf 137999446966294) (lf 1695947) (lf 1695947)) (node (lf 974951) (lf 7969849215037097885734) (lf 974951) (lf 974951))) (node (node (lf 1677910025) (lf 9150593952646429409308) (lf 1677910025) (lf 1677910025)) (node (lf 97318524526761) (lf 1116994970223067194) (lf 97318524526761) (lf 97318524526761)) (node (lf 66526426865689) (lf 1103489671851704356) (lf 66526426865689) (lf 66526426865689)) (lf 3162383)) (node (node (lf 4228112411) (lf 1080956277062582312) (lf 4228112411) (lf 4228112411)) (node (lf 137451504222362) (lf 14362165338) (lf 137451504222362) (lf 137451504222362)) (node (lf 1859683) (lf 134703328591940) (lf 1859683) (lf 1859683)) (lf 83571944144920))) (node (node (node (lf 221195) (lf 9150341748868272947224) (lf 221195) (lf 221195)) (node (lf 88859811120685952352403462) (lf 9150404814656219037748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1777861) (lf 1103463281961631756) (lf 1777861) (lf 1777861)) (node (lf 7449960527) (lf 891800691847462934) (lf 7449960527) (lf 7449960527))) (node (node (lf 5570256915) (lf 1080947480969560088) (lf 5570256915) (lf 5570256915)) (node (lf 24741897609229) (lf 918834386655871030) (lf 24741897609229) (lf 24741897609229)) (node (lf 1843405) (lf 16845176854) (lf 1843405) (lf 1843405)) (node (lf 140754200477940) (lf 855780693203468336) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 87971199090824) (lf 9150359772062875484200) (lf 87971199090824) (lf 87971199090824)) (node (lf 3959840787) (lf 1008923977966157900) (lf 3959840787) (lf 3959840787)) (node (lf 136903762026649) (lf 1103489671985922086) (lf 136903762026649) (lf 136903762026649)) (lf 3195163)) (node (node (lf 87046200935750735069642768) (lf 7527082324569524437036) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 516129) (lf 136353804124266) (lf 516129) (lf 516129)) (node (lf 55531914428452) (lf 1103503968992739416) (lf 55531914428452) (lf 55531914428452)) (lf 98965106933812))))))
set_option maxRecDepth 524288 in
private def p38991 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcdc03e82f90e0e0c2c17b8d750042009401a8fef1a4a06d404587550e6e1df41fb80cd03e612ac7048d011bfa03ec2c78198a00b1c2c383831706360cf43a14fc7817e3f1a3a1c22905ed02ce0ab8dad016640148068dc105fa32cc07181571b5a40148068dc101660bf465982fb1aea012404d81c11a4a06c405981571b5a40148068dc105fa32cc17d8d750092026c04f8743097e37f42c78f6b1c11402e3e987aa8e87370417e8cb30e8612fc6fe47bd833202ec3bf87838faa1d823a1cdc105fa32cc0e28cd901f20204805400783321dfc3c1873b0e861d843de80bb000e1262805c4ad1ed6131c7048de31fae0784805500d83d6401e383833707ed401605981571b5a02046a78fe5200a02fc0f981ef1c1234046928fd702b63f6c07d900701ae036c6598c7d007e027c25684bf098e37f46f1858f2017102c0cc849920131e0c3e587bca00f03ec02b80810e0e3fcc05d82db05ba065c5ae877d0b561cdc3c281fe9fe703ec02b8ff294af295c3b350059a9e100c80183371b81400e38383f6a0031b0439a4fff86820fda7fec501013d3fee38381aa9fa71b0402f83a71fa53fe639b874b00c93fde07d8ff581763fce3b18ff18e7e1dd40a34fef83de281a7f6c74f00d93fae3bb87cb0f213fa60a280651f871dc43e9874a8edf1f543b640b381661c1c7e183f681671dbc0594fc39f860d0419b8d97054a37027e1cfc3016624ae3838fe8816702cc36486c1017e07cc0f781eb1c12340469280fb125637f47c38557146d3fa61fb83411fcf293c1f94fe3897e129a7e1c76f01661c1c68083f7067a36b47f180f501f63f0a7f1c0570e0e0fcc1fb8391063a0d040a68d970ef2087452bc27712ef1d1c3c949298bc619723b7c70d0d921b0405f80cd03e607bc0f58e091a4a353c2c78fdb1bfa3e1c2538557125212fc0e6473587ee10b61a083a684df1e4c05d87470ecd099e2018dc082af1c1c08bc33d05e502ce0598fe31a4902d6133801704dd02ce7f28d4f03a602cc05680a714ae25dc38381ab035e06fc0d881c1002a008407a8cd919663404019808b0eaa1d6439b873f0e6a1dbc05a829b04d235d411e82370226045c008815702a610b47018c7d0906378a05ac1d30e0e02d41fb4fe583ae34027f0c21d04ed02d60e980b501661c1c0678341067a3f846cb8dad1c1208742de83f3072209dc3c887430eee3f8c69281af01ea04046808cd903ae05246a781570ba2380a7f1c1dd1a013f860f28d009fbf02ec3d18fdd8fa61d7a495cd251a9e3f6c7eb807f0e1a163c4958199039a072c3c18047013e1d0c25687bd0932102c2638de29fb706c40d981b519b232cc7ecc04701353f5e26c84d51fab37bc7c38dfc9fa71c1c06280c707f525d636486c112e6219c2d5897112ea15bc2a84fd1817e03041fd4fcf80be0d047e6c22705213f2e38486c10d761bfa7e4c05f0682089c1494fc781820fda7e0c6d90e4d295e52b870b0d8e1aec23f860694af295c7e04fc5803200941324fc3940e34927e0c70b0e121b1c36086bb0c0e1bf4223843d14ce293451584a9092637f2522c70d0d921aec2248540940f1c1c0d74977940e0fd45228a5d12ee295e70186f91c19293e36083a692ef1b1c3608a570c660a244bb83c70b062232522ca070e121b0435d8a3b0ada1c02503ca45149e16ac5038e0887eb1c1c1f9c3f501960fca7dfc707068a1a4c52cc0cd07ed295e1f08a570dbe296433d87269f7b1bbc1d24fbb8da611142d085409f731b4c2b38700845f08bc3664fb780f20b527dac19103753ece36c87289f63049c7d7c6d507193e860f98fa107ed1c0e36785710e053e9e3748f9694631ba47d54a0787c216a47d38a1914761bbc394872b0d5a1b6452e8faf14623ec42ac8575140e22327d8cfa714320f842d487290db229743958a3b0dde3eb452d867714b13eb63678fac9f5f1b3c2b38a590cee296c7d6c72d0df9281e367852f0212043c1c68a069f571b3c3814fa98456009a7d3c5a907c23e927d1c6cf0a32159c7d14fa58dc21ca27cfc1271f3d3e8e09a85429f43033c2df4f9f8d9e0e327cec6d30a3215a42d181290a853e6e369812f07193e6636786e50dfd3e5e36786fc87b71c1c1ed4f958042008c2f94f9386760bc27c8c6d10c0e1c642a04f8f84520f7a7c6c3db07be08a47c5c33d05e13e2602e80eb059601ea7c3c4e7083a12aa7c2cf850c7a19245cf4f85974618fc5ce47058e5e1c121efc70707bd3e0e3e587769f030324013422b84561b327bfc4f101a13df608185229ef71b0c36585509ef31b943814f778b56172a10ac0bd018a0842107c215017e083a7bac5810e093dce36787049ee30dd47b7c0cb0421176e07783728aab046c12580268a9f1554362854e8bab176c2ea871a9edb1b5412c860e9ecf11cc2a745bb882e3d9a2dcc5bb019a16e27b5c1ed0ba63da627185bc9ecf12e4251c4df09453d9628f85210d7e0e2c7b1c263049e009a7b0c5a50e353d7e24985929ebb0cfc17942ef845a0bba2cec59d0e353d6e3628f5985120e9a7abc4930b313d5635f813107193d4e081810503953d4627c850d01a13d3e36586c50c6e18c41a182909e9b2fac2ad8bae9e97146c28e80269e9315f44554f4786a61a7a7a2c37d07c60f427a1c22d06760a627a0c3b30786267279fc3b3078626a279ec3530605) (ReplayFast.packedGroup 6 0x26a82dc7070cee2daa7f1c70d007e01040e74db38cee29823b4c4df1fc51d2626b84db1bc91d1e3da80bb0e921da239bc78b0f261cdc3a3874b0f6636ca39fc73f20b31d8c05d505781761d7c3b187370e7e1d2c3d78db39b6601a282ac0bb08ba1d8c829c7d10f5d414602c805b1b09413e10b82f6a09b087413c504b800e3f9a822c40d08c140ee311845ca06f008417b5033867a0bda814d0031a65404626b84db1ffb36dc7c38db494cb3dac69940078e0e0d0481d80b314ca404400383410e0e404c1a0870707e60fdc1c881f303de40a47fe8c96a0530cac040829b208a0bf406c90372052137402b80bb0ebe1d8c39b873f0f461dd41ae90490d2e40ca821cf871bcd2996003900502ae02cc64a904314c940ee0e983f6a023001c8028157068202cc3839011192a404c532503981ea03ec7f78d0e94cb366406c807d064a0d043838d3107ee074c0f981ef19d236a45328d0ea02302cc003834100be1c1c040832b2076410c1f983f7072202fc0e981f303de411481b84dd01b240a402b832b010202ec3b1873f0eea41240a7815502b632f48089038a093015c0a550479a323e1c68d50459912320c6558c8501be015c0ad84dd203f03ec80f5043868241063839012a07f01940008144a07702cc00383410e0e325c7fe901383d60fda808c04100f5402626f80d09ffb0cac04083410e0e34cc1fb80d703a607cc0f78ceb1b7a29946884007800e0d0413380b30e0e3ff480881d303e607bc0f583f307224024163901319be100c6755013a02613744f88057207634cc6888d9918c6056c07d832b01b6407a81ed02f017540ee4f88325080640e602b8d0518aa03ec06e815f203f407c05d50358fa21dd2809d0371b7940268098267044e017c1499035201140de2018d46a06b1c2438586c70d821aa43188f87080634c46a58d410d2e19644fb503399fe056c6a550318e161c24354502f8eea40b63e88762a027099c113804900be0a6c1499013201140ae2018d04a053100c66f501f8eca3e0c0a2501385361b1c360863120260af415f8c78a0271c2c36386bb00f6119423e8477004e060c303811b04d540264f886c70d8234cc6888d9919d636f4195805701f6056c26e81450eea1cfc3b180bb01b6318c23d86309fef0af46284fe59fba347c0f28cda9fbb07740f08cfa9b67001422e4cbf8cb233d24f8c07f0102343a003c3410e0e001c1fb43f5838a3f62052c7d30ee1001e003870b0682099c18a805f01661c3436386c1017e074c0f981ef03d60fd4040832b197e029414d829313e200fc03d809b0396046401384650c6132fe6ac8ce31a1234a46b680df14cb13740ad8a5894bf06c40d9809b008e32fa052c0b30682099c1fa832b010207ac0f781f303a602fc38583150d8e1aec0528d331a2233ac6de84dd135a318c01f809f097e131c6db860d1b6619642c78c0f0bf236fa52cc0571fed26b602b802f01b6056403280bb0e773f743a540a581660d0413383f5043607ac0f781f303a60334385831505f6029438383f3072226b2052c0a501be1cec7f18d40935b0cac04084031a0a337c6a380fb00ae13743bec0bb0ec61cfc3ba814c87eb07ac0f781f303a61c1c6cc8d0f19d236a4698832500fe03ec02b84dd01be02ec3b1873f0eea404c1f940078e160d0413383150166005c01080251fde0fd480880bf019a074c0f981eb013e026c25584ad03621df40108fef01020cac4d68007056234446de8db701f613742c78659093a40240cc473b8656020426b865914920b8c3cc873b0ec202ec06f8d050b1e351a003cd591a1234a46b68d6701f6037c00349f185620adc63149ad99d60ac467143f58e0e0fd414083f292f3299433c8a5e8efb1df467443f5802e1c2c1a08267062a02cc38383f5051a25e44f889ad19d23ff404f84ad14b23f927fec707017e0fda7f2c025095600847f7834104ce343c0ee801700be026c06881b103e607ac3be49f1802e27c433c89f701ce3ff24d6c70705be19ec4d6497992f619ec4bc477d9a6236646878da91b4a037c192807f01f6001e26e858f000d099e3838fe481671c2c38380b304ce3f9c1a0877d062a3f9611682f68efb1c1c1f980b30efa099c6ba830d1b5a086c1c88d0100ae40346a78fe502b6407c0a287730e761ce40409027205200f40178de3090231f2814c011080e12a46fe840b081a378c2398deea04f086c04084c7097e378c6fe803d08160042812c61108c1408e383902183de0fda80fc0f501f63fbc692501d867a0fda80dc1eb20330e9c1fd50178642016438380bb0ec61cfc1f9878f072209da80ac39107e5404e1c8815b0289099e49581eb04cd3f9e3838fe684cf099c6a750118e0e3ffa807c1dd0289400e0e08ffa9fe711a431842678efa02cc18882668f7b017403d477d996602cc802900d1a9e035c19b807d0e161df46d683190f7a403c06281f303de38246808d25036a3fcc0a7815902a2400a7f9c0fb00ae3f5c7f28ff301760c9c6cb82c505220e440a287710ee61cdc39d87850efe07fc2d58198a01f02cc8039004a007336463e804d1f111ef60599005066e400c65980b3200a40346a780211fde34940da877d1b5a1c2c18c82271b2e0c9c02c802501ae3f9403e80cd03e612ac7048d011bfa3f5c07d858f0f791df665980b3200a40346a780d71fca)) (q (ReplayFast.packedGroup 6 0xdb2527c5c50b5215442ee8be88f1b0c440e8473582a21aec360870907860ebc1e08b43117e1c042ba8b1882a31aec38381510e6a1e340f481af0202293c4d383ab071a2642527c6c1074a1c1c39a878d03d240023c6c1510e0e26bc1f387351a2640340f583f307ee34441c8831d067a0d041a28d0f1a1602cc3c682fd210d28763b380ba8fe3403480247358e0e05444d783e70e0e05443868a1d0e6a341485581ef1fde06ac66f8cbd002a074452787f110f642a40a98c548e6b054439a8a4f10f51cd639a8a1d02ce336c8558cb48e6b054439a815b10f51cd650e870707e61b0439a815113ba1c3438481ef03e6408c68f4a4f93ba1c343848a4f13f23ecc2d490238b5627944e9856f0bb9293e35d86c10e121c042ba89d2944b0dec1e94a1d8e0e05444d786c120620e944d3415182a2099c5128a4f20462874864d0c91a6943462558dc8a193100c6d74a1da04633b402b8daf0e0e07a40d781ab2006008401181010362326c665807d01b200cc04587570faa1d8450e82f7019e0c7419f84ab1baa372426b80bb1ed607946e74a1d8d761b043858317074a0e3450e83ab141542fe17b8d9a96c31c1c5ae8b7316c22d945b585ab0c7e381a811c6c11f7f0e94544c70707ce43423c6c0591a1e27c410e878d1fc1293e1338d11144a0ff46894a2584ce408c5278d1084cf05443838a25217e40840a88a250e0e0fcc0a88a250d820e9c38390bf07ee07cc68f8cdb03a6403468282c505923efc1338d0918a202cc68789f109ba0cac4d64a258d820e9451290c906ce28741f38a8919d9432651283e70d820e9451286bb0e1233b45448a1d2192095437f8dd3166a2d0c3248b40a1931aec1c58d5d14f60e0c1e94a898d761b04384839707560ecc6be82c507164172512c6bb0d821c1c512836706be43241d28aef07d633b41cb83ab1afa2a24162838aa19718cc31b84ef0d1d43263838b7107e60fdc06681ef0d1e02cc86a867905122daa0a8c707219642fc81090c902a2435435d86c70e161c1c1628d09071618248698a88a1ab336c36087071a160e9c1cb8aeea197054486550d187d62bba865c6bb0d821c2438383a515de0ecc37f8b72a193054486590c921a1434e11f8b64a1930be449586c10e0e0e9457783eb1b5e43246cd50d1a1960dfe1bf8d12a19f0b9c3cd87d10f1e43361f58fe0a197412c360870707e63efc1d350c985fa326c20182db1a69431e6e484d71ba924ae383892aa0bb1bfc56f504183de0fea495c2f505e600840658a0682a30f9c0a8476d820206ba1fac03100d10dfe1fe8d1085b707a4801415187a60f541bf837d06f60b6c17c876d02a2408c628892b07ea321417f82fd1a120b2c688492ba17e4104682892b03a6336c02b81450eee1f2c3c88fe10806342c1648d1087eb336c0aa8cb907ea056c682415185f2344c6338ced214a326c070905d218607046658d3502a233b4070905d038234d40eb90c31996015c0a287710eee1f4c3e5876b0f22431c7f080391afa0b1c6ae50a585fe0bf46ae82cb1b5d1db638390a51a2633b48648d3503d206bc80181011936332c06a81530ed9432667680db02b21db6862805505f201943a5874d0fa61f543c5876d1fc235f48638c9b05fe0bf46ae82c51b5d431e38390c31996044c0d881ab035a02fc00a809aa1871c1c86150c58e0e00ac0168c9b1996430e08081c30359429602a80810e0e42fc81183f7019a074c0f981eb19b6347c68280db02b205143b887770fa61f2c3a587650176136426a90a51a35408e81190bf868a0cdc82550bd868a0fda818c37d07da0f4a1fac0e307e925f6263809e92f70d1c52790bd016642fc4bd8677206225f2860cd0f0cb2346a85fc347217a001c15282bf1b2542f6383834507ee0d1452786c10d9203340f981eb0d263f9c316855712e20afc2018d4aa1670afc7034a4f8e0e0fcc8598a4ea1771b1c36090b98c6e1a4a85bc31f064235e285ac4f10b7942ce1a3904b1f7f1c1c1f982891f7d42c602b90b5063e3f7c85890b318e942d602b8c5f2167056403650b189b2135463690a51bc942be0209084a123136426a9090a15b0acc6a950ab82023fba7ecc0bf1fb1320685590ad190206cc64250ad837206d465c50ab997a34140db8c88a10b0174076807aa107421466d81d519bd1e0e17180bb0f061e623cbc7d30f2d0c061809083192942a6070807aa14f173c2a950a59f0e422c679802b02b20192851cda51f0e368280bc21d202d4286253908b095a00ac046509f80b23f8413e86231b4142766748cc518be426e0a98144a133037406c8c4886030c0417e8d56a12f1f443a7509598de3e1c636507f80b20a9c83f509389ae136c848cd891f0e36123bec0570ef9423e06683faa11b0e5c59d508b9f0e129c25f8ca098831854620508981be037462a50878e161c2436386c10d5218cc1a98c410c2e32bc8018d22a10b075c0ee8d04a1070bec6465081968219e459d507f805a019280dc7070d82406a83ecd890c46379283dc7d50ead3f7e7ef835ca0f3188c30b8deaa0ef342c68d86231f0e346283acd850c2a364a839c0e720e3012404d506f848a0b3a836c08100b20874826878d85c61e34835c7d50f3141a63198c14a0cf11ec637502da05a1e3a832c1d5036a418e05d808d20c31d7c3e98754a0bf012c04f505d807e) (q (ReplayFast.packedGroup 6 0x1d2c3aa8391031605440f481f103a6033406580c500c6089c148829905360b14893912901061964890868f0c5a1a541ca8d35214236bc06d82dd216144ae384870b0d5218b46da8d3d0802371a893c0cd01961b1c3608f870c62449c3475129872a3722893c0cd224b140425350d9872232f40f7805521b20e54812511d880e116a812c0cd019603146e48f870956371c0128407204a0a6286ccff7197a062c0a881ef21b2196488ac3951b3543661c88cbd03de015486c9115223a184482291210c5a0e546e35121872a375288ec0cd0196031414c8693044e35d288ac0831fee32f40f481ef03a60334065911d0d26020c7fb80550c2241143168dc71a7a44546d0511d9baa353c6d69115865226b286cc0cb018a015414d8291052e089c3089045209e35d415d8e0ca09f18b46b182bb1bd532f60f78ced03d21d761ff8cde82cb184414940af83d207c40f781d3019a032c02a80af02ca337c6768cfb01b60cb4888875d222a02ec3b187d10f1e32f41508ce3220233a410e827f0c221a4c86c4cbd81961c1c7f08277209e33a23aec1ef02ca33b40f48cdf080233aa0b2c1e900c605943ae8cb981b64224699475d82ca02bc0c5815103d207c40e980cd019601543ae82a7054234cc3a190350f96445a3aec0af03d207c40e980cd00aa1c1c88e832d1fd232e40ac8cbd1a8e430c0808c89035a01f40d88feb0f261f043ae4feb81961c1c7f08277209e34c27f4c055207e1f043c982770016000c7f44165815e07a40f881d3019601543838165223a0cb47f591211a8e056481f87c10f263f8413b904f1b5140fe02a87530ef240fa7f5c165223a0cb405781e903a6032c02a80db01aa32248619109197a34c40a980f71fc23fac0a2512182ca447419680af03a60334065805522421f2c3b2879104ee09f4004861101761a4c891c4dd1fad44860b2911d015e445c890502da05a09f2890c1e9019a032c391911fa002353a88ec0af03de07a40e98055218a34d406d815900ca1d2c3e987710295059606581e905420abc0b280af031605440f881d3019a015424890350f9607a488b8d4aa2371c1c1f38ae6a23335047c38d3ca22f1ddc0e9805502b2052a248cd71220236aa0b2c0db1a9502be0f78165073602bc139c2af1ba505960f481ef19be33b40b28401221d05960f88cfb222207bc676832d03d2337c06d818b02a2074c06680cb00aa1c1c88a80bb0ebe1f4c3aa8165190600ac1398cb9196a04040d681b1011a022c25682f9094e24ac67a8ce90cb24004680427382ca320c01581f119f644440f78ced065a07a466f80db03a60154065911501761d843ea87390ebe1f4c3a587550316054405f870700ca0a6c1398491035a06c4045878d85f20db2248c1e919be033401180f5020212ac0088cb519ea12440dc808c82cb07c467d911103de33b419681e919be036c0e980550196445405d875f0fa61d2c8618cb5005a0594032829b0542338c3c69070a22b020403e8ce922274424641511189aa136467a8f8719e502be0f481ef01960154383839b218a34d406d815900ca1d2c3a687d30faa1d7c3b88757214202bc19083271b5e366c495910905ee0be464d8021011606c40d650a183de07a469a815903a601548508ccb01ee051a850c1ef03d234d406d81f11b9e074c06680550e0e430c0808c9b035a01f40d880bb09aa13648508dc8a21f36bc1cd8cea8f1b1e346715035864e087404087650f2202ec13f86110cfa1a4c7eb8e089ab303ec0ee8081079a0e6c0cb90f3206a1e023cfc7c10f3d1d0e3838d590e863662886d10d1a4944061149100a21b0f346d6510b895636da3dac7a50f694426383830d05e5418683080baa20f1d8405d42db81b6035469682db192144166cc83cd1b5d440e21e8f62a2031c1c18582f49973054c65c4d4582ba351287fc04d21fb089c13250cb8d8e1b0486550fb879a065a87bc05501aa43da87cc0bf06d943de045806721eb425c3ac50f381f60512878c3cd05c143be02f8fcca1db02041704ff38d0a1b1c3608ff2a1d71c34383833506da02fc07281ab140e04040e8416b82d6058465a50dd866a0db2843c70b0e0e417618d831920570ccc17b4ff78e0e436a3aec7670eba02ec26a84d92142350265cc16519bd05460a887350d821c1c1d283a703de3ffa0a8c151210e34447fb902b20ba32e40a8829b215d40ae8438d1120ba32e40a8902b02ee3fda815d08720563442843d05d19721cd40a8829b0d82437402e804101d601ec0bd90870749293e38686c10e121b2452750dda1ba3142874c7770f961ec422f50e78f5e1172872c6c10745421e68e870d0d821c2438386c9201a0cdc68283f703e6347c2a885dd210d437686e8d22a1c71f043ae50e19a12437e072831106d943761618150a0bb05441db905ca0e303941889070a0bb042435d838d20ba054486e83c315bd437635d86c10e121c042ba8ab2a0bb042435d90dd071a417286ec3b702a1436e116833b05ed41760a886bb0d821c2445483c720b91d163cf80110f821d1286cc7231a01435e19a8290a1ab1b043648556a1a702ec39dc73b00cd42ae00a803f03a206b20aec15d19be05c4627415d82c2057462a4d4599f235140ac8c72a10f17145f45023881a116a800c6a30d1d3fbe23585569f9b0cd47e6478d8e1a032c05f81e90f1a) (ReplayFast.packedGroup 6 0x3ec0e98feb1fe31e4c3e0877902992b966b880b1015e1b041f083a915122b947eb8ff121120e6c19681d3019a032c02a91170f821e4c13e86110cf61a4c704511780aa1de4871c15f21e5438604590e30f25434e38390bf87ce265a844c2af1c0d3fc61cd832d1fe140d617c82e09fe307b407d81d300aa05343bb87cb0f223fac1578d4a9faf347c0f68d0495cb0e6c88d83e70b521b0438386c90b562ba4572856b0aa135c605880af019a032c36087070d92342c696901b03da0ea46be8d8f07ca163c6c48f870956155c01282f71af20f346acc3eb15c90f961f5911a84f703ec03f834b032d02c638380b107220fcc13d839b07ca02bc68980fb02b2036c0e980551ab2019c3a587d30ee2051a6acc0bf005200ac0188c9b0e86371265ec0cb0e0e085c10e90be8e87131c04e43e5815e1c1c1c883f30736344c07d815903a601540a387710fa61d2c38681f7015e07340d8870707220fcc1cd8d1303ea16a40ac80db00aa019c036802f05360a9c65e910e86973fc43c0427b8e0e02c41c883f3072a35f2058c15901b602bc0e98055016209ec685807f21e61dc43bb87d30f961d543a5876507ca02ec1a58d53092300bc15b80648697036c05f805506960194014802b192241c404d8d7b061e42da1a5c0af1a1601fc06d80bf01960a6c1a58d7b20e20db464882f9005635621f2c0cd01961b1c36090932122365c6c7869303e60ea46be911b151212546c48f870c6d09ee0ac80db015e074c33e83e51a2209ec68491011a1e0c9c7f482af1a4509ee0ac80db015e074c06680cb00aa0a8410c8fe9207e0cbc3e08d250f2609ea1f2c1d30cfa0f940ac80db00aa01fc87987710eee1f4c3e5874b0eca1e442488c970e8600ac15080648cfb056406d82a706423fa2248c05502b2074c87987770f961e443b887d30e96036c06680cb0cfa12447f48065065e000c017875b04f709ec308869289230a8415784909ab306d4045475b9b5a44046ba467d80aa05640e990f30eee1f2c3ce87910eca01fc06d80cd017e032c10e832701763fa413f829b0c220db434982f905c60b8481a867d079a07cc6ea43e582b2036c0e980cb00aa0f9403f90f30ee21ddc3e987cb0e961d943c8875b05360a9c15082af0e86437c6b8474383a603340658743043a0c9c05d827f2022184416dc6931b8102c60fb80af0e1a073405883e500fe1c340fb80af039a01540ac81d307ca43cc3b887d30e961ddc3e587910eb60a84153829b0eea1f443c080fb0362032c16d8199032e163c65e87431b7a0b640f99104997b032c88490df1ada355c0f98d591ab91d6e0ac80db03a6033406580551fd201941908327065e000c017874304f6442430886931b590f960ac80db015e074c06583e51fd20c841938d112212343a1f2c0af01960a6c15382a107c90b6e0ac81d300aa0b6c3e5877702950b6e0ac80db0ea20b6c16e43e5a1c2344216dc70d03ee02bc0e68769005e032c6b383e505360a9c16d43e582b2036c0e98fe9065a3f9c6e442dd80aa019a16dd0df1b6d02c638681f7015e07340d8815901b6074c06680551a1601fc07d90f30ee21ddc3ba87d30f961f443a587650f02065c0cc80b11b12129c26090a11b0102c603f81d30d82163c6c781f3075235f454483e5092a02ea057c0cd01961c1c0f781f103d202bc65e80b105ba0b6c6be8d8f1a5a43648698d7912560bdc17c8021004a06b425581b11b12020c2008d7b222e44243e58c910eb6022a16ec0cd01963fdc89a908905ba135426e84d91fae1a4c347862d216344946f25089810201f40418c9519731da46d242dd9fee07a40f781d300aa0b746cd8d3101b6422465c80baa1133fdc06680cb06620c8c6d6903da002366265cccbd03d23fdc6988159226d0b7665e815f197202c465e81ef03a6015416e8001218a0514194903c85bb32e40588cbd03de074c06680cb018a015438382dd035a008401180f5095605143b887770fa61f2c3a587650f62019405d829b06520cac1498dc91baa184431690451b8d32e60f4806301b6422406a90b11a650b760f4806305ba32e40f782dd2276074c02a9137017544ee194831f1b5d0b760f781d3019a032c02a82dd216244dc05d8329065644e68008dd4a26f02c465e81d300aa1d8c3e88775029542c60c5815103d2033406580db19121da48588d4085bb06c40c5815103d2074c02a80d521ee0be416e80bb0ebe1f4c3a58065053643aa89ac1e903e207bc6e7913387fe351a058ccbd03e207bc05883951b9d44c606680cb09a6135c6f38e09225f18b434951279c120fa632c8df4816302bc0f481ef03a6033406580550e0e02c416d8d7d1a5a424486c90d31af224ac17b82f9004200940d684ab0362362404183e90faa1d5c0458c91221210046bd43e98ec20fa405d50d3815e43648488cbd03d234b40ac81ef1afa0b6c0e9805501020ca486950d9805600b464890c3198542860188066816332f40f480cd01961c1c7fb90a10162135426e84d91fae428c349868f0c5a379469e84ab211605643518023005636d40d682fd036243da850ccbd03d207bc02a90d90f561f4c3a590a1005e449c69a80db02b2019415d8dd2a25b0cc46d65127872a32f2858c659223d428665e81ef21420e546ae50a183de32f47fb911521b21ec43e587770f5e1f443b187ab0fa6)))) (q (q (ReplayFast.packedGroup 6 0x456c05780b11fee27c48a981d300aa12e405d87630fa21dd43b087d50f321dfc22c86c70d9200642038427229a0f348ae915f044a07b467d8df501f61964111819c844b0f3405780b11fee27c40e9805501761d843ea87990e0e37ac1128cf49bd70f3405780b11fee27c40e9805501761d8c3e887750ec21f543dc87990efe03ec0cb81b10e8637ac6448d4122c319641728089093537ae0e980551bd5457e0e980551c1207b46a78deb1a0145761e684590d821c1c36485a90aae1c8c6fe858f16a5456e0588ff7015e45660a890c11a49127e32c849e8e8702fc3a151578b1e45563918dfca29b1b1c22c84350d92109c00c80af01623fdc4f8915303a6015489c84b901761d8c3e88775017e36b48508d31225a131c04e81b104f702bc0588ff71a1e074c02a827aa25b02c47fb8d31015e343c0e98055192a06d413dcce902b243cc1f1827aa14307b4292c7231b5112e6194912c886b454c89c80af01623fdc4f881d3019a032c06280550912129c25584b90ed212b421a8dad1b3e0cc40b280ba886b101c00c8023004a454c89c80af01623fdc4f881d30196031402a8329017610d40b287231bc505963b187d10f5e1d7c3e9874b080e009402a803100d2117414d8164886b02bc0588ff713e2454c0e98055065202ec3b187d10f5e1d7c3e9874b0196031421a81ed1bba4534018861100d20a6c1494435815e02c47fb89f122a6074c02a832901761d7c3e987a70e961d5438681cd214234e46448031086a023403385251902053c09d50a18652454c05780b11fee27c402a90a119e2320c66d803120c9428605780b11fee27c48a981d300aa0ca405d87630fa21dd43af87d30e9605646a590a11a2d454e89c845901623fdc05781d300aa136c26c87491a4a36b40598e090ed237540f68cb3079a353c68081b5229f056413d5139a2720b6a892c4ab1b4943a60af814688233fac6e781eb1a8d0b6e05880af03a6033406580550822344416d8daf03d607cc0038d3319d636f4349912f02b203ec3088db509b243a40a342db8162104406680cb05b640446e0868f225e36d426991251b6d0b6e0588ff70822366419480af1a220f344f881d3019a032c02a870701761d843ea879905b636d47c38db7225e3704112c65916ba088e173871f0b22089411186b6a2170ca41e6800d001e067424b82e685b702bc0588ff713e210446cc832903a6015405d87630fa21ebc0668dbf05b61174203840d22150b6e06680cb0c22185416d50b187fe34ca6f5c1591a9703ec1ca8144882302bc0588ff713e2074c06680cb00aa1044349868f0c2218b434a914f0646352c0f690b101761d8c3e887af1bd645448228df908c2101c25551518582415a6f5c0af01623fdc4f8832303a6015405d87610faa1dfc0668d191bce36846798deb079a03ec160819d1fbe163c17e908b1bc942c606691511bce13548585151819a136426991251be9352e8a78323019a032c208868f01621a4c3168611080602bc7fb89f103a6352c69e82c120ae134c8928d40a0af015482b514f882202c406680cb0d2618b43088403015e3fdc4f881d300aa3fac8a88d311a7a351c18f914ea2a3100c7f584110162033406586930c5a18440578ff713e2074c02a81eb2282371c6e7914f89b21d1c22f514b89ae452a208c055015e02c420180071fee45041fe8410a29b033402a8df51f0e12ac6f3840708b9452e57284dd09b607b482144139f0e37d2208cff713e2074c7f58d131baa366c6e7913719da02ec07d87610faa1dfc3dc90250cb2163c24f8411033a104c38e83cf0d6d40960e9913701761d8c3e887af204a0e443be50d181623fdc6cd80af13e2033402a802f0436004417184070cb243428a4c15921e51d263a48def09a637f28a3c75f017545163b48dc8a28701540365141a2760c8c6cd504789aa1364823513f81ba1a8c699513d880236da89cc0cd0196400289bc4d509b2372489acf871b8d447e88f832f066235f288fcd97065a375288dc7691965410e8218df4a233100469851178b1e36da889c0bb22231d7c3e9874b00d142263918d9aa03719645ae849f079e35c638e911687330e6435b47b38cb22d723b3c3cd0cb2163c5ae40b1a11202c405781d3019601543838cdb19ca33ec03f8d7122221d9c67482f70452338c15087b31a020cbc80d826f01ba03548898ceaa037185c67f47b3816202bc66d908919f6033438380cb0ece33a417b8ce50452338c15091111ae201fc0e980550d261a3c308911b04de0c8488c426f84de09e23b3c0b1211233ec8888ce51ae202bc66d807f03a603340658055064e1ecc68086930d1e184480d82790f261f043b380bb2237037488cc6a319d5406e1578cfe8f6702c46728327211233ec88880af19b601fc0e980cb00aa1c1c3d98cf50b1e19645ae871d0e460f3c676901b19be036c05d87610faa1ee424f91178822104c35b47b39ae2033402a8f87095633cc203862308ba1ecc3e08793055609e2844c0b103e633b40f6875c9ae3032c3838217043a0bdc6744ae589ae136c88c40b1816202bc0658ae51ae2344c80d8d049fd707b40f98d349ae335c41558ae51ae23fac1cb8cbd01f6074c02a90891fe209da844c0cd01960c8419791391b5d3fae6b880b1019a032c383901b07e60e447f58321065e447c6994feb80aa) (q (ReplayFast.packedGroup 6 0x2e44d6874f1fb3452c6a7474f81623fdc0b28fed017206440d882db015e27c406680bf00aa06cc0da902709ae422c67a8cd1194a05648388fd91ace0be4017821b05c21e6c3e8874f00cd409e0da80b9031e06443838fd51fb632cc24a848b05f20c445a582e51aea409c3cd873d8fa21cf27f6d0a309ae36b24d6c1b102ca0b6c05780b11fee27c406680cb00aa1a4c8978d3d19e636840da8159086a32843cd90710fa2413c7f64499a02a07cc0588ff7135a12647f5c4b922c5126680a81f3135a06440d8816505b602bc0588ff713e2074c05f805501761d843b187d50fa21dfc3cc87b90eea409421a8f870932353c7f58d412216196424d82e5095a022417c80a1191112660c7819103620b6c05780b11fee27c40e981b3036a08dc65a8c8320e2126221ac1b11a7a06cc0da8ccf194241c47ec84351ac5409605780b11fee27c40e9805501761d8c3e887751a6233a40ac911521e526b60d8816505b602bc0588ff713e2074c06680cb0d2644bc69e8cf31b42371c0da8329194241c482789ad1ac540560b282db015e02c47fb89f103a60154383818d082607d489c80b3065602ec3b187d10eea409467d90151a8d40960588ff702ca063405781f5227202cc19582db082627c40e9858f206a3e1c6a0902519e940d60b280af01623fdc4f881d31a7a33cc812c15914b1104e06680cb2002448c6f39131082508966e38dcf1f0e163c6e4418da146163c6d44165815e02c47fb89f103a6015489c915302ca34946879035065602ea0b2c225227202c47fb870722ca06340b28b5d21a207cc6cd8dd5204a43a632c8dc8a1a345940c6870702ca2d7489c8459015e1b1c36081f5016619ec3188b5a82cb45940c6822503a60154868816503e63fac8a78cec82cb45948a99139015e02c47fb89f103a601540fa80b302ca02ec195916101f633a20b2d16521d203ec0b250d1a2ca454c89c818f21a207cc8b0914ca2cb089489c845901623fdc36086c903ee07ac0f684111b36375481285571b9219648aec58f17bd06360c6822522a644e405780b11fee27c40e9805522ce45a405d916508b21b04364855703ea45740595169815e02c47fb89f103a601543af87610fa61f543a5877f0332000407d8cdf02de019a8b3c22522a644e405780b11fee27c40e98055032a43a405d916122cb07cc8b1cd9b065637528b0c0b11fee02bc0e980cd00aa07d4059832b1a6233a46d4858f046e36943bb84ab0f96101c3d8845aa1d308940e987630fa21dd487481f31fd6457e11b8ceca1d31d8c3e88775015e074c02a870703ea43a40b2901582b233c680a90f282cb454c05880cd0196031467d858f19ea12ac0b2841719e1409605780b11fee27c48a981d300aa089489c8dd51b360cac05d80cd019603142558165082e37120c6c2252272116405780b11fee27c402a86c10d9206440c6915f03ee07ac0f6841119da155c6cd8dd506562f7c32c9024a2bf43440f9913921a202cc22c86c10d92155c8a6915d8d022f7a8a6c2db016206c48a980af1fee27c40e9805501761d7c3b187d30fa21d2c3ba90e9036a08dc248512d856e26b2248c055190605bc838849119c543a60e9805521d2337a868c1b1044a454c89c82db015e02c47fb89f103a601546cd8dd51a6a0cac0d981b50176332c64d876120e23f643ea8d5d05f21ce43cc90d08a4b14946d65127858a42861d28fcca06b454c89c80b1015e033406580c522b612ac0b284171a2d37ae25684a694bf054c033474382a6051a24ccce91906338c7ec8435843640d211bc05502b2051a112c0af01623fdc4f8915303a6015489c84b901761d8c3e88775086a456c1128dad1b4a4284698912d04f610343b087d50f721ce43af87d30f4e1d2c8a982db015e02c47fb89f1017e01540d881b320e233146ab8047005e1d0c04e8d9f095a126421b8069031e08dc0084225a27210d48ad80af01623fdc4f8915303a6015425c80bb0ec21f543cc83cd14be0b8417c822494bf44e405780b11fee27c48a981d300aa12e405d875f0fa61d2c22c80cb018a085c0018a5f053601a252fc6c70d8218c41494225844a44e421a915b079a02bc0588ff713e2454c0e98055227212e405d87610faa1dfc3af87d30e960b6c05f80cb06da0a6c1628069000200ac01781971a52297c646478d80aa02ec3b187d10f5e1d843ea87990ebe1f4c3a5803108121174034861105360a4c10b878d05c1089689c843522b60f3405780b11fee27c48a981d300aa12e405d87630fa21ebc3b087d50f721e643bf80bf03da08946f58ddd19f638246fa840b01f619640cb82e5093606c417c84ad011202846554deb80aa1c8c6f18dfd0816116a112c1ed227210d48ad83cd015e02c47fb89f122a6074c02a84b901761d843ea877f0e720894014804f00a2012c6f587231bfa34046ba840d01f6086c0084deb99f6335465580fb036e065a112c1ed227210d48ad83cd015e02c47fb89f122a6074c02a84b901761d843ea8799044a085c173915d224d08960f69139086a456c1e68225015e02c47fb89f122a6074c02a84b901761d843ea877f018a009c07a819d22ae44e421a915b079a074c05780b11fee27c48a98055097202ec3b087d50efe0314112802701ea065c0d887430ec61f443ba87b90f32457c6fa8cab081a4582112d139086a) (ReplayFast.packedGroup 6 0x19c6888c850ed240048ad4067800a035406e80b1019a032c383806703d607b405c908b02ca09ec24c84911b9e37d470483cd0f65124624c8165000a035406680b92116019c0f587070e8a2d74248872321d112460b287070e8a2d4c05880670196033400280dd017209ec6f781ed09211d1624c80cb019a02c400280dd017209ec0b280d52116019c0f681eb0d821b241e68dd51b9219643a2855117bd1d1603381eb017212641e684791b8d126606580cd0162001406e80b904f6019c0f681eb1fee413a248c6c10d9210d623c855084f71a3c89786a31b69059600280d5019a02e4845806703da07ac06e80cb044a059465f90350172019c0f680cb019a02c400280dd01aa059465f8ff7031a07ac11286c10cb23efa0b2c1650d1d02e603381ed03d6001406a80b11fee1b0438386c908b2155c13d80b9209e104c1e68b5288271b2436084590aae375464d876921d22f7a05cc27b00ce07b40f5800501aa03741e784130696163c05c8dbc8827446c39184118ed232aa1a5d0351bf902e60588ff7000a035403381ed05b607ac1e783cd069603ec13d80a9015e27c4065840d0b1e38246558659017235b416290de879f373c64d858f22890d2e7ec876919050b6e6d48c950b1e32e213dc6c900ce07b436084590aae07ac00280dd01623fdc06680cb0e0e1a3c13d86a3220a2d4a13dc00501ba0334065868f00ce07b406a81658d46325c6de8769222d05663518d9880cf001406a80db01623fdc0318d3119121da46a080671a9e19640b28d3d02b20f842088cdf0b1e057c47e8479030d056600280db01aa32243b48d4101623fdc69880671a9e19643838d3502b20f342058b5d1a72123c2638b4a82cb001406d80d519121da46a080b11fee34c40338d4f0cb21b043648459081a05641f081f30822155c8ae4159800a036c06a8c890ed235040588ff71a62019c6a7865901ba34cc05480af13e203143608d35079a337c07d80b9224e34a205cc055005e086c3a282e680cf001406d80cd019644fc3474005816202bc06680cb02ca001468c8f87225e456a002c16505b602bc0588ff713e2074c06680cb00aa02e400281eb03da1d3c20980bb0ec21f543bf87990f72056489781591f0e413c033902501f606741e683cf1b9e37246b8849e80cf34040338dd482b333cc6d08dc700cf03ec1e6819c800b02e40b280af01623fdc4f881d3019a032c02a870700ce07cc3a78491000a0d2c7c3815904f61dfc3ea87610176409c86383cd16ba126433f8d4e84f706640cd80fb079a33b20acc0cb019a02c40b281f30e9e02bc7fb89f103a601547f6827b01750016248806703e602e40b280af01623fdc4f881d3019a015438389ad000a10d47c39027218e03ec1e68b5d033a19fc3c08d4f0fa205643ba912121e510d669e8749036a422a002c9ad0922032c06680b102ca019c0f9874f01720b6c0578ff713e2074c05f805501761d7c3b087d30faa1d2c3bf87990f723f6c21a8f87204a03ec0ce83cd1a6a37240ac8005093d40966768cf519e3442c24f44359b8e0f3421a49ad8922032c06680b102ca019c0f9874f1fee3fb4812449181960334058816500ce07cc3a78ff7225e36841a58dc7079a26b2033c0b902ca02bc0588ff713e2074c06680cb00aa1c1c89c80670e9e02cc1958d3119d240e40ac849103321e043e8877519e112460588ff700ce44e406580cd02ca1d3c059832b1a6233a40ac82db03a6015438381b1036a32548388d57005e0adc032874b0fa61dc46784067a27202c416d8165082602e40578ff713e2074c02a80bb0ec21f543bf87b921a202cc0338199001a03ec6798ce91f0e127c67a4067a2623e1c16d90fb015e02c47fb89f103a6015405d87610faa1ee43af87d30e9602e42488cdf1a82057c033849e89233e1c0d880af01623fdc4f881d300aa02ec3b087d50f721d7c3e9874b01720b6c0da849102b2019c24f8ca520e244b46b3406780aa00160028066a26306c40b282db015e02c47fb89f103a634f467981b5194241c48968d62a1f706c405780b11fee27c40e98d3119d206d464a9071225a355a868c7610faa1ee43cc877f13e2074c868819b0332003482783cd1b8e37547c3849f1b9143460e980bf0362413c7ed90d11b8e34d47c381b3036a37246658c9b0cb2011c24e84ad0139434638383cd086a2d747c383e98e460fa27edcd4f1baa3f6c1e682f9033a002c170504f8a4a366a0cac7231b5902e60b282db015e02c47fb89f103a603340658055017207ac0f682250e9e063420980bb0ec21f543cc9139032a3e1c65f9015206b1c8c6fa5015879a088e32c82229fb333ec2c78cf4997f38242c78fd4832b37bc3918de68173059405881d3019a032c80a81f301721d3c0ca8cbf06963e1c89790c7079a409c24c8fd8a04f340426b8cf4893301548a7434b83e6059405780b11fee27c40e980551a7a33cc24c80fb02b20d2a65fcff71b4244bc7f6474f8e9e0ca41958dc7225e37523a7cff71b36368489784b8832b02e480a81f302ca02bc0588ff713e2074c06680cb00aa02ec3b087d50efe1e6424c8f87225e09ec0ca8197001603ec1738cbf1a01065680a80b904f61d8c3e8877503e6074c0ca83cd22be34d213dc7630fa21dd40f980b11fee366c13d8d30893333cc6d08dc701f643ea05cc1910932))) (q (ReplayFast.packedGroup 6 0xf3c1a082db000d06560ca80b9015e089439f83010656448c0f0807f00aa02ec3af87d30eaa35c40038daf0f4e0f3a3a7c2fd0e9d35c6057822514af001419a82da8e7f1cfc19a8a568e7f1cfc52bc72314ad32e628180d094af0ff46e047a785fa137c3a7cdeb197d13060178068844b02bc05c84c10e9e089406a83cf066e4022112c0b9015e0654260874f0602033c2558417080e0c747c3912303c201fc02a80bb0ebe1d8c3e987d10e961ebc112833714ae3f6c3118d7b1b0200c415e8068844b02e41808055044a40ec6be474f819e12ac203831d1f0e448c0f0807f00aa1d3c05d80d50e46446a3a7c7230ec61f443d7912300aa116c6f744c1815e001426082db201113060ca80b909820c0419580af1f0e448c0f0807f00aa02ec3b187d10f4e295c00285ab09be1d3c25384ab003e101c0688d710a0e19ec33c8c2e94af371c6c290171b691e9e39f80ae898302e4057819503c201fc1e6872309811d3e26f8cb88983130406a911a8983365c10e83292246015405d875f0ec21f4c3ea874b0f320b8439f8dc11bba0bf420b8cb3098212a239fc00505b7137c0798a57095506560028707032a0b6c7fb8fff1b350b6e05c81950602448c0f0807f05b61cfc18e833d066608946be8daf0c46037415390568e7f0b6c057870705ee009430dc4df09550c060598dd485b706540578f870172448c0f0807f00aa36b46bc8d9b065e0c04694873f05b50c0605c8dad1af20cbc0ca8d9b066e186a16dc78f065e001438383fb07220aac84f4195815e02e489181e100fe0154385874f019e0c7425384ab095a009400c8407082e06547fb83351b3e366401880dd05b602ec042875f062e1f4c3aa874b0f4e023c034843706020a6c2fa8268832b02bc3a780cf063a06541998fdd20131da47df4fdd817202bc25584172246078403f805501761d7c3e9874b0e46377602a8d971b82378c15383f4832b02e40ca474f815e02e4694874f1fee0652694c0050e0e034c06a82db05ee0074804474f81720f8488f80af2246078403f805501761d7c3e987550e461d3a65fc02b011d1d3e03f87071b5a0bcc17b82f9004a08a42548d75095a12fc017808f196502be2c780b92246078403f80af197e36946948dc906820cdc3a790349a5302e48ab4cbf815e02e42c78fdc873b185c6fc422181761d8c3e8878f04de09f4110839d0d6d1d3e06d80dd197e3502057c0b90b1e37f40578da50656448c0f0807f00aa1d3c05d80db01ba35046db900d1bb91d3e05c858f1bfa02bc6d2832b03c2001402a87070ec61f443ba878f22aa37241fd83910e9e36246948006a0730ff46db40af8172163c6fe912303c201fc05780dd01aa36dc8848ca4a06b36246db9017854e405a7eecdfd067a37763918dc89adb188430f86b69a5340347ec91491a8102be02a87071fee0bdc6c48229065e02ba3a7c05505563f822c6c3931b1102e603f800500aa02e42c6874f09d605942558da9082e37740188769195603540c6831d06720d0c6de8d8f05fa087415382e100d2425c3cd418d89d612ac00f818d0d1d1d3e2c680b900fe01546fa874f063a0ce41a18345067e36f46c78dcf1b52037410e82a703be34a46f38d6d092a433a6b6c05501761d7c3e984730e960fd46ee4d2989a609bc30e8e068e9f13942c68df5017201fc002868f0d4636f40c98e071b523f7418f82c101ba1a4c30880550c26379c8978d8f043a4134137878f092a1f443cd82e68c270374269915080cf01543838ff705ee363c114832d00ce35b22c6c07f03c21d3c18e833906860d142c682251b5e35f469c8dd28b1b1d3c19f834306720c74067858d0b1e078403f86131f0e129c3b484ab080e186c7df850100aa1a243088fdb1b0a36d41538d289fb7015426c873f1ae13efe06e80d5192d35c602a90e68c37163c0f0807f00aa0b6c6cc90a31af2035401584d9054e444a309c33f06860ce418e80551b4a36dc6c480dd043a0a9c6fc8d391bca11cc6eb803100d21d2c3e9878b209a09dc30d8613073134e606e84d90c3a4542694c21d0d1218442d8826e935b0a9c137474f8b1e001438389ad09ca1a3c65c874e997f40346db49ad8b1e0014272868f1972126600284e50d1e1a8c24c80d100be018485d41938e0e0bdc00e8192893336dc0788491880235020c6c18d094d064e385870705e60bdc0688229092102e605c8193018e0d1424c8dce83270014383819307ee373a0c9c707079a12646d4801d05ed02e60c8819300fe015405c89ad063a0ce41a2833f079e366c89b8daf01aa00ac17e9061011526b627280050d1e26b465cc4a70956142452bc01f01a126b605c858f000a1c1c3a7c3f71b9102e62c78707079a02e400e801f018e032417b9124893300143858707079a36a419f82f305ee08a427284988e8b08741558a570175063628480d08173163c002870b0e0e0f3405c818d067e0bcc17b822902ca379427084998d1e0344351849181ce0c6a0b2c707067e0bdc01284eb095502e61e6858f0322064c03f800500aa116426c80b901e213940588da505b6129c06a802b01a212b4046831d20c102e626c84590b1e01fc02a84e50162369469882db094e036c01584ad20ca0c74191903c8163139436386c11fee0cfc85c40af9ace019e05d82a1005e4442002c0cb019a02bc00280dd01aa) (q (ReplayFast.packedGroup 6 0x206452b8dbb1baa1ddc28285070f962dc4068879d066a0b941a98dc09b770d0c6dd4a5787c21b0452b4dbb8a0a1a3a6c6c6c70d820ce43498d710c6d188622c84d30e923dac24c8d41067244f2207c18f0652077c003807f000a015405d87610ec61f543e887990eea103c31082231bca13b467a85c101f6152c0a381611be11886207818f065201fc0ef805501761d8c3e8877507c2001c3108dd51b1a0d0c34786931b763dac8954dd5800a18842e080551bde34042a580fb028e05847014dbb866a0d1c13d4d8d800e001431085bd031e0ca403f81df00aa02ec3b187d10eea087c10e80671a0236346cf8da78a161a226cfc0550c2209bc15382af1b7d363619c8d8c80cf077c03f80669b1b188400290011bde01846b8462189da13c46f7440f831e0ca403f81df00aa02ec3b187d10f5e1d843ea8799000e16a4310822308b6103c2c94d6d89c6001a111c3cd065201fc1114d638e3e1ada3a2c049014518863a286211bfa0d0c24c47458e8a063c194807f03be015405d87630fa21e3c3108d891b6e1d6e15390cc8e8b1d1419a8621093237f23a2c459000e1b1c36086211bfa13c433ec339217118860c7832900fe077c02a80bb0ec61f443d787610faa1e643bf910b079d063e003818f098313a400282218b7a064e27f84a6831f077c003800501721d6c0c784db0e92135c7f680611fee409c7b590930736350433e8db7066635c20c7c75b0662077c003807f000a015405d87630fa21ebc3ba818f1fee36943a28da109da33a42e080fb0a96051c0b08da6831f1d6c198807f03be015405d87630fa21dd40038621031e367c10f819300ce33d20c9c00703be0cc403f805501761d8c3e88775043e16440c9421f800a01546c284ed19ca170407d854b028e05846c641938662015405d87630fa21dd43af87d30f460f8400286c10e0e064c06785c11ac6152c1d4814b054e130417a82f906ba2a2433a826f043e0882260c7630fa21e3c3af87d30e96015410b822904ee0e6c2608ce2829701548878dbb19d605840a54d639b6a10047b58d3c8327001438382f305ee0be410b82291ac613b40c94d638ec61f443c7875f0fa61e1c19880551b6a358c153802f048209e413b83791ad9367e198807f03be015405d87630fa21e3c22c8d9f1b1241f46db82a704fa0e6c67a4d9f80fe015405d87630fa21ebc8114d818ebe1f4c3a580550e0e0bdc1148d53005e0acc034419581761d8c3e887af2075063e03f80550176001c00287070666440424782f305ee0be400e8217031e35c40ca8de49ae313b4646c0f301a106563b087d50e721d7c3e9875500fe01546b18ca1005e06520c7c07f00aa02ec3b087d50e721d7c3e98755191a00bc6948d89192210340c74d2980aa188c150826e991b1d843ea87390ebe1f4c3aa807f00aa359c646840d0056063e0c7808a8c430cc403f81df0c411d6e00380b907c21b046d68dfd1fee1d6c24a8a5787522a223adcdad1fee365c1f0911f03be01fc0338d008e8b10341e7c05508b505663b187d10f1e36b47fb8d9707c2447c02a875b0542086413b839b1a0102e60ef807f00aa13c405c8ff7068644bc3478da114ae0f3c3d787d10ec602ec19181588173001427885c103be02e43d3874514ae152c2088d791b4e36646748161054e2dae1cd8fe894af08940588da0844b116426982248f4f0c8c1968d7a8e8b001405c84f103be01fc20886219af2019c6744411867e064a1e7c05520461164112c0b11b4902e627880af86724002033c0fb07361df2003c0b9015e08947c38de700ce10441cc8dcf000e07546a3900d2095001e704832b09b601fc00280550e0e02ec3b187d10eea0f3c6c78341000e0fec80683911a8e452467d43cf8656136c03f8055043a0f3c311862104dd0e66208807f03be0e62208c0d508210e66704832b1f0e379c26d805501761d7c3e98755073236f43b484df0e9e32aa1cccf871c12379c26d832b00aa02ec3b187d10f1e295c704832b1bce01546c7821d0c4609fc1cd8cfa80cf02e40578e09044a3e1c6f384db00fe36a47fb8d8f065e188c3a283991b9e077c0334745815e36a411280dd1a520ccc6de40679fee363c7c38de700ce415c310c2a71b79019e1998066844b02e40578e09000a1b1c36087071bea089406980db01ba03546a38dbd195640346e7848f1b5219641e688190c420cd406884e11bce18c4703873f8c2a2daa310ce091b1e188430b8e068c431b1c36087070c662daa30fc62316d5123e1999108844b02e40578e091bea135c03f818b000a015438382251b9e0e646d4832b091e363c1a0800707f640341c88d4702de3f9480f8fd8891f02e40578e09073236a4195904b079f01fc00280550e0e0cdc80683fb1a8e0e440ea874487330014383901c844b02e40578e0909ae01fc02a81df066202ec3b087d50f3208947fb90151b51089605c80af1c12135c03f81df00aa0cc405d87610faa1e646c782251b5219641e6821d05cd08960578d8f0172382426b807f03be015419880bb0b2208946de82a707321a5c7034399866202ec3b187d10f1e1c1c7ef82f905ea085c13782770c42187c1cc42258ec21f5439c875f0fa61d54057807f00aa1c1c199910905e60bdc65582f9042e00ac0caccbf0116123c0c7c18f002102be05c8005015e089439f819501aa) (ReplayFast.packedGroup 6 0x1c1c15383990e42063c34a8fdf05f20f9417a8391042e09da0c7c6c10d8e116431d8007031e188c41b8194831f01fc02a80bb0ec61f443ba87af0296063c7048d391c191c8622c87071b5a427c31183ed16b50e66000878d00fe015488f80bb0ec21f543dc814b0e0e033c27183990e420bda1cccdad21120e62000c78d029603f403f8055000236d489d80bb0ebe1f4c3a58cf107eb371c6be82a708e60fd46e24cf180fe015405d87610faa1e643bf814b000e0f340ce819b001606c417082f905fa0bec678875b80aa02ec3b187d10f1e1d6a6dac4e501fa00146da84111b3536d63c684e5029603f41918de28f1b077c0ea8e03200d000600080fd2276052c003807f00aa02ec3b087d50efe1e643c68d7d079a06740cd800b03620b8417c82fd05f633c664890731aa51e363b187d10f1e01541538fe1209a0e4430e83e51ba5000622c814b09ca02c47038d9b03be0002390c2171be1052e07e814b20963f740a5c0fd000e01fc02a8daf03be052c6e0833101761d843b187d50fa21dfc3cc87b90eea1c846da8ffd0f1a3fdc6788d988f1b13846d78dc103be1e346bd472181fa36bc0ef807f00aa052c6e0833101761d8c3e887af0e4237043d984e3079d052e07e8daf03be052c390cff70e41052e07e84e51b5e077c003807f000a015438387a71af602ec3b087630faa1f443bf8775203a36d47fe8411029636648828fe51b79407607e8daf03be116405887218e42366280dc069000637c280bc7231b1d37c603f805501761d8c3e8878f000e0a9c13b839107c91e363c6814b800a17042a5814a9bc700040028410906f19dc60a47b39b5e37043c6c7231b791c8603f805501fa44ec05d87610faa1dfc16c8007220a067407d8cea800301fc02a80bb0ec61f443c787610faa1dfc3af87d30e96001c6bc8d9b054e01a40008003033a0f8c13b4195983619ec60b40fd800a065402f833501fa134464640fd81fa37c48068f6b200d03f60ca8335000a1c1c1fb80fd032a0cd47fb805f000e0014646865b89c613940ac85bb0e461eca2ddc4e11b8d056627284e11bdd03fe2708da081fb065419a80fd0e0e20da07ec195066a03f402f8005191903f60ca8ff700fe015407e84e51fd602ec07f84e31b9d03fe3b087d50f7213940ca8ff709c60e6207ec195066a3fdc003807f000a01542728feb01761d843ea87b901fa366c18082db2012372207ec07f00aa02ec3b087d50efe030c0ca833500be001c3838159079a2d743c6819d0e461c846f180ff01fa16ec8aa865b0d6d405632b86b69bcf170480085bc8f671c1c6f38da91c123e1c1e687b31be90e66003807f1c1236a41cc8df52013103424f4b538e0e2d4a0acc72302b1401e0ef81e11b9d20de00283f6832b0014803819483ff40b405d4195800e00147f680f3032a134405790c7106e44d20cacfed00fe01540ca8dcf1c06138c0ea80af223e02ec3b187d119da1dd40ff41959fda03cc003807f000a015438381e1032a02bc88f830101761d843ea87b9106e371c0308f871b920344199901b1b3520de1808d7d0d8e1b0438384590c4618ec41b8c1516b6034433b8333182e366c1b082df148d06567f68d7d00fe015426f84e109ca37246e3911f060210340ca419389a200142de81930e913fb60038dd58d820ea41f2418f80aa063c6ea4fe596ba067432d872101fe03f435b4deb866603426b6c05501761d7c3e9874b00d2000c137478586d203422e7c04b01390b9e6bc848f1921063e22c845b08be101c20684ab20fa37f20aecc9b091e366a003c005000e063c0ae80d301b603747018a65066e138c5b6415d800a1c1c0ae8fff05ce05747fb8deb1ada063c6e38daf1f0e14148a090c71fc90b9e0ae80051ada03cc5a5415d9fce05720ffc0fb046d05760ae86731bd6063c6e38fed1f0e431a0aec18f06023f74003818f1ada00142de80af1bd6170c03f80631afa371c6d785cf1c063e1c2088f6b216e05740ea8dc919da366c7f2849501f6087411b87710eee1f4c3e587850f3a07fc0c882e6a00315ac2a94feda23e3f966f58007000a35b42e0818f00fe01546e3854b19da373407d81dd02c23fd27eec0050e0e42f27edc4592175381e36386c1063a42e22e7c5cf1b99380e7b58d349bd7116400380051ada37aa6f8c18b210537ae2de85c10d821b248534d8d866e0b6a1e7c4db08b201541e78407081a12ac83e845e96db3f4c06843cf89b60f3a40cc6950cf220624fbc9f30cf627da40cc70720b62db20c7c007000a1b0438383e1031e034c06d80dd01aa299433e83cd1032138c5a5908b1ed6350469e8d2d00c236341d48cdf1a9e36ee1cd8a578cb22bba40cc007031e036c06a8a5701ba299433e83cd01a600146b68b4b0ed220625a5c05f066a034252bcf6b1911206622c86c70d821c1c172863b1ed635046a78d2d0cb2187a33ecf6b1a62123c644448b9b5a123c65942e58d8e1b0433e42238f32088a0c7c2e5031d103e1a1818c85cb1304003418f831e0f340ef800700fe001402a840f09a2170431082e51bca01842a58cf51be203ec0b081470eee1f2c3ce848b1ed635042008db7066a35c2282c343225d122e67a84d1065200146c4821d07360b9c7f4867f054e37f46c68db685cb001c0c7840f0c42001426885bd079a0ca40ef807f0e0e135c24584951696))))) (q (q (q (ReplayFast.packedGroup 6 0x140d7810101ea00040a880550106135c32c8d79198a33a40a9839b028a1ddc3e587650176036c06a8d31200632520f3c00b0e0e00140d7810101ea01546d68e0907ea020489187770f961d9411280ba833700040028d191a4a056403083331ae2066a0cec0ff000a06742e085bd08b21b043649000833b02bc07f8001000a079c2558023140e06720f3c0af08b2447c07f800102a200143a481e7031a0ccc292808107d211863838005035e03d40058d011b2e0e6c3be822581b60354112418d8e1a1c1c0c641598002456207fc00102a2001406784611fee122c07f81588917033c06480af1fee0b6c3838005035e00840cc86c70d82116431842db800205440028d2505b64302230c00109c6033c0a880050e0e11840ac848b035e008417b80ff81fe196416d84e11bc9122e2708d1888c3033c00282db0002002c057911f019e0544002870708c206bc01080f502020bdc05b80db01aa149411286591a82400c652446189a2033c00081510e0e34946858d1b2182020c880848f05ee3424642821701aa34a205bc4d10002054402a80b7010202ec3b187d10eea0fd432c8d8919ea08dc66843f580aa340466c82371b2d02de26880cf00aa018c05b8d7919d2020c1cd80bb205e42721e7c3a521ad09ee0f18d0119ea09ce32c8ce8846f0e6c84d42259a9e400c65942219b5a188c6bc421f89d2066a0f3c001033b34940cdc7231a3d066636083a50531064e1968d78831f1874691418d9ff606bc00d810101a2039407781d081fb402c3a540af89ca02ba053c001000a1c1c68980a71b3502de00080050e0e346c6d280a7a06e06ba005c1e303ce33ea003cda52202359a000c0050002034c005800720960d142728b6c800f002c00080d501b602ac05380d3000e01fc00280550e0e0cdc8068d8d07f635046448391091e3f4c0688d3109c2139469e80b320121eec3e8877521c6337a005c00101ba036c00580fd016e0014003800b0d8e1b040c6805f066a0b6c0c78301191a372427085bb0cb2374c31886151829063e05b83cd000a0004069818d16961384271800721aa2d4a0c6c0b7000a001c00080d50016034c36386c11fda326c1808d7d0ed2372432c883d031a1384068827313ba0d8c60d867920d106366be83010d8e1b0431d8dc70c46305205bc00101ba002c06d80b701fb29943d940b78002035400580db091619f40ae8fed1fee42246d4400b89ca02bc00080dd000e36bc1f2800509ca02bc00080dd001636bc1e68707000e034c40a80d106864392000c0fd0002412c7ee8000801b36dc26a8dbc8003000407e80070e0e003405b9123014206341e68b5d0cfe03e20c6c001016e448c8638dcf1f0e064a05bc00d0002134400280b700be14141a1818d031e371c2698dc8831f13443478005031a001c38383cd09322d7424680d10a122d1a05bc199000202dc268800500aa018c0cd8fed226e35f46e78dc7054e17047018f6b0a9633b46a280fb046e1dc43e9874b00ca00c40c7419b8332003400084d1000a134c26c819b1b9e08846e4419b8002136426980fd000e0f340cd84c10c41066e16c870b0e0e37d43b4831719560bf451041998002134407e800503320d0c13d818d09a636da0ccc0fd1fda36ba006c00101fa003489180a10296136c26b90431ed6064c5728f87080237220a5c30101f338247b580b98802353a050d0111b81003600080fd000a00346cd80a12146122426a80b91b51028626c8225098236a2006c4d10821002e2088d98800303f4000904b1fba00060a580fd000e01fc02a878d00023fdc8a080bb0ec21f543bf87990f72087c1e7846100160c046e38f871b92196424f849d001a003c256819905c606c417c82fd1936039c050400b8cb645043c6807f079a06740cd800b01f203ec0d882e105f20bf417d908b204a0fd2230c3cf043e1e3403f8055029603f40008ff7228202ec3b087d50f721d7c3e98755000e118418090091b921da426f874f193511861e7821f0f1a01fc02a814b01fa00047fb914101761d8c3e887af0ec21f543cc877f000e1c1c1e68b5d033a066c006800b01f206c417082f905fa0bec1fa867b08c10fd666c8cb31aea01341cc43cf829600047fb83fd1b35087e3c6807f00aa052c07e80011fee450405d87610faa1e643bf8343043e0f3c27286930a0a18446e391511ba50f3e1a1805f000e01fc00283cd033a002c17082fd09ca063434980d1093218440738caf0a0a184c650421f86863fdc27286930a0a18446d091511b55063e2398dc48003063c3c6807f00aa000488f80bb0ebe1f4c3a5814b07ea063c3c6807f00aa000488f80bb0ec61f443ba83cf1b2e087c80b43cf8f1a000488f814b054e01fc02a80bb0ebe1f4c3a5901a831f1e3403f80550002447c05d87630fa21e3c3b087d50f321dfc3af87d30e96052c22c818f079e0f346be8301054e188c82643cf8d821b1c31d80fd000e01fc3838b5d033a066c5ad800b01f206c433d82e119b2377417c82fd009e32cc1ccc0e70135063e36080010d8e116431d911f0f1a052c003807f00aa1c1c0c78d7d1b360c041538623182a09bc10b8677032b0bd417c8fde831f00043c6807f00aa447c05d87630fa21ebc0a5818f1b2e35e41e780cf1b01063e00380010d821b1c22c863b0f1a01fc02a911f01761d8c3e8878f0296) (ReplayFast.packedGroup 6 0x1ebc036911d095501b6000821f1a4900260068f870012002e00584e90919002605387a7001a3e1c2448001000a1c1c0048ffd1a32361406e81af054e04043104009814e00340028707001200b60d780230c3500263d3802d0912000402a8d251a22342c83b84db01ba0a9c6b68737001209e2016cf870002001402a84eb02ca12ac0118417140e345c6888d191a16343c01880dd054e01a43a587d30f16063c826400d8002054400680a11fee09ec00680a11fee05643838005035e0404053839d0002054405684b900da015405b8fd519ea33446d2802d02a6020407c80bb224637d47b5840115c903e602a873a816f00340508ff702b21c1c00281af0202029c1ce800102a202b425c8055010602dc05d84d509ae03e205bc00102a23fdc07f80550ebe1f4c3a580b70cb2063466240b78ebe1f4c3a58055031a3362050c0a103c607640058f6b19bd0286053800d00da447c05b8707000a06bc080839d014212747fe40a1801a447c05380b70d820ea40b581950142135426b814a832b24ac17c80830e0e00140d7810101ea3fec0d8839d00aa02ec3af87630fa61f443aa874b0eea0fd40ca81e721b23394661808b02a63244032830f2159079e041805501761d8c3e8878f0ebe1f4c3d1875505f200040a882a706ba19d41f2826f04fa124c00182190736023c671830f1905065602a8ceb198e08dc6bd416b8e0e00140d7810101ea089424540b7800234940ac8d111a36342c04184d705b60a9c06e800102a2015438380bb0ec61f443c78cdb073607fc13b8675042e0652036c00d014e00040a8806d1fee05641ce827b097205643838005035e040407a84590e9200040a88055016e020c05d87630fa21dd407f816b0cb21d0c66c416b80aa1d0c66240ff84e6340205bc0551b4a33d4668808102a63fd2056cdb71b3219646e0406d88b201b400584e3091901b6053800d223e01b43838005035e040407a80210d820e7422c86c9015a379c006911f014e01b41ce8707000a06bc07a810108b21d2402a81e701761d8c3e8877508b60034053911f00da079c3838005035e03d41ce84590e9202dc07f892b05f205aa0f3c6c90d8211642ab86c70c76020c6fe907d105d05ae15384590d821b1c31d805508c23f7c311905b07c607fa07fcdb7221e174467540b780da0e7422c874900aa03fc29281e71b6e020410e907d135902b638380cf05ee02da036c4590e9200046928d1b1a160b6c31180830002344415380dd00aa0e4c0ff400d8002001438384e500da003402f83430a0a34647fd81af01a2040426c400d80da139405380050e0e10447fd81af0362006c08085bb067e003405681e303b2002c2468ceb196a33a466f85c10a9600b48018cf9190605ac17e90f6801b029c272806d082200147fd839d0e0e06bc00d81010b760cfc07a87a700aa00346bc8ce5198636240408153028e1ddc3e58765093202ea006c4e5000a00342de8da709ca0014053806d08223fec1ce8707035e006c08085bb067e03d43d380550c2210d415384c1209a020410e87931b3e1f043bc849919ea0e6c0a644998d820ea40008151092a0f9221ac0a7221e33ac6638dbf02a60abc7f4400d814e13940368411000a3fec1ce8707035e006c08085bb067e1e9c02a800d1af635e486c8ce51986363c0408153212202ec6c9875f05823fe2006c0a709ca01b420880051ff60e7438381af003604042dd833f01ea008c3d3800d054e130431084350c2633d424c8cd08c4333cc24c8cce886b1b04364843508e1184e10e808100aa18446cf904d09aa1e4c67d8cd50f820e6c0a9903e801b029c6db910f19d600342e8c0830ef916ee00280d109b31c3426c44c1998a126467444118f4e00040028d111a36346468580dd054e10442e0854b19b634740f1839b02c23fa2208c001000a104468780831a2203740058d1f208e1d6a036c4e5000a1c34383806d1ff606bc00d810109820d0c06884d981e2039c0e844c189ca1164036848d014e0e743838005035e04043d38fdb067e03fc6db849d9b1233d466882a709330e6c0a98fe8891b001436086c903c607640058cdf0b8216f42e88552873b001406d80dd20523efa07fc40d09a6020c3d38707000a06bc08080f500aa02ec3af87610ec61f4c3ea87d10e961ce43ba878f01fe0e7422dcce50e86330a1cec707000a06bc08080f500aa0874008802d198e32d4153839b1fc103fe3838005035e04046cc8cc519d203fc6bc406d89ca029c0008d111a360c8c041806d06861a4c3088d230c260b6e0ec800b1ed63412036c40d09a6029c0008d1101ba001468582a705b617042de806d0ad63472036c00100aa116c3d587d30e963dac03681711a090b6e0008d0b01060c8c0058d1f1a72348a0cec29b07220a420cdd13b228236620c6c02d14bd03fe0a9907e814f00040a880050e0e02bc07f8d13060206bc01180a70cb2052630d8dc8814f03fc05383331b3503fe057800501fe05247fb8335031a0b6a0a4c0ff00020014383819d02923e1c2558d19004606ba0a4c19d015e447c07f800102a2001402a8707033606bc0c680f502020ccc245848d0cb2362467a8cd1043a0e6c0a981490eee1f2c3c8839d04fd12366d28ce903c60892245c0551a0236b46cb81e307360fd43bb87cb0f223f841578e0c87d31c8c82142258e0e)) (q (ReplayFast.packedGroup 6 0x17c00086bb0d8e1b043858335015e034c6338dc91b360c04164865908f6371c3188dd30526185411384811aba18246e285f91869034e0578009066a3fdc02f80010d761b1c360870b0e0e034c6378da51bfa0b241e6847b1bca18c46fc82930c2a089c2408d670c12375c2fc8b6281a702bc07c80091fee27c436086c901a611ec0ca819b890a142c0b5419988d6154a0cac0eb05920cd41ba40d383be3fdc7f5833500be000435d86c70e161c1c63e8c5f18aa135c32c83cd16ba205c11187d50ec21eb43e480bb01a6035c624819518da066c34a868318f218440cc8473044e31ac3038c590bf22d920cdc0011fee317c1e68659066a1c1c5b8881918f2066c14480a083371c1c5b886bb0d8e1c2c4d783710c960c443048b64832b135c000840d032a1a54341861518f10656383881716e219e422e40f980123fdc4f89007032a37246cd8d351b9e13542c780af06023fac32c883b01f2371c80487b90faa1d8405d80d70825065e1ff8d40832b02bc0c9d1330e46063e1ff8d4e801713bc2824009801600241bf400b801637240c78f6b1b9e1b041d1858f1afa000463386bb0e1212146e687011ba61be4593839719d9063e00580092191063619f869282d7154c2dc406787ce019a0a9c15316790596000809a82b3196405c40b7892236da005c0092072002405b83fd1ed6002a05bc3fd001242c2053c481099d002e0058dbc811f1c343858317039a00d41e6808f014e163c2008d46814f1c1c510840105fa3222047c7071a66325c6de81b50b1e2542016c001005a318a01ad1191b3100b62008c5480131c1c00480cb03a600b46898d1b1a16020c02c832d015e45646929101091e0bcc26b8d09190a0be401a808f0052035c3918fd6811f000462884af0902345a016c08f01f200b2047c02d0002419c057911f005a002438686c10752023c0f680a72202123c0e6847b00fe000462e8c4f18fa315462c8c4900b20e6c26b8035036a035c4a4906509262502053c6c1075202bc016847b014d028632c8a88811f02bc016847b0141001e3838da5000e0bcc151836721a5019e3838aef15ce124c571402d80fe0024066905105ca1d240168dc91afa0c046e38cbd081a188c67680fb00ce19646cd815d2202357401a815880cf33b436083a91afa033417283011b8e188c363863b211900b63608009019a0b94363863b0e0e00b46c48dfd20fa0592016c009019a0b9488f86c10d8e18ec3a4905100fe074c065870d0e0e0ea403381ed02d600b416c9101091e0bcc17b81cd05f2085c05b818d1b0a339469682e71aa6103407d81b5006a035c008808f011506361cd8cf319be338c641862301ae33fc151826e816f02dc83a9079016f1c1c5768b210322251a016c6c10d8e18ec383802d016e36146bc8d93079a196439f416b8d821b1c31d870d0e0e365c6808def0736383430e8aed164244340c8848f039a251a033c6c10752002406682e500cd05961d48cf5073605361f38aec816f0e6c05b83cd19d100b6383802d079a295a053c00118be0f34053400980121c1c19982f7003a00040a68c5101d603440578d251a261c8c2718d1e829b1c1c004833305ee00740a8800905b205340ae91011aba00d46be8059015e431c1808dc900fe1c1c19982f7042e371c206862319da03ec0acc0110e721f543d69044829b1c1c004833305ee00740a8814c82a719ec840415181e61384068414d8e0e002419982f7003a052c057834b015e1b041d48067829a019c1f2414d8d821b1c31d814d1b2e36146c78d930b1e1854590414d8d921b042ab8b110e0e163c2c88e0920f22cec57686570796358a0a5c0f30293138c06840a1800231f404dc72318e9023e39e875880534184047400980121e3416d8d12801300244f880af22b202840148d7d060233b41cb809a81f3000423d8c66813703ec10e8059029a1ddc3e5879104fe185c6e940298d820ea40048707079a00a46c48cf51bfa016410e80fb07362bbc33d8ff104fd00a636083a900120f3405380eb0052021e1c980f880cf163c7ec839b1b1d00a61e6870710162b9c577849501fe196424b80fb1b2e0874033814d0eee1dd43e587d10e821e743c0801105c2065c014808705f206c404d8cb2828f0fac49d40f9872a339205bc707073633cc68080ff0c3d029e000870718ba313c6dd8c7c814302bc8ac86c10752000462f8d9b1b4a35e4674839b08f600b66d686c70d821c1c6d0863b04422bb45908b3b0796164438f9014801b196440c8b708017163c6ea400980120ca41938d7c8013064c6cd4005a1961a2a000c707000a00047ff800b00020024825400b800200143608707066e4062004c707000a42f4000c001000a1c1c0048d13035e008c0a48001001233b46898707000a06bc0808ccb02a603d400d8021014e0e7486281510106002c6be8ff71b36066c32c8301068601b40068055005a02ea036c4d109a614146e3402d80aa1d7c3b187d30fa21d2c3ba8065033a0512005c00919da002c006c1e503ae380c6e7400b814e00246d7800119da344c3838005035e04046658153073a41fc3a587d30ee203d402a81468013029c002800d1f0e00247fb819b081e002c7c3848900020014383802d1faa34640d78023095613a41f4402d800a1c1c016800100aa34444f88d2501ba136c05d87630fa2) (q (ReplayFast.packedGroup 6 0xe3a069c6cf0dfd02ee38383dc81731c1c1ec400989120022000c001212902de36a838a815f017c7a140ad800231d2053c00118e502860008c6e81370004631408b8002317a043c00118a901ee0008c4e80db000462440678002319a022c00118f100e6399871a806b15c437386fc8067018423840099fce0012003c0431f110016002800720723722003c00903161b041d28735000a1c1c041804503d2400c7fd81af036206fc010801b000e33b46d78c9b1996015c06c8033006a3fdc6cd865905fa0c040458343001601b43ac82991b8e1f4430887af208900d6004804503d2400c0038c9b1ff606fc665803319da015c0028daf0e0e06bc01081b101061b041d286c70e121c2c6be8397054a00d46cd82f7067e0c0435486331ba61a5c0a94035864203647f082fd21c1001e0048005008a07a480186c1074a019c00380390069019e1fe8cea808b0014864800507fa42c201cc70d0e16029a003c08303d23fec0df81b1200600046318c4f21323124625832300ae078c019800701161d5c3ea8761017613547b58c74800f000417c82fd1256317a002c0090316001401c829b04ce0b240034039800a017c00486c10e0e00e40f481af00420f3a01cc0051fee017c004818b0d821c2c1d290eb0e6a3f3486b8319000e005c86190a9090a060a003c0051fee001a016c02308ad00360f8814a800b002400086bb0d821c1c1d4800503d2400c7fd81af037e0084016800d007233b46338d7d1936332c6cd82cb214a0e346ae9087072e011201cc70703d206bc010802d2006062c39a870d0e16001c0578f6b0902133c01c834a808b0e1c4fe402d8e0e40aa006c009000a062c36083a90e6a00b40068dc8805b1c1c0f481af002a00847fd81bf2006062c39a870d0d761b1c360870b071a001c04380af1ed6120423d8607099e18cc292826b0072421c6b38dfd194a41f417f8a1a800f00046378c5f0cb202bc63e4005801200b40c586c107521cd4000800719da319c6e48d7d1a6a075c041804505360b2c6ae8dd30432003416c892b066605741b380d7000a447c18090c70c2e09ba022c00118ce019c075805d1a6a35f467686c107521c3435d87090e0e1b2403d8045091e0ccc17b8021140e06b40f881d11b9e05ec6e687010bba15441cb8f410b8a2cc2022c18b0d820ea439a800d9b3619640578300800f002436083a90e1a1aec383800d00ce001c165838b008a123c19982f7004206b404d81d0808b002436083a9001a02bc022409b80f21c3435d86c9090204fc2428540808b062c39a86c10d9211ec2428553032e00e427f85b90a4a19640c7400780121b041d4800d01d6011416c833306ea1404003404580121b041d4800d00ba03ac033807b015e1b1c36480450466120423d84850306109c0808026808b0034075818b0e6a0114280809a80cf0104033409b8072065a022c70706ea0114065876c80cf1c3438390aa807303fc01c8066808b1c341ba837701960c440e88ffa80730e6c6bc86591b2d001e003875d006b0e5403340079b1216340038df8805b015c02c8ce4801b062c39a80010e0e31bc0578c7d0cb2317c19982f70042281c0f8809a801300341bf800d00123fdc0579158801b00247fb80010d761b04384870b001a00d46338dc91b3600e46d7802d058e1bfc6ae831507160bec022858f1ed6373a022ca0307762932016c0350012003401c8ff71b36372436083a5008a0c0432c802c808b36bc0008c6701d23fdc6cd805f0e160d0c1488017044e01ec6ae83151ed6053c17d82b112ea373a01cc00118ce03a47fb805f0d761b04384870b0592011405c8d5d063200fc03d817d02ee3734380838b19960e1c6e982b90df2265201ac00d00121aec36087090072028405b80ad058e1bfc81c8f6b0d760e2c1e683fd1b7a163c01a40b781420f3401c800d0d820e941f28f6b20721c1c2c780b71b7a42cc4cb40ad807200041fe8c62814300247fb803907fa366201cc1df001a00247fb89f100be1b0438580ef015e3fac01c80ad0592011405c82f9063200fc03d814f074a435c10b90f10f361f443ba80d3014233d4894805721e5034e0ef8d0100ae352a05cc2c901de4372056c00118fa3dac0b24039801a03bc0048ff700be000435d86c10e0e317c16480451aae02b401f807b19d2053c0bb805701f64454879838b074a33143b88039070e1f4c5358a730ed6064408940ad801200340008ff718be011416480ef066a1c2c05640b7872a3f62056c31906d9023e0128456808b0b2402f86c1214100d63838b5f07762a0a016c3011b5e000463386c70d821c24385847b0d52374c3188dc70d2e3102006c00d01a64322006c0d3016e034c016847b0012034c01680f9006a0f3402280ed1fee1b0438586c9001a023c1638193062a027c24280b8811f00b41e6804501da3fdc02f86bb0d8e1b0438586c92152120421384850c62181c04780ad062a027c05cc4ff02d502b602f86c9044e09ac0cd80270aaa041a047c6c10e121aec37e83cd0e1a17745b08159015900367fb808f079a1b1c3608707032a18c400680b91b81066e1138268806b3fdc01a40f98012034c016834300161394347819501f10116386870b0e0e010401f8fe3008a3204267895112a6124c4a741958d821b240cd40f986861394076805f03ea0342069c0091fee) (ReplayFast.packedGroup 6 0x1efc53286e90dca031c062805f1ee61cb41fc8a89102220561f5881494cb032406285bc94bf058c70c4a5782b63842407ce1902aa384a0b4c16f02d2057c73447bf95ca295c06280c90ae216fc571806100be01745278a5f105a299435182d515da1fbc13a880f0f7d2bb60a780c5017a084a572c0c5019215c42df8a8914be20b2571c05f00ba38ec0af8e8a95130324063806100be18443488a8394ca3bb477386151ddd29965328f2d0c2e3cba532c61d0c463cea52bc58714ad297e06480c700c2017c37280d30c721cb43474a57949e1cec3ed4a4f80be1ba41d3429d853a390a407c1fd101d1efe02f805d1d5e38b41578ec28f77017c1d347a180c2017c3cac5e90c6d0d2e24b831884f30d2c13c46838d9608ca245c3db05ed0d6610c832f04f10d5600c801f004a3d2c0a9429990ca0eec42d427d85321a0c13e87be869f078c07b815509150b9628f827f884a1b3202cc05b0c46020c32c821d069e016413c82e50f2a0d5413f8682869f0d3c17087a120d609fc88383590d050d3e1a8834f0f761a0a510c3c1077226523b4c56b0ed23d4250ec3c511811db60e6876d0929281e02f80d093e322f431f88ba935f1b6c37d49ad8a3225f637786cc879b0f3424349758af63eea4a9c5e30bf525460f58762929f211c358865c92931b6437d45298d6214a42ff493b8e3207340e58047013d24ae2f4818e896f022425b48478b56164a41ec6750bca197241dc66f01320c5a41cc43d089a009a016c015005920de02580a2905f01e416b481d8dc6179435b481986fa0fb43c848178bc21ada40ace9d072e3b8233fc5811f2d15b62b6867e90171ac407c87d5821214c23e9c6650e351f4603c81848f9f15f40c947cd8ce61c9a3e5c0790ae611ac24347c980f2061a3e3c109039d1f1637581988f83166c2b186088f7709f450e47b98bc617f23dbc4930cb91ece32585fc8f5f15743d5c5170a5d1ea62f182df0f4f124c33147a58cd20c5a3d1c2df0cbd1e762d5859485cf00ac16e90f505cd06de0db8e5c8f370cec11681968f330cd411382c5032d1e4e33d877c8f230b7c1e8478f84621b323c6c6cd04620f7a3c5c081063e28723c4c0f30a251e1609580f88f030394186809e8eff07bc1eb81a68efb1b7c393477781de07ac068477581de07b4068477180461d7c7a5813a854b0a9472182ab1db10af607480430f790a9615f82a5057a38f23b5c5e30bfd1da6030854e8ecb18b40f34763867a03423b0c051004d1d7e2f7875d8dda1b323adc0c301821a3a16dc4db0c2a0b6a3acc65f0eaf0f8416c80b886ef1aac392436f86ee03041b7475585be19dc77b474f8b0617723a4c7490e9e26543258ad48e9f193c324898c8e932b844c9864d15a51d0e19b83fa8e830e54744473f8bc217f239ec6790e4d1cee1f58fa48e73193437d47378b36044a39ac6e90e431cb406941438202069a09ec143002a04f2382c6770e4d1556041807d0e0a211c27f85548e3f11140ac4705810601fc2a188388e03044c37fc6cb031d1bf619e83f88d77044c3628f968d4f1cb438d46a581ce027a346cf970d8607fa33fc6e71f2d19f62d585c88cc30ffc2e4465b84be03e2310c6ef0aad187e22486138a32054a307c44902b1183612c80f88c171cc438d46098a32064a303c5a91f65174e2bb81128ba3113c0ae45c584be02da2ddc6770cc10f561f383d48b230f841ed458d8bd6063a2aac4b31039152e37785498ae615422a3c6ef0ad215422a2c4491f21150e2d585968a8304cc07f45258bda17ac013451186c21e12105c20b04060342282c3530609136612c80b689ab11cc08944d38af63eb2268c22905e1132628880d08983178c33144b98a2e166224fc33d07ae410224ec08309ae0a4a24dc0e301a1126600a8264881f03c420740fd85b603f4034414983da03c40a444978daa1b4413544958b3e0742248c03f0139123e272868c891b19bc267448b872a0512238c22104211186366822b004e17ac136445f866e0dca22ec421083e1b3222dc6c301a510d635386a50e35104e2f085fe882300ac16e440f8ba608421fac3df07ed052e19b81f302950f8e0f983e287d302dc0a143e58aca14647dd43e3868a3dfa0e4c0e70392132404e43dd845609a21ecc11f048e009a1e7c22b04d90f362708032873b111c0c7438f81ce25f21c6c41b08321b321c5c0651f8603ea1bfc72d1ee50dc6074817700821ef2137c5d3042500a603e802880b30164137435d8ab2293a1a5c05b0e6d0ca60958554864f020c24f432380fa43da190c7071f190c060778f7082a301840a842e780fa32fa172c32720d90b8e3678f7480d30154034406580aa0192035c05500d50b8604082e285b7016c22e42998106126a14bc05b08bd09e602c8278828b015c0a2408d80fa023201ac6cf00690a563e887c485271f4c8a342918fa61eda13fc7a50f9d09f63e087cc84f71f043e342678faa099a13bc7d50f5109ce3ea878880231d0400842678e72004207dc0fb00ae403a11bc0e1007e1ef2112c5a31f45088e3738fb884431b3c382421f8d9e3de20ffc6d10c1107d602f829083cf017c14c419d80be0a520cbc05f0525065602f829683271b4c2a1418f8da2181a0b5c6d10c1d0596368860a82bb1b4430641598da615220a9c6d30a89044e369854081ff1b4c2a340f98daa)))) (q (q (ReplayFast.packedGroup 6 0x403e16c8662a0130f8405d4ff587123fd42ff50078bda09240ff50038cca24aa800c5ed049a07fa7fec3ab143d3fee214876a9ff31bac3664ff58852042407f4ff18ab217327f6c18b0b213fae36787070dd21b327f4c3ab16093f9e1b3831a9fcb0eac5914fe38a2e2f8a7f0cc0f1a3a308a777ca49157e303c60e8c07047e1b642ad8eef1fc20e146cf85290bee1ada7f0cc1d180e1b646274d099a121db2568c3bb15a13f7e3838f609fbb3bb46164fdb8cf61b7c3924fd985123b827ebc3b713c13f5604282d906313bbe7e9823f07121acc35a8eef0bf93f4e5248d1d14a13f360c580ba9f87156c5944fbf847e1ee27dcc3df1bae06a27d1c5011f193e4e35c86bd0c613e3626f84a69f130eec4a64f7f8ab62b1a22dc45b031d11d623a8636852b0a5482c4d8983fa1732049c093039a36240e74f798dde15427bac33f01713dc633d8ada86d70dac1b180d09ed71bac235854c9e87312c1d14f3b83f607e44514f2f8ce6366225ac42f098212d417f81b684ff108c13f4f2d8dd2034a77bc55b17c93bbe37c852e9ddb179433d865c9dcf0de41c44ee18dda0e8a661ccc305e13b0e04483069bf3012404e4a6f94de37e45544a6f877629ba753cea7071137c61dd8df09beb0eac5984d179a2e0eec6fa4eaf86ce095418a4ea78d6a14c2745c73b168539a61f08e689d13039c04e4e69868e101265ec3bb1979396e1d58b009c870d9c71dc2d71c5b124418d4e15876e26ea4c1c3c31305384e41c818e9c2310bc2994e09885e14b2703c7070ebd380e20e84e7094937f61d583bb161d37e61d58b0e9beb0edc4f44df1875625326f3c3ab164d37964ca83af14fd378e0d483de9bbb0eec6054dd787e202e26eac6d90dbe30e26e9c3b7124d373e2d587289b9b02e40f781a89b931c1c38d4dc783f607e44814dc58dd618ea6e0c121004d36fe1dc89129b7b03341fc45418b4211442a04dbb867a40826dbc3b713f536d61e189849b5f19ec6064dad803209aa6d5c3b3166d36a61f087289b4f0ee448e4da58d9e1cbc38d4da18a3e009a6cfc5330a5a0e1c2944d9b95c2352c5664d998dc20fac3934a6f876629ba6cbc3b314e5364e078820101a1363e14486349b1b07ac1ed4d89840e04fa6c2c4df031e10942554d81878a22926bec3c5115135ee373854c9af30a7c31245998b32198a661c333198533e61188cf89aeb14840134d718c8626ba6b6c6eb0c61359e223892a9ac70fac53d4d5d876629d26abc3b314f9354e275868e9a9f347460e4d4b929e2b0a6a3c5e91a5935160888d4183f606f269ec25502d534e636f86790e4934a66948bd29a6b079c1694d3387e20e92698c2d506160b4a696c6e50c6134a633c8bcc9a4b19dc33d8c2a979f19dc33d8bce9a4716ac5d24d1f8cee19ec56c4d1d8a2e211a68dcf7d0d99346629086cc9a2f262c1e18acc9a2314843104d0f83f61722685c3ab163934261db83bb13f134161e1898c8d4f1b3c3534ccb8c96332a3b6c76d15bd340600e80c705ed33fe1d5881299f70f9c1e84b5787ce2d5a67cc22903fd33d6324894899e70eec1d58b3899e30eac5a14ced87662512675c26102b933a61dd8c3e99cb0f0c4c94ce38cf21df266fc1e901a1336e1dd884c99b30eec6184cd58ab23eaa668c1fb0b99333e0c58cae99970d5c34f4cc78306120c0bf4cc5876624b242dc1fd10b5330e19f86a8997f11e431a4cbd876629ea65ac3a10de132ce53e83b315c132be0fd81ba912f22b41d988969957156c55b4ca587661fe2650c1e904211db61e1899084fb135c13e4059863e01621ecc59f0ed9045612b83d8807700ec08a434b8e2a0d2a4a7c677129d28861e28a20935b1b4c4d64777866e1dda193c4d7064d0c8e01583228ba7166c2e94c75858e31d2624c1f11891326e0f881a8992f18f439f476586861d92207c1ed081d0b8e39782e2992b1c1c0d680230356033425581ef000915b6397856c8393011c0e442ef86760bba001c623000516663588598992300940f34c8d847e0c1a642c5871ee5320e11e87b29903159408946bb8af61aea295c5730a9d0456295811498fb008400a826a833b089c0ce4c798dda0e9a63ac04321f909e616290ee8007000c13c4c7389e231be0f985bc98db01340a04899878a0eec44c41b7885e1daa0d9c1b3036e3a9a0aac1691c3e055470a4c6b8b36064a633c73f0bfa178c5cd4c638dda17a43184c5f87be0c2c19049b7878626da62ecbd1085e2e7a248c0e109213166114826898ab1b341c68c518be2009a627c55b0df5312e1168f9280cb05bc06d8064989313a42de4aed8b3e1cc4576468b844e079a344c689019e1a2a40fc81f0ab620a2620c3790d6d2dc63f080610ab61f743f3854f0b521efa5b6c5a101fd2dae35f86b90aad2d960e0809c8f3f145c296478ba1da1e7c3c541b3837206cc72d432d83c60cb25b1c0610026007424b8d6096c31bbc1d44b5f831e2d7636580fe96b70cbc0144b5380c21b2c3618556968f19e41f5877c95df17540c34aed8cd21c6a064c0c900be017400f84ab00120282572c5e903fd2b8e36586c30aa50a7614e8e3c8c731b547b0449d893a1d2a196c32d16d518d631c86c30c692a2636c872494b30f9c7d940fd83ba2962001c00f000603f221bc665031d09de21b82770e99299603088118a32154a3dfc7bf1f56) (q (ReplayFast.packedGroup 6 0x35c4327901d1b361bb412490a90172312c17880c7067e429a854c3f9018e0d141a090a7804e42962328634900f3d2409483ad007204d43fd88069e67031c17843b58d960ed40b2818b0641352e1e288a294fb200c55648078ffe201c4018d4a900f2ab44a48806876b3d2428a83ad0ff604d409480392132201c1da88038ac2227a1dac3ad00723d2409a87fb0a2a426440381290d961b144a4816510061e8479990ff1b3631e432783b514f9426655c8a931eae2b227a4c5a302b2420c07f851d0a361b2c01c87fb075a05947a4824f04c63d8c81dcf81017a144a7a4c7ff0d8a15644a488030f4220143278d9b1e67092412d8f4a9b370f144344805878a3d22401c803100a35c480e4d4b95722a4c564905b15952d7e84c83db03d6072a403cae115be2b0c54d84931a9520164c9825b1326201c81d48038c9e191c56c47ff95be2b0c54d84931b3500e601c87fb8b720eb42d1866520062d7c0c786cb0bda17ac07f84a9024204cc09a80271f02031c3ff87fb100a200440186930b5619ec2498f3296bf3e8c5af50a3804e42860d18f8aa13f081c0e880e1030142762f68232a1370eec1d583b9118542660e581cf01c6084a84bc66b031d42561dd909387560edc4d5461b8c36133a848cb1f1eae2be2845c6771511422636887070bda1b32640c5190b463202843c493129d40e62d19038a0ff146464043ad88920eb23acc9011f3a2f8a1d6c3ad07761d6483f85a3210e19dc8448cdb209a28da844d04d1499421e60e8cdb17bd41fe2d18c1f19b62f823acc5a30e0e400c8368c19183a13a62f2867b0eb21e4a1d6c3bb09d20eb484385ab2112422c4238fdb092641fc33b87250e561aac846c6ad07c2197c2ca8fcd85b23f3283fcba320fe2e72845c5ab0b46172c2e3855902e6044c0ac86c502523eac48e50898b4619ac26785c70ab2044c0ac86cb03860c842e850878b56168c383900320da2d7c84388471fb6124c5cf508797fe3e746d350838b4604a42be8158a1031bb414485e90c652d7e3328b5ea0ff1b94495907d8e22034a836c6650d4d13a6274906c8a6b1b1429a8f96a0db0eec6058ddd20d30eac58f4ddd8dd215ec7d54dc18b461b2c2f685eb1b8203fa274c4491bba0eec27483ad20d2168c836905b172a336c5bf50799b322be283bc6e920eb15fc7d5506d9866336c5f550698cd62d7e2d184cf20ce070c5af5067864205aa5afc66b16bd416e24985bb05b241a405c50118a2a044a6eec3bb186211242d18be919b714642b38112989319e4321869889d3168c38386650d4e37741d684e90b46312438386650d4e336c24983bb172935ee1dd8df499b71c1c33286a707763f7466cc449200513a638385a30cca1a9c1c08cdb09d1312638385a30cca1a9c66c44e98cca168c3688707089e133c04b818f02d61b2c3618321034611821d6c3ad09d231242de8d6783e60f6a1d6c3810759354e3358d669a9f1b443358fde9a8f0f8482b40398da21c1c33585a500710eb682d8f871a9e12241d68d7b2022129c2758d47108e3bb45ee43ad9f46353c82d8d530b46122442383ad0cee404432e84a90bbe1acc211841701fe04241c4823502c9211e2d58543108e062c35886ad0cc61ca4804c2d920110eb659283ad183d354e7c3848920ce35ec82b83e107de354c6a38eed1dde2fe2808c66b2021419e2d186d10e0e1224399871b0cd6129c25480cf004a108c21282f11c0e1b3481a80b90dae0f8477687290b562f7282dcd4f1f46122482d8f870b46419c6bd906d208941ce1a1868ea08b4114777506d8912415c834c3e11ddd419e1d586d10e0e1224399871b0cd612a421183bb1fba381c598505b9dda30ac2f4905b07562cba82dd03517d5415e3749026a0a30eac1dc88b8a08b0fac58950398afe40e27e9c3b912093bbe33b865d0d561c9a3e3c389060e02143e34d85821207dc0e54d4f89123e8c6c28d4f20ae416c8228eef1fa53f862b8821e9ddf3f8411f8c971a3a30547778d1d06a641440fe88fd20cb161c10f50618dce3eaa82dcfa317a612247c38bb70b56411c2c98515175a1bac2a685590b8d415e7d18d4f18460eec6188a51047e30bc5f48571192e087c6144d4f9a9e105c22384a8a0a310141f083eb1a3a02e45918c4b0dd20e8a821c0891a81353e7d18d8520860eec82b84a709d63e1c244904520b6353c6a39050a0b72f546a39046a0af410c335848912564114828d0471fa6347460a904f8cf241361a9869ca08f2edc81f8bcca08b2f4c68e8c1aa0873e1c2448bc1180e145c5f484b90316410c1dd8c310dce15342ac85750a5e043c48350438d96108c19084a90cd6057281ec70718a9405611f86009b0b3e3422285a10776361481e904301fe40544ba8c1ca02b0424244897514ce30f411f9015071140f61dd8f87186240f4821c51b0c3536166c2844f2083105c2544d859b0a3e3281fc5ab1a7135ee28c8d7aa07b35ec5f44d858cd6361281dc2491e9540e60948158a06f19940b550358e0e26b2817c5ab17b535ee2b38d7aa05b0ee4480502b83f61012814c3eb164d409e7a180b8a04b16ac39d50238dda17c4366501f8b562fb280ec3c5114d406e1e189869f733ee408083dea0332aec5628a770b561b6480bc3eb0e513e2e1ef8f8b07b536f60678dbca02b1ad44234ff58d6a3fd2808c44f1b09) (ReplayFast.packedGroup 6 0x1c7636886e50d9a148438e4f499ebe235249dc5ab0b9207dc32990c3176624ec05f86fc9e5f145c41e4e8b86a21a6a67cc51f0d992ee63758f650d992e3e7d888fc8fbf0f147d887de96f319ac86181a3109642ec0c781ff08823d8a592c5170ab620f2590c18b164120f641e852e96430c8405b4aa58cd6429c05c83df03de068c05b80c7849e031c7b14a1583fa1722063ca4f004e3ccc063484b8262211e13180f8907b04247d7458d870216323fbc3ad1771195e0e5804b039d163632b810b0072212c590858d0dca1e846a987f7107a19dc6cc904d142920f61d58b248fef2e3c42385ab0316124c5528b7b107a2bca2c6cb211096195c085858d0fee33e45bc4d858cee366267cc8470b56124c7ed873b15f91fde01c8bb303161fdc5bcc4e9182e0d2452347f7908e16ac3ce84931fb62de22c6c66b08a633e43fb81a1088e16340c790a72176031e05c80c707f133e6229866b0216111c0c78a4f21752c86085872d1f321c1c085906d0b4a212c32b80390e6a076c0c58b8f075613a45904b8f908e1e742d584930e762bca425c657021600e442587a10dca17a467c8b8f19f23a2c3ce846b16463cbc6b64b8f83163f94552c5170b562a9438887191f2e15642978d850b912a9655290668f43042c37287a10bd200e47f58bb303462e3a425cf491f020eac4254f819e9200e45d9818b1f021e7460d8c15209e29227a4c0390e6a1cb40ed818b006a3a2e67c879d17bd33e65db902516151bf61ef86fd07b531061a9869a9857005c01090b090972c8c5a0903f16751f5622681648caf212c32b810b0faa00e46158677176641e482d8c4097671ba47c590c3004a2ecc8444c2b83b62fac8618bb38e2200d2517cc09172630ac4c4c4931dd91f5632b81db14a230bc1a98039178242cc603851707be0b641818305046a02140ff81650e3210a43ea81ce9097195c3fbc66b088e419a32bc1a30316042c01c87070fee212c4c486570dd228bc41a84e9180a43045c7d07d12561c7421e8522945f1ba428b8f57103613a45bf8b8f20fa1c762f4892b03fe20e423582270c6d195e834851709723d5c2ca909120f21c7432b498997662ddc82d8bc3108a2e9a425cbe90e071b9c38148458e5a00d23fbc10b0e0e19ac2d284530d4e2624517884b0fee2112620cd99163d211633b8d99209a285a3fbc66b08a61c1c2d286a7145e212c42283490dd21fdc85d818f154b10a466a879e9097062c604851709722fac4258b2f0dc2366432bc6571881212e373884b21763fac274851f1856428c1468cf90c6602e41a290b6945f1c1c2d2866b0d4e114c5288849185e42ec1a98be90dce1a74339867918520edc1d5863313ca0a24596498982161c1c2d2866b0d4e00e45178bc106922f0a422c453106a42ec1cec66b073920f633b86e10e490d261a986770d39042e085834915862afc1d98a73103b13a41e18abd13121ebe3768f58869300e4085834915523d2454d8adf0926283425c8ab7031642cc0ed8ae1107a0d4c56d869d08d619cc6b646618bd243521a4cf49021600e41a484310bce156c01c8f49021643342f3465383161e722f3c3ad151910c65528d9b0ab610ae3308fb2869300e4133ca9f0a2e2b24549909920b6062c0ed8aca821f043c3d741db8cca430a085cf4907763a2c5c68c0b00722eec085855917c6379c60e86ef09d230642f4846b18c618dc2a78c4b18e602e2085ca4d183a1b4438381db164e042c28a8be304ce0a562f48ff884cf307452681db2052411a085c6e106f2211442085f50a5a14bc40e86b7085210c4215810b1832179c8018267183e1f0c33b869d0d320d4432941db908a21042fa870709d2306486085150a5a10a48018c1f0cee17342e3869d0d32076c2d680df06a20d2414a86529d17432474585171fba34763ce818b1a3a2e2427490d3173d3f7601c8b95215a124c7af818b1fba434c80f4e8b98622ffc3ce85ab03163a2c86cc6ef07be312c1d34d1d89263472864c0392191435e2f48164a1ab11ac6b650d3a16611ac375863718960f7a867c6ed219d43463328ae4a19f11ac31b44b1892612c2866c5170f3a1e7c297818b0852042485983211f16057400b87190395432e28b8594a15b2e548568c0b1eae30c20e5c1cb039e038c04f50c997762f145ea83ad16f9431e28b8f56a18b1ab429650c3a1660c840ff50c18da217a43ae479d8a2e1e7285ec25b02d542ee2f685eb214526061d983c3130142e636e86db161142de37586370c6611bc34744538b4a19ac00c809708a6186a823cc1d0f2630627c0d04717a51ffe0d181a10bda17ac7c087ff214537162378dc4a16717b47c550b1827e2d7a856cc0b0a2e2f12855c3b710fd225e84d8896a153138c2df50a799f23cca844c0210a464222176c01d04660bb40684f339e66428a81dc05d03093d266a78dc18a021cca01cc4490071200640090a29b3716ac55f4d718b4615640ac812914fa2ada65ac5e50cea197a5a9c8ad076229fa403c6370c620a1c34746ff826a3eba35dc711031d00e601c85a30af61aec08987110dfd20162d58aaa8073168c83f80388fff16f45a947fb996a1b321daca9915822b741d6c493108d00e61d680391e9204d43fd81290ffe29f40998121076a201c40285ed0bd640ec6e048058b46044c368870702ca1b3419081a1100a))) (q (ReplayFast.packedGroup 6 0x14d449d491b836e08fc555445395222e2c39683ab1e5a2bda172c7f50a0a3e7c1728a130b56285422983ad108a246a229c6e703fa16ac2294a15942a211446a4a158dce07f422944b5892612d2509cf9f1052284c1d688f0942707f42d585c90ab21cec1d68bfd16321cb47d349b39fda1ca2414c5ab0e762e1c39a8af485cb1fd44d988290fea0b9460d873516450b963fa82e51365280e084823501f120a67cf882905cb1b9c39082e493673e7c3fa8a030e762c4437480b70642062c069872d1366292a501c8cb11fa1cb479683b1162123a6026819a8feb1fd438188e893bb16ac05c83df07c2062c39486ad0b2923a62d58a131a72171c2ac821f17ed1fd63fa88e913ba292433b86990c7a3f8452349dd86a60d2455f823f209a1a7c1d58c970ce6192c5918c1513ba253e2358d8e91d3280c51b47f58e063e7c28287f511d228f44a78493144d23a67cf8b2111d11fd63fa8a368bcf16ac2f343778b560ddc505483f96421e72229ccd50b910ed63738c1b05ca2b041dc845311fd0b9641f86e70d9e1c1c7cf83b5016e3ebc2748115182e1174172851f071a17bc2134a138b56178c33b872b211a1c924dac3571369282e2d5872b0f3a197c1f08fcc936b192c34d49739e7a196482645058e0614140c587070b4a23344da897311fa2f843ce8595175e145449d497392e6169450185ab0f3a165428a86ad12761c9433b8bac94070d245ef49e78dd227162c38faa936b1c1c2d288cd136a28fc4b9c973147a19dc39d872b1a8e284a4dac50503161c1c2d288cd136723a447e873b17c2165458d86ad1b52415a47ec5ab17c123a647e873b0fea165435687290e4a0f8433b905716311fd647481fd104a1fd247ec8cb03fa20941dc8804904b0d4c20287570ffe3cf2282c8fd006a28ec01a87070b4a233447e8825205e14144d989b50e520fac59a45058e0e169446686cf0dd20f7c3d082d90252073c042850517e526d681789b30e520fac3928677166d26ce3708b1491fb209436788fd0dd2209c3d048fd8b22209447e89730e521b8450949738b5628da47ec8fd047e16941ef86fd05b208040e68085060d23f636788fd0b223e7c4b988050e5125ce3708a708f8f08fc3e3493b825215fc0c948fd8dd241d43d048cb8b5623a2412c5a511960c8405b8824919b199c35348cb8b4a2d7c7c580250042148c29b8848912319ec6d9478d8e0e1e347c548558d4a0732424c6c51f55025e0928097039d20964ba8824906b08ec43448318bc6197a414c3b111f909d613a8624904f1114841482598563e2a40dc4f319711ffe11a80b68fef23a43fac3b915551e863838f8b07be00843d047bf88ba00ca3d0c0250a461e3a38ec42f0f3d1a3608485590a5d16f62a8855309da16f2229c5751f55099e07980cf06e5076e28f8f6282172c8486340c79f62247201cc0cd0a2500d601a850104ce00d606380350de6042c01c84530cca076c8618821103620d4424818b218d114e063803508a6301c5218c090cee1b641a9869b1b321c9c274864f163e0f846028fd913b1114e0638039006a1bcc08584531782145c41e855f0b1b3ec44834453818e00e42298b7720b62f0a229c0c7007200d4379810b08a63ec428b883d0abe416c46744538a2e2e4c41e90c7145e3d340c590d2818f031c28080c704cf353c01a86f30e65031e01a86f3021600e40638267176e156c6c48b8e84cf16ac59285cb03fa3ec447140c7806a1bcc085884b018e076c00e801f1e6602e41f087df0b563eca063c0350de6042c06382670cee212c3688707209a1fd485d8c49148e2ee451b4267878a3ec447f40c7807200d4379810b164a16ac84587f6806b16341338035159230c47cf84d9120e0f044f2403584ce163401a844708a619ac063810b10aa2de201ac267006a042c60e85ab00722f547d885e7123900d601c858d006a2afc5db8f9f0ffe23f201ac58d0d1a1cb401a883103b62aca346c58d0d1a366c2c68add1416413433c8ad70e761e8453d468d89b23e7c01c85ab0f7e1a3438e89c50782238a38ec84b21763e7c383893b0aba22444788035209a1c4433c871d12291a367cf8bd31236157449d426784ce1a340858a4d10860d240ed8c1e9003042407c468d8b1a1a344008ac10e5a00d455548018cee4134501468d8d1a1cb40ed8035104d1ffe2ae8d888d1b13647cf83b50cee13641a4897306ae1a721dac9df078223fa133c58d076a099c229868d021621345bc468d8cd6111c0c785ed0bd62a944004267876a099c0858b95109a076c82d8c3284cf00e42c682670d1a1cb40ed803510511a3626c8f9f0d1a416c4da83c1119d1a364f383c112110ed62c683b5088e353c229866b1b82031e833818f02d6068c0d085eb0ffe42ec06388050f7d179e2ae8a14876b00e41da810b0bce2df44128493129e076c5eb45e79a3a0ed62d5858d00721efc34685e70a2e16ac46583b50e5a00d47af8a8e919716ac82d873b0f3a29b40c58bb28d1b3e7c26c868d03b6232c4d99087138d232e46590870fed076e42590bb0cca076c21b8f8103fd232e1e088ca8fef1fdc5bd468d89b2212c85d8f9f0b56145c49d85590aba1a347a488cd129e124c436468d909642ec396866503b610dc3468f818346440a466c5ab0e0e3d244a78677092623341ab80350e221c7434d864511a5) (q (ReplayFast.packedGroup 6 0x156c1da8093021616b436c85ab13ba312c7ed8725144e2a8a346c3c511011a061da83770b5f16ac21545ad99562a722bfc55b145914d603c82d2876b0ed4237c3bb06ed0ed61da83770126207455f43b586ee024c4674377806e0ed428c83770da611bc3778a3b0f1911be01b83b51f3a042c0498433a1362d4a1dac377006e168c0858093156e16ac4ee82d9076a062c5208595047e14543588ff4876b0f6c1f0872914821abc3e34377806e042c0498ac307721d62112d02d1585024e37f8037044a024a18fc5650c110b961238257004d08962ad86d90df6089431f864d1f622c9417280b71f5e1f7c08a82ed078a23ea176c6ed051217bc232863685cb0f144394225964a3ec41d982e4821f0ecc4cf4093806e1b640498bb70b561ca41f083eb16162eb43779026812700dc3468fb10126158411288db0b5627742748a891896289c47040938db21bec7d8863f078a02dc46d88e1064227743768a36811b0fe41a283410c6900de01a810b006e309c5e58c3d09d230e460985ab06ee27743ce873b0ce6312c0c58b391f161bb41188632806f042c0498a55006e2b3411f884d186228bc0d8857f0f7206dc1d58b3109d21dac219808d05b2375c1da409786f21b8435b4093945e00dc085831f141a299c52685ab075a0ddc51586730cf629042d2873b0f3a043c53186eb143e062c44a83db07be0c847c5809710520fc46258231012618ec23782ec863f042c5178037063e2b7c60e83ab0f3a2d0c0c590d917fd0c7e0858a2f006e13a42d6831f0a6a2e345cf83770f3a277437686730316312c31982311f150c7e0858a2f006e16b427481b1063e062c0d0879d1586210c3fb823f1f7e1dac219808d05b20ed650980b8811b08fc1da8c8d1e7a0c0c32a80d9011a41ec3e1431f821600dc41483df06423e2c625831e8b5b0eb40db823f158514d63fb84b510490c7e2f183df05b2197c33983db07c208c400b84e90b4a024c18f83f105da16b42d587290dae1abc3e38ab70a6a3dc22d6cc191b8a2f8a29ac46f0c750c7e1ef82d907b61bf43fb81eb0b56073429a8085191a29fa183c6ef074d00de0858037186229545178c0b0afe02dc11a8321031612e44b9850118650bee28f85ef1ff1031e33b864b05f500de51780371f62042c0638c1d0bce2472063c10b0e0e13a441f8fb10daa210c4808c19078227845f180b71f5e0454041c51f0ebd00de0858037149a409450f4037821628bc01b8b43164e178c50586730cf61e7459f8b1d03161bac18f4037818e06c451e83db0172062c16c86e107d6130439480b70f3a020c2d785ad046a21046cc830706061dac0db868101b200dc8314a3d87c202dc190818b03420fe41a283410f3a1e4c60c863508d62f8a517c10b145e2f1251dc9dd146f312c1eb83a8945f2f545dd8bb113ba13a416c8c4b17a220c4513c6730f41280e5018a1587762b12501c0351f6227961e2890292770ecc1dd8a7692370eec55049079bea2b3247bc64905f5233e1dd8d96919b01e424348b799e22b7a412ce5b15351fde6f38ac28f1710bc0db8a030a650c7e36a878d07be1b2c625863285f71ee434d82fb1061031e1d880c6843b087418f878a8d1b0ecc1e28fb11165164611f8a408aff30c46058a55096a2e522bac55f11d50b961e288b6844b158446c416d878a22ca085c2e5006a042c601816d165208945de810b05ca00d437f8ac50dd20ee47d5857f12050896172803502161ba428b8225158a16441dc8fab0aea240a2c8c10b05ca00d45f242258dd216420b6c10b05ca00d40b68f9f0762240a0b6c3ab1589042e172810b14a205b4564823f104a2e441d58b2d044a2f042d1868d19b640d421485df0bfd089660383ab165a1ba428b842f044a14b43fb8c2e904b0b940858a5102da2b2438385a5119a30bc1128bc107ca1a36172810b17d10896603823f0a2e0eac5968c971e7a30a416c83df031616545f483b9076e16a4483868d13c905b608582e51f3e241c4128b91180e05b45e0822517d105b628b842f0f3e05b429848258dfe042c17287070b4a23346038c2f14a23e7c4838bc10a2e20947d7810902e614ba3d0c46b0c691a362ba8f5b1ef1042e381810a8b233ebc3468faa89a7192c3dc410b8b220b9408587a10dd22f6451c8aad16fe08fc82d81b717d6134c5d347a185ca042c55683ab16251646172810b0b4a16446ee87a09053008485047a18e0e233451c891b119e41122c8c59105ca28e22c8c93b05ca042c2d289e70e0e2334414891b142a16440c588f68b231b3c3d083df0dca0b642c84a15a0d22ae249dc10b05ca2ab41dc88ea91ef12e4467c973047e361453a410b8dfe24ec17280351472042c5ec86e9016e3ebc02683a70336034c144872d1a4a24a4249904d1725042e1728f9f1276042c1d88b12821723dc46e810b119d24ee38385a5119a0b9450a893b142e36145294a15a0ae293c1f88a1387de206a49dc2e50b4a1c1c4668beb016e08d44b9904492372cbc1d58aca90533fa454f47f78ab23eb23fac3b11145164669288308a6b16447d245058cf23b52229c5a90e510b9638180350a0a0b945ed8b81075a2fc2172c2e50a0a1fd438188290b560eb439d8b190e6a2ff21dac23f069a0c0a172c7f505ca21141da42e585ca1fd42828a3708a61fdc5f0872d17be246c5d285a32072) (ReplayFast.packedGroup 6 0x26c0ab806c957f1c1c3054ab98dd63462552c66503fd2a461f383d2881b049c109427d881a1964311827c85e70ccc179497b80a2063a1b6c0cb21f10bf67e3833706d9055e0ab897b05fa022a4bec22905e912660108498895712ac00241db8da225f4368897303b5238e3948fa511c529de093818494cb148c0818fae94ab0c1c7de8a538682065a528c3450d25293629081068127024c5f14a4b87ce2d32524c1210346041a517ca2f1ec5291e32c827c94870fac85f4a3f956e28f61db89d694770eec6da4a3787ce2d42519c3e70f2528be08f8fae945b07fc2f585ed01f2289e08f8026942707cc7ff438f80960e3a505c343032d280e392872b0dbe0f9c5b749dd8776406a4e5cd23174d26b65b9867b16dd26060e0817e92e71bbc68c48f98e4e23e4392490b8b463d2c01381210325182e2cf860a91ff31cc5b085b891f336641f38ae90b562b9a478c72b0efa30642d58c2c91d7049c07c48e587ce3562471c6df167d232e1fe83ff1d65225e46588ea90d316ac4e5485591ca2884855484394420f0c434484190820ebc1d8887e9083230c1e089aa90530f141d983c310d520864e483b71551200e1f583e715e10a9615282c3057e0ab471c45af82061b32246c6d90b5d0f662d2848c84170f9c67140918416034404883d88f1b16dc2ab478b89ea424c6f2471f95c20d5c4ca44f587762602265c013003e01740308457090d11865d6855f11e1042e401810b07761182085c8e308c2208408584cb09ea33d456e44f5806a167c2f184f50c12056455a84290c9217ea27ac5e310521b4c01a859f0e0e04cc27a85190dde044c532842918aa17ec282c63f0c922b6227accf51569132e230882119ea355a262c6f3078a225a244c2d90911118601a850b11c6208408586d3006a167c38384c5099620a427a87c10a321bbc4d6813302261e34532838d207a17cc0d084610d121e3c05c83ef006e12a438f8a6715be311c621823f0a091c7e42188ff108208fc526905b14d113d62628bff021613d4262882111c600d42cf88ff0b221c7c7fd81588e3f208426284f5021623fc2c8867111c61b4c01a859f025204cc38f878b031623e47fd81128f17167c42a471f8e0e175401a44f58216238c01a859f0e3e00d42cf810b0996238c48581a1038613d43c58fba92170f7c625890a8f17146c29c861a89eb1c4427a878a92170e9c3628fba91ff2b84561905b1535132e085882111c6131426584330252060a265c035041210ca262c0350e5e238c7d380350b3e1c1c6d286710216132c2628cda899700d4085872f0b3e1c1c6d288e30ce21b4c265878b034213d247ccbff0a2a0ee44808f5711ad23de36f8bfa91cb288445648e3821615dc01a44898912198a46dc0c1017e0fe2265c0350b3e1c1c37e82030995213611f823d12fd1e2e2cf878b037e1772421cecd1da6196476a4841945608fc54d44c989fa1322410c6ff02151e2e2628158876b145c5f0410b9006042a1bbc33707f1042e0858035076a1e2c1dd8ac109fe0dda3c5ccf502151c7637686328b830eec55343b5821617041da467f85ca02da2e0ccf51f623cbc1e288fe876b0ed47d883c511c50ed61da8cf514650ed67d883b5078a2392265c1cd0b3e132c38d410b8b82161433f88210e3a307428b810a8e3b17042c2867f104200d4285878b0e3a28ac1a48ba2907f19c438d478b949a2e340db823f0f162b0a410c5c10b0a19fc01a8bd516fa2eec82d850b17ad2076534823f15c1200e28580348cff15b401a45c18b0a17045d88be30e3a2e222e0c2e3006916be3708b1c875b1b941d644f589ea17022c2c4ff0069150639785851f2d141e37483ad8e5e19fa085cbd51c122e82049c517176100de28384f501a100d60498035006e042c5018c26806f00d40858093006e30f456886ff006a042c0498037187a2f246078b2515a100de2a08037012600d44018f9d103a16bc2b088f907ca0eb4468481d8dfe200e2a08037012600d4401881d0dde16bc2ad8bb50db216ac39489dd07c23d0a2d7c3bb0b5e2aea40ec3bb2031200e7d887cf8f9e156c2b088de8f9f10ac1e285ab11f1150601b8093006a15043e3c3bb155d150637f85408b1b15844764541806e024c01a84b5205e10aa25acef7175100de049810b006a00dc369884f0e0e20a460985ab075a2e645fa84e90e76146461c8541167110c609487ce812712d42188093021616343e38f9d0772242a3f0c6eb0d9a1f7e2f78c508f8f042c0498bec8f8717c414186368b1b00dc25ac3bb0863163404984b508620f144518f9d155915062a08e070d03408c013458d8dfe12d604984b5159210c41e2858c896b024c3408a05153e10c455c84b5076a2a4c2808aca8eb30a0429a46818d0210c404988290e0e02dc7d8823507861d643dc87c30ab21b5431f87df0abe2dc43e389048fbf1b544108bbf0f8f0bec17247c38aea2e9a3acc9bf0e73157c43a468188621b6404980b71f5e3ec437d87390c7e0f141d987e1120a21d445c82ed022916b6214901088df10fc07f44318126042c56686ff006d024e2378092876b19dc47b4377954e1c7454c409386ee024c3408561076a10c45598f9d11510ed61bb86810ac215641da8093021616b42d187591f3a146408983e5085212c444d4759900635c4413842909622a3a2d6c3770d02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x86627d8510828b1ae436786d51c7900461b3836906b23e9c1b0801081eb2fec32689d08023053c36a86d118fa006c01086bd0d721afc351847b0902142c27d8501090a18c4068819703a6154c0088ddf1abe35fc3bc82a313a1004635c86bf0aa61af431886d50da231f407a86cf0da600446b78d690ef23564371842f1705004635e86b90c6200f43288fcd1c1633f46f48d910722015c0a284090432188c7c18555002119462fc86510ef31de430b861d1bd91de66ca86151b05194636886cf0da627ac6ac82a31b150d661b380151f4e053c36a86d118fa03d401180210da60d8434a8c571f9a0e4462686a318ee31ec81c8c5303ae05143bc897704f6142c280845718d217e4328819718b6185c15183588ca331dc36886bd0d721844318865108f211ac6388ef71f5940e67e6801b0d7240b627d8ecb8eee0e92764c3a50f15380e25f8e028697009400c834a9c731b3c71c4e3d874e1e2a71cc6d5144138c671c8ecb058638c271cc2b7057238f2719c3df03de02e2407c1f103550a76407829c92470f9c1f58ae8901f07f40fc8922853b21d40fd885882d30a744078ec902d20a744078ec91c65203e14e82b505760a8c71c4169855238c20b3c16902ce203a814c473031d379e2238de6a0471994224816a9b4b022408881bc836706cc6d2501b889241fa80cc59b0aee183a808c6f310853d863378f60a01b0f9c393500185120b52764c2af05820aec7644fff8cd21a9a7fdc11d0ad206125aec5a1089e2d742e84d0186320c6c6808dea99d70bac05c44558cda11546754ff98632039404e4ff584a20c527f6c42f12a53efe7df8aa89fd70f141dd88a49fd301441354fe58da21b542828acf0c862b4a7f0c22717c528f61dd8a3c9f7f10bc54d4cab8daa3efc6558d170ab628f2655c6cf0da61b546558a9c9fbb119c2a94fcd8d9e1b543c54cab99562ab27dfc6cf0da61b544de8bb1077a2a727d6c6d10da61b544de8ba9047a2a727d3c6cf0daa210a7cfcd2b15b53d2607384c70b9d34ee2398dde92970ecc4a54d2b8bc217ea13ecd3b1a9a34bc695827d1a7d207e2ac86cf0da603447a4881f10653e6635c86bf03da15427a4cf4909f603423b4c5b50ed13e065df856111c13dc62ad855f12093d6e01081e69e931ae435f80610aa53d0e1b1828505a91b8e36786d30dc62ec2799c55f11d93cbe1db8ad49dff142c6cb46e38da21b4c5d4864d137909d637182749db319d434c4ed58b5e009a769c3bb11453b3602380a29d0719b412f8ae49ce70954736c66d03fd39ae2d0844f0225359e4b98026854307c46b3429d85420a7471a42a19cd60a9c1508ece9cd73b2c1598ed89cb707740ea81e11d052a1e5048a8705be2b5a70cc1dd03aa386272bc7190399393e28c8b9299731c6418b40e18b4632e201fc03f01c1387e25584170009151e28c85469c2b1f042cd8563009e044a6fac6770cbd37be2788d8e9bcf19ac0b54de58b4603fa6ebc40307fe3bfa6e2c6c5074509de37587c319fe009a001c4db000501a6018840b095e09dc06a80689b6b0a241674db38b4205626d4c64912a536967278e6b036a39b26cbc9f31b2e27bc4fd863d13e927ce6d289f313da190c4f549f38c7e19244f94da58c8e19343278c369b2f365c61f86451871365e320864b1889363e1a2868e82e7056c0b781731c3d31ae0ec8e7294af15dc63543d386fa0f4a0b3c16703ee05a452b407f810201fc72b4d89808609ac1328d718cda063a19dd071061a08ca116c22d067607d209fc041027d03a607482129ab330845e3855b1871139e273841d006521760fe81fb10b9355e1a181949a9f0ecc1dd8a6c9a8f04bc07c4d258e2207fa691c0271a3b046c7d74d1988ee0b4267fc5ef08da18da1eac3d514a933e63248cf58df61aac2fe4cf1825e15f40a94cdb8cca09648038f6d03fe03e420d804f0236009a66ac127213d1d7e36a875e99733d2c0894ca58a42154a646c0af059d314659f83ab15b530be174803498570b1c11381f498370cec0684c19889219b44954c1781aa00ac1c547fd982a1ff402f83a70756203260acc15182e1ba4373880d07561ff260bc80910661bbc67f4c158776329437787fc8863168c2184c0b889210da604c14103091eee37787ba980f178431f85fc980b0b6418a4c03813a0c6a5fec6ed0f752fa6224892a97c718b4505435d83ee0d721ecc09907b12f863368d3c8ba319ac2e84bdf8cda40022a0c6e90a8102ce6f780b31f0e00123b8c0250ee103f603f80fc957f2afc01a4bdb86ce094416b4bd9831e401c41c4bd3878a22fa5e4c57918d52f1612880b6978704342974bbb80f215cc0c24bb997720efc1e38984977322741de886e976f16ac7d24bb5819603343474bb3858e0e9a5d6c6c5020d0386070809e888717ac221818e9197232c77e84031d712e966bd8d5c886713142194b938dde154a5c8d00d00092e3e1d082c503fe2e2e36183a4970f15bc57148f78db223da5c0c62b0d992dfe1f388ae96f707cc1fb4b798dda18da524cf4b1492009a5bbc68705ed2dc60f481ae96bf407c5f14b538bda2a925a6c02703460f6a591c51f084d2c863778cf8963f068c57bc119020d215618c831b06c20bda421c8550776210a57ac3db03d61bf2573ce1515352b4613283d5844e0c1a181c2df07a9055e16f830280db) (ReplayFast.packedGroup 6 0x15442a9846703e61442025c40905b5003602584790d46012c00680030d7a1ae41b383610c621e640ca8fa7074a017c36886b90d7e052c2a4848508fe31dc62b8c69057217e44e7404b801a017c0fb86d10d7a1ae436786d50d7e0d9c1b0804b1f4e1a8c2408183008200bc23d850b0aa618c40ca83a50296345c0078e011bb235a46ff85f9205d012e0fb8367030e3e9a00ec4ef003900be36886d5044e09aa00ecbe30c5a0094019401b98ba30e2006c3670289000e008800d00060c341b383610daa1b3c3c586b9074a07ac00d8de32025006e0f581c107e9000e006806300221b3c36986d506ce210c001804b02fd000e1b386d50d9e1e2c1c88843029e000c15b800d061a00bc03182f90132006c2ac817f0212070c00e821b00aa340c66e806b01f5015615b802f0d9e1b4c032874d04e6090c12083bb137638444e4401d9a1a339c69780db0715006e1b386d50d9e210c0318186801f1b3c655400d8d9e1b541b38a210d9e1b541b388430cd2000c11a831900221b4c36a836706d20d8417c800f003600740a08013009e029406a82e7064610443a5800d0efe01540da8d4900d234da02acd1500d23482006c0d500fa0154351800d095e01a46fb8d491c16374426f81b5066207646f58d21052607c426e8e0480d31b4436786d500d1003603e8dc31bc234dc0ec8331036a0a4c68a84dd001a376a052c6d10d9e1b5464e8cad00d30aec2fc89ef00570eec4c6401d8e2e06c40e68323190e00741ff8c98803b07bc1eb83f6803705e400e81eb003606c41048323194e13ec40f401b8da61b540a080130035007635c86cf0daa3b2200dc1eb0ec613f4108400f8cd2000c11a831900aa00441b4836105f2003c63f86a300fa0354191841119ae06c43a5801b1976103c66984dd003a32dc0f0829306620cbc6648cc103d6017c2648210803b142c650401b836201f40da8cb70efe33240ec83310526137464d8cd2801f000c1b380630d721b3c36a878b070e0adc27d87eb1d9605fa001c3670036000c185834b0da21b4c00780510a02115a007c01b003a0d9c1b0800f00561a8c65884dd09b632a45b181488057003c0558367003a000c71c801b06160d2c17c82e7064612b40d884a30d46103c0158dfb09ba37ca015c4d7095e3782007c3670036000c185834b003a003c0158ca30a02128a015c6a319620c2c35e8cad19261ae41b086590056054464f86310c2a214410c402b996207ac0f68c990e4632a2007c3671c720be406a82e706ce006c001830b069601541b084ad001e324c64e86a3010200c46568cb109460cac651840b1f4e053c16e874b20160a4c16d81d302a2327a007c4ad06ce006c001830b0696007436786d506d20be42518069095e36743518de114421964195802b00fa015416e83230e9606c43cb82910526103c1708ddb001e16cc1934069805601f402a8da30d4637ec1958fa7029e0b74191874b03620a4c0e982a28007006c00e805506ce0da433482f90632322c03e80d500563e9c0a782dd05ce0c8c3a581b10d46000c2078d731abe35ac25784dd1aca137c67081e505260cc41978d5b1aa207ac02f87628097011c0a0401b80960c441868d55003a0d9c1b082f90d46000c6b9832b00360c4418680691aa9012e188830d1aaa00741b3836906c20be405486a31ae6012c00d806980c213840a88e0302921ddc0f48e331aca35ac6ad87671a0d006e6af86a31ae635bc35e86b91ac218c420482db00361eb402f819720d6052410b90ed1ad60f2439190131ab5012e36886d30096131c04e845709f6007c6c98fa6803b0d9c1b0801d01b6035469390df190d00a60278140803b015435e86b906ce0d8434a86a3000600746938d371a9a437c1858031190e0d2c697832b0052350c2808479094618c469f8799095e09f2014c6a31a9a0cac6438d370ab21a8c6a686d10da60be428084fb0946132c2888d3f03a6135c2578028803b000c35186bd0d720d9c1b0866905f20074319863100be1384288847900d2357c6ec90df044e125c0b88c9d009a0c8c0dc8ccc80d3074c02a803100d20c341888d551ae635a41958e0302e2359424e82dc80d300c403186cf0daa01a41138497009a0604421406983a635a418c8171045a0b741c8874b014a4124670401d80aa0d9c1b0801d00be1e640cb879b004a085c6aa86a31ae60cac04082f90a0213ec25185111aca074c32c84d70f05007600186a306ce006c034801d0026125a034c6a306ce000c00d830b06c2437c1a5805505f21a5428084fb094a14440e980691bbe382c6568df71b2200c425784d716b501a636785551bc236546588dfb055e01a425783590c7e26ea2aac55506b20abc6bf8c8f1aee361c195840b095e291a2aac0550ef2185c23c8d8b191e35dc6c3817108220cac24e43598d9e1b544fa808f8776263a00dc6d10da635bc6b98d511abe185c15789eb1386140421789b880071a8c36886bd0d721b541b383610a0211cc318801b032e3fa46b78d731ac2354419782af0005006e36886d3002e023a008c01b0daa0d9c35c86cf06d2210c3c58119074a0d641b386d50d9e210c0088063030e0d8401083670d721b54367878b074e065c35e86a308f218c2035cf830ea201aa1acc1eb0547142c108401b8d9e1b541b388430022018c35f801b020e07a40bf401b8036)) (q (ReplayFast.packedGroup 6 0xd3c3b9876f00761204794414b858e3f3c7068e0b0296089c5298c7519423eba651c4031e1532863768c630bd211740204c6b820631b2266c5391ef90bbe26685ce83c70eec56f41df923e0ee457041dd9e9a30020ebce191c46075c70b41d583aa07740eb81e31d49075617781d503be39ea177cc6b1ce1045e17781170745327e1cb8e9e808301740208ed4993b2c0c45a855f1639326e37e83f299331b347d781030299324e4d089ab0ab6266a63dc66d18f62f7c41c4c8f813219bc30d4c8b85020b4a643c57d05452ef62b98187177a01e4010852103322952642c191206131fe12a8367206e3d2418d4c7d88d6187a63dcc7b031d2ef60c181870082050244cc899177931ee292826102d5315e5ef8e1298a706441e94c3186460d04523492d9f1224b20a3c3e7028d306e1228253004d10b6377842d1f79303e28c873697b30f1444e4bbd95160ee44644ba7820e1f7a5d2c3bb1a092e0e6db8ae085330a645c183c512712e0e1dc829897033cbc4f748ab915621f41dc899291570edc1e088aa93070eec4c14b65985a3f6c6184a9587762a52412cd4f10492d8e2e7831296b711fc2398ae295bf0f144554add99d22b4a452c8a5131a0ee443b48a587820edc4524ad79fd62b5a512c3e714492b5e48983b915a92b461d98b149513047409680268c4b1b7c31241998dd60662137c1ed04dd042e2fa810a920f15f44834847826e211a164c33505910e6637583988297010c0a541e581e60792237c5a108dd01b6802806c8c3f15a472745558dd633fa27ec05f183511662b2861e86bb071427e407f837e155203ec07d00fd02ce28c8e1481171b0436386890c6e13bc7c38d8f0009000636386c10c621c2c384847b0c663fcc28084a70a1611ac2dc80ad0d522e440438459000202cc7fb808b0cb211e41ae80a694072a2450148e39f66238a42ac66910a92606080898080b3136c02c478d8dde1e32420c82910812b263368eae956702d413582291971038e07185ce8fef233c3fb4a7b81c62d9252fc04d1f51291e36283a692ef04cc09087de88e311c40c348f18b022b246cd897711e128868628c4e93d7168c094857d0c1d26e62ad85cc932300d44bcc66f1fbd1f4e36887d292ef1c0c559490d8e5a3212478c8f115bd241e096844b02a523c655983b314f61d1c7d948dd8bd21e54318834309e11db621d81128e5f04a40c444f189e21a3a2c0c5810e5e1db2454c3fd0d35226e12a8de68b0316043b6cadf0eda35f22c0c5811135153623586eb0a32153244dc76d11520f1456f83b11f2e1ba453d481f8dca3e5a3b6c50b15ba226c6718ab315ae1db453d83b3103d1db62a084dd0ed9226e2858add07c2358c2a08adf0786312444d899091b319bc6e448cd8ade153a44dcfd915ad132612484c8912311ac428c6eb100e13946b6481f8ada2b7a3a6c74d015e02e20ddc11103751fae1a987b48fab32cc1d583bb16891ed644889788f5b1eb4622867b188d1eb633b867918851e0e37585528eff348c0958fae8c4b179433d862486130224184477b8a1616223bcc1c9056d1d9e22384368ec319e40ec475f8b42044a3a8c37b071107861d283a7068207823a6c34103cd1d2e0f783f88e8f0f847de4731824e0622391c35915a11c6e15887b88e2f08d447546e39f5e02dc095819a8097016c02542ab843218ca14fc2ab053d1af600b802102751a2e098811f0fbd0b2616481968d030b7c65a465b885e14c2328c1031b4118b62cd812f0326146c28e82e501f118260c68a51017116fe3af86808b3b118c37785190da6112c23b80451ff60c1c11780268b2f04040d44575808e3a222aac10103d206a227ec0e309bf011c04e44dd85120c1a0ccc5730331135e5d2890685570ab4718429f9c620aac14f8e348097012c26d87468997008400a8268899314940b244af8ae62332256c6670e621672252cdaf181d0cfe098833e893b19a41298fe6892f2f648038525107242f2208c42f0bf5102e2f487d488131ab429743998bde11b43184359809a010c0c2434b88d61e5219fc25d01f10cbe197855f0ac22e9a198cf711f010af616382bc865f2fb42ae8bb0864f23d4193857511b90c9e2ad88d8864b0ef445543238d8a0e92186c4930b2d076631e869882e7017c0ec406382e6018a173c5191cd50b862b4860885bb047c32d42b78daa1c6a151c4451b650a5e36186c50a890a4e2d1819308fe3792148c6ed07660a447d883c511710a4637686e5174909f60f985be84e7097409b80f884871c4c3888399099d086636183a2842f19b412a8ae483a7037c0e941f187d62dfa0f2c3390d460dca0f0c22f032d0766113814c83a70c9482c41b9867e18d20cac6290c5e1b320bcc627170105c63bd87b5052d05361c6876082970b1c0cd4145816e3ebc09fc04d027503561e2890c801b00341dc83c5153502ae39386d911e102a62af85611779029633483671fe901ae2b987c880d30fac1f38aea80cb0fac0a6401180220652031c0551c56057c740405582ea297a008c68b05ad003e31f86fa801b235c1dd889a80071ae41b38fcd074e003c001800d18a60d9c7e686b900be40b2007c6cf0daa0d9c3c5848506ce1b543678843001e1ae40c183a500ba07ac10c400f80ba003400886b90d9e1b4c36a86bf06ce04fc0bb817b0a16350c3c583a5001e) (q (ReplayFast.packedGroup 6 0x101e2af8bc2873f19bc04c8318872b08d416f8f3c86e304047d7434f877623c218ec11b05b7003c33f42c9801e1322163cb7103a1085621f875e83a70f5c0d541b1801e04c451340c5851a1c7205ec15f1c950186710816f1d09017e0af815b1c5d017633d8830803f3c9c772861d1e31004e04c866f0635003e00f81d307660eec00787f900263ec43f44013801e074c1d9801f07761fe4009857d025e40ea009c1d303620f0c1d9800f0fda0eec3fc801f018a02f402e8061030e084436a805f00ba004c1694061801e074c1d9801f0ae62032007c1d30786007c02f8a4700c208542ac87fd17fa02dc36c800e842b017c1d3801f207601740c386b9058e3ec409780b700260852163c01f00be291c3fe806180c207562b98b9283a7074c41981d300be075440483ab182a0e9c40941d5803e15cc81d82c700c214ac093840e81931ffc39f401f83a60324030805f00ba07541d083e1003e0f141e083b90fe620243dd80b70daa2ff411a825910a6213c7d785e119c6215c16a85ff0852121c3bd853b0869007e0e981d50fce0f0c1dd87d70fb202dc5fe823504b21f9460387e280270324030805d003e004c24384ff0baa181422b42c780ba15cc0c3400f8fde20b412c800f105507560ea83b3078a1f6a0eac81307621f9a0e9ca4f0e0620340e983b10fb9074e0e980c5017a01742c38a7708e1074e38187fc83970e541c98e8c834f327c771419d8bc218f42fd4171820a072a07ec4490af63e5c38887130e0103ee36186c50af6151207bc6d30b5e14e452f40d98bda089c0ff40d78afe28e203ecb5f00b70eec0254057a1b60c52025c805155901063358ae4807705c4824402f858e089c017819700ba010c655804b090206745298b8b1b12046c0138c310f360b2423d84270076425c25e84bf062e066a01dc47b073e089c163802f14a601040258371195612040ce8b8b1b12046c0cb80cb194e049c0d3805d0086009c20382c9063a0e44505879b090a0d3c0a7849100fa03dc01d805700b6100c76086f9057e05f202dcf0107fe3ada02bc1d50f5a12ac02d80570df23aca02dc6f91e05015e02b84db05b618543d8905300b63e0c0e980d701f6396201dc481058e01040258371090a32ac0a7834f005e089c1648a53141606740cb831d1716362408d80cb194e049c0d3839f01ee036401d40f784be365c07b80d99bae3ad475f8ea91cc2036426d80fc805f012c6558481058e089c021805d1952046c093802f033612ec33487a50196009c61584650dda1dbc69986a316ee14043a747a580860b1c017819b097619a40258227090232a4655812700ea13ec28084fd16961d3e2488316897732ac11382c7090232a425d8043005e012c08d8485069e08d402e8cbb07c21bb465887df004e119431886730e4e1b645fa86ab18021ecc4eb46c189ca363a25dc043058e32ac113848500ba12ea017c227058e32ac242804300ba00bc25dccb1069e037a017c481044e0b1c0258cab06e224ac3858075008600bc65d84bb17c6328225dc92b0e321c448018d5318c613942898def0e9d12ae3f587b5069a27da040c6ef0aa62b8c364817a8097089c163808100960672193c34d06ae29a215bc5770b36056207fcf4b01fd05ee5908d6682870cbc19340df81be0ecc1d789d681bf26741e18b1c8103120416382271f5e32a2020ccab058e089c1cf8041059206745298a0b13ce037c1b8817b01023a1c2018e94810302043d686f91195037e1638041033a089c025ca530902012a040ce851d3e1004749404b97163ebc6c4404189020b1c1138ca900820dc47d7404180ba010c1138cab058e12046548ccd197607d418e80cf019608b405c827919921e94308839f00ea01047a780df0236049c0a1834f0fbe009c0ea8631080e109c36082b709fe15d4255804b01023a1a025c07d0976012c02d8e90897739d472a81b51241037e65587a50305012e06f84011d3e3a6474b804b1d1d02067428e771cfe39f4025c081009512ae2558e7901b23942255c0df01ae394a02dc05b09b6415215bc5130e6612ec25e82b6808332ac11382c7199a32ec02181f5019e1e94017862f0c5211942558041030533366648227058e12046548cab008601747e7876f08ca348a664c39f19830d0c65bc4e50d1d1e9611382c7090232a4655817b1f5d0e7e2408cab00ea11ec27d8501058e089c021805d0f4a32a4801819b196e0d047e7839f1f5e3ec42ba8cc10d461dba660c669044e0c5c3b780d11a662dda65bc227058e1e9465d827903ea0d0c65b4cbb8dda0e9265bc4810f4a400c23d8043058e066c3348227195232ac280805d0ede08b418b8fb109211e962408cab0a020b1c1138043059206743cd8a53196e3ec45c58491086e1e940cd4cb79716362265aca8902a532ce86d83169963066428f8d74995b32b459c83c3134532b61d983af13dd248649083af07862532490c9210766249a655c043058e4212654c04304d617a46c44ba78d962e9a653c227058e31d6529879b01710fd60f583f490b3156c4e6477383d608423b7c6ed044e318c318826b0bde1dfa1a7c21f13ce067215ec3c310b105f64fd835312fd05c626d81708297040c08d90c104d500ee0a5803a81ef3b1c1ff8f2680773c9c01d83ff1d8d00ee63a8381058e0af41b88ea3029e05f47378f3901ee) (ReplayFast.packedGroup 6 0x148c5fe81eb0afa1bb40c3818308f601bc08e87d90c612ff62be89f30dda0a3c19b8633129e2ff23f5c50b0b710aae13e8bc3022a1ebc3c187eb055521560c88f568fd714047c680050fd63b8414686270f9a15f4037844b090d1fae00e8ee085572f0c08a87af04fa0aac05f8ee1051a15f43768c070c621b2c2f78bfd0526241c3f487e1129e0bbc13587d90fd60db40d28854980f2f0c13e8ee1051a15f4232847b0fc20612155c9f3051e0aaa3edc43b084d0a4e36587db05252e4e65f847302a51f3636984bf0eb91e0e23585190aca1e0a155c6ed0555148e1f086d90f9909f613e85230db232ec1f08c7917261f3414686ed180e18c25c9c28d08ca1dfa4f9c4fb13e5148e3d7827d11fe27720cac4650a46065247fc6ed08d629dc5c9427d822a13ec13e828f18221bb408a850f01a207cc1d2427d9822303c47f827d074123fe08a846b0c6a1a1c47f89f298232f0c08a850f0a02303c3798c110b12050c3d786ed186e31e41468c55003a30ac62b8c251836009a62bc6d50d9a3ebc85780a6984b00646124c558daa304408a86ed000218c43668a6588ca2992612c419184930de5e181150a1e140460786f3182216243d786ed0be217bc1d3862918563ebc0d88144985700540168c258f7a121a60ac3ef07e20342608cc1108d62f0c60a8627051a1b5431086c902f6344460dcf55028930462358c1116f130562358d6d18231b2c310470180321c02607c50b0229301e2f7877e949304dc524443f8b4211440c98113087e1f82228c5a10a3612fc3f0845102b12ff62f886cb0bde1f840c94be3836207425e1c7af20212dc636586290aad28b60d88fae840b08140c3494f8e321c4c3544685929e1a143438b7111fe03441b58a2c91ff16dc47f4b71949e1b2c235862094732a742af889e8d0b1a14234863493e7143c068450583e6034208ac6f316e2365c4f985050229245e2b2851900f2187c7ce85471ff6241c0c3846708c6009c3fe867f05020b52282c6490c7e0eec2828fe5122e15cc03c8a2f14be28e45dbc46301012dc64f98115176e29dc326864916e224425dbc1150c9a19245b8891113e62e9e23586ef172715cc2958ae30c6231cc7de4b718d8227ca397c2090e5d06b608081ac922f0f1448b49f3822a18fc3248bf9022a193432487af13a92496079837292230f1443e41158de604544f989251222365c4f18b4d8ad601e40c3820509920a1418349c18ad601e41048186922324944f981150ad629dc4888b2113812496321892501aa27cc08a86f3124a15ac6cb86430dde01e437c8a27014e1b545178a5f147211740404925822a27cc53b864f0ad62494590c46b15c6293a53bc19908d61b2c2958b790b6e0a3c2644a5f80f228e45178a5f004d27ce4f98bf294bf046c3e84a498246009a4f9c64313e62fba516c077200127ce32787af139d27b61e288ec860b06d418245bf8dda0cdc19c82aa885708242c187c8822b04542df842b1f62278e1e2891093830f1c4f64961851a2de22dfca5f022b10ac2df81150c9e3ec4492c3c510ed045621585bf1f62190c7d780b7022a0bb406a46c18512293c4a786c1043116fe3798b210c861ebc513442b8856309432789e30c861ebc610442b8df216fc524842a8b7f193c32185bf124a1ebc4b045bf945a29dc4f98b4d016e3ebc02686d50df2193c38383c510ee3e6c08d89c10b7e145441e4b4d8de62c861dd874894ef29dc569cbc51f5e042405b8ccf064129de3218a271fb20f847f5807920020d1c8154a2d8df229dc3278ad3145a33444f14ad38f5e2b4a544c6ed0c662a245bc4ad394ee190c37c8c2119a2258253bcb6714ee0f0c4f64a8988d21a3a53bc7af187630dc2f2867b14ee2f1452f4a7798761e8c52d4a5f87762b4a527c289219d29262d58c1094730a0412382d2945f095c3c243299f5e0ca405b4a2d92ca193c4924a2787762b3a4bbc7190225254628f87d692170c847d78857820204ea429c4bf04291a6633b869887db0fb45db462d8af218b2427c11b01f1158e2b18c0e907319a41b38314906702642d281cc905b0b7c418482b8e6618e240dc2090305204e28c87d6901b10a4300480986be0d9406847fd81823dba3fcc5a303261474163c2c7039d039618a831901ca0dd23f9c281004d1fbe140826c81ef022472e400f801e03da07fc00f01fd1fb60078cde8103003c04047eb801e2e9a0bdc00f02f51fa60078cb48fcf003c52f47e5801e32623f1c00f18351f860078a888fbf003c63d47dd801e315a3edc00f12ed1dfe007877e86d7003c1b5459d801e1672316c00f0c59194600786508fb3003c3ef47d7801e1f82345c00f0d1516fe00785be829b003c0a64525801e1492070c00f01c109de00782768f77003c66d47b5801e348a24bc00f092d1ece0078b4c8f63003c6c947a5801e28b23bdc00f14911dde0078a2e83b7003c0ed4775801e242a01bc00f006d024600780908ee3003c40d42e5801e0b923b7c00f18a91d8e00788388e9f003c4a8471d801e37aa380c00f0ee119fe00787748c0b003c3b1457f801e1dda288c00f0a21126e007849a8293003c0a44115801e04521f1c00f07c50ca600783288a73003c7b144db801e3d92068c00f01a113260078f50804f003c01344bf801e3d2a25ec00f1e9d12ee35586fa895710bc62786ab0bf5)))) (q (q (ReplayFast.packedGroup 6 0x191c1dd8ad8864b193c1e383248947379c0b285ed032e11a606080cf0a250dc6479864f10e10af642c89bc82ab1e54319846901db363c1d140e7803a17a402c837101ce19b46a990290a261d6c63140e7803a0dc42f480590de6354c15e870b0e32144c060875b01e203b40738a8918c60314235846508f211cc0b284a3202214e41318be30f9a0552251c77f21fe06221b8c4e109ca318a15ec5e90dda40a40cfcc630f2a1394147868e80df0eec5ec40598a16016202dc7e11791016602d801d00b2199424b802319b2112400a9007097e302c36183a5017a128c2be86d907c23db40378728817b15944b9855080b70074332805900b634f41b3825509020b5a03ec3ef13e5016e02c801d0cca401c24b802300b628b4284801d0cca016424b80230de6140402d85b900fa0dc42c484a30286005414d839100de120405e8f43033e27ca05ecea10d4a120405e82bc8a13016c00e8059006a199424b8fbd085a14845bd862108f23de21b8c05b003a0164332849700f204647a1817f040227ca02dc6f9003a016426c805b06e201f400e866500b2125c01186f30b120a64251842907762f64299810d113d128e332818f206e0f343618bb286e3007402c84d9003a199402c849700b604f4290810706e2069421689f286e33ef42169020857b399c7258ea1182e3ab202dc01d00b2199424b807d0f760af403c802300b60f340c28187085204240fb86f90b9a14cc5df89cb1fb62f0202dc01d0cca016436c87bb08fe063c5c583e100b50af63778bbd0a42103c2a4405b80b61ca203ec01d0cca016437685e9051240a43ca4059803a01f402c8a5f1815016600e89570cca2b3c131824f13ca008c3bb801d12ae19945678263049e279412f805906e20c8202cc957003a2b3c12f897d04c61bcc280807d13da14242c48665049e279401182bd14be10dc33284fb094640a4240820f00c61e647d082fd14a62344528889700b12b3e00e807d0cca07fc52fc66511a527b633289ed04c6093c4698437087a1ed24f6c8d303fd27963b18525031d1ce60d187de857b0cc43238739057a158443747398ab61ce246fc4490afa237a284c07d0a1200724b9c1f30b791426332850892b315cc7ee4957803a01f4332850913b923460f781aa857b2efc32389be8367120423f818480fb0074332892b21a210f44ab87770dda1bcc00e85010cca24ac8688957087a14e4741807d121e13ec66c883711a216240aac143041e17a437686d1014e43042d7810502aa06cc15e48d188d623446318d1118e6387a4abd01100fb0074332892b087a434403e8d1d0a71245e08c8180921f11dc017879491ff0e9c01788fb814e16bc0c2407d91fe1bb41d283e10de61b6403e872891c337e418b48df8886063c36585ed0fd11e6605b820f07421e6446548d38d86234a02ccead1e563cc47758f071df63cdc72d805891a70e9c1d280d914a50b9e2b482e68a13295406c830689ef142427b80d0819b030c066821091a317a437686d112e6231e0b983a6911b3e542d748619e662ea23e8c85f11a2022444641158fa22eaa00ec1150a1600723e8c55f11dd0d56017848681471584477402b9f2a25ca00ec355014627b400e83550da6028c01585650776360405b8faf04ae091c0918bb7004d1f3e2be87d086ab00ac00e891701463e6c3e3401d81460d5400e8be486ab028c00e89ed0146007425a801d0776028c1aa8fb1155d0d560518cd112ad0076051802b022a00743e7835513c91f3e43080a30f9d223e5e2803490c300740158355022909f6481855b11bd007600e80a304fa0f1446383e70f26243a13ec02b022a01e47a1808e803b2184051801d04fa0352430c0a3003a30845e383bb159e2c94606427d9f36289a051c27d0c7e00743de827d0c7e00ac00e88e10df2028a07bc43b0ee9028e1e288ef0aca0f9446983bb114e02dc5e286ff04ae223c1078861014607ec07b48e1878a23841dd88a7164a23ea303c3e10c0d1ef61e289048aeb0eec80e427d822a0074015827d06aa18fc5f3827d022a00ac1aa85751f621ef23f5c57d025206123dec63f003a189a2bac27d022a00ac1aa85748c4f0eec5584575805618fc00e895907762b4c558435580f23d0c3778d3313e509f637c83bb0056045403c8f43011e18fc00e827d1f622ac213ec63f003a09f45f342ab825e297c21d835484fb18fc00e8cd112b1023e03c8573030e404c7de402b803a023c01580b707aa0aaa047c01d005602dc1ea827c8057023c51386470055023e31f864d011d15361e2887884d3009400c82688a6f137c18d4523931e0efc43c42ab939e191c5f7427d8de618fc07a406f912e0efc025401d84fa01bc7cd827d022a00743c187ea803b01bc13e87af0dda045415585010a1e2f0c09b8123026a15d43de87d90c4e14dc2a684870a4600741d345378da611e429b86310d9a1a8c0364627826e048c3ec843b08e6258452442ab822a0aac27d850100de09f436986ed094e001431386cd0a362f0c524828d074d2f0e7d7806e8c4f1bb431383a8855701bc13e86ed05560a345fe847917852ff608a86ed04fa01bc155828d0f5e148c5e1c6310bde2e4e5248fae8a471bb4155828f13e60a34000846508e618a452487cd02b209cc1b6894e855718cc31a86cb0be217bc5248b9280df04545e1827d0556) (q (ReplayFast.packedGroup 6 0x1a1c14390a505c90c1647086f911aa19f400e88d107e60f141d9830507fa100c45788dd106d22be10788af117e220c16f8eb0906f20bc11a8501106d238600e867d11aa0d8c3a583470df20c1246ec079025e15f40c243058766237420281fb15d22cb450b830305be0c1246eccd112451d2e05b84d10e960c82268c0b709a202e246ac01d0de62484285801d0de61be4656864d076633444d048d192fa02da439c01d10e6290a449c0b71f5e132c09f48738c9a01a2431c01d132e19345754837803a218c5088af31616022476186d9106e1c9a431c01d0df21bd44318873166a21e62178e090d6217fa439c1b714321c9c04488371d85218e2e68af88cfb0eec00e8cc507760ecc00e86f90cfa142c6ae467d83f619f4539484786b209b241bc6590965204e21784b68fcb0eec4fe434b8dd60d2a3eec01d143219344b7479f803a2c1c326899a8f33007459a864d134d1e561d98afc8ebb0ecc4d246478cd231fa2c0c8e1062915266468ac88a47147429c450987662872254c6f30fa9128e12c88ea88831b4c40942e18fc20b8220fc01d09890d961d98364811b02e419081ef01190fd61dd8a70878f1e7c4674365878a22ea0e8c01d09e900fe01f81d08187030c1b942659c5a0b420cbc33905a903b62209096818b0d9403982d6811f1e6c0cb40598b5e04ea024c049009a074200ec01d00b2031404783bb08920efc13280ed078e190c55840e78892039a1e3c01d018a023c22483bf04ca0164076832503c50efe12c8ace86e312fc08940e78aee174c0b5851b0a3a039a192c44900f215f41e685eb0a363e42132c6ef0a3211242e980bd0749023e00e80c509b20eec13283250c86023c558432580b2007406283bb011e136455a40eda1021bb4144879509de03b2132c0c500b20074376828921021e542778d8f1fb20312047c01d018a055404783bb04ca190c1e284d9114d099600e8059018a0eec132815509b2160456c84ff038e3bb2132c01d018a023c02c815504ca09641dd8adf0c864072132c01d018a05541328643064a02dc6f388f1158e2a5c8438abc864b0074062815504ca190c04783310db20efc48289150b9a19dc38284010d39099605b8059003a379c062815507762b6454c88f113122b020e3ca9911e2124c560416785020c1a047c0c50dde0074047825b049201e45dd8573030e19442a4842d0291023e06286ef00b2007436886f3169a01e45dd8573105e0b4c0c38733050a176c077808f0cda372469981c7042105562f48a4e81cf096c1248026818b007407380c502ce055422485770ba605ac14b851b079a00bc1d34155803a016406285e9064a1c2c0aa884704ca1f320aac01d00b2031407383250cda406422490d721fe0552192cbe90039067e25f805a82cf166c80d801c818b01640b380c5016e0f541e189ec82cf03140738059003a059c38590c1064a0554532828f18c613e4347416780b2007407380c515ca098c12789e5064a067c1e3864f06e217a40c7843d0dda243c6a98e8302ce1ddc41b84a907ea00145c8806c87eb093c2f486ed0da21f921e3c01d00b2039c0628ae5064a17a40c7843d1aa610a40cf8e8307ea08d415f83c70eee224c46a830910c50fd64ef89c706e21e7a0cfc01d0dda031402c80b7049e098c1fa870b21821ed420f819e87eb031400e85e9016e098c12786ed01ce063c2c189e5121e046c0c243258dda11ac631879509f241ca062c3c301890a9638289f70e4d031602c80c50945099614681558bd21bb40aa40c5a0220a9400e83250cda17a402c83f5018a09921fac2a501ce160c1ac4371937a157c1b84325864a40420b3c42902ce11fc0534167803a17a437686d10b5e059c437879f10e50c9615280e70b0600742f486ed0da20c943ee86f911fd0c9649580510dda099406c84730f290a96152801d21ae10a4572870b0bd239b437680e700b21b443ae8515018a1d8c1d38105051e3e2c19183f50ab2404c19243f58a5a2ee2192cae50e321c4486b85dd08e62372152c01d00b22b9438585e91cda435c37686d10eba03143b183a70b5e04146638c310646312c1fa40c58dda0a340628a89068a0e8a073c32501ce0164284864f0c8e0a94017830717f1142602c80e7064a0a940178a5e89470eec3cc4325816e01640738325094614244f64325864a148a3ccc98f0c86264a251c4a3054a11dc7de852b07c216a437a8728894700740b286c30d8e1b2c07384a282d705940b586cb12ed0a96468801d054a01640738449159e097c1278263097e33c43cc86ff046a21e43278647057e259c5308309173921e602c80e7078a21e2567c16501f229462f585ed149125ce33687dc91a3234400e80e7054a4044224857d11a61c8c7e283cc91a3007407382a50892059443ec6c30d8e1b2c251c6d103c10a9602c84a312e62344528801d04be0dbc152487990f2190c43e4a5f860e27b2528c0e712e60f5402c89ec8a472944321852294a3264c1df887c91a719b4469818e93db275432189d092e702dc46849578ec605aa468c4a310b30c1c4ee4197832e0cd418a44a380b2039c00e84a3088e11a40cb8227094611fc42c80b72021216607380b710b21e6c5298341004206140c38029037e0fd242ccfbd13b9128e0738059003a128c11381970182033c28987998cd6234c84b45098c9e) (ReplayFast.packedGroup 6 0x1bcc42787d485271ed401082da84cb0a4c1d9834b00ae213c13284bd0c5a3ec40fa47a588721cc2024c049026203e21a5c057003a14220fac147003a0d2c3d284d903e90d2e00e834b0de6212c3248cac9097015c425834b8696015c46888b300ae2344324801d15a12346375846b09f22e1c403431d863a3eba459c057003a20da439c109030920de1d98b1a8697051c00e883709b221cc0fac66103ea0d2a439c147106e1e9626c87a483eb0d0c0fa824f016d213e26c80571097007479f48378326192400e8ced0326192400e86f907663344594419380ae00744a58057003a20dc1d98192906f0ecc6688b2e8fb70bac119440b84b6102a3bdcbaf0abe23ca3b6c98b0ab6261237ac8730ab61584459464d9626156c581463f965e156c586453786a60c2226ac1650bd60f3225ec01d166e18fc59e4147828e0a4c1dd88f1003a0ecc1a489fc89531984660834a878f156c5564293803a015c254427d972e259425b8a5a84cb007459b864d13510746565855b154d064e00e81d10ab62cba0a3c01d09ea051c00e819317be09545f08f49090209941af8d3484cb32341894147803a13d402b8217028d074600e8b0d0c922c1a0c9c057028f007437987d50c9224ea02bc4bd03261bfc00e814700ae064c13e850104c9064e0c981d084e715943094193828e015c00e86b5106d015e0a384bd00ae064c05b824b04ba0f1c25f87b5087633c20d2c44b009a05620c9c1d100af140402b40ff897e02c409c8027087603fa058c57d0526064a02bc147034a02c425e801d0f3e06940a3850f097a015c1298df9048a12fc13942938afa1db43f042738a1e0d9c334884f0b02253c86d8635197e135202bc3670cd2015a0d2c1470a1e0d9c25e8669034a0944139831b0dfe02720d2c147097a069424e82930a6e0bac1228283046514de3bd84bf08ca10ec7d18426834b051c27d850f06ce12f4334801d0b02212c29b8253034a1d3c7d184c5097e15f40c1811d0fc21f6423287da834b094c25f81a50fc61f64232843b0d0f3e34213453786ce14da25ec501097902961b38251014a436c16744bd8d0e12f446886f48ef30f6c05c81a1185e0342058c66906ce094418d80a5115e436c23d863501f202c4350877891a3051c5e2868783a2051c00e86b50a1e1a1a35ac3670cd2085c12a86b48d0f1a1c41b48b9958a156c55046b5859e02bc18a46878d0e051c3348367003a015c11a88d08d0f13ec0a384bd11720d9c0688687050e0ba435a82cf08ca0f7c0d187e2917300740a384bd06ce068445c81eb11c238cc16c830f039a23544a748e1803a238403c84c491c3051c1b382d6917312f40d083da893b025424e44bd8a1e12f229bc6691c7509f62e2827c897b051c25e86470a6d09961b3866904ca029229bc4bd1172140429b405780ae0b3a132c0af04a2099229bc14706ce19a420f82510a6e03e246ac673127620c465e48b99172051c25e850100f22f6c11a801d11a31bcc49d8a6f1a9e06dc65e48b9828e12f41b3882e915f015c168484f86ce19a418d8317048a2dda425c017048a300a0d2c0b907b60ba40d280d0897b12f43d2c01d1e8112f61e381d1028e12f43ef825f109d12f60a3801d03a212f413e478584ba1e1225ec46b033212f412580b68eef14840d281068023004416a475d9f6213d21dfc6ad0dba1b6c85c8afd1c122cca13ec01d0eb9051e1df827d0cca051c42587a5049e2794011877690e722e42af8b0490c72f742d58be6886f1d8c21b41478a0200740a38813197a233c4c48d4e907b145c7af43bf877e051c41e4331866218fc05443bf84fa3ec41df47dd8c7e019213ec50b04f90efe0a3883684fb1f7413e88630cca11241df88df083d218e0a387dd04fa20dc46e883d803a0ecc1e289f0906f007441b47dd84fa1f7460584490d96007437984f519e221023eec01d028e1d76379875c84fb09f40a3801d0fba204c2748cbc906f24ec31f881387660eec53c47dd9f5e1d2c06585970df91d76656801d0c7e19343ae47bb9efe2a8a3cacb2b0ab62c2213ec6f904fa00740a387950fba0ecc3329007092e0074011801507760f143dd877d0cf623c43da88be8f772dfc1f387bb14d51f763ee83b319a2251a3cac501028e007436c87950c7e01a4393867b12c6334461147958f2a0ecc5998a1b1612204c4a347dd87662caa13ec147003a0ecc1e1875d14861e4c4d340a9815209f2148c48100d9051e0a382910dfe0a440a3801d03a21e7e26280790fd51e662b288108e6302dc1238a2c8deb3ec41e3c01d10510a462858290860b01e439842918df20c14148900321a210a412c86f3003a0f1c53742918f3e051c01a86f50f320c1400e80b7048e28b42f78465052219cc2e6c8e50e4d0a4601a83f30de618c431a829104f23ec42e6858903ee232a3cfc1470f3211ac18286eb0f861e7c33980350dea007447c479f873228b23ccc501060a1bcc00e8a6f1276131426b8d4f085e01e42e6853303ee04240bf4305828e00d40e883052006434421e8776860b21cc18246b58c6a0a1c4f9467d83e6153a182c3b30f321f74431879f0f221ad437c883c828f007433e814721a20964801843d089a093c3da8828828f142c18286d911aa19f400e83b307fa250c0a38dcf12810c1628588d50cfa007418283fd816e3ebc3a583210202))) (q (ReplayFast.packedGroup 6 0xf41d9824104360cac1df855b09e20f0c4d043bf865600f4120821b076601241e186fb0d5a1b6c29781090c1a354c4d2432b898a00f4120821b07660ff402483bf07860cac37d421b84820124259860f043512ce12086dd0079090601e80490de6090425984d70a4629bc37d839f0db610a440985e9212d12ce12083b3098a0124379893b09ae1e2c5378953189e10a436d88130f960fd2173c4290f95090601e83b3098a090417383f4848324ec01e83b3098a01244a984290c9a0fd201ec03d076609041328523077f1bcc1e184d919250cae1d9899b011a42e2120c3b3098a00f40248f9b0de6353c12089eb125a233c24984b301121f92120c6f30f1616b410b87d51db2204a01ec049007a0cac10d87b9046a200401e83b300920904195821b09820f0c1df863f15e6156c57c463f9fda24fc58290431421086e1d980490de632b410d808d135e2cca260c03d00920ecc19583c3098a1bcc3dc823501f204241df8c93011a190c3ca8ed90c7d0efe1d980490df60efc204808d13350cae2628f9b0079090601e8fb10989086e7e18b06807b012439783b30dea1314379803d125a0eec26b878b1a9e07ec4fe8089037a15f403c8872807b0ecc37a84c500921bcc17c892d07760f0c26b8d4f127607ec3dc8953007a10a42be88cf09261304494832b043629c412086130f0e04243cb8fb521d91bd602486f50e5f1bcc26b8d4f127612ac53746f58de61e7c3c543fd825e0ff236ec4c50d6f04bc64346838bf61ac4298464f89c6153a326c5690a321d7a2d6c6b50f1515261b385488a471bcc26b855b14dd0f1e1e38a9c891304a431687e0889f178c2fd85ad0d6d0ff6227848907fa148c5b6464380f22f6a316c2eb09f30f7c719859685470adc151824b01f1131627c862d0de6131426c88408c5b0ecc1e2804911761314307c7ff0f71174644e855b1145048609981210a49171e2cd901a8b7f30ec5a38c348b1b223409d44f987662f4a278c2591bcd133619a81e6897b19947b644bb8daa182a16ec2dd0fbd0bce79d82f2894312fc1758682891317445288b5c88df0cd42df441f8af21cba0f7c6c316e1074e0f781d2880f1064266426f81e209ba076c5eb01d90ff628d846e873f156c5104115822a2fea1cac81318a10d961cf848907b10d2e6e3885f03fa2572179c85b12650b965a7855f11890a0e14980790b06119421c848684fb109c362863683670c6c0d9831880270e7c00981b386be0bda0b6c35f059d04360278456811b2f1426c87af011a142c024827d02da043423584af03661bac23587c30ae604ac32887c484fb237408641938546174a086c10d0a160232086c193011a0ff4086808d0092099424a850107662f4c3dc8953046a10a407c813702460d943ec828304660bcc167410d821a09960248948821b15641a5408d8f5e023441b82e5011a0124132846b021a224425785df09fe10a42fd873104f909961ca808d080e1ffc1324407876618fa1cac8dd05cb1ebc046850884cb012425d80490bfa36aa0dcca4905ca03e2046c7af0119043623285ef10a102360868fb1011a06e41d980490de632744a441b9811a064c2b58264821b012408680790372160c28684f90d3e0d1c16a8287040a0342086c1b909fe06e404680490de604342ac82ed04cb1bac23584f904c90bb61d98c9c83730234024819302da15cc23586eb037213cc132cae3100d05b636c816d0df506e603c857308d6121c2348cb70d3e0e641a3845704ae20ba0c9c04907661bd44a4416d87661932086c6fb0d561ab436e819302da104429788b1021a24f20c9c6dd0d5a2c1c45d84071289051e2508806811b02341768faf016e048c172408d828e02dc7d78247149211943a5808d050e06e20a3c8dd0326051c2e982b70d8a1b2c28e851b026e009c1728264828f0a8c2f882470506051c11942a3889610ec52484bf14ad064e3d7804903261e0c37d86dd078a22d20c9c7af0325099614182331eba18ca0c9c2650be2091c0c942658ab20994151842906ca054c07c8257097d0d960918137149212fc3ec84650d0d0d2e23586eb10210a8e151878309290a8e1d98da9165a158445f42659f760a8c0fac51b149105c638c870b0d9a16bc0b8419385060b3c1698233066601dc1b941479eba0bcc68c863480af0a1c2788556809300740c986430c9e0ecc1b28049134a13644094049803a015c20f826506ca1bcc0fa80490f16015c20f8265085607d202bc1930c86007402b83951025015e1ca801d09ea0ecc02b8365072a051c20f834b003a0fd21cac265083e064c321864f06ca0ecc00e84d9134a269c74181f5006a25bc4cb8395016d099620f836513d6237c1328146883f107c00e882909b20d961d981930c9e190c324801d1666268c1b2858d0b0612f40fa8209060a24ea25ec3650766064c00e8649097916361d98193003a19241b2864316662ca42c681f51f6224ea2c6c5c7032600741d986490c862ccc2c68b148b8f0d941d981930c9200742ad8b07097b12f458a4365803a064c32483648b1b14642b28f6b0b52171a25ecf9d1f36051a24ac58d17c90d2e03c8d530ae6198423484e50f62061a132c57d025e1c6430740498b3e082409384950092160c6a98e8319aa027a0c9c057003a1bcc3ea834b1f6212f41a582651f36064a25ec057003a) (q (ReplayFast.packedGroup 6 0x4fa0c9c193001201441f986d5043e00f4338880300f2019c57741938012160c028c009032601420a3c5ef1f0e051a0c9c07920ca161c1bf81ad030e03c4238417585ae13341694051801202dc11a825904ae01e401e880300a2130436e876b0ae610a42438463052504fe01e87ad1b322cfa028cb69167230f41be805080d3325c62e4065903230f2028cb690f22297201cc175146900260048039016e3ebc5e28257066100e601c82e3178a00e428580390012014411a825900ca01a43cf82ed0a1233e43ca406983e215ac09f8069123e338c48c406987662002032c05104b20194004823500d20fcc0c9815f059600bc21a853b8762327221ac3f300c23bf41e287e4832700240288065046a09640348193078a00bc23e80db0ce618d41c5cc0119c62fea0c9c051046a09640328009007201a41f985d702dd036e246872680d301a440180db07d6327206dccf916ad0196004805104b208d401c856b027e01942b5813f07e615ac0af81930ad60e2a032c06900ca036c39f41b9923a232448f875511290146004805100e200e416b82d30f0e0cd42644039801202dc1288257121602dc0dc825100721c0c12382f5118a07c41f985b9112e183c21a8ef505be22fa21ac8971f4906e605b825704a200244858435007202dc1f9820f0a760dfc0dc855d8e06239229dc2590e060fcc10785b911ca1e5a229c5fd0c7e1ca47d286df162d10d601c8703016e095c1288009043e3ebc42b832107e6083c47281b8807302dc12b82510012242c01c433190ae0c8201cc0b704a200e43d441938b52238a01cc193016e0fcc12c8009041e00e40b782cb0eba10d446581430662157436f847b08a6153a21ac3f3041e00e40dcc48502dd064e05b82510f5202dc1f9820f0012064c09f806302860b2c4654193816e00242c4846b0dd6064c01781b8871711ec2a741b98c6a18dc33986cb1fde00f42d488030e5506b606587870021064e10783f302c605ba01cc3c51005002605b824704ae0024018c4bf0325002605b82511f5e048c40980b70072091c12b8faf001212fc0d64009816e09440188039048e095c1bf80091f5e048c0dc8519059610ec23181130aa6253c36b86730a9e16a439240db80d21f7440140099f5e1b5452484bf042a10ec1aa87450012121a01cc48500723ebc29d80b7048e1c1c01882510daa10d416a874d050e1d2a01cc485016e15ec12883f3041e00f43d4880302dd00c605b8257048e204401880771f5e048c06d8a49097e085401c86fc81b702dc12b8247097e02dc4088faf048e3eec06d81ad87e6083c524843b022616e43898f73007a200c5af8bed10ba3aea06dc0b7102200c47d78123048e06e403b84630c9e144a018c811016e095c123829b1f5e048c0188a49097e085437e80bf007100c610783f3149212fc21d81ad0d0e16e403181f1112e3c3c7558ebb1c923a7406d80311f4a0e2a343c43b042a118c2a986c30d0d20467d78123016e094440888138e96032c37e48118aca15ec01e88030dbb2d7c36e48019182338c45e47e5943e0d4c5a247c39e363bcc32c8f2082eb2f543c88b5082c700f4401415f82c63a6c0af8e4682c7058c0ba8e1c8f5300f43cfc8c911860df401e81f1112a23243c8891c8f2f1d7431f8e9d02b63aea0b7c79702de056c70e47979cf6057c714479592260ecc45d4787819602fc1b946fd83521bf23afc5b9112e3c723aece9f02b63af23a0c91d1202232448988d70f522252397cfe30a5d1c5e3828bfe8deb1ee43008c670e7e10bc5e6463f8c7e12ca326c64d00091b7624687288c9b1a2482582cb00890d562b2843b08c6121a13bc465071a0d5431b40578ca209dc3758057073118be16a862f090d157648c8bd10aba30b2321c42f17ad07be0f784fc8c7f18fc431863d205d18fe431863d17c9002623284e708421bc400486cc8c5329a46238b7510322d12307c883110a222c1f688888c1b11742a94279816e092c51640a194b62cdc61d881916cd002600280a100da09e400444c189822d0a1dfc6d5077e01622d6c6eb0fb218ea291c4a313f113f655c8951004d13c6089871902b913162f4887c872f105c5c943938d8a109a030c061072e0e4c74d40618e823b7a02fc05f00c113064b58b7318a630721f4c023003204ea028c3e901f1013e027805101f112ce47e8bea894726ec24989e087fb033c84743f581e2144a09fc46b0dd6154c05b8faf0a4204fa1dfc629074d0cae2f08410860b102437d40c997761bbc18383df050213f43288958807b0cac06483b3007a0c12064c03d07660cac59a80490786269c04680c916750c161e184d9134d086e1d9803d043613141048049065625241e18559060a269a10dc3b3007a131410d8cbd0786128c4d3421b876600f459684c516323e74585855b04362d0459a832b0e2e33e210dc03d0766086c2808afe84370ecc01e8049098a086c7ce8b0b165a12ac59a832b09461d72195c03d1979086e01e83b3163100f601e83bf0436012426c832b1e7d0efe01e80490de61f54195c6d9048319dc4548704807b142c01e421b84360ecc3798241195a023459985e50cf6197c3c982d907c202e4034430383220c0a120c0490c1e086e10d86f314de00f4024824109fe353a120cfed1275086e2628f9b007a0ecc024893b12a610a42b183f4807b) (ReplayFast.packedGroup 6 0x6bc0048115003a12fc7d780670ab21cdc24a85fd0bc2028c3de404f824604dc36a8027071a013a0d7c009022a06b42ac82aa822b02340d680090daa06bc08a86ef03f21c1c05b8faf0642409c12b858d03420fbc264803483f3002400e81af016e08d40fc82318f7217f42f083c51229086e5bd8fbc822b1ffc08a41af9f6206bc05b8faf048e02920d7c009145e1a240d685590daa06bc3778fbd060e086c7e3845f05020204013904b08b906be004801d035a06bc11880b7046a13fc37a41af97e606bc5f7421b8236086c07c41158de621843bd8c97022909f60818f791f7a10b45bd42518de60b943bd820b022908c636c813f1e9a0f9c67188630e51086e1d3802f030907f62688285074107e606a81af13c506e61428b7a835f082c33c8c41144506b60af800882df19e4620415f803a252209fcb4f0ab62d5209ac1f903fa257a085cc3d173230e44c48c1281b71eac299842f1719033e27c8231014b3e2c2cb80a181960bc4719409f817238cc1fc406788762922032c80905a101862b587c480af04dc018404f826e0dc201cc27f004d00b648e88d7122606dc473401397aa1e4c5e84011805a0b1a004c0110a16002401c8bc5016e004c7d8825900220b8c10d804f0dfe015c08a8c9d168e300202bc10b17e9013e01c800900220b8c00987310e0e1b5428f856b08c618342a786d70b52086c3d68724807300441718013027d00b604f80bf035d004e00480130e622f143a58287214a033c6c78f7480270024398846500220eb4004821b100602dc5e2897d1f5e04d400984d91f620fcc01680390c6a06e4017815e807319cc5da8039050e132201cc3f3009e14ec0308b1c805b2f1400480b7005a004c00883ad1f62136410d880312fa0fcc36a8039005e18d4339880301b5013e48e88c9122620b444a40398b3e019c16a8287196e06e40b782030bb21dc441f402d858a18d43ad82828027002405b8faf048e095c08f873108da015a008c009111e00243988011014a004401680090dfe09f4009850106fe1c8438185590dae1b9405b85cd046a00e4027887917de1e4c5f8404f809e19ec5c2404f973628a45a4881915f900e64e58728805b10f425e401380120fcc0168011004a0bd413e80390436143c03280130852105c20a843920be02844d6804f0bc217ec2ff86151e263bc4732865905fe299a050c3f31e4e3c640d686190e4d004e004802d0022086c37f83f304fa009417a80390a020fcc03280a1135a004c02785e104a210bc3ff85fe84a32c04515881917410286788877d18b900e610d86ff0732119401c8635016e3ec401781430b1202820d6c04f16dd02860af87c31239013e5318c4310322cfa009cbd50cf62f42008c011087200b40088009004a004c076804f04fa094416581ad01410b2e016801100120fcc13e804f04a2086c3d6870301da16e41658f231e1e17e42fb8452859712cc671886284a303b41f98f2704a218fc2dc8f2484a3086c381825084fb002410d855d100509463d680aa835b19dc2df8b3480ef2f3c694401384a2004a027c011005a00242f7843908ca022c696803880232f14027807708f606b423481510021083611a85fc80ef1194027cbc5009e01dc0a3c481028d01de027841b0012086c0168d2d1ada18c44018bc50dae1c5c314404f80121bfc7c6802d016e0964045804f041a01dc7d5420d9f1a2f14016808b090a051a0cbc6170c2a3b720a3c469124a0042045c5ef072618c203bc6c50d86109a027c21b0f5a200c1f98f11178a006c67186288073105c37f84250c6a35b431880b71f62162401782c50c5d00b60048731001200b401c84ef004a1d9403b804f06fe1c84372869308fa065a027c3f3009d01de01684650d11013e00286d508c61194378845c80731074398402d87e600240168039000a013c33386a10c7101965b48b3900ca2972039c5330a5214b2027c009009e1a2437286890e6213942f78806809f0fcc01c800904361a243ad8bb51006013c00487a50059013e0048fb100121bfc10987310bde2c8c2c481431d361d7c0ad8eb8807300b428080090e62008c275868f0d121d6c5da83430072013c3728146809f1ccc0458638807306bc2d284c31cae1034163402d8ce600e401687210dce2394106402d807213641f98077000a002437f8073009e115c01684190d121b54372876e818711fc7d54073816e3ebc12b811f00e60b2c3628cc10c6e1a22039c7d90d1100e60048fb1178a030c24080c3001200e403980770dfe02dc017827d02862b8c591873084fb12f437f873107e609f410d88031e2a3c3478f8edf0c3a006a13ec5ef04f90b2e21387308187002401c83f300ee001437f86d5090e013c0f282d505ae0d0c12c801108ae18ac1c640738072030c240807285070ce41b940c387e601dc00280090daa121c06182830c560e34398407389ca01ca01ccbc50ab219cc00486ff1f5e086c08488030e4e1ab4357852f0071083636b87268187030c1a1819681871a44061801080ef13ac25340738a2601dc243405180e608340c3400980a2002418e8023178a204a141c63503ca0b520f8cca31d8d01465e2805083273fe418a40518326142c028419380a207c4004819300a228bc141419389b2064a149cb69187e082c61c419380a2064c0f8c2e3027f00f43d688030efa))))) (q (q (q (ReplayFast.packedGroup 6 0x80e37b855901ae02dc01e82090516080c4ee428b80f2245c3f982d284072704152407584ca035c01e80b7040601d40f8c6f3001a0b9403740758ab2167c22680b7041207c43b18525064e01d43ac89dc837309fc37d40758b06082418381870b6a0a2c03a8a06827f02dc06b803d0da21bcc3328abf16a6142c1328559027e210c16d8142827f2a9436580b7037204fc1dd804b14b106e62a58a55060e06e47de433187762a8a17ac2f500dd0cbe1b388ae8407167c05f82030342417c0e643278412167c69285dc81cb039404741fd8cda125c22687630a4a03943ed41f1834604647a9810681af035c0fe8264808f011c0f842f18a3215a43f440d781ae02dc178832713ba39b42ef8be1089a19b40c982d9077623c468f865e864f02dc06b864705e2277218ec46718290bc605b803d01ae0bc402489490dee19b4152855905b50bd686286fa85e32d4c3238a5485db0eec51c40d781ae02dc03786f3001a0994172c55f077623c4453898911410b6e24b81ff0a423de43038b8a85a3156c2af8ed284ff1b6c31340d7816e00f402482db05ca099436c82d101ae3d341dd835304fe23c2168c0b705a10b9616d803d016e01245528b5305ca1b6437d89dd0ab201e44178187171603342bf42e58d861b2c2b98f7b177a29544ac842d0cfe20ba16dc0b70b06142c16d89dd00f20b2c0c342db84ca02dc01e850b0dee0b465de82a5059701e441782d3066a176a152c6f31a123ef41f082a50e4e0ef468f42c787860af20b8c6d102e21d8a090c6cb02423792151c66108d637bc29542938d961b1c0f0427f8cee1a6a12cc2812139095e28c85690dde16f2123d0db20660e8a121c66d15c908de226843d0f650636272818c846315f43f441fd8ab2006a0fcc0cd030503963cd828b01c907c60c984df01820bda0eac3c310ed071600481ae82fb0c9c0be41af87aa02da0bfc0090daa0f72003c237000e0c5a0bcc0090daa05e4505417b82f619145d1808914d105ee5cf808914c505ce49389bb011225fa0b5c49114f606020a6c11b0256009a0a2c9c91796192c5eb402d805a30f209ac3af167d042e11d85fc80af0a8c02b8025016e092c5c940d5849e01da055c9cd0ac221c203bc525086d00e625f8bc8805b310c32089f8802719144b4400980261ebc004402b826e110200ac5a5191d004e01580130dce3eac0158571002700ac26c80130daa00542d280090dfe1cd43748faf016e042408f82350a0e0e9c16287311e5a3eac34487110e1215640b9827f099e071401680770a5e145c1da84a5192e2f72016c5b903e218fc78484031d89005601580090dd227140048faf002a00ac37484d90daa3cb438480d4802b00ac3748bc500261b540918137074e0a047968fab0e1214f400a402b802600b45e28585005a002405b8257048e1b54383802b02f63ebc32886ef09b2004c2f9845d03aa0f941f4402b807200b45e280130b0a00ac01684d9178a02dc11a8faf02120c840c5810b17ea256c6578c33192e30b2016c0130a0202dc11a84d90056042c3d680ab0059042e27f801281ab0fa435e81ae80731404009402d96de2da464b8b74802b00e41214013802a004c05b8247178a002401a80a101aa07f2009c01500122f147d7813100261ba41d382851e5a1c4c35283a52042404c0e640138012005405b82471f5e04c408484d90dfe00ac01686ef00261cc406dc65108c6154a009c5590026036c085402d802a1bfc26c802b016e08d47d8802d1f5e042409a832f028904d62858134828b1cbc009ca37002504d600a802b0dfe02dc11a84d903f103561f784c8802b005405b8247178a02947d74015802a0354004830700d63ef4142901281ab002400a86ef1f5e035409a8285016e095c09d8103029904d61d3800881ab002400a86ef0daa14642b28faf0246035483f870d0c1a0b6a06acfaf0246035200dc44902d5005600486d51f5e006c26c86e9026a3cb44e287090b1a00540a241358012377400dcfaf021200ac09a80b7046a09640bf82310036142c5af88f71fb60a4c394413580562f147d78ecd025e04dc05b824704b21d040188b5f0b72083c09a895b1cbe290404488f714961ca2149c3e716e508c6046810a83f307e4149417f852605fc11842ab8c862e8a118c5ff0d6217842988bd083f302340bfc01b192e311c5d181b717ad02a62498598811b17fc3b585e1188500ae5e2802a80cf19442a8402b89b202340048067005602dc12380a100fa07f2036c13710a62922015c0670a02002401586ff00ce3e6c285815f1f5e3b3400e806d0151035621d82da8153083c1a58e61078a1f42036c01d016e08d43dc873f122a1584614402b801202dc11a802b1f62019c28580a9003a01b2054c01d01a900ae00482ab016e08d400e80670e8a00ac28580d500db08c4054402b848e1b547de8307050a0b14017901300da05fc01581f88557002400e80b7046a0aac285806685571b6437d84b50f721cfc5fb40d58df61aac36d85fd01a907e637786d5145e3ef45bd817b0ca2009c2108556835f17cc68d41ad82861bea0a6cfaf0dde051413e8fbd16f611e42ab41158ab21bea055c3e70155019e0468009022a019c0d680b71f5e091c09186ef003a1b5452481af072e19340a641af8a321bbc2ac86d502261c343064067816e095c1238235035a) (q (ReplayFast.packedGroup 6 0x7409982ed129104ce064857504ae081c2bb86f30192210c02980e10502091407b834f0cf604ca12bc2070bc20d7a103c0c901cb0b240af40c98192039453b80e5174e0322072c9dd0f5e0326064850b040e09942f080c904ae0f5400e86f3072e3e740728a3b082205c21cbc4ff0091081e06482571382081a1afc01d09fe0ce6106804884af2774064842b04ad0cd62648301850a0d7c16a426587760f0c4c7425793ba081e10384ff0191081e0248253048a032408b80b18b3602c2064c01d04ca095c7ce80c905a2140412b801d04ca3e7406482d107aa039633780e5060d03261328257040e12745dd80c900d5081e1328257040e10b427987b100d5081e13282571f3a081a12bc26504ae0cd4280825704ca0cd41f2866f177a0f543fe80cd0602039418d8b6103d6126a19ac3d50091095e19c826504ae0cd41c9416d850a05b219ac26504ae15cc5de8bbb060e10b419a439389e62ef41b8c33b105d0cd614086ef04a60cd219dc57f1f790ce61328257003a012411a824504a633d43778559177a2eec21683358292019a12bc3e503db01242a3861f09da15a412b8c6f03da2d84017818684cb09944ee42bd809208d467a427f8596057a132c26504fe007416d4265857a209c13242bd81fa0af2195c56b08d602dc12586d504ba02020e3c1650786071a193c565016e013436a8bb7172502ae1e180aa86471b6416386fa83fb02dc125825d1f5e194400e81fd0f890c7623586ed0f310c1600e8cf485a31bcc0b88d17095628ea10dc21b1a21081e00482071382078c6248574840f002400e86f305a206fe5dd806b024a03260df8201040e10b437780c901a225641fb832285eb0b946248ab085cb0eec55a42db85961bea08bc009009208d400e85fd0c0217841dd811685a301bc00684ab027d0b2e1dd83c683b3099400481e30aea00241a7867503b104ce361823300e30b644184053812a094c038844b0266014a07bc281074d038607b80e084cb01e4841857d0862112c21d86cb0a3a1dd43f1828104660b34250878104c902c625f80b081fb19bc2d0844500f215f4643811301fa047436584510fc60a04166833b0c350b261dd8a7c857b0124151c235003a0a2e3dc834e8507174c15b86c50a3a146c09987f3074d09962be81290ff1096615e83bd078d090e2e8855f0ac22a7a105c0251b5907f62ac894883ab3c5c3118ee2838f17f430085e1085e270a075c02312a1012603a80eb0092071c00489b6838f01d40758a950093071c004804901d601d41e189ce838f012407580750f8d06ce33c88a919c5012605b804880a30f140ea4049877600f402480eb00ea23c41e18feb131a151c26e85a91fb6289a024c0eb00ea012402883bb0365014601e80eb00ea0eec1e18feb126a2a84478898d0ade014455d85171ebe21542d48a85119a0c747de41b391722522023c04720b903ae05b80ea82cb0f141e1886c81d703ac0b283bb151d059601e86ef02ca07f4075803d0de600344c18bbb0212059400e83bb151a2a4c2ad830482cb03ac379800d130600f400e81f30a1604861dd8a97153219e44548fc081d702dc0e383bb01d6048449881fb100a172a090c3bb155903ae1e183bb0416071c01e801d0ae60994090876d0a3206cc63e81130e1a03aa090c1c7007a1bbc0fe820b007a071c03584dd177604240fb8265077600743dd832b189224bc09081bd105e02241b38164841702dc0e383c5077604fc1798f771141071e05b820b0b361b6401e801d0de625242ac81c71a121ee422786990706142c67241c7807a007412181f3003a1b6428583bb11e2347c12081c71251090e1a786990a16078a105c03d003a0a0c145820b03e609641dd82431539096600e89490ab23ef402883e11f6616a412c428b8de628ec7f68d08841700f400e828303e600f400e820b050701bc7f6834e84b30c7446642518366158a0f8c01d12920bb4037832b082207c42ba420b84160c1c7de834120262ef2105c3bb0a16090c5518aa704162a02121c32b156108561dd83b314e1080e2f08d790e7d07f605e8fbc83e70a2429a41f18bbe293a0f0c017059106e600483d481fb146c10a40fb81f603f20cac46b032902f628c80bc8367167430f417f82fe0f3a0b8c98315cd059650289ff09562802090cacb09562a9a08bca97085e2a8a075c6d30a321bbc0f0407580ea090c06bc075007a02dc37980eb01ae210a075c07521a202dc01e80d713ba0a8c7de40d7a1a236d4144908105a603ac141407580ea035c08b812102c904fe1dd8d4a822f112403ac11700ea00f45f0813e822f099405b81f104ca156403a803d022e04fc165807900d6135209fc0b70da22774377829302c9045e81b8075807a02dc379807502e2156408b88431cda1b2c1768ae31ef23ef4233847703e6202416b411781ae01d4336803d016e045c09f80e510b105c621480b700920bd406b80750cda00f405b8049022e04fc0728307037104fe33680791cda2f7c365813f0366125c4c08af6827f1b2c58f81fc822f19b45528b530d961b0c3b18af7074e068c86d8ac9011d01d621480d7007a02dc024843d089a04fc03a82650ab205c408b82d100dd05c63798a3b073e345a08bc2cb051501d605b807504ca10f4226813f04061bcc01e88430ab2035c12886ef05b6045c301825902e1) (ReplayFast.packedGroup 6 0x1ebc5a682050a160cd42a08583002201fc04680b111ee02cc21784ff1f0902ce6cf80c90212149c1c281110312205c1048968811b13fc03f808d016610bc155816f145501fe5e88bd7155201fc51a40c98b223a9a046cc5d011902c6570863d15b502366958adb00af18041c3868280a700e4004805302ce2eec035857301b6033419d882f18d6103c7bc405380a61cd401c801100ae1ebc5d8808d06ce20bc11a841317f5015e008803900a6002439a80b100ae03840648ab681c31cd4217850100222e22064cbfb0bc216442ff4057802200e40298735016207cc11a8057011b10bc033c5011711015e3b58bfe80a7279c029803900ae059c03580db019a0cec046816701b62eec2b9806b0dde20bc129840f00cd0236004816701b615cc2fa88470725015e3d7808d00ad01fe11f8c9680af004460040538072279c02b807f0022014a058c0111761015e4f380390f5e015c03f808c813b03341fa408d8ec200445fd40578022279c004805703ba01fe03580c907e9015e03f819d00ad01fe5708d9f17ad015e5e88d9f15b5014e5c4842f176100e602b850b00ae00e403c8053025a04a405840538af2166c5e481590a36112c070819e8073015c01c812d00f202c414082d500ae004401c812d01620a0408a854101e6117c1b98dc504320ccc2e98233085208d404640398af2166c0ac8bc900f2143422580390502014c6e2405781ca002402b87cf025a04742be80fd00f204cc1b3850f04ae0c0404e80ff197227cc0c3807f03d6122a099c0e50afa28c400887cf025a047409c87af0f5a2d7c0998fb905b220c46238d39188504ce3d681328273059c30f8463004d04ce5af8a028253091464540f78f1e064a02bd077002201e43e7805702ce0d543f040578f9e2d7c03c80570afa061c0fb85cb16c9015e08e812d00ad02ce0598d2b14c5039621880e1097e112c84140e18502291a059d0151f3d01be11f8834809f11ac2d640118022013c00480b7046a00741e283c30f7221ea027c0110bea013c07080e501ee02cc00e84ff00de1bcc024800d046a10bc30040b381661f0409c802104da04ca07bc01102be0bb400880e101ca057c2ac859b072e1bcc421804f003a17d411a81a504da1cfc07b86ed0ae9039600880e101ca1bcc42181f109fe0032072c01101c21bcc421801d02be1564141843b0852112c3ba80f70dda34ac2ba40e180220394107804f01c21bbc00e83bb05e604a41dd83c511021bcc14c85f50da614641f28049001a1d140448c89037a05fc084844b04e50396008801d077604a407280e08253090c4a440e5803a32042148953069d038607280118022013c2fa80e1024b0c1c08bc0090dc5038608b84ff024a1bcc68b8011007e04940708a3a824b00445a68011007e045c00e8307051214041dd89490f7631240e840db8dde2eec2b98119024a036c0134117802200fc00e811705a21b642858a770549045e02785f50022007408b8049046a33d42ac83590fde0c1a08bc1bf002100fe1f28f9d003a09440f64011807e045c00884ff0db20024163801d0df5045e01f86b70021040e1dd8331140205bc2e0403f807e004400e84ff0596252201fc0110a0227740278011003a15f403c843f1f760a046e2850308be0b3411a828a8023013c00e8011007e040c2858009078625c47a389d48207013c008803f13ba040c08b850b022b01e4800850d08de0dca081c01113ba00fc02782090b0601e40c48917024a015c28583bb05e9015e03c86ed05121f6480081e50c6500fe00e827f00123ec416382bc80233e6c008850b002217d4027803f0092007402b810302120452090cd1f11e104560248235024217f435985e10712282449b853715b100fe2cd8209025200fc20f4103809208d440682b680233e6c151804f0021015e05a8079200211bc492405388be0b52008c0490252168c84184310cae112c28e80350021013e02984ff009d014e02780570a16014c05b8103009e08d4004832b0786153464b891080af040c029800902ca014c08186d900ae02dc11a8009003a1bec23083c5078606dc4374103809e13fc00e80531f5e02dc194811b00ae013c11a804d0daa160c37a86ed0fb2119413b81d916f1015e027805700a501b63768276809f081c029800900da19bc38c870b016e092c11a8faf02060c142ac80ab0dde013a036c053040e1b6405b824b0de6002436a801d00da1bfc08185a5035a1bbc280873310562364003c045048e001a081c053040e1b6405b8235001200740e386fb03fa0b1a036c053040e1b64004801d020601b40d681fd035d01b605b824b1f5e007408a806c8207014c10386d9016e08d47d7804d00120074132813b038e1bec08185590f8a0b1a132c20700a6002405b824b046a3ebc1828327015506b637981ac840f014c0048faf025e007405b824b0646046c02686d503720c1c32887d703b300bc022413387ca0122064c46709c614aa029c6f30192210c099805303b215ac59041d9819215d4029850b1892078a029c1330de6032442184dd019204fc029806f01c3156c0af4053819215d409986f3108615941f2820703b2014c1b380e104af0a04837420782660f942f0801d067104ce064813305da057a099c6f30192210c09986ed01ee081c2bb825700a6038212bc207069e178c1af41338192))) (q (ReplayFast.packedGroup 6 0x10b4017805505860afc0eb80690e0e317c1df81791c4e386c71f8e4502b600ea034c46b04350156107887f053a27a44938055010e343c2d481ee805b015c05b8235000e016401c80110bea019c03480ad005a27240db8501137501a603487b90349019e02b808b016e092c7d7832700c7015c05b82351f5e001c02c801100c604bc5ff8bb1036e019a031c06f00ae022c05b824b04ba3ebc02c86d50072004463c802f01ea16240a189d7014e02c416182bf1c820c44707806303621a2c0364063841e215c71580631c4a06d443240b180b2004402b808b1f5e02dc125806f01ea16240a180b081eb1bfc0d6406f80b200e400880f500dd04ce01c8057016e0164008823502661ee44fc4133846a0512092c3c111ad022e02b85f50116049402b808b02661b5401c85f5038e1bb40948235099609a40ab87071f5e1f9c08b8a4682af01640088039035e29045ac8157057e275a0e3c059002204cc01c80f4811704cc02b80390bea04a413481c70dde022c7d781b1044e0e9a045c007026604a401c80570bea224c02c8011038e08d401c805f00ae022c7d780cf2069022e0e882bf0782022a0e8c927136227e418189e0815b190405640f593ae190407a41c7807217d4008805900ae275c32080f50dda0e9c0cd804d1f5d017e02f897e8267015c2fa8171024a04ca0d7c05900222ffa0d2c3c1123905162fe85e1015b0f0448c40698e7e27d202fc3c11129001e02b80590daa00e400885f50e6606940a2805f016e3ebc026819d035e09e40038d970c960e642aa808313d227845da90b5005e16ac05640078daa02dc37782790a3e092c11a86ff00d2020c703870b000d01a634487ad1c1a3d841c680691e5106be2fa819b060d06764fd83c1123d05160928329016e147c0cc81b880bf069402c8057007200442fa805f1b2e11ac0ce8faf021202dc026824b0ca20c7409d81451a223ef43e285a907c215642048728833b00e402c85f5033a017e0d286ef00b2015c01c8011016e08d402f887f123e134c48e402b824600aa0d2c13300b200e400881a4835b02dc63c802f0daa29242dc8b5f015a1c020d2cc010c96275a0cecd9700ae3ebc63c88e9025101be02b80b7046a0164008806e816b1a2405a41718072015c05b801100b208d43dc891d078227e2099c059002204a411a87b917fd04a605b8056816b1eb4785406f8bfa17845fd405780ae142c02c801100de00e42fa87490265021633b88f080df015c285806f016a015c01c80590bea365c53b8a3c80df015c008803900b204a4410806f010904a602b80b5007201641288a3c810b13fc0b840578022016405a8057010a00e44ca864115b62e9c55b40e187c20e92042c057016a016401c80110bea067407081290dde3e741838085076e3ef469989c9068213dc6848171036e10bc1c38d9f0ab2196c28a85bc81c300e402c8d17033a02d400881291f3a0edc4e489b1174e27d40708fd6833b067409486ef1f7a34cc1f7803900b202d42fa805713e602120cec3b7007201640088dd3136228940c88fd6810b2e9c6cb4057810a00e402c8057033a02d400881a51f3a34242f187b912a608d421483651f7d0696008805900ae2ada042c03900b2004402b89951a2e24e40fd8ab71f7a0f8468487b90562101202bc19d016a021401c80591a12178c0088a3d1f3a208402b806f0f7210a40b8823506c904a601c80591479021601c8059025206743348d170022374c0d28d090f7208d41c38caf1a8207ec0c5808507b639a418d41a58072016468b80111ba604a40ce86691a121ee411a823d070e0e0c4d88d411faa33ea0cec03900b200440d28995141a08ec0ce41a5802200e402c884d0f7234220cec7b911e104a6094803900220164099c71f0d3e2b82094c03900b200446db86991a1102d602c80391085022e43283090a02235a02cc9e700b101be217805680b302d4374806f1bba00e405b824b0e0604a4390813300b2192c1e088f280b31ba40698709016e09747d786cf011601642ef820c82671ba439080b51f5e04246ee8fab0e061564099408b8dd2034c38487211f5e1b3c0454133807226f41d283e113aa274c33b84090e4d022e34582790d9a0e9c211841908ca0a3c65b808a80bf02dc10783a7005e017a05ac0b502661c0c0ac41898c961b7c33c8202826704cc05ac3b700721c0c05a41598782227a05ac3b910e101be4f386e9007217d40378ddd0e4202d40ac889282ff0e9c7e483a482b302dc7d7813103360e9a05ac0390bea02d41b788ab0e0605640b2c8710772261a0acc1590c960d44767415987820edc440413982720f041db88a2827321d41dc898a80df08d401c80b700de0ee41e08235016e04ce01c8703130d04b635e8129874a294c1d3406f80de219c11e8880822b064456140fd83820c5a058c5b916be3cd201cc0b10e0602c439a800900721ebc07e403981621cd401c88f300721ebc3b088ee81fb03f43b080ff87722ad207ec3b9156103ce1dc8aca81cb3f4c56340b1802200e405880e50012032427480b281cb00440048039113202c406486df016619ec80640e18a2e16ac36f8dcf21960f2c40b40c992320ee456d40b1851202c434286c1016102ce6d388f0816300e40048011011b23d41dc8ab680ff202416a4053912a0ee4506403980a600e400480790b06) (q (ReplayFast.packedGroup 6 0x279c452400d801a142c008800d06ce006c01c82551ce62f8416b848308ee2b8a01cc039001a1cd400d8007037e2b5a01cc011001a191c008800d06ce1cd400d800715ae059c2b98bbb00f220bc03d8c6d1f7a143c034400d802200340368052801b00e4035801b13820032035c01b00722d34035801100a619b412a801b0072039c5f08497027a11345268fbd03a6064a035c0111136014e00d80390ada001c5a68ad68073004401c806d00721bcc00d8007010e059c5dd806b142a01ec0fb89b900a5021e01c80071fd500e6008801b007200343368255092e15cc03c80c5105e01a45c7400d8022006c01c80870e062f8400680b3085212c411240878022226c01c407b8c3e118c3f04039800e00e400d87af1f7a0f8461c8add1baa1cf201cc7030037006c008803900db0954036401b80f6006c0088e7306ce09541678ac921b62e2c1f8816d13e501ee00d8735000e2fd2037cb991826262461e406d9bce01d200dc0110072085c12a801b113601d47398b8b07c20e2a034c187030a07ac08c821080cf1eb4393405392362f2a01cc01b000e00e200dc9e7003500e63e38bf48037004401c825500a6006c03a808c80a7004401c86e901862f8200dc011113600e2008c0070036019c034801100a62e92008c01100d22d3403340698022142c00d801d05ca1a641a740678022142c00d86f310861ebc2ba8067003a05bc0f1406787761a3200dc01b0022019c2a0850b02fa2e0c34e86771a11019e00d80110a0e210a031ca6912da0c245d1401b8f5e006c0088507169a02cc06484ff001a26241124059988a307c5d18989188d006e00d850b0021006e3d780110a0e3004008801b0a0e01e42c1820509921eb414282d5068e1a7201fc3ff1b49006e00885070119004600d803f0022210c0038ba513ba014e2b980530e46035a01fc01b0022001c01f8843170215cc391805921a22d4c52a40598022006c01f884302fa2e0c34e8ba70f59014e2238d530cd61b44377857305261c8c0ae403f802228fc00dc053003600fc02c813f02ce3ef4287806c807f006c029803f00b2019c09f401b80a6007401f801b0cca401c02c86ef0f5e143c7de83a700da09c42ba8625069d0166029803f00c61ebc36c801d05b60f14192889e8037014c36c801b007e00743d786fb189e156408185190892406c22c854519021c64067827d092d006e029803f0f5e1b6400e805900360b6a02cc05903c5018e1dd805280b31b644a48c4f18922eac19280a2807f014c0038feb00b2059c01f857301b6211c1c9804880b3001c3e3405380b2014c00880630cca1ebc803850f1f7a0f84034806d80d6036c3b9406981921e4c059406380b200440038ad51b7e01ac0b3857301b6211c066837080b300443d78bfb009613a45ff405380a6004402c800715aa055456d8ae1209e2832029c0590022018c0aa80590022018c029806780d6059c5dd80db0ffa176c417825b0ca2103c2a540538022077c02980c901661a04274889880c7001c61f8063000e2e9c6df4063800e30e46ea86790e8e1c9a02cc7af00223004520904f17f5006e2be83250036291420585e904921f3202bc5e50cbd012e5fd8b5914662ffa01dcc731a2100c632286791d1500464f386e90d9e001c02588a501a61c443848011125600ec5724011800e012c45287030dd2034c38487110e263eac2ac8735027200443678031074e05fc06c895680971c0c39a801100ce1ba47d585591e5a1c4c38880631f961b3c24b803101ca015c33c86df00b100c601881f71ea61b342ef803500d2012c09088f10e4a197c36f8a8680d301a407f88f280d30ee44778679209a221a033c7030073001c55783b911d9004637486cf002200e406987110e122b94495803b00c71ba47ac40398072015c07286790dbe1ba402cc0e10e4d015e079890880ab05941db81588077126446340398e0628c42ac885d0063172444b83b9009500460038011158a0ee44814011800e0d2c7f88a30800f015c0038031002202dc2c18c79051e00bc10284c88023001c28580590022015c01c8007006204a47d7812f046a13fc2fa8d970c0217f42f08c5c8063001c02b86d5007217d401d86ed006201547d7868b00c609e428f846d1c0e1e34033828f07460d1431d40678ed20242031cfaf026202dc030c19b18f10156018803b000e015c0338faf016e0974125865100c100c6003805700b200e400880310dfe02dc7d782350212024c03484ff00c60152034c9f9139206dc27f89ba806300ec376800700ae016401c801118f202dc147802f00620e944eb81a500d21c1c03d9013010e056c47a40698022016402a8057016e08d401c8069036e0492034c6d5095a067432586988063015c03380b704ba00ec63c828d0062001a033c057007217d4449803b00ae00e42fa8faf016e31e409b819a80c7196c09240558782239a01dc00700b200e42fa8eff026500b60be836f0169001e02b86d501163ebc05b825d0496018c328800706523ef418381b908da381c5098620800f015c04580b7049609747d780630ca2001c02c86d500720044016806702e200ec08f81b10fae0e642aa802f00aa0afc351809a80ab21fc4f489c90bce278201dc17100ce0164008805700c6022c05b825d0daa092c01686111f5e194437780390722083c09d885718f2) (ReplayFast.packedGroup 6 0x2406c89fa823301e4028411780f20182081c20900a103fe3a8800715e100ae0158a1e81eb15ec2be805081e702544568703113d03b632c88f081d7305401e40e7807a1fdc4128493116d03964bd81fe81c719ec478408b811629fa070c5eb02b9036e003882481b30ebc01640d7825e014206ac72d00c1034e3688294819f08a466140a581a60182015c02b167101de36786d500c100be12a8217000e1522016c007019e230c53f802d16721714017800714fe033c4618fb1016e3ebc12780a4805f001c2e28a1f15e23ebc05b812b0236093c0178077168900b60038a7f0daa26ac06788c301aa287c0168af10e0e02dc1948785046a2d0c2f185fd0c82026c0758b1c805b001c0168ccb168900b6003802d1602035c003842f016a0ae40db8b42805b0f2400383f310063ec44a686d501b22cc401684ac81b3001c0fd8b43080a0afc38d40d5800e26ac06a8b45018e2d0a06ac0071356230c06a82bf01b23ec44a640d9800e00ac18485011601035e7cd8b0e81ab001c01587b91685033e0a78050812302440039051019e030c04887f4819f030c0488009019e0ebc43a40cf8762030a064c00707720f0453680091331030e02880c3000e0ee41e0870314e200244ce40c58ace4182061c051000e1c0c45a40b58c0217ec11a880a812b1bcc028409185c601460488050811f1bcc03ac0070fa90096012801904d901b604a831680ab001c58283ab075e2a7c00489be8087010c81b8b5b1549010e6f380750e06010c4fc89fb0952026c33a8055209a25fa021c4a900861c0c6f380750f59010e021808f02d201b40038d56811f01541b7406d80da023c72682b31dad023e16082b51c6d01b67858e4505763b4202ac7031bce01d40218bdf1cda19b42ef85e90136023c14f89f913f6128c33a865c8087010c38180b700c1010e021843d00aa14e438180608087015402187030a4a01b423d80610a723e3459140558e0601540218061004600843da40558e060152059c539028100e61f380388163001c7e7401581da111c00a40ad89263bba055c6ad1b9d026e0038395013600244fa40a7800e36f2051c2e9062d026e00381348127001c656409180120152046c00714dd022e4a68111161d021e003893a8107001c10a8d0b156d0206334831480f7072c0d3406d8a4a425a035c00707e501a6130824d004d018e00384f480c3001c3c5405f930e0eac4ce4055800e2102028c0070865012e003803c808b001c1ca403b845209b40048c58807319dc777872b0b1e2892017cb43007200bc580403996860b7c33b865f1062179459c8d53167d00be16f85bb09262c9a016cc95164e0644689402b847e08ec53f8009135500161f98004803b3ebc7c7826a80370024116809f068202e2009c09f066e02e2008c0ef06e9003625f8152800f003436a8011003a001c36487071f5e02dc026801b0026093c3858d5308d61984495904101021d8c002856b0075006e7de8307051e0a345bd814d08da1882003c01d0022003400385e903b602da003c011001a1b5400e8083000e0c1c1948116800f004400686d5003a020c3778009000e006c034805100560134016824b04f213f41df857115c500b60068009003a0144034804d00c1007600881c50019004e008800d0012001c381801a802300340048011002600b42e29003003a1c1c7f98e1f05fa0e3c148401d802200b40068013200643042038fae802701440068009005a17141b780110dda31e405b802f00261c24022809b01a60072009c6ed0bd21b54146828f218216bc0fa81950025007600e817c805b00340048055005a4194008402d800e003400489cf078223b2009ccb718c50046009800d001200447d883c3078a21c2009c00d00223ec405b8faf023e013401c80d5001a00240088fb1016e05fc37480390b8a093c0be836f005a1a243d6804b001202dc0bf86e918ea275c1568eda80230034004801100a201a41318013003a017c06a811b1292142c055405f801a004c00486d9003a0f0c4ea824113a5004e03d800d002201a4131823500a201ac2e280090026035408d805e8027003400885c500d201ec3a2823500d600241b7817d0d121eb405a8e6300c605cc0bd801280bf017c4eb8125078201b203dc011001a111c3358009098a063a036c865069a0c22035c011001a014400486e901f6279c0964011801a0024008805480d302dc0064055800e273c1e18bf480a33ebc00640118022003201cc009000e004400dc05113de0f04489401180121ba40bf80b6801b001c008800d003601542a0806b0b0600e410480690cda1bb44958ae50bd2243c48b897280d3003400d80550a82001c03580390022234c2c18bdf0ec6046440d403980aa006c2c18011000e1504006806b00da01a401c406d8cda1bb44958d5315ca17a45ef844d121e25cc0c383a5030a038c3f8814a8073003400d80550a8200e2035cba5170101a65ef8a548073277451f401b8022006c5ef8011003619b4368800d00aa00e437685e913ce3064572892b174e25cc487806b08fe23ea01cc00d14aa003402a89e7007201a4035c259147d01a6006805513ce057c51f403980aa006c008866d00721124221823080ab0034421870300a9014e33685ed049a057201cc6cb08aa12fa00dc00d000e2e9400d800d000e2e0200dc00d000e)))) (q (q (ReplayFast.packedGroup 6 0x1dc00384791a760b546ec82270eca1be46f0869701ea0392022c6d10d9e1b540648075008e0114025863d0149032603b800305aa11cc1438cb71f25030603b84290192012c36786d50da2011c03a80a701d6382c31e80c1013503ae36786d5014e0304072c6cf0f59035602587ac8193000c16a8343044e10a436786d5000e029c0f380c18f96020a05fc6d10d9e1b4c36a8047011a10bc06d4003800602c636786d50105000e367805100061afc0cc40a58d9e1a243d68e0a8007029405886cf0daa012c04d800300ea19e43448e0a81631b3c36a804b0136000c31e8074814b1b4436786d5008d000e35c870f0daa000c052836306d6138c0a88b6a8007000c1b680b10d9e0462058c6cf00a21b3c36a806106c615cc05889f2816b15cc05340b19f32061a053c6cf00a1027e1f385ab0b26373c09f86af01da0f4203ec5c5005d007e08a80c9003d01be396866508b61cb423f8f7280d307ac1bb404380860a8403487070cda039427185110c12253c353802e80d3142c02182a1215100be01780608087001c35a806f008619b403e80c101960ba4051806900461f7a034c0690172326c0d185011bf101f603780e50cda035404f406f8cda01bc0ff8e730e0e01f405883db01721f7c082879b218208b203ec06f1ae201f4053872d0dca11d440f40a79ce6018203ec06f1ae219b40ff8bdf00fa1f7c11b81a307be0ba4092830f0e2607340f589f280fb01bc6b8843d18161d9c3368bdf0a1601f40038dbd11b600cc2e780a307f202d405f407d98161d9c38386d107b61f7c05a81050ff501be33685e900de02e403e8647014e035606a8124814f01f432390231bce02d4030407d80de1ce41ed406f814e17a4361870717be142c36886090f7e046c39680bf00fa00f403740bf8c1202fc1f880eb00df1d34037411b8bd21824361866d0d520d9c05240cd8ffa03343f68d8d0421045608d8009022a2ac208dc06313a1045600383ab162d03260cb81d4816b1c1c7ff850b0b4d003e22187e10bda063c00781fe816700240464063875e0edc14d8063078600b2031c0c300c6001c381858706fe2c6a031c063000e02cc05a80c91162419457e81890c8a19e457d8c410b8a283a05ac115016a161c0614115818641940038357022a1a7a05ac447212e1b0c7d540b38186001c03180b31f36419408a811b03662ccc21780b48237001c0d98b08822b192c3228b328167018c07d80c30b0e02dc7b98fab04c61c443618faf1f62063c08d843d0165018e1db800700c629fc3818a7080c70a6c03141078112351207bc0ef0e3903d63088654801b003409180f70a3614e405b400d889203e4131824f01ea003207bc449010f33c4028406f96be2a0c04d4067800e0dda032c00500a9016e004813080b33ec40284053904e0142024c3b1029e030a023c08702722b5200bc11515150016062805107ca1464483800520fe09cc67887191f1a005c023805905e2014c02481c91565016638c846302a6082c024c1c90635011e03c8355000a41fc7ce80790e32005c139811d05e21f8c31688ae802f005c233800520fe1c4c28c8cf10ac60f943c482230021005e00284af0a3200142b28cf10aa61b9c030401186ce0182002c15501ee00446a38ceb07ca3e742b28155009211240038519002e1f1400286e70136041c030876100f20164334832e800b159428c87c51f3a0f9400881550092241c00286d30aa21e3c2d481930e2219a4111809b1a72016200bc7c11f3a159400883e502aa01242248429000a146436987c5008e25642a98551002e08bc23b85b70e2219a411180651b2e01ba023c3e50092001c36b86e71006142c03340118876146402d843b05c2055407b843b0a32241c7ce856507ca1c6429f8193008e055c0fc801082af1c6482e82f701820bba008c519120e3e741f281930aca0f6c174877702d60c6c0c188090a2200420aac0f7087614644838f9d0aca055405c8229091205640cf87771ed23d9a0aac0050876146448385650da6055c11580270fc205540c241579f3a15940ab811d175a203c0d5852b03d211dc0c041578dce10ec28c8907004e1f8c1258060820f2ce46138c1307da2da207bcf9d0aca0f9400384730cfa055c08383fd01ed041e21d856508e619f40ab81070aca19f421d8f9d07ca001c3f082eb11b60ddc5b141078a32241c7ce83e5000e0c7c38c8193093e0cf41fd82eb020e009a0adc8db0b0105660a5802682af11cc0ab852b0f82159433e8f6882af1594830843b023a04bc3f1806081ef3f443a185cf0c0a0c4a002c3e5000e1c1c386907f20820012023c2730896009a00bc047002e03da0aac477090632920a9c5eb1645042e2f086410215052e1148dcd1f1d051600480de8287192404d406f813634ac03741418756030a09fc5ab0e55025604a813f108a21c209fc12b000e21ac6c2887a812b025443f412b825627ec38189d4827b001c49640df800e037a09dc007124104e60038cf2826f17c44b0413580420782099c007212904c60478ae0825b001c3fb40bd8ac602f2095c0071e7d039638385e90da219b45ef80e509f904a616c8f3c824b0c2c0c686a8824317943db409182422b340929065012104960928acb158e001c5a38a74824b0484566837f0b0e0242090c6f3023f001c26b40a386c2028a06cc0750702) (q (ReplayFast.packedGroup 6 0x87201bc04b003a005408781a1000e0ddc41d83f906821c1c0728dbd1b1e068c052814902ce05e424983ab1dda000404d833f009d005605c801d009602940d0870701ca005402382d901ea178c05182e9006d02ae0428d9902d9025e04b816c80970074081804a8147197c3d38084809700742cf81cd003a0f7c18780b70126000200ec0a500960074032c00b07b5007600a804701ea178c00e80650096059c249900f07bd019602580f50cee0054023807107bd012e02580ab0e6603240b2818b00c9012e00380ab0146409402540ab8316140403281650f3a02aa032c0f50926150c863806502e500766e080dc802b171400e80f50002029400a813300ea036c10b809b0cea0482055c169000a05ba051c4f30a061de405180d10c0a0cdc41d40a3834238cc3a78832813f19e4095401180220e22048c139018e05e2020c235008200aa044c14d011205b2042c67702cd01be037810480fb057c0428d9880df142c05280910b561cec0514049809202c2029c06f00f9003607d800c808700240954001827a04c4021816101ce03d4071809b014a0f9c0b88001012202ac04f400181ce19cc09e81310cd200140ae85170002014c060812d10aa05aa09ec695020b0214073c0071b32057a039c0f509d2026a017c02f008d010e0738043008e03d4334850100e606040ae81b7046a390c03040e780160294383866900a606040ae80910ca60f6a051c00702bd02066fa87570e0901ce039806d80da05aa039c38101b501b6004806680d704b4004813a808b0eac09e402780de00ba009c0f3026900461bd8379029d002e0c0800b0cd2004c01380110629009e2808013046a03d4021804701b606dc04640138a02002c3838073008a0f7c11a825f04ba092c02380130346009c07a806b0136000c0b481b702f501ae320873e8027002c2808669000e004c0ad406780c604fa02ec06302a9002e03380f505d60b6400585c5008e143c27d8c150036017404d806b0ce620c2035ccbf0c6a11ec232810500a1019e28080f50086011c2f1833d05b203d433189f307e2039a01ec3ab0245002e0f580670015007616e8042801700f40f580f1042608440358187001605dc7d880430cd20cf4051808100da070403c801c830f07ac01e80f1042201ac1098fb1008619a40c3833d0682028c41d808100da0d740e082d50039061e0f5800a807b061c334803c830f1c1c035418380c604620c0c00501d905661d5814e81eb001c07a8158823b085c04d40f580c60eac08e800911e1012e02580f481e7012c0794073809601ca045c04b011500ae025802a81ff012c07f40d980960362016c04b0059026e025809a82fb012c0be417f8096407a0bdc04b176105e60258c0082eb012c58e417380962fb20b8c04b156d05be0258b7c82db012c580416b80962a6a0b4c04b1711059e0258ba282cb012c5ca416180962a2a0afc04b14fd05760258aa882b3012c5a1415780962c3a0aac04b13d1054e0258a6882a3012c598414f80962bc20a6c04b143d05260258b448287012c4aa4141809626c209fc04b137504e602589d6826b012c506412f809625fa096c04b1271049602589948247012c4d5411d809627e208dc04b1299046602589c8822f012c41140a7896e10a40534113809629a433b8a66810b0214098410f87ae36ea082c14d0301016e02d812a81eb2d145a19087160103ce0038ffc81270144099858300a208243e48050808f024c004804681db0514041400380060bea075c003157103960018aec81bb000c4c840c9800625e2060c003095902fe0018abe80a7000c305403d8006175200bc0170af621244ba401780a2321c084812f09fe014c01e80a5000e0f94025801712b62d640c883ab195e2cc200bc939151629fc00b9030807b13fc003803d00a20f945af8007091a029422285a10afa044c28a89b30b2902d60318a428163050407940a5816202d40528703155502d61d580b1000e1c0c58840b1814a04b2053c111071208d403c90d7026a05d2052c0a5000e029c1d6800901621b8403189d907d61ca43818868814f029405a8063000e029a05ac90d0169029e004812b133e2d1c4ed40a58012029c05240b58012018c06183b1012902c6031899e814f001c0048063021d029603189e080e7002402280070cd20f7c0c580b90e0e004c46d83170a0237e425d89e913c2148c2a140458cd20f7c07c831506320da40e1850109bd000e05380030d9e1b5408b400b800e0fe2001c0030d721afc05880b50aa5000e00180bf014a13b402286b90e1e1b3c36987150d5231dc285850f08f203946388c4d18ca002c62d83a900e60e6c16a8c9280170114001870f0e2a002c35440bf814a13b402280030e1e1c54287847908e61aa406480e5017e370c6d88cef01ba03040b0832d1afe0d0c0a484011a6d03961a2850481830b0406040bf817e0112064c04500061c5438786a90a1e02946dc8cf71c02037416083e31b9610046a1814904de0d0c0a7832d1b15030614d82a7056636447f08d6e814b1ae435f80b1014a154205fc501017d029623c8b6a811f023c40e40778c7a050a022c04500061b3c36a80a7105e0182039c003055e0aa463040458182011411a80770daa1b4436786d3090e15640238073011901de02480630182011463480031b6203748a1875304f6) (ReplayFast.packedGroup 6 0x182005c0f5028600e405240038006002400080110015000e0008003001e004c03340038022000c07a804701220082009cd5300e5003e01b80f50cee003c0098d990029004e00080f50022000c0098705000e1232009c0f5000219dc0088013001205f434e401380de0004008800d01e600fc022400f81ea0f9c05680a4801b001c000800d070201d400780f50692012a007c001001e003405f80a5007203d2007c159001b000402c807c8003006c037801b001a0dec1e48001000e058c01e8012801b000400d800d0017000c04140018016003400d800106f633ec16c8061004e20e40238235001d007600381628003006c046800100ba00b400d8429003a05841f3802f085e011c801802a805f006c280816a803b006c00e850101b610bc017401d8036000400e801b0a16047a00ec0130b8600742148041046a08fc81b804680830eac07f8007070a058c01e814e80030004020850b009e006c009404f8036013c037850100a6041c06d405380360112027c01b023d010600d808c8003006c046800b00360004006801b000219a41bd80410ea2018411a8cfb06ce3012020c01b00020444022402d8e0e02c402787110fa5006e0048063003604bc1c0802d07d601040a0800301bd01061be803d8f2203d200dc00900c604641c0802d07d60144005866900a60504023801b007a04ec64280a4807b169404c8127039e062c1e9401b80121e1409f842f1e8a0b64007823511d6064a00ac007029d0036003815880170294003803d0316005407a8011001a010400d8055001602e416c8047015220c433d809b0f4205a202ac0110e0e03040068047007a062c07a800b008202e416c85e30cc601542ca817f0036005427487a10135015635685170b16024c0028157204a0152020c03d0316003402380f500221c1c0008181008203046bd85ab21960232020c5e30082145c04640419eae025a01ec0650021005633980f50022002c006804700e202e2008c00701ea03640088005001a011c2f1848d0101004600380d9001a011c07a85e3002a19dc6fa82d9002200046f88c831bfa044401e805100620f8405d818b07fe06ea018c77d0e4e026c356848d05ce14c2008c00901021b84036400d801a1714000400d870203d403084e90239000e00180a5001a013c059866501ea19ac0188011000e02aa008c5171eae062c0084031809e02cc33280d88023124c05690090b750036006800502ba00240c1400d800a0e040468003009e02cc332804b006a1c6405280f50cd61c44028856f041217742d4883d02ce02148264003801a142c00280030702001c00680110116046c0a881fb037a1404044402b81ea1e4c04d40118756000a006c00d017e000a006c007000603cc00280030702003408f8df10756022c0ab802b09fe01442b780108057037403b40118702036c6d281f70f9100366f885c300220de41c0808d00a20184088800c80231a541c0808b06a607ec657840503160f840518d4100220e2417f804100ad00461c18129017500361c48235047e011c0538de701b5000e039806f0e0e000c26d80d280071c1c0378003001a002402380f5002200840638d8508d6048c09b877f00a10086097811313690046031805a801b01bc05b870700de01cc008800909960c8400680a10351004600190d10bd203ac29c400f8ed603d2006c021029500160628007000a1594007802b001a112422c901b1816408c3328cd902121c4c14b85df046a033c04d80bd01720044018402b8aca14643e2802b010e08d406280d701f1021e01580c5008e026c2f085190bfe10a4043402b8056031404d800f000e0314004806f0a1635ec05285ab1fb603d2018c0f5026a058407187a2801f0014062800f0ac6171c21480470f06026c018800901a900c6062800f0b8e1e0c04d80470ac610a4064400f8aca14643e2800e80570314030400f818a0014003809b001e00c46cb86df008e17842fe802b014a023c04f86790216054a047c2750e4a16ac0aa4031801e031404d80d10212159400280070a320034224901b0e3200c403b823509e203842f6808e81bb053411c812280ef0e240318379024500c60988125006204d2007c0d10aca031403b901b148a1c6414b800f00a1023e3f0805080ef00240628005008e0344084800700ee023c0988ee7029101de04d804700ee06ca068c0c5000a159422c8613008e10a406880090f06026c06ac5e10bfe1d8404740d18aca0314309842908b21e0c023809b0193365c69540578136015c07a40bf870201d2051c11b02a2022c0448d4080bb017438c80b3014a02fc0038163014502fe02c85a501b5028e39486ad017d01762cf80a50b56028c004805c8147167c05180a4817f3d7c07a40b38162001c07a804b069205241d783ab00b502c600a80be80af035402b404f802a013c01a40a38b56047a049d01702e901b60318122809f013c05280a3012601b2051c09301ea124c023804b0146142c058876b0476016c33b8928816310a42178563006d028e0a281708097005402580090025013e00a858480970054031812e806f02cc0c1401d806a005607a804b003a005408783e1014a06840c5870701ca001c6de83f906ee363c1a0883b094e00dc0278005091a1c12027c2f9079202ac33b8493061a12e47828ef91dd216cc2d8811706b6))) (q (ReplayFast.packedGroup 4 0x1c4400e801f00060f6c05c81e9015e34c403c80e8803f0fcc46d8dbd0e9e01a457a80fd019900760098011003a0fcc46d80350ee5007600f80090026002c0018015003a02e41ed80af03d20084167826701ed00861ac803a803f000c00a8688803b002400980010016000c00a8005003a1e1c13380ef1696006c0198079004a0b4a00ec01d000a002c004835904da089c7db401d905e0022005c0130016003400a800300221b0c388818f1ce60e740a3401b87e6239400f4001a0c2000200ac37f0001004e518800080230884000400f8b0e0002006cf730001002e7d58000800f018c003805e80130124002c00700021c0c0008005001a0dfc7d58063001204ac36b87050015003600080630012161c04a83b11339002e03189d2800b001c00480b500020f8400480b9045a00342c38571014a030c00585b90009003600080b71f5e01341f080b904520f6c080800d0ec6149435d8f72801b00041f080b70172002411a822d20c2003403d80630012269c3dc89ce801b0004830821f00120dfc0318043139e18f408a4005902a018c002400b85c60002002c0090b562732001c21f0003000400280ec8003000406c8037001a000c005806b000603d433b8d99002a0f9c39386af15220644052400b81ea002c33b801d02220e0400380510062) (q (ReplayFast.packedGroup 2 0x44000801d00f2001400584e708e613841e683f5004600641ec8c08801700040088013002a000c005801f00f2121c0068469091e061400d8c910219003600980150006000400e801f00f2121c078800509e6131c344800d019608040c2801b1eb600a2006c00d0e22340403f82c51965007e0088013001a) (ReplayFast.packedGroup 1 0x1000a003c02440018002000c00280068007000c00287c90091000e0048011002a01e400187eb002e0272001c0150006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38991 : (runProg 6 (evenMask 217) (s38991,get4 s38991 0) p38991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h43 h46 h54 h58 h63 h64 h69 h75 h89 h94 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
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
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s38991 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4286,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z785,Z5198,Z785,Z785⟩,⟨(R u32 Z1614 32),(R Z5814 u43 43),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6694 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4768,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z945,Z5330,Z945,Z945⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6032,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u63 Z2840 63),(R Z7198 u75 75),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4881 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1088,Z5462,Z1088,Z1088⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z6232 u75 75),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R Z3120 u92 92),Z7704,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R Z594 u75 75),Z5073,(R Z594 u75 75),(R Z594 u75 75)⟩,⟨Z1288,(R Z5719 u43 43),Z1288,Z1288⟩,⟨(R u100 Z2285 100),Z6420,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4562,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z827 1),(R Z5227 u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1701 65),Z5838,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2631,(R (R Z6762 u75 75) u116 116),Z2631,Z2631⟩⟩,⟨⟨(R Z297 u69 69),(R Z4791 u109 109),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z973,Z5376,Z973,Z973⟩,⟨Z1898,Z6076,Z1898,Z1898⟩,⟨(R u104 Z2912 104),(R Z7287 u75 75),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨Z473,Z4906,Z473,Z473⟩,⟨(R u7 Z1135 7),(R Z5483 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2125 121),(R Z6286 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 Z3230 63),Z7793,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z628,Z5095,Z628,Z628⟩,⟨(R (R (R Z1388 u75 75) u89 89) u92 92),(R Z5748 u117 117),(R (R (R Z1388 u75 75) u89 89) u92 92),(R (R (R Z1388 u75 75) u89 89) u92 92)⟩,⟨(R u126 Z2391 126),Z6468,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4641 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z885,(R Z5283 u43 43),Z885,Z885⟩,⟨Z1744,(R Z5863 u117 117),Z1744,Z1744⟩,⟨Z2670,Z6835,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z321 71),Z4810,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z989,(R Z5394 u109 109),Z989,Z989⟩,⟨Z1957,Z6118,Z1957,Z1957⟩,⟨(R u121 Z2954 121),Z7485,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z491,(R Z4958 u109 109),Z491,Z491⟩,⟨(R u71 Z1172 71),(R Z5503 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2183,Z6328,Z2183,Z2183⟩,Z3323⟩,⟨⟨Z680,Z5151,Z680,Z680⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5770 u117 117),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6532,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4746,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z909,Z5304,Z909,Z909⟩,⟨(R Z1791 u43 43),Z5986,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6944 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z361 71),Z4863,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1044,Z5415,Z1044,Z1044⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6178 u75 75),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7602,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z555,Z5042,Z555,Z555⟩,⟨Z1212,(R Z5568 u117 117),Z1212,Z1212⟩,⟨Z2261,Z6374,Z2261,Z2261⟩,Z3384⟩,⟨⟨(R u7 Z720 7),(R Z5170 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1553,(R (R Z5793 u43 43) u109 109),Z1553,Z1553⟩,⟨(R u57 Z2509 57),Z6626,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4306,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z797,Z5203,Z797,Z797⟩,⟨(R u1 Z1663 1),(R Z5820 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2608 u116 116),Z6708,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z267,(R Z4776 u109 109),Z267,Z267⟩,⟨Z952,(R Z5336 u117 117),Z952,Z952⟩,⟨Z1871,Z6044,Z1871,Z1871⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7223 u75 75),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z440,Z4886,Z440,Z440⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5468,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2072 104),Z6240,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 Z3195 126),Z7731,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z598 u92 92),(R Z5080 u109 109),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),(R Z5723 u43 43),(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,⟨Z2291,Z6428,Z2291,Z2291⟩,Z3489⟩⟩,⟨⟨⟨Z35,(R Z4594 u43 43),Z35,Z35⟩,⟨(R u65 Z843 65),Z5263,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,(R Z5843 u117 117),Z1712,Z1712⟩,⟨Z2655,Z6784,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z305 7),(R Z4795 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z977,Z5380,Z977,Z977⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6090,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R Z2926 u116 116),(R Z7305 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z479,(R Z4928 u43 43),Z479,Z479⟩,⟨(R u7 Z1143 7),Z5488,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2145,Z6296,Z2145,Z2145⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z7817 u116 116),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5099,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R (R Z1393 u75 75) u89 89),(R Z5755 u43 43),(R (R Z1393 u75 75) u89 89),(R (R Z1393 u75 75) u89 89)⟩,⟨Z2401,Z6484,Z2401,Z2401⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4658 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z894,(R (R Z5288 u109 109) u117 117),Z894,Z894⟩,⟨(R u100 Z1752 100),Z5956,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2677,Z6853,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z329 71),Z4824,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1002,(R Z5399 u117 117),Z1002,Z1002⟩,⟨(R u104 Z1965 104),Z6134,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2959 121),Z7490,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4962 u117 117),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1186,Z5537,Z1186,Z1186⟩,⟨Z2188,(R Z6342 u116 116),Z2188,Z2188⟩,Z3328⟩,⟨⟨Z696,Z5155,Z696,Z696⟩,⟨Z1447,(R Z5775 u117 117),Z1447,Z1447⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6580,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3820⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4752,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z913,Z5310,Z913,Z913⟩,⟨(R u100 Z1797 100),Z5998,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u126 Z2813 126),(R Z7038 u75 75),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4868 u43 43) u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1051,Z5424,Z1051,Z1051⟩,⟨(R u71 Z2018 71),(R Z6188 u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3048 121),Z7622,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u28 Z560 28),Z5049,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1224,Z5575,Z1224,Z1224⟩,⟨Z2272,Z6386,Z2272,Z2272⟩,Z3390⟩,⟨⟨(R u71 Z733 71),Z5176,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u32 Z1558 32),(R (R Z5798 u43 43) u117 117),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u121 Z2535 121),(R Z6646 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4350,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z808 u96 96),Z5212,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u1 Z1677 1),(R Z5825 u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2613,(R Z6731 u75 75),Z2613,Z2613⟩⟩,⟨⟨Z287,(R Z4780 u117 117),Z287,Z287⟩,⟨Z964,(R Z5365 u109 109),Z964,Z964⟩,⟨Z1877,Z6052,Z1877,Z1877⟩,⟨(R Z2876 u127 127),(R Z7241 u75 75),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z459,Z4891,Z459,Z459⟩,⟨Z1114,(R (R Z5473 u43 43) u109 109),Z1114,Z1114⟩,⟨(R u104 Z2076 104),Z6252,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u126 Z3201 126),Z7775,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z609,(R Z5084 u117 117),Z609,Z609⟩,⟨Z1341,(R Z5734 u117 117),Z1341,Z1341⟩,⟨Z2313,(R Z6442 u116 116),Z2313,Z2313⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4606 u43 43) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),Z5271,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1730,(R Z5848 u117 117),Z1730,Z1730⟩,⟨(R Z2660 u116 116),Z6793,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z310 7),Z4802,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u28 Z981 28),(R Z5385 u43 43),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6098,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2945 57),Z7425,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z483,(R Z4943 u43 43),Z483,Z483⟩,⟨(R u7 Z1149 7),Z5492,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6304,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3304 126),Z7837,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z652,Z5113,Z652,Z652⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5759 u43 43),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u63 Z2415 63),Z6502,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4694 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z901,(R Z5294 u117 117),Z901,Z901⟩,⟨Z1756,Z5968,Z1756,Z1756⟩,⟨(R Z2687 u36 36),(R Z6902 u75 75),(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4853,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1019 u116 116),(R Z5404 u117 117),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1977,Z6148,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7521,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z547,(R Z4971 u109 109),Z547,Z547⟩,⟨Z1195,Z5549,Z1195,Z1195⟩,⟨(R Z2238 u75 75),Z6350,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3355⟩,⟨⟨(R Z704 u94 94),(R Z5160 u43 43),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5781,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2487,(R Z6594 u116 116),Z2487,Z2487⟩,Z3854⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4759 u43 43),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z917,(R Z5318 u43 43),Z917,Z917⟩,⟨Z1817,Z6014,Z1817,Z1817⟩,⟨(R Z2821 u117 117),(R Z7173 u75 75),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4872 u43 43) u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5429,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u71 Z2023 71),(R Z6204 u75 75),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3069 u127 127),Z7653,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z564,(R Z5064 u43 43),Z564,Z564⟩,⟨Z1231,(R Z5581 u117 117),Z1231,Z1231⟩,⟨(R u100 Z2276 100),(R Z6396 u116 116),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3422⟩,⟨⟨(R u71 Z746 71),(R Z5183 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1591,(R (R Z5803 u43 43) u117 117),Z1591,Z1591⟩,⟨(R u121 Z2548 121),Z6660,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4174 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4406 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),Z5216,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R Z5830 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2621,(R Z6749 u75 75),Z2621,Z2621⟩⟩,⟨⟨Z293,Z4785,Z293,Z293⟩,⟨Z969,Z5370,Z969,Z969⟩,⟨Z1893,Z6066,Z1893,Z1893⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z7258 u75 75),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z467,Z4896,Z467,Z467⟩,⟨(R Z1127 u94 94),(R (R Z5477 u43 43) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2112 121),Z6268,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3207 126),Z7781,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z621,Z5091,Z621,Z621⟩,⟨Z1352,Z5741,Z1352,Z1352⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6452,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4631 u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z875,(R Z5278 u43 43),Z875,Z875⟩,⟨(R u100 Z1739 100),Z5855,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2664 u116 116),Z6807,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4806,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z985 28),(R Z5390 u109 109),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u104 Z1951 104),Z6108,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2949 121),Z7457,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z487,Z4950,Z487,Z487⟩,⟨(R u71 Z1165 71),Z5497,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,Z6320,Z2171,Z2171⟩,⟨Z3319,(R Z7851 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z663,Z5143,Z663,Z663⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5765 u109 109),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6518,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4733,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,(R Z5299 u117 117),Z905,Z905⟩,⟨Z1765,Z5976,Z1765,Z1765⟩,⟨Z2735,Z6921,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z337 7),(R Z4859 u43 43),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1023,Z5409,Z1023,Z1023⟩,⟨(R u7 Z1995 7),Z6168,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7586 u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z551,(R Z5024 u43 43),Z551,Z551⟩,⟨Z1201,(R Z5557 u43 43),Z1201,Z1201⟩,⟨Z2242,Z6360,Z2242,Z2242⟩,Z3375⟩,⟨⟨(R u7 Z713 7),(R Z5165 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1495 u89 89) u94 94),(R (R Z5789 u43 43) u109 109),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨Z2499,Z6614,Z2499,Z2499⟩,Z3986⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4763,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z940,Z5322,Z940,Z940⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z6024 u116 116),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u63 Z2830 63),(R Z7191 u75 75),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4877 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1076,Z5457,Z1076,Z1076⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6220 u75 75),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u28 Z3091 28),Z7677,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z585,Z5068,Z585,Z585⟩,⟨(R u57 Z1239 57),Z5712,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2281,Z6404,Z2281,Z2281⟩,Z3428⟩,⟨⟨(R u32 Z770 32),(R Z5188 u117 117),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5808 u43 43),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2576,(R Z6668 u116 116),Z2576,Z2576⟩,Z4254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4294,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z788,(R Z5200 u109 109),Z788,Z788⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z5817 u109 109),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2592,Z6700,Z2592,Z2592⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4769,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z947,(R Z5332 u109 109),Z947,Z947⟩,⟨(R u100 Z1859 100),(R Z6036 u75 75),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2848,(R Z7199 u75 75),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z422 65),Z4883,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5464 u43 43),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6234,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R (R Z3121 u92 92) u116 116),Z7714,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z595 u75 75) u92 92),Z5077,(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R u28 Z1290 28),(R Z5720 u43 43),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u100 Z2286 100),Z6422,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4581,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z828 1),Z5229,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1703 65),(R Z5839 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,Z6764,Z2632,Z2632⟩⟩,⟨⟨(R Z298 u69 69),Z4792,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z974,Z5377,Z974,Z974⟩,⟨(R (R Z1919 u69 69) u109 109),Z6078,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u104 Z2914 104),(R (R Z7292 u75 75) u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z476,Z4914,Z476,Z476⟩,⟨(R u7 Z1137 7),(R (R Z5484 u109 109) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2131 u109 109),(R Z6288 u116 116),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u63 Z3231 63),(R Z7794 u116 116),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z631,Z5096,Z631,Z631⟩,⟨(R (R Z1389 u89 89) u92 92),Z5750,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R u126 Z2393 126),Z6470,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4642 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z887,(R Z5285 u109 109),Z887,Z887⟩,⟨Z1746,(R Z5864 u117 117),Z1746,Z1746⟩,⟨Z2671,(R Z6837 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z322 71),Z4811,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z990 28),(R Z5395 u109 109),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1960,Z6120,Z1960,Z1960⟩,⟨(R u121 Z2955 121),(R Z7486 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z492,Z4959,Z492,Z492⟩,⟨(R u71 Z1174 71),(R Z5504 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2185,Z6334,Z2185,Z2185⟩,Z3324⟩,⟨⟨Z683,Z5152,Z683,Z683⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5771,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2454,Z6570,Z2454,Z2454⟩,Z3794⟩⟩,⟨⟨⟨Z141,Z4748,Z141,Z141⟩,⟨Z910,Z5305,Z910,Z910⟩,⟨(R u100 Z1793 100),Z5988,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6991,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4864 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1046,Z5420,Z1046,Z1046⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6180 u75 75),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z3033 57),(R Z7603 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u28 Z556 28),(R Z5043 u117 117),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1215,Z5572,Z1215,Z1215⟩,⟨Z2269,Z6376,Z2269,Z2269⟩,Z3385⟩,⟨⟨(R u7 Z722 7),Z5172,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u32 Z1554 32),(R (R Z5794 u43 43) u109 109),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u57 Z2512 57),Z6628,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4313,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z799,(R Z5204 u117 117),Z799,Z799⟩,⟨(R u1 Z1666 1),(R Z5821 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2610 u116 116),(R Z6710 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z268,Z4777,Z268,Z268⟩,⟨Z954,Z5338,Z954,Z954⟩,⟨Z1873,Z6046,Z1873,Z1873⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7224 u75 75),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z450,Z4887,Z450,Z450⟩,⟨Z1103,(R Z5469 u117 117),Z1103,Z1103⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6244,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u126 Z3197 126),(R Z7732 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z599,Z5081,Z599,Z599⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),(R Z5729 u109 109),(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨Z2306,Z6434,Z2306,Z2306⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4598 u43 43),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),Z5266,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1717,Z5844,Z1717,Z1717⟩,⟨Z2657,Z6789,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z306 7),Z4796,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z978 28),(R (R Z5382 u43 43) u109 109),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z6092,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨(R u57 Z2939 57),Z7367,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z480,(R Z4929 u109 109),Z480,Z480⟩,⟨(R u7 Z1145 7),Z5489,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,Z6298,Z2151,Z2151⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z7827,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z5100,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5756 u43 43),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u63 Z2404 63),(R Z6488 u116 116),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4662,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z895,(R Z5289 u109 109),Z895,Z895⟩,⟨(R u100 Z1753 100),Z5960,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2679,Z6878,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z330 71),Z4849,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1008,Z5400,Z1008,Z1008⟩,⟨(R u104 Z1966 104),Z6136,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2961 121),(R Z7499 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4963,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u32 Z1187 32),(R Z5538 u117 117),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2220,(R Z6344 u116 116),Z2220,Z2220⟩,Z3351⟩,⟨⟨(R Z701 u94 94),(R (R Z5157 u43 43) u109 109),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1459,Z5777,Z1459,Z1459⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6586,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z3823⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4753,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z914,Z5313,Z914,Z914⟩,⟨(R u100 Z1799 100),Z6000,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u126 Z2815 126),Z7064,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4869 u43 43),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1054,Z5425,Z1054,Z1054⟩,⟨(R u71 Z2019 71),(R Z6192 u75 75),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3058 121),Z7627,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z561,(R Z5052 u117 117),Z561,Z561⟩,⟨Z1227,(R Z5577 u117 117),Z1227,Z1227⟩,⟨(R u100 Z2273 100),Z6390,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3412⟩,⟨⟨(R u71 Z739 71),Z5178,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u63 (R u32 Z1560 32) 63),(R Z5799 u43 43),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R u121 Z2541 121),(R Z6648 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4362,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z809 u96 96),(R Z5213 u43 43),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u1 Z1678 1),(R Z5826 u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2617,Z6733,Z2617,Z2617⟩⟩,⟨⟨Z288,Z4781,Z288,Z288⟩,⟨Z966,Z5366,Z966,Z966⟩,⟨Z1879,Z6054,Z1879,Z1879⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7246 u75 75) u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z461,Z4892,Z461,Z461⟩,⟨(R Z1123 u94 94),(R Z5474 u43 43),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z2080 104),Z6260,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u126 Z3202 126),Z7776,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z615,Z5085,Z615,Z615⟩,⟨(R u28 Z1346 28),Z5735,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6444 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4614 u43 43),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z859 u89 89),Z5274,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1732,Z5850,Z1732,Z1732⟩,⟨(R Z2661 u116 116),Z6795,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z311 7),Z4803,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z982,(R (R Z5386 u43 43) u117 117),Z982,Z982⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6100,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2946 57),Z7440,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z484,Z4945,Z484,Z484⟩,⟨(R u71 Z1158 71),Z5494,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6308,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R (R Z3315 u96 96) u127 127),Z7841,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨Z653,Z5138,Z653,Z653⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5761 u109 109),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u63 Z2417 63),Z6504,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3649⟩⟩,⟨⟨⟨Z87,Z4702,Z87,Z87⟩,⟨Z902,Z5295,Z902,Z902⟩,⟨Z1757,Z5970,Z1757,Z1757⟩,⟨(R Z2690 u36 36),(R Z6906 u75 75),(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨Z334,Z4854,Z334,Z334⟩,⟨(R (R Z1020 u92 92) u116 116),Z5405,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u7 Z1990 7),Z6158,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7553,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z548,(R Z4975 u117 117),Z548,Z548⟩,⟨(R u32 Z1197 32),(R (R Z5551 u43 43) u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2239 u75 75),Z6352,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3357⟩,⟨⟨Z705,(R (R Z5161 u43 43) u117 117),Z705,Z705⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5783 u117 117),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u104 Z2489 104),(R Z6596 u116 116),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3866⟩⟩,⟨⟨⟨Z184,(R Z4760 u109 109),Z184,Z184⟩,⟨Z919,(R Z5319 u109 109),Z919,Z919⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6016,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2825,(R Z7179 u75 75),Z2825,Z2825⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4873 u43 43),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5454,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z6208 u75 75),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨Z3071,Z7656,Z3071,Z3071⟩⟩,⟨⟨(R u28 Z565 28),(R Z5065 u109 109),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1232 u96 96),(R Z5582 u117 117),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u100 Z2277 100),Z6398,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3424⟩,⟨⟨(R u71 Z751 71),Z5184,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5804 u43 43),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2556 u117 117),Z6662,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4526,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z5217,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R (R Z5832 u109 109) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2622,(R Z6753 u75 75),Z2622,Z2622⟩⟩,⟨⟨(R Z294 u69 69),Z4788,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z970,Z5371,Z970,Z970⟩,⟨Z1894,Z6068,Z1894,Z1894⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7261 u75 75),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z469,(R Z4898 u117 117),Z469,Z469⟩,⟨(R Z1128 u94 94),(R Z5478 u43 43),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2117 121),Z6272,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7783,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z623,Z5092,Z623,Z623⟩,⟨Z1358,(R Z5743 u117 117),Z1358,Z1358⟩,⟨(R u126 Z2386 126),Z6460,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4633 u109 109) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z877,(R Z5279 u43 43),Z877,Z877⟩,⟨(R u100 Z1740 100),(R Z5857 u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2665,Z6815,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z317 7),Z4807,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z986,(R Z5391 u109 109),Z986,Z986⟩,⟨(R u104 Z1952 104),Z6110,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2950 121),Z7458,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z488,Z4952,Z488,Z488⟩,⟨(R u71 Z1167 71),(R Z5499 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2175,Z6322,Z2175,Z2175⟩,⟨Z3320,(R Z7852 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5146,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5766 u109 109),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6520,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4735,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z906,Z5300,Z906,Z906⟩,⟨(R (R Z1787 u36 36) u43 43),Z5978,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2738,Z6928,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z339 7),(R Z4860 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1025,Z5410,Z1025,Z1025⟩,⟨(R u7 Z1996 7),(R Z6172 u75 75),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),Z7587,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u28 Z552 28),(R Z5027 u43 43),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u32 Z1202 32),(R Z5561 u109 109),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2254,Z6366,Z2254,Z2254⟩,Z3376⟩,⟨⟨(R u7 Z714 7),(R Z5167 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1496 u89 89) u94 94),(R (R Z5790 u43 43) u109 109),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R u104 Z2500 104),Z6618,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3990⟩⟩,⟨⟨⟨Z188,(R Z4764 u117 117),Z188,Z188⟩,⟨Z941,(R Z5323 u117 117),Z941,Z941⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6026,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u63 Z2836 63),(R Z7193 u75 75),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4878 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1077,Z5458,Z1077,Z1077⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6224 u75 75),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7682,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z587,(R Z5069 u117 117),Z587,Z587⟩,⟨(R u57 Z1242 57),Z5714,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2282 100),Z6408,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3430⟩,⟨⟨(R u32 Z774 32),Z5190,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1605 u127 127),(R Z5809 u43 43),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6670,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4270⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4298 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z791,Z5201,Z791,Z791⟩,⟨(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R Z5818 u109 109),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160)⟩,⟨Z2605,(R Z6702 u116 116),Z2605,Z2605⟩⟩,⟨⟨Z247,Z4770,Z247,Z247⟩,⟨Z948,Z5334,Z948,Z948⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6040,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2857,(R (R Z7200 u75 75) u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z431 65),Z4884,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5466,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2070 104),Z6236,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R Z3123 u92 92) u116 116),Z7722,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z5078,(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R u28 Z1291 28),(R (R Z5721 u43 43) u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2287,Z6424,Z2287,Z2287⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4582,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z830 1),(R Z5231 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1704 65),Z5840,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2635 u179 179),Z6775,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u7 Z303 7),Z4793,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u28 Z975 28),(R Z5378 u117 117),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6080,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u104 Z2920 104),Z7298,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z477,Z4915,Z477,Z477⟩,⟨(R u7 Z1139 7),(R Z5485 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z6292,Z2136,Z2136⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z7795,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z637,Z5097,Z637,Z637⟩,⟨(R (R (R Z1390 u75 75) u89 89) u92 92),(R (R Z5753 u43 43) u109 109),(R (R (R Z1390 u75 75) u89 89) u92 92),(R (R (R Z1390 u75 75) u89 89) u92 92)⟩,⟨(R u126 Z2394 126),Z6472,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4643 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z891,(R Z5286 u109 109),Z891,Z891⟩,⟨(R u100 Z1749 100),Z5866,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2673,Z6838,Z2673,Z2673⟩⟩,⟨⟨(R u71 Z327 71),(R Z4817 u43 43),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z997,Z5397,Z997,Z997⟩,⟨(R u104 Z1962 104),Z6124,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2956 121),Z7487,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z514,Z4960,Z514,Z514⟩,⟨(R u71 Z1175 71),Z5506,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2186,Z6336,Z2186,Z2186⟩,Z3325⟩,⟨⟨Z689,(R Z5153 u117 117),Z689,Z689⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5772,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2461,Z6572,Z2461,Z2461⟩,Z3795⟩⟩,⟨⟨⟨Z162,Z4749,Z162,Z162⟩,⟨Z911,(R Z5307 u117 117),Z911,Z911⟩,⟨(R u100 Z1794 100),Z5994,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u126 Z2809 126),Z7002,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4865,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1047,(R Z5422 u43 43),Z1047,Z1047⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6184 u75 75),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z3046 121),Z7604,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z557,Z5044,Z557,Z557⟩,⟨Z1220,(R Z5573 u117 117),Z1220,Z1220⟩,⟨(R u100 Z2270 100),Z6378,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3386⟩,⟨⟨(R u7 Z723 7),(R Z5174 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u32 Z1555 32),(R Z5796 u43 43),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 Z2518 57),Z6632,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4334 u43 43),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z802,Z5206,Z802,Z802⟩,⟨(R u1 Z1672 1),(R Z5823 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2611,(R Z6712 u116 116),Z2611,Z2611⟩⟩,⟨⟨Z269,Z4778,Z269,Z269⟩,⟨Z958,Z5363,Z958,Z958⟩,⟨Z1874,Z6048,Z1874,Z1874⟩,⟨(R Z2874 u117 117),(R (R Z7225 u75 75) u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z453,Z4889,Z453,Z453⟩,⟨Z1105,Z5470,Z1105,Z1105⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6246,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u126 Z3198 126),Z7772,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z605,Z5082,Z605,Z605⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),(R Z5730 u109 109),(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨Z2308,Z6436,Z2308,Z2308⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4602 u43 43),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R Z5268 u43 43),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1720,Z5845,Z1720,Z1720⟩,⟨Z2658,Z6790,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z308 7),Z4797,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u28 Z979 28),(R Z5383 u43 43),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1924,(R Z6094 u116 116),Z1924,Z1924⟩,⟨(R u57 Z2940 57),Z7392,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z481,Z4937,Z481,Z481⟩,⟨(R u7 Z1146 7),(R Z5490 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6300,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3301 126),(R Z7830 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5110,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u28 Z1398 28),(R (R Z5757 u43 43) u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u63 Z2409 63),Z6492,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4666,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z897,(R Z5290 u109 109),Z897,Z897⟩,⟨(R u100 Z1754 100),(R Z5962 u75 75),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2681,(R Z6883 u116 116),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z331 71),(R Z4850 u43 43),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1017 u92 92),Z5401,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1968,Z6138,Z1968,Z1968⟩,⟨(R u121 (R Z2964 u89 89) 121),Z7508,(R u121 (R Z2964 u89 89) 121),(R u121 (R Z2964 u89 89) 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4964,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u32 Z1193 32),Z5540,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2236,Z6346,Z2236,Z2236⟩,Z3352⟩,⟨⟨(R Z702 u94 94),(R Z5158 u43 43),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1461,(R Z5779 u117 117),Z1461,Z1461⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6588,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z3824⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4757,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z915,Z5316,Z915,Z915⟩,⟨Z1805,Z6004,Z1805,Z1805⟩,⟨(R u126 Z2816 126),Z7078,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4870 u43 43),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1060,Z5426,Z1060,Z1060⟩,⟨(R u71 Z2021 71),(R Z6200 u75 75),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3059 121),(R Z7630 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u28 Z562 28),Z5054,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1229 u96 96),Z5578,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2274,Z6392,Z2274,Z2274⟩,Z3413⟩,⟨⟨(R u71 Z740 71),Z5180,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u63 Z1566 63),(R Z5800 u43 43),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2542 121),Z6650,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4390 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z810 u96 96),(R Z5214 u109 109),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u65 Z1689 65),(R (R Z5828 u109 109) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,Z6744,Z2619,Z2619⟩⟩,⟨⟨Z290,Z4782,Z290,Z290⟩,⟨Z967,Z5367,Z967,Z967⟩,⟨Z1885,Z6056,Z1885,Z1885⟩,⟨Z2878,(R Z7247 u75 75),Z2878,Z2878⟩⟩,⟨⟨Z464,(R Z4894 u117 117),Z464,Z464⟩,⟨(R Z1124 u94 94),(R Z5475 u43 43),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2083,Z6262,Z2083,Z2083⟩,⟨(R u126 Z3204 126),Z7778,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z618,Z5086,Z618,Z618⟩,⟨(R u28 Z1347 28),Z5736,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6446,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4622 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,Z5275,Z864,Z864⟩,⟨(R Z1734 u36 36),(R Z5853 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2662 u116 116),(R Z6804 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4804 u43 43),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z983,(R Z5387 u43 43),Z983,Z983⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6104 u75 75),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2947 57),(R Z7442 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z485,Z4946,Z485,Z485⟩,⟨(R u71 Z1161 71),(R Z5495 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2164,Z6316,Z2164,Z2164⟩,⟨Z3317,(R Z7849 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z654,Z5141,Z654,Z654⟩,⟨(R u28 Z1403 28),(R Z5762 u109 109),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2432,Z6508,Z2432,Z2432⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4714 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z903,Z5296,Z903,Z903⟩,⟨Z1758,Z5972,Z1758,Z1758⟩,⟨(R Z2691 u36 36),(R Z6916 u75 75),(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u7 Z335 7),Z4856,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5406,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u7 Z1992 7),Z6160,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7563,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u28 Z549 28),Z4977,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1198,(R Z5552 u43 43),Z1198,Z1198⟩,⟨(R Z2240 u75 75),Z6354,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3372⟩,⟨⟨(R u7 Z707 7),(R Z5162 u43 43),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5784 u117 117),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u104 Z2495 104),Z6600,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3868⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4761,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z926,Z5320,Z926,Z926⟩,⟨(R u100 Z1846 100),Z6020,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2826,(R Z7187 u75 75),Z2826,Z2826⟩⟩,⟨⟨Z387,(R Z4874 u43 43),Z387,Z387⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5455 u43 43),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u104 Z2058 104),(R Z6212 u75 75),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u28 Z3080 28),Z7657,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u28 Z566 28),Z5066,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1233 u96 96),Z5584,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2278,Z6400,Z2278,Z2278⟩,Z3425⟩,⟨⟨(R Z754 u75 75),Z5185,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5805 u43 43),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2560,Z6664,Z2560,Z2560⟩,(R Z4222 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4535,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),(R Z5218 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),(R (R Z5833 u109 109) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R Z6755 u75 75),Z2623,Z2623⟩⟩,⟨⟨(R Z295 u69 69),Z4789,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z971,(R Z5373 u43 43),Z971,Z971⟩,⟨Z1895,Z6070,Z1895,Z1895⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z7262 u75 75),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z470,(R Z4899 u117 117),Z470,Z470⟩,⟨Z1129,(R Z5479 u43 43),Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z6280,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 Z3228 63),Z7791,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z625,(R Z5093 u43 43),Z625,Z625⟩,⟨Z1359,Z5744,Z1359,Z1359⟩,⟨(R u126 Z2388 126),Z6462,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4634 u109 109) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z879,(R (R Z5281 u43 43) u117 117),Z879,Z879⟩,⟨(R u100 Z1741 100),(R Z5858 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2667,(R Z6816 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z319 71),Z4808,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z987 28),(R Z5392 u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u104 Z1953 104),Z6112,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2951 121),(R Z7459 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z489,Z4955,Z489,Z489⟩,⟨(R u71 Z1169 71),Z5500,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,Z6324,Z2177,Z2177⟩,Z3321⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5148 u43 43),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u28 Z1409 28),Z5768,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6524,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4742 u43 43),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,Z5301,Z907,Z907⟩,⟨(R Z1788 u36 36),Z5980,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6942,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z340 7),Z4861,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1027,(R Z5412 u117 117),Z1027,Z1027⟩,⟨(R u7 Z1997 7),(R Z6174 u75 75),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),Z7598,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z553,Z5036,Z553,Z553⟩,⟨Z1205,(R (R Z5562 u109 109) u117 117),Z1205,Z1205⟩,⟨Z2255,Z6368,Z2255,Z2255⟩,Z3378⟩,⟨⟨(R u7 Z716 7),(R (R Z5168 u109 109) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1497 u94 94),(R (R Z5791 u43 43) u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2503,Z6620,Z2503,Z2503⟩,(R Z4014 u43 43)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4765,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z942,Z5324,Z942,Z942⟩,⟨(R u100 Z1853 100),Z6028,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2837,(R Z7194 u75 75),Z2837,Z2837⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4879 u109 109) u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1079,Z5459,Z1079,Z1079⟩,⟨(R u104 Z2064 104),(R (R Z6226 u75 75) u116 116),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z3118 u116 116),Z7701,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z590,Z5070,Z590,Z590⟩,⟨(R u57 Z1248 57),Z5715,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2283 100),Z6416,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3441⟩,⟨⟨(R u32 Z777 32),Z5193,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R (R Z5811 u43 43) u117 117),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6672,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4278 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4302,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z795,Z5202,Z795,Z795⟩,⟨Z1659,(R (R Z5819 u109 109) u117 117),Z1659,Z1659⟩,⟨(R Z2607 u116 116),(R Z6704 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z259,(R Z4775 u43 43),Z259,Z259⟩,⟨Z950,Z5335,Z950,Z950⟩,⟨(R (R u100 Z1868 100) u116 116),Z6042,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2858,(R Z7201 u75 75),Z2858,Z2858⟩⟩,⟨⟨(R (R Z436 u75 75) u89 89),(R Z4885 u117 117),(R (R Z436 u75 75) u89 89),(R (R Z436 u75 75) u89 89)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5467,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2071 104),Z6238,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7727,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z597 u75 75) u92 92),(R Z5079 u43 43),(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R u28 Z1302 28),(R Z5722 u43 43),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u100 Z2288 100),Z6426,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3488⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4590 u43 43) u109 109),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z840 65),(R Z5259 u43 43),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,Z5841,Z1706,Z1706⟩,⟨Z2652,Z6782,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z304 7),Z4794,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z976,Z5379,Z976,Z976⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z6086,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨(R u104 Z2924 104),Z7303,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨Z478,Z4919,Z478,Z478⟩,⟨(R u7 Z1141 7),(R Z5486 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2140,Z6294,Z2140,Z2140⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z7796 u116 116),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R Z646 u69 69),(R Z5098 u117 117),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R (R Z1391 u75 75) u89 89) u92 92),(R Z5754 u43 43),(R (R (R Z1391 u75 75) u89 89) u92 92),(R (R (R Z1391 u75 75) u89 89) u92 92)⟩,⟨(R Z2396 u109 109),Z6480,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4655,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z892,(R Z5287 u109 109),Z892,Z892⟩,⟨(R u100 Z1750 100),(R Z5869 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2675,Z6852,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z328 71),Z4820,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z999,Z5398,Z999,Z999⟩,⟨(R u104 Z1963 104),Z6128,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2958 121),(R Z7488 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4961,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1182,(R Z5534 u109 109),Z1182,Z1182⟩,⟨Z2187,Z6340,Z2187,Z2187⟩,Z3326⟩,⟨⟨Z691,Z5154,Z691,Z691⟩,⟨(R u28 Z1414 28),Z5774,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6576,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z3799⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4751,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z912,(R Z5308 u117 117),Z912,Z912⟩,⟨(R u100 Z1796 100),Z5996,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u126 Z2812 126),Z7031,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4866,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1049,(R Z5423 u109 109),Z1049,Z1049⟩,⟨(R u71 Z2016 71),(R Z6186 u75 75),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3047 121),Z7615,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u28 Z558 28),Z5048,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1221,Z5574,Z1221,Z1221⟩,⟨Z2271,Z6380,Z2271,Z2271⟩,Z3388⟩,⟨⟨(R u7 Z725 7),Z5175,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 (R u32 Z1557 32) 63),(R Z5797 u43 43),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R u57 Z2525 57),Z6644,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4342,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z807 u96 96),Z5211,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u1 Z1674 1),(R (R Z5824 u109 109) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2612 u116 116),Z6727,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z270,Z4779,Z270,Z270⟩,⟨Z961,(R Z5364 u43 43),Z961,Z961⟩,⟨Z1876,Z6050,Z1876,Z1876⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7229 u75 75),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z456,(R Z4890 u117 117),Z456,Z456⟩,⟨Z1108,Z5471,Z1108,Z1108⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6248,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u126 Z3200 126),Z7773,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z606,Z5083,Z606,Z606⟩,⟨(R (R Z1340 u92 92) u94 94),Z5733,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2310,Z6440,Z2310,Z2310⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4603 u43 43),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z853 65),Z5270,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1729,(R Z5847 u117 117),Z1729,Z1729⟩,⟨Z2659,(R Z6791 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z309 7),Z4799,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z980,(R Z5384 u43 43),Z980,Z980⟩,⟨Z1931,(R Z6096 u116 116),Z1931,Z1931⟩,⟨(R u57 Z2941 57),Z7420,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z482,Z4942,Z482,Z482⟩,⟨(R u7 Z1148 7),Z5491,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6302,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3302 126),Z7831,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z5111 u117 117),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5758 u43 43),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u63 Z2411 63),Z6500,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4686,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z899,Z5292,Z899,Z899⟩,⟨Z1755,(R Z5964 u75 75),Z1755,Z1755⟩,⟨Z2684,Z6897,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z332 71),Z4852,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5403,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1975,Z6144,Z1975,Z1975⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7520 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z546,Z4968,Z546,Z546⟩,⟨Z1194,(R Z5542 u43 43),Z1194,Z1194⟩,⟨(R Z2237 u75 75),Z6348,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3353⟩,⟨⟨(R Z703 u94 94),(R Z5159 u43 43),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1464,Z5780,Z1464,Z1464⟩,⟨(R u104 Z2485 104),Z6592,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3825⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4758,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z916,Z5317,Z916,Z916⟩,⟨Z1808,Z6008,Z1808,Z1808⟩,⟨(R u126 Z2818 126),(R Z7172 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4871 u43 43),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1070 u69 69),(R Z5427 u117 117),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2022 71),(R Z6202 u75 75),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3060 121),Z7631,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u28 Z563 28),Z5058,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1230 u96 96),Z5579,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2275,(R Z6394 u116 116),Z2275,Z2275⟩,Z3415⟩,⟨⟨(R u71 Z745 71),Z5181,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1590,(R Z5802 u43 43),Z1590,Z1590⟩,⟨(R u121 Z2547 121),Z6652,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4154 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4405 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,Z5215,Z811,Z811⟩,⟨(R u65 Z1692 65),(R Z5829 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,(R Z6748 u75 75),Z2620,Z2620⟩⟩,⟨⟨Z291,Z4784,Z291,Z291⟩,⟨Z968,Z5368,Z968,Z968⟩,⟨Z1888,Z6060,Z1888,Z1888⟩,⟨Z2885,(R Z7257 u75 75),Z2885,Z2885⟩⟩,⟨⟨Z465,Z4895,Z465,Z465⟩,⟨(R Z1126 u94 94),(R Z5476 u43 43),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),Z6264,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3205 126),(R Z7780 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z620,Z5088,Z620,Z620⟩,⟨(R u28 Z1349 28),Z5740,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6448,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4630 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z868,(R (R Z5277 u43 43) u109 109),Z868,Z868⟩,⟨(R Z1735 u36 36),Z5854,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2663 u116 116),Z6805,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4805 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z984 28),(R Z5388 u43 43),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6106,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7443,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z486,Z4947,Z486,Z486⟩,⟨(R u71 Z1163 71),Z5496,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2166,Z6318,Z2166,Z2166⟩,⟨Z3318,Z7850,Z3318,Z3318⟩⟩,⟨⟨Z657,Z5142,Z657,Z657⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R Z5764 u109 109) u117 117),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2434,Z6512,Z2434,Z2434⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4722,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z904,Z5298,Z904,Z904⟩,⟨Z1763,Z5974,Z1763,Z1763⟩,⟨Z2731,Z6920,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z336 7),Z4857,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5408 u117 117),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u7 Z1993 7),Z6166,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,(R Z7566 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z550,(R Z5023 u43 43),Z550,Z550⟩,⟨(R u32 Z1200 32),(R Z5556 u43 43),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2241 u75 75),Z6356,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3373⟩,⟨⟨(R u7 Z710 7),(R Z5163 u43 43),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1487,Z5786,Z1487,Z1487⟩,⟨(R u104 Z2498 104),Z6608,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3978⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4762,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z938,Z5321,Z938,Z938⟩,⟨(R u100 Z1848 100),(R Z6022 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2827 63),(R Z7190 u75 75),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4876 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5456 u109 109),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u104 Z2059 104),(R Z6218 u75 75),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u28 Z3081 28),Z7659,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z583,Z5067,Z583,Z583⟩,⟨(R Z1234 u96 96),Z5710,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u100 Z2279 100),Z6402,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3427⟩,⟨⟨Z758,(R Z5187 u117 117),Z758,Z758⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5807 u43 43) u117 117),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2563,(R Z6666 u116 116),Z2563,Z2563⟩,Z4226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4554 u43 43),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z825 1),Z5220,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1700 65),(R Z5835 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2626,(R Z6760 u75 75),Z2626,Z2626⟩⟩,⟨⟨(R Z296 u69 69),(R Z4790 u43 43),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u28 Z972 28),Z5375,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1897,Z6074,Z1897,Z1897⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R Z7263 u75 75) u116 116),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z472,Z4901,Z472,Z472⟩,⟨(R u7 Z1132 7),(R Z5481 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2123 121),Z6284,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 Z3229 63),(R Z7792 u116 116),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z626,(R Z5094 u109 109),Z626,Z626⟩,⟨Z1385,Z5745,Z1385,Z1385⟩,⟨(R u126 Z2390 126),Z6464,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4638 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z882,(R Z5282 u43 43),Z882,Z882⟩,⟨Z1743,Z5860,Z1743,Z1743⟩,⟨Z2668,Z6832,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z320 71),(R Z4809 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z988 28),(R (R Z5393 u109 109) u117 117),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u104 Z1954 104),Z6116,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2952 121),(R Z7472 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z490,Z4956,Z490,Z490⟩,⟨(R u71 Z1171 71),Z5501,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,Z6326,Z2180,Z2180⟩,Z3322⟩,⟨⟨Z679,Z5150,Z679,Z679⟩,⟨(R u28 Z1410 28),Z5769,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2452 u127 127),(R Z6528 u116 116),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4745,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z908,(R Z5303 u117 117),Z908,Z908⟩,⟨(R (R Z1790 u36 36) u43 43),Z5984,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6943,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z342 7),Z4862,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1032,(R Z5413 u117 117),Z1032,Z1032⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6176 u75 75),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7601,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u28 Z554 28),Z5040,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1209,(R Z5564 u109 109),Z1209,Z1209⟩,⟨Z2258,Z6370,Z2258,Z2258⟩,Z3382⟩,⟨⟨(R u7 Z719 7),(R Z5169 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1498 u89 89) u94 94),(R (R (R Z5792 u43 43) u109 109) u117 117),(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨Z2507,(R Z6622 u116 116),Z2507,Z2507⟩,(R Z4018 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4766,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,Z5325,Z943,Z943⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6030,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u63 Z2839 63),(R Z7195 u75 75),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4880 u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1082,(R Z5460 u117 117),Z1082,Z1082⟩,⟨(R u104 (R u100 Z2067 100) 104),(R (R Z6228 u75 75) u116 116),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7703 u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z593 u75 75) u92 92),Z5071,(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R u57 Z1254 57),(R Z5718 u43 43),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2284,Z6418,Z2284,Z2284⟩,Z3443⟩,⟨⟨Z780,Z5197,Z780,Z780⟩,⟨(R u32 (R u28 Z1612 28) 32),(R (R Z5812 u43 43) u117 117),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6690,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4282 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38991 ok38991)
