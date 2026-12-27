import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s15624 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8855464081656258527296) (lf 155653) (lf 155653)) (lf 1613893) (lf 1080995317913796782) (lf 774702703623634968)) (node (node (lf 1543675923) (lf 16844718102) (lf 1543675923) (lf 1543675923)) (lf 16040730831) (lf 1941693) (lf 8633895976193365557292)) (node (node (lf 1297089473536073758) (lf 1130534362313244752) (lf 1297089473536073758) (lf 1297089473536073758)) (lf 136903762043033) (lf 3522861) (lf 864791188308705334)) (node (node (lf 3959857203) (lf 130856380121176) (lf 3959857203) (lf 3959857203)) (lf 1603336999258325028) (lf 3375481) (lf 5637734458))) (node (node (node (lf 873787397950750852) (lf 1053959967663112276) (lf 873787397950750852) (lf 873787397950750852)) (lf 126458200121538) (lf 811059) (lf 8855256894083166552088)) (node (node (lf 47830433718291) (lf 2056224) (lf 47830433718291) (lf 47830433718291)) (lf 15101206673) (lf 3350935) (lf 9150449846254446313516)) (node (node (lf 1324087980348203042) (lf 13153894422) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 1826911) (lf 3522881) (lf 8412580088802280210486)) (node (lf 30239992635415) (lf 16711999717) (lf 83566776221707) (lf 1035947767908483130))) (node (node (node (lf 106507) (lf 1080992560946430036) (lf 106507) (lf 106507)) (lf 15772278987) (lf 2007269) (lf 8265006119719660945432)) (node (node (lf 50031738707987) (lf 138004682096678) (lf 50031738707987) (lf 50031738707987)) (lf 1761367) (lf 3178773) (lf 8043600170231632674868)) (node (node (lf 26941055082509) (lf 13959299108) (lf 26941055082509) (lf 26941055082509)) (lf 53332689952801) (lf 3391829) (lf 1080963973643927606)) (node (lf 4362559519) (lf 13355938164155175485482) (lf 864791188308672523) (lf 963875879145504832))) (node (node (node (lf 647199) (lf 9150639029324633423974) (lf 647199) (lf 647199)) (lf 129755929673868) (lf 206716307161176) (lf 8265105198911463276568)) (node (node (lf 12617678988) (lf 16443293766) (lf 12617678988) (lf 12617678988)) (lf 53332287348809) (lf 3244321) (lf 8265006135112823734324)) (node (node (lf 3154468903) (lf 13153894448) (lf 3154468903) (lf 3154468903)) (lf 7181492323) (lf 3457383) (lf 8486529194683838267446)) (node (lf 17181450428) (lf 1957999) (lf 1026926274868150283) (lf 8412679173491640680512)))) (node (node (node (node (lf 548875) (lf 9150620994035402981440) (lf 548875) (lf 548875)) (lf 15369543875) (lf 1076488969238724782) (lf 8633850929201975492632)) (node (node (lf 10403094675) (lf 138004682096662) (lf 10403094675) (lf 10403094675)) (lf 14966972615) (lf 17249018097) (lf 94563637608492)) (node (node (lf 2885984291) (lf 93467883945996) (lf 2885984291) (lf 2885984291)) (lf 136354476007576) (lf 3309873) (lf 981884780365168694)) (node (node (lf 12148170899) (lf 8191291228506517274698) (lf 12148170899) (lf 12148170899)) (lf 1892455) (lf 3473785) (lf 128649974579258))) (node (node (node (lf 2483200005) (lf 1035947767908483156) (lf 2483200005) (lf 2483200005)) (lf 48933166964805) (lf 2007267) (lf 83568521330712)) (node (node (lf 10256777031044749778962) (lf 16844718116) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 5839167571) (lf 3178765) (lf 1053936877918814252)) (node (node (lf 90067113590792198824411146) (lf 10335076378) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 6376054863) (lf 3260743) (lf 9150449851752004452406)) (node (lf 16510279858) (lf 2040039) (lf 1080947480969019403) (lf 1026943867054456890))) (node (node (node (lf 1155211) (lf 9150593986731289870426) (lf 1155211) (lf 1155211)) (lf 129207314768067) (lf 8121147479) (lf 8855301930079440338968)) (node (node (lf 85232590957989897410068490) (lf 1130514568553513002) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 103367511432038939215151174) (lf 3162391) (lf 864790088797077556)) (node (node (lf 103915460059277) (lf 13153894438) (lf 103915460059277) (lf 103915460059277)) (lf 141302345490649) (lf 3359063) (lf 8634040096878999814198)) (node (lf 532535) (lf 9224444023324234301610) (lf 4832313355) (lf 1053947873035092032))) (node (node (node (lf 1695889) (lf 1130496974353940492) (lf 1695889) (lf 1695889)) (lf 5436465223) (lf 16712130777) (lf 8634103130781108699160)) (node (node (lf 270367) (lf 16846028880) (lf 270367) (lf 270367)) (lf 53332287332425) (lf 3211559) (lf 98961684234292)) (node (node (lf 909359) (lf 972885277557686320) (lf 909359) (lf 909359)) (lf 15772459235) (lf 3457387) (lf 8855473083357955145782)) (node (lf 4765294659) (lf 7584211047) (lf 1116998268757737483) (lf 9150548936441364922432)))) (node (node (node (node (lf 1138821) (lf 117653516222536) (lf 1138821) (lf 1138821)) (lf 56630151028807) (lf 202317723713584) (lf 810731500642664472)) (node (node (lf 46732801155093) (lf 1130512368456482842) (lf 46732801155093) (lf 46732801155093)) (lf 62127843434569) (lf 17248952513) (lf 1116987273641410604)) (node (node (lf 29140078338083) (lf 7969885229540465754124) (lf 29140078338083) (lf 29140078338083)) (lf 122610245001371) (lf 3473717) (lf 1053942375476838454)) (node (lf 169328347856932) (lf 13208400238163494748198) (lf 3219847) (lf 123151745450042))) (node (node (node (lf 1220741) (lf 1026943867054456916) (lf 1220741) (lf 1220741)) (lf 1477229061188665412) (lf 2023603) (lf 1035911484024504344)) (node (node (lf 18143619768341) (lf 138000118136870) (lf 18143619768341) (lf 18143619768341)) (lf 14698569923) (lf 3293453) (lf 8265123224305089069100)) (node (node (lf 783720904639398026) (lf 13153894432) (lf 783720904639398026) (lf 783720904639398026)) (lf 123710025195679) (lf 3195211) (lf 1080963973643829302)) (node (lf 3959775259) (lf 2040049) (lf 94563637493771) (lf 1080989262411497530))) (node (node (node (lf 1155085) (lf 8855464099248444571744) (lf 1155085) (lf 1155085)) (lf 14027415693) (lf 974903) (lf 1053925882802536472)) (node (node (lf 981871590588432522) (lf 1130534359763107882) (lf 981871590588432522) (lf 981871590588432522)) (lf 999917878962176198) (lf 3326231) (lf 1008905279020417076)) (node (node (lf 1062952877763674252) (lf 14496235558) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 123709958062288) (lf 3318163) (lf 8486484158687564480566)) (node (lf 450591) (lf 15906726117) (lf 125351036928011) (lf 981890277923520576))) (node (node (node (lf 1433759) (lf 137998641659924) (lf 1433759) (lf 1433759)) (lf 6375989323) (lf 2105595) (lf 819749694074175532)) (node (node (lf 6375596059) (lf 16846274670) (lf 6375596059) (lf 6375596059)) (lf 48933972287513) (lf 3326247) (lf 1053941275965423668)) (node (node (lf 62126769446959) (lf 122058944790596) (lf 62126769446959) (lf 62126769446959)) (lf 15504007363) (lf 3408241) (lf 963875879145439290)) (node (lf 13356277955) (lf 61030076833871) (lf 1035947767908483083) (lf 8855419045659984740416)))) (node (node (node (node (lf 1597579) (lf 1117010363385823304) (lf 1597579) (lf 1597579)) (lf 12027736550504854511682) (lf 16175177937) (lf 819738700702728216)) (node (node (lf 10268876933) (lf 16844636192) (lf 10268876933) (lf 10268876933)) (lf 1513271053890756686) (lf 3195139) (lf 8043645201829859950636)) (node (node (lf 55528894341157) (lf 118757188632596) (lf 55528894341157) (lf 55528894341157)) (lf 1126020317460381850) (lf 3440955) (lf 864791189650931766)) (node (lf 134153036538034) (lf 16577847527) (lf 3408255) (lf 131948912214074))) (node (node (node (lf 13221666949) (lf 1117018059967332436) (lf 13221666949) (lf 13221666949)) (lf 58829979607107) (lf 1859763) (lf 864774696171208728)) (node (node (lf 14563877013) (lf 138001997414438) (lf 14563877013) (lf 14563877013)) (lf 5973385237) (lf 3244303) (lf 819754092120686644)) (node (node (lf 1417261) (lf 311332) (lf 1417261) (lf 1417261)) (lf 1008928926708973726) (lf 3211601) (lf 1008906378532257846)) (node (lf 1581245) (lf 1630363545429098570) (lf 98961684070411) (lf 1080992560946430010))) (node (node (node (lf 11611021453) (lf 8855491120846208843872) (lf 11611021453) (lf 11611021453)) (lf 15906513037) (lf 16712130743) (lf 1026904284635758616)) (node (node (lf 10335977612) (lf 138002668585008) (lf 10335977612) (lf 10335977612)) (lf 53332287348821) (lf 3293467) (lf 864790089333997620)) (node (node (lf 3288719403) (lf 11408900138) (lf 3288719403) (lf 3288719403)) (lf 1859683) (lf 3457381) (lf 8486511180285328752694)) (node (lf 175926222913568) (lf 16175177901) (lf 136347495383051) (lf 1053947873035190336))) (node (node (node (lf 1187981) (lf 16442884116) (lf 1187981) (lf 1187981)) (lf 7449862223) (lf 2105581) (lf 7896026213243641315372)) (node (node (lf 14966579355) (lf 1130517869235929162) (lf 14966579355) (lf 14966579355)) (lf 66526963769369) (lf 3375405) (lf 8855419039062914973748)) (node (node (lf 11216124835161333678124) (lf 114362765934666) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 8634112179769926238370) (lf 3359091) (lf 1035933474257109050)) (node (lf 13624729795) (lf 132507192090799) (lf 1053968763756265483) (lf 8634085138372831739968))))) (node (node (node (node (node (lf 286725) (lf 9150611986836148224064) (lf 286725) (lf 286725)) (lf 46734143692867) (lf 8855513644349823500462) (lf 774702704428941336)) (node (node (lf 1812111379) (lf 2007062) (lf 1812111379) (lf 1812111379)) (lf 13893198023) (lf 1153058959936815292) (lf 8855256905078282829868)) (node (node (lf 10625756967207516225560) (lf 9395535884) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 136904298930329) (lf 3178801) (lf 100060390441014)) (node (node (lf 3959873587) (lf 7969930296323065118788) (lf 3959873587) (lf 3959873587)) (lf 195719848296484) (lf 3408249) (lf 123151745351738))) (node (node (node (lf 1409392645) (lf 1080981565829988436) (lf 1409392645) (lf 1409392645)) (lf 126458200178887) (lf 679987) (lf 9150404799263056248856)) (node (node (lf 47830836387863) (lf 138002265882656) (lf 47830836387863) (lf 47830836387863)) (lf 16174948497) (lf 3482023) (lf 94563637723180)) (node (node (lf 1324114368627269666) (lf 13959299094) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 53332690034775) (lf 3547567) (lf 8486367065097252634678)) (node (lf 3691307031) (lf 1892581) (lf 864774695634010123) (lf 1053962166686400570))) (node (node (node (lf 221195) (lf 9150593984532266614870) (lf 221195) (lf 221195)) (lf 14698504387) (lf 2007221) (lf 8412580072309605793816)) (node (node (lf 10404224882845061103626) (lf 138000118186026) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 52232775720983) (lf 3195157) (lf 8264961099116549947444)) (node (node (lf 1351106279510458404) (lf 14496235556) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 6510223393) (lf 3473749) (lf 1116992771199762486)) (node (lf 532539) (lf 131407411765419) (lf 100061195714571) (lf 1008911876090298432))) (node (node (node (lf 1216014783430770698) (lf 9150666050922397696102) (lf 1216014783430770698) (lf 1216014783430770698)) (lf 129756332327052) (lf 25233924214) (lf 8634040080386325397528)) (node (node (lf 1302559) (lf 16443326538) (lf 1302559) (lf 1302559)) (lf 66526963769431) (lf 3277089) (lf 8633941016587685855284)) (node (node (lf 385067) (lf 13288128560) (lf 385067) (lf 385067)) (lf 6913024067) (lf 3359083) (lf 8634103147273783115830)) (node (lf 2097345) (lf 62129856929895) (lf 1035933474257109003) (lf 8486466149786613104704)))) (node (node (node (node (lf 286739) (lf 8855491103254022799424) (lf 286739) (lf 286739)) (lf 15369543813) (lf 1974385) (lf 8855211858086892765208)) (node (node (lf 12013707411) (lf 137999044362266) (lf 12013707411) (lf 12013707411)) (lf 16040714439) (lf 17249018081) (lf 981879282807029804)) (node (node (lf 2886000675) (lf 9395634188) (lf 2886000675) (lf 2886000675)) (lf 1794139) (lf 3375413) (lf 1008906378532044854)) (node (lf 12282388643) (lf 61029808136231) (lf 3506553) (lf 131948912115770))) (node (node (node (lf 4630683653) (lf 1053962166686400596) (lf 4630683653) (lf 4630683653)) (lf 48933703852103) (lf 2007251) (lf 963853888912834584)) (node (node (lf 10256777044239291973655) (lf 2007076) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 6107619411) (lf 3195149) (lf 981879282807242796)) (node (node (lf 90068884478223274941366282) (lf 114359544709146) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6376054815) (lf 3342663) (lf 100061195862070)) (node (lf 16510279858) (lf 16712081637) (lf 810742494416699403) (lf 1053965465221333050))) (node (node (node (lf 1269899) (lf 9150612001129799385178) (lf 1269899) (lf 1269899)) (lf 8634058124478159274122) (lf 8121147447) (lf 83568521445400)) (node (node (lf 14698143899) (lf 1130517867088445482) (lf 14698143899) (lf 14698143899)) (lf 103367511405016791359471638) (lf 3211543) (lf 98960878813236)) (node (node (lf 103365704237196) (lf 13288128550) (lf 103365704237196) (lf 103365704237196)) (lf 141302345490641) (lf 3424599) (lf 8855401025763917086774)) (node (lf 483383) (lf 9224435015574619766954) (lf 5637619723) (lf 1080969471201968192))) (node (node (node (lf 1302667) (lf 137998104920076) (lf 1302667) (lf 1302667)) (lf 6376005711) (lf 1153058410315284696) (lf 8634112137980363456536)) (node (node (lf 6375612447) (lf 16443441240) (lf 6375612447) (lf 6375612447)) (lf 66526963769429) (lf 3227943) (lf 1035926877187407924)) (node (node (lf 16040452267) (lf 108864805060676) (lf 16040452267) (lf 16040452267)) (lf 15369789635) (lf 3539307) (lf 8855491097756464660534)) (node (lf 5033730115) (lf 62129856897071) (lf 125351037141003) (lf 8265123235300205346880)))) (node (node (node (node (lf 1204357) (lf 123151745450056) (lf 1204357) (lf 1204357)) (lf 56630687899719) (lf 202317723467824) (lf 810731501447970840)) (node (node (lf 10182981044251920580612) (lf 1130514567479771162) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 62128917192783) (lf 17248821441) (lf 864785691287486508)) (node (node (lf 55528357404707) (lf 7969903243938975268876) (lf 55528357404707) (lf 55528357404707)) (lf 1126021967331868874) (lf 3522869) (lf 1080963973643714614)) (node (lf 169328347856916) (lf 13208400242012120989734) (lf 3416479) (lf 125351037141050))) (node (node (node (lf 1613957) (lf 1053965465221333076) (lf 1613957) (lf 1613957)) (lf 1477229061658452036) (lf 2056419) (lf 1053925882802421784)) (node (node (lf 48929945346069) (lf 16844718118) (lf 48929945346069) (lf 48929945346069)) (lf 14698569875) (lf 3326221) (lf 8855419034664868462636)) (node (node (lf 1053937981860438154) (lf 13288128544) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 123710025162911) (lf 3244363) (lf 1116992771199664182)) (node (lf 1414162721943142426) (lf 136355549855972) (lf 1035922479140667403) (lf 1117018059967332410))) (node (node (node (lf 1206988890263601156) (lf 9150612004428334268512) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 13624713357) (lf 7986798679) (lf 1116976278525247512)) (node (node (lf 10403094669) (lf 2007088) (lf 10403094669) (lf 10403094669)) (lf 1108004270019068102) (lf 3162395) (lf 1053941275965210676)) (node (node (lf 1062952877763674252) (lf 14898937894) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 140752589668568) (lf 3375461) (lf 8634058111277509328950)) (node (lf 11732417493144888000542) (lf 1941739) (lf 126450682773515) (lf 1008911876090396736))) (node (node (node (lf 1695903) (lf 137998641692692) (lf 1695903) (lf 1695903)) (lf 7449731147) (lf 2056429) (lf 7084369473998944649260)) (node (node (lf 253975) (lf 1130514570432561222) (lf 253975) (lf 253975)) (lf 66526426865689) (lf 3162411) (lf 1080962874132299828)) (node (node (lf 62126769446957) (lf 114362497499206) (lf 62126769446957) (lf 62126769446957)) (lf 15504007331) (lf 3441009) (lf 981890277923356730)) (node (lf 13624713411) (lf 61030076833839) (lf 1035951066443415563) (lf 9150566950839874437184)))) (node (node (node (node (lf 1335443) (lf 1117012562409111624) (lf 1335443) (lf 1335443)) (lf 127008023044291) (lf 17248952529) (lf 7896026202248525037592)) (node (node (lf 12147957909) (lf 138000118136864) (lf 12147957909) (lf 12147957909)) (lf 15101206735) (lf 3260675) (lf 8265006130714777223212)) (node (node (lf 55528357404677) (lf 311318) (lf 55528357404677) (lf 55528357404677)) (lf 794715) (lf 3473723) (lf 7896071254737473241142)) (node (lf 1098981675319574676) (lf 16040911047) (lf 3441023) (lf 136347495596090))) (node (node (node (lf 1253509) (lf 1053968763756265556) (lf 1253509) (lf 1253509)) (lf 12175256455500754599946) (lf 1728691) (lf 864774696976515096)) (node (node (lf 14496768148) (lf 138002265882662) (lf 14496768148) (lf 14496768148)) (lf 48933972254741) (lf 3260687) (lf 7084369478396991160372)) (node (node (lf 26941055131685) (lf 11408850980) (lf 26941055131685) (lf 26941055131685)) (lf 1008928926708908190) (lf 3244369) (lf 1026920777310175286)) (node (lf 1548469) (lf 1630363545429098538) (lf 981883680853491723) (lf 1117021358502264890))) (node (node (node (lf 11610988677) (lf 8634112179761805312100) (lf 11610988677) (lf 11610988677)) (lf 129756332376260) (lf 16577781975) (lf 1053925882802634776)) (node (node (lf 12617728148) (lf 138003608223792) (lf 12617728148) (lf 12617728148)) (lf 48934106603593) (lf 3326235) (lf 864790090139303988)) (node (node (lf 3288719399) (lf 107763548586026) (lf 3288719399) (lf 3288719399)) (lf 6913040483) (lf 3539301) (lf 8634085132875273601078)) (node (lf 1581244) (lf 1941733) (lf 105557948629003) (lf 1080969471202066496))) (node (node (node (lf 14026940557) (lf 16844587030) (lf 14026940557) (lf 14026940557)) (lf 14027448523) (lf 2105533) (lf 8043600165833586163756)) (node (node (lf 53330676293657) (lf 1130525565817438282) (lf 53330676293657) (lf 53330676293657)) (lf 66526426767385) (lf 3391789) (lf 9150566944242804670516)) (node (node (lf 1369155863667154990) (lf 118761215164496) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 1876069) (lf 3391859) (lf 1053947873035026490)) (node (lf 14161600707) (lf 131407411994831) (lf 1080990361923141643) (lf 8855446067257749012544))))) (node (node (node (node (node (lf 548869) (lf 8634112159970596012096) (lf 548869) (lf 548869)) (lf 55530236715075) (lf 1080995317913600174) (lf 7895981166252251250712)) (node (node (lf 5570207763) (lf 138002265882646) (lf 5570207763) (lf 5570207763)) (lf 14966972619) (lf 909407) (lf 864785690750566444)) (node (node (lf 1335331) (lf 9395552268) (lf 1335331) (lf 1335331)) (lf 136354476007638) (lf 3211569) (lf 100061195747382)) (node (node (lf 12282405043) (lf 8781623064364780814404) (lf 12282405043) (lf 12282405043)) (lf 15369789637) (lf 3424633) (lf 125351037042746))) (node (node (node (lf 2483134469) (lf 1117010363385823316) (lf 2483134469) (lf 2483134469)) (lf 1035945575865442498) (lf 1666396739890462770) (lf 864774695634288664)) (node (node (lf 47832447000599) (lf 138003608223776) (lf 47832447000599) (lf 47832447000599)) (lf 1080987069898670224) (lf 3514795) (lf 981879282807144492)) (node (node (lf 1400875) (lf 14496235542) (lf 1400875) (lf 1400875)) (lf 6510338139) (lf 3162439) (lf 8633941017687197483062)) (node (lf 1499314) (lf 16712081639) (lf 1026904284635267083) (lf 1080983764853276730))) (node (node (node (lf 352267) (lf 8412724223781565628506) (lf 352267) (lf 352267)) (lf 15772246211) (lf 991351) (lf 8486367048604578218008)) (node (node (lf 10404368998033136959498) (lf 1130511270018580522) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 48934106488855) (lf 3227925) (lf 8412535051706494795828)) (node (node (lf 1351106279510458380) (lf 11408850982) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 53332287299617) (lf 3490133) (lf 8412679167994082541622)) (node (lf 4362526767) (lf 9224444023324234498250) (lf 1080963973643681803) (lf 1026926274868215872))) (node (node (node (lf 1302673) (lf 9150666053121420951658) (lf 1302673) (lf 1302673)) (lf 1695823) (lf 206716307161176) (lf 8855401009271242670104)) (node (node (lf 2214846491) (lf 16845979722) (lf 2214846491) (lf 2214846491)) (lf 66526426882121) (lf 3326241) (lf 8855301945472603127860)) (node (node (lf 385063) (lf 13959299120) (lf 385063) (lf 385063)) (lf 7181459491) (lf 3391851) (lf 8855464076158700388406)) (node (lf 17181450428) (lf 7584211051) (lf 1053947873035026443) (lf 8634040102376557953088)))) (node (node (node (node (lf 548883) (lf 9150639008433912496192) (lf 548883) (lf 548883)) (lf 125357547602052) (lf 62129856716849) (lf 810731499703140376)) (node (node (lf 14161191059) (lf 1130496975293464602) (lf 14161191059) (lf 14161191059)) (lf 16040845519) (lf 17249018049) (lf 1008900880973905964)) (node (node (lf 12013887651) (lf 114358605185036) (lf 12013887651) (lf 12013887651)) (lf 6107521051) (lf 3391797) (lf 1026920777309962294)) (node (lf 12282388627) (lf 13208400242012121219142) (lf 3539321) (lf 136347495497786))) (node (node (node (lf 4630814725) (lf 1080983764853276756) (lf 4630814725) (lf 4630814725)) (lf 48933703852101) (lf 2056439) (lf 981868287690752024)) (node (node (lf 10256777044239291965458) (lf 138003608223780) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 5839151123) (lf 3244301) (lf 1008900880974118956)) (node (node (lf 90068884532267569981440010) (lf 7969885237237047148570) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 105784551419033653416149022) (lf 3457353) (lf 1008906378532159542)) (node (lf 2015415) (lf 1974501) (lf 94561892663307) (lf 1080987063388209210))) (node (node (node (lf 1400971) (lf 9150639022727563657306) (lf 1400971) (lf 1400971)) (lf 14027415749) (lf 974951) (lf 963853888912949272)) (node (node (lf 14698111123) (lf 1130522265135022122) (lf 14698111123) (lf 14698111123)) (lf 122610110881991) (lf 3227927) (lf 98961684119604)) (node (node (lf 129754989961386) (lf 13556596774) (lf 129754989961386) (lf 129754989961386)) (lf 141302345441489) (lf 3211615) (lf 9150548930943806783542)) (node (lf 483375) (lf 9224444022773874507946) (lf 117653516009483) (lf 1116998268757803072))) (node (node (node (lf 1433739) (lf 16442818572) (lf 1433739) (lf 1433739)) (lf 7449747535) (lf 2056427) (lf 8855491081263790243864)) (node (node (lf 2080595991) (lf 16443490398) (lf 2080595991) (lf 2080595991)) (lf 53332287332377) (lf 3260711) (lf 981883680853753908)) (node (node (lf 15973343402) (lf 114362363281476) (lf 15973343402) (lf 15973343402)) (lf 15369789603) (lf 3285391) (lf 105557948629050)) (node (lf 5570601027) (lf 7584211023) (lf 126450682986507) (lf 8412697187890150195264)))) (node (node (node (node (lf 1335429) (lf 136347495596104) (lf 1335429) (lf 1335429)) (lf 56630687948871) (lf 17248952559) (lf 7084369463003828371480)) (node (node (lf 10268876947) (lf 1130534358689366042) (lf 10268876947) (lf 10268876947)) (lf 62128917192777) (lf 1157561459784024256) (lf 864785692092792876)) (node (node (lf 55528894275619) (lf 9932423188) (lf 55528894275619) (lf 55528894275619)) (lf 1126021967331868826) (lf 3359035) (lf 1116992771199549494)) (node (lf 1387137825643986964) (lf 16040911075) (lf 3359103) (lf 126450682986554))) (node (node (node (lf 10000375941) (lf 1117015860944044116) (lf 10000375941) (lf 10000375941)) (lf 1663051) (lf 2056371) (lf 1080947480969297944)) (node (node (lf 48930482233367) (lf 2007078) (lf 48930482233367) (lf 48930482233367)) (lf 5704933445) (lf 3162383) (lf 9150566939844758159404)) (node (node (lf 1053936882281627786) (lf 13959299104) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 1008928926708973774) (lf 3342667) (lf 963870381587464246)) (node (lf 12953559221) (lf 1925227) (lf 98959939239947) (lf 1053968763756265530))) (node (node (node (lf 147335430619140) (lf 8855473106447699329120) (lf 147335430619140) (lf 147335430619140)) (lf 15906463885) (lf 16712130791) (lf 981868287690965016)) (node (node (lf 12684845197) (lf 138001997414448) (lf 12684845197) (lf 12684845197)) (lf 1108007568621101254) (lf 3195163) (lf 1080962874132086836)) (node (node (lf 129754989961356) (lf 15972810790) (lf 129754989961356) (lf 129754989961356)) (lf 140752589668560) (lf 3391845) (lf 8855419040162426601526)) (node (lf 1581121) (lf 15906726061) (lf 128649974464523) (lf 1026926274868314176))) (node (node (node (lf 1695919) (lf 1130496974890811412) (lf 1695919) (lf 1695919)) (lf 6375989319) (lf 2056381) (lf 819749695013699628)) (node (node (lf 6375596055) (lf 1130517868967493702) (lf 6375596055) (lf 6375596055)) (lf 66526963769417) (lf 3195179) (lf 1116991671688134708)) (node (node (lf 1369129474381430828) (lf 118760544075846) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 15772442819) (lf 3457393) (lf 1008911876090232890)) (node (lf 14161584323) (lf 7449960527) (lf 1035953265466703883) (lf 8412724209487914467392)))) (node (node (node (node (lf 1597587) (lf 1117015860944044104) (lf 1597587) (lf 1597587)) (lf 117661570228418) (lf 1153054011731837136) (lf 8412535036313332006936)) (node (node (lf 12147925125) (lf 16844718112) (lf 12147925125) (lf 12147925125)) (lf 16174948559) (lf 3293443) (lf 8486367059599694495788)) (node (node (lf 10773348927599370608674) (lf 108856349081622) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 745557) (lf 3309887) (lf 8043645207327418089526)) (node (lf 134153036538004) (lf 16577781959) (lf 3473791) (lf 1008926169741606970))) (node (node (node (lf 1253521) (lf 1080990361923141716) (lf 1253521) (lf 1253521)) (lf 12175328513094792527882) (lf 9224480056518695862450) (lf 7896071238244798824472)) (node (node (lf 1269787) (lf 138002668584998) (lf 1269787) (lf 1269787)) (lf 5704818709) (lf 3293455) (lf 819754093865517108)) (node (node (lf 26941055131661) (lf 393252) (lf 26941055131661) (lf 26941055131661)) (lf 1004422578034032798) (lf 3260753) (lf 1035927976699134006)) (node (lf 1548461) (lf 1630363545428901930) (lf 1026919677798285323) (lf 1117024657037197370))) (node (node (node (lf 1155205) (lf 8855473108646722584676) (lf 1155205) (lf 1155205)) (lf 114362766885004) (lf 16577781943) (lf 1080947480969510936)) (node (node (lf 12617728140) (lf 138004682096688) (lf 12617728140) (lf 12617728140)) (lf 66526426882133) (lf 3178785) (lf 7896071253637961613364)) (node (node (lf 401455) (lf 114360618450986) (lf 401455) (lf 401455)) (lf 7181475939) (lf 3359079) (lf 8855446061760190873654)) (node (lf 17181450428) (lf 15906676909) (lf 105558753935371) (lf 1116998268757901376))) (node (node (node (lf 1712273) (lf 16844619798) (lf 1712273) (lf 1712273)) (lf 14027448519) (lf 2007277) (lf 8264961094718503436332)) (node (node (lf 1297071879269629976) (lf 1130534361910591562) (lf 1297071879269629976) (lf 1297071879269629976)) (lf 136904298930391) (lf 3440941) (lf 8634085131775761973300)) (node (node (lf 1466419) (lf 122059750096976) (lf 1466419) (lf 1466419)) (lf 195719848542276) (lf 3424627) (lf 1080969471201902650)) (node (lf 15235342531) (lf 131407411994799) (lf 1117019159478976523) (lf 9150593972437638709312))))) (node (node (node (node (node (lf 155659) (lf 8855473088855513284672) (lf 155659) (lf 155659)) (lf 55531042054213) (lf 1080995317645164718) (lf 8486276976612030644248)) (node (node (lf 1812127763) (lf 138003608223766) (lf 1812127763) (lf 1812127763)) (lf 16040714443) (lf 210014640652382) (lf 94562832302124)) (node (node (lf 2617548835) (lf 909804095509151756) (lf 2617548835) (lf 2617548835)) (lf 136354006220952) (lf 3260721) (lf 963870381587251254)) (node (node (lf 12148170915) (lf 7969903275824812474438) (lf 12148170915) (lf 12148170915)) (lf 1099008066820260036) (lf 3449251) (lf 126450682888250))) (node (node (node (lf 4630618117) (lf 1026940568519524436) (lf 4630618117) (lf 4630618117)) (lf 44535120453701) (lf 2023669) (lf 83567716024344)) (node (node (lf 10256632915856673923090) (lf 138000118136868) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1728595) (lf 3383707) (lf 1008900880974020652)) (node (node (lf 58827831877675) (lf 972888576092618774) (lf 58827831877675) (lf 58827831877675)) (lf 6376087639) (lf 3227975) (lf 8855301946572114755638)) (node (lf 16510279858) (lf 1974503) (lf 1053925882802143243) (lf 1117012562409111610))) (node (node (node (lf 614411) (lf 8634085152666482901082) (lf 614411) (lf 614411)) (lf 15772377291) (lf 8121147495) (lf 8633941001194523066392)) (node (node (lf 10404369013426501148682) (lf 1130512369530224682) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 52232641372183) (lf 3277077) (lf 8855256909476329340980)) (node (node (lf 1351104630041640972) (lf 393254) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 123710025179345) (lf 3539285) (lf 8486466144289054965814)) (node (lf 4362526751) (lf 9224444023324234498218) (lf 105557411708939) (lf 1035933474257174592))) (node (node (node (lf 1433745) (lf 137998104821772) (lf 1433745) (lf 1433745)) (lf 5436465227) (lf 25233924184) (lf 9150593950447406153752)) (node (node (lf 2214846487) (lf 16443375696) (lf 2214846487) (lf 2214846487)) (lf 66526426882073) (lf 3195173) (lf 9150449850652492824628)) (node (node (lf 7449468967) (lf 14496235568) (lf 7449468967) (lf 7449468967)) (lf 15504023779) (lf 3441003) (lf 8634112154473037873206)) (node (lf 1597507) (lf 62129856929871) (lf 1080969471201902603) (lf 8855401031261475225664)))) (node (node (node (node (lf 9518817198302440800260) (lf 9150666030031676768320) (lf 9518817198302440800260) (lf 9518817198302440800260)) (lf 1630279) (lf 202317723713616) (lf 7084360455804573614104)) (node (node (lf 1220629) (lf 16845586458) (lf 1220629) (lf 1220629)) (lf 1712209) (lf 17248952545) (lf 1053936877918699564)) (node (node (lf 15235113123) (lf 118756651761676) (lf 15235113123) (lf 15235113123)) (lf 52232909840411) (lf 3424565) (lf 1035927976698921014)) (node (lf 1482805) (lf 13208400242012121219110) (lf 3187075) (lf 119852807913530))) (node (node (node (lf 1155205) (lf 1117012562409111636) (lf 1155205) (lf 1155205)) (lf 12101460473106039095364) (lf 2023635) (lf 1026904284635545624)) (node (node (lf 1253401) (lf 138004682096676) (lf 1253401) (lf 1253401)) (lf 14698602707) (lf 3260685) (lf 1080958476085788716)) (node (node (lf 129204227498147) (lf 311328) (lf 129204227498147) (lf 129204227498147)) (lf 123710025195735) (lf 3162443) (lf 1035927976699035702)) (node (lf 16510279858) (lf 2040037) (lf 864785690750451723) (lf 1117015860944044090))) (node (node (node (lf 1663115) (lf 9150666044325327929434) (lf 1663115) (lf 1663115)) (lf 15906513099) (lf 974935) (lf 1008889885857742872)) (node (node (lf 120407194820755) (lf 1130525563669954602) (lf 120407194820755) (lf 120407194820755)) (lf 122609976631495) (lf 3277079) (lf 981883680853540916)) (node (node (lf 129753983303820) (lf 13959299110) (lf 129753983303820) (lf 129753983303820)) (lf 1153045214564909264) (lf 3277151) (lf 8265123229802647207990)) (node (lf 450607) (lf 16175177963) (lf 119852807700491) (lf 963875879145603136))) (node (node (node (lf 1695883) (lf 1130514566540247052) (lf 1695883) (lf 1695883)) (lf 5302214727) (lf 2056411) (lf 810742495758942252)) (node (node (lf 253979) (lf 16443621486) (lf 253979) (lf 253979)) (lf 66526426865737) (lf 3309863) (lf 1008905279020630068)) (node (node (lf 62125695688749) (lf 118760409858116) (lf 62125695688749) (lf 62125695688749)) (lf 15772475619) (lf 3375473) (lf 105558753935418)) (node (lf 5033746499) (lf 7449960551) (lf 1080981565829988363) (lf 8486484164185122619456)))) (node (node (node (node (lf 1597573) (lf 1008923970718318664) (lf 1597573) (lf 1597573)) (lf 12027664488512367419458) (lf 16175194321) (lf 819738699897421848)) (node (node (lf 12147925139) (lf 16844619808) (lf 12147925139) (lf 12147925139)) (lf 1513262256791076936) (lf 3187075) (lf 7896071249239915102252)) (node (node (lf 29140078338053) (lf 114359142055956) (lf 29140078338053) (lf 29140078338053)) (lf 1126021967331803290) (lf 3391803) (lf 864791188845625398)) (node (lf 169328347742228) (lf 15504007367) (lf 3383707) (lf 128649974677562))) (node (node (node (lf 13221601413) (lf 1053967664244621396) (lf 13221601413) (lf 13221601413)) (lf 58829979639883) (lf 1859795) (lf 1116976278525132824)) (node (node (lf 48930482233365) (lf 2056230) (lf 48930482233365) (lf 48930482233365)) (lf 5704933397) (lf 3211535) (lf 8855446056262632734764)) (node (node (lf 1053937981793255562) (lf 14496235552) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 8265145767599913156766) (lf 3178833) (lf 981884780365381686)) (node (lf 12953559213) (lf 61030076604459) (lf 864790088797028363) (lf 1117019159478976570))) (node (node (node (lf 1187981) (lf 9150621011627589025888) (lf 1187981) (lf 1187981)) (lf 14027366541) (lf 16712130775) (lf 1008889885857841176)) (node (node (lf 12684796045) (lf 138002265882672) (lf 12684796045) (lf 12684796045)) (lf 1777753) (lf 3277083) (lf 1116991671687921716)) (node (node (lf 1433647) (lf 972886377069330470) (lf 1433647) (lf 1433647)) (lf 140752589619408) (lf 3424613) (lf 8412724203990356328502)) (node (lf 4362477601) (lf 1974509) (lf 131948912001035) (lf 1035933474257272896))) (node (node (node (lf 927837191354318986) (lf 137998641790996) (lf 927837191354318986) (lf 927837191354318986)) (lf 7449731143) (lf 2105589) (lf 819749695819005996)) (node (node (lf 778271) (lf 1130534361642156102) (lf 778271) (lf 778271)) (lf 53332287234073) (lf 3309867) (lf 8265123228703135580212)) (node (node (lf 1369155862660497452) (lf 130855172161606) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 15772442787) (lf 3482023) (lf 1026926274868150330)) (node (lf 15235326147) (lf 132507192090831) (lf 1080989262411497483) (lf 8486511185782886891584)))) (node (node (node (node (lf 1597603) (lf 1008923970718318676) (lf 1597603) (lf 1597603)) (lf 126457663250626) (lf 811091) (lf 8633895965198249279512)) (node (node (lf 810731505810817156) (lf 2007072) (lf 810731505810817156) (lf 810731505810817156)) (lf 16175079633) (lf 3318163) (lf 8633941012189639344172)) (node (node (lf 56628540203047) (lf 118753161691158) (lf 56628540203047) (lf 56628540203047)) (lf 794709) (lf 3350935) (lf 8265006136212335362102)) (node (lf 1499191) (lf 1108016365720846534) (lf 774702701744422923) (lf 1026940568519524410))) (node (node (node (lf 10201727108) (lf 1117019159478976596) (lf 10201727108) (lf 10201727108)) (lf 12175328519692063694858) (lf 2040053) (lf 8043645190834743672856)) (node (node (lf 50031738740763) (lf 138003608223782) (lf 50031738740763) (lf 50031738740763)) (lf 12544182333624451366932) (lf 3326223) (lf 7896026217641687826484)) (node (node (lf 24741897609229) (lf 13153894436) (lf 24741897609229) (lf 24741897609229)) (lf 1843297) (lf 3342673) (lf 1053942375477051446)) (node (lf 4362559543) (lf 1630361895557480490) (lf 1035926877187244043) (lf 105558754000960))) (node (node (node (lf 1417357) (lf 8855491123045232099428) (lf 1417357) (lf 1417357)) (lf 129756332376204) (lf 2039929) (lf 1116976278525345816)) (node (node (lf 103364428988556) (lf 16443277380) (lf 103364428988556) (lf 103364428988556)) (lf 48934106603545) (lf 3211553) (lf 8043645206227906461748)) (node (node (lf 7449485359) (lf 130853293113386) (lf 7449485359) (lf 7449485359)) (lf 6778806339) (lf 3424615) (lf 9150593966940080570422)) (node (lf 17181450428) (lf 1941677) (lf 963875879145439243) (lf 8043744292016778559552))) (node (node (node (lf 1204243) (lf 138000118136854) (lf 1204243) (lf 1204243)) (lf 14966989007) (lf 2007229) (lf 8486322023603420708908)) (node (node (lf 1297089471455674392) (lf 1130525566220091472) (lf 1297089471455674392) (lf 1297089471455674392)) (lf 123709622509721) (lf 3457325) (lf 9150593965840568942644)) (node (node (lf 3691421747) (lf 130855843250256) (lf 3691421747) (lf 3691421747)) (lf 195719848542244) (lf 3252619) (lf 1116998268757737530)) (node (lf 8338874188302428700867) (lf 1080995317913796814) (lf 774702702684110872) (lf 8634103152771341254720))))))
set_option maxRecDepth 524288 in
private def p15624 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x138c2bf856d09d6141c4f7817b089a26aa192c46f0ee611c447d8327064a1dc43ba888706a5231646488d708ea11cc51948b1919e0a0452180ef008611d4237847108da078446288b1116622640d881d70ef61dcc11b830f00c622fc25a833b0b1e0cfc26e8100918b11c423a81e1119e0a0452180ef008611bc456833b067a0b044fd88c50362042c4638a2d143a2334500887a943b0a0423681d70ef608dc14f8a3907fd231e46788ad148611c423a81e1050211bc19e89fb118a06c41608a2d118e233621a842d08da08dc3bd81af134d231e5008880918b11bc140833b068e0cfc238847503c2290c23688c3113623340eb8a2d143a1dec11b8a4104ae231c46282290ed928b621a842d145928760778043086a10b408084e30ada12ec0318237035e2872456c47108ea078452180ef008611b44fd8a370362296c514830f114a075c3bd823700c612dc2c884d509ea293c09d88ac94b7295446d4a3780a211c423a81e1051e10d421688c3113628dc5054a55861e28a623a8435085a11c40d381dd1455233e521847508de11c40f08a5500f200bc063828d06760cf41ab888785fe00fa063c0ef0086233c0d888ff096e164426a80c70186021c44348ff94b228a447f4a5984ce018a467c47106aa11bc461889b119e232c52bc1d7061e0d043f54a5588e6097a529c025147929460838120949f04a4005810b019222ec18788be898f15b42634a4d83ae03f2525c8d711860edc46e4a49834602b2523c4bb00c528fe0828a3e945b06bc515ca2b1459282e0d781d7145927b64f688dc91e7099451d8a0b11e5291602180c6938f05844e345318b2214c2264c4c90b1e27524efc06313be02a2480c46f08da092e027824a91f314dc14b47b591f224041db820f086610b423687b51179280607780431401283613f828d120123ce52288f3118e099c50688f4948b09bc13488c9141a23e2521c15d02ca22ca520c46f051a0cf416080ef0086282c4588a0110fd282e236816b1415280604381a3140128fe1c589c88f6b0e7c1c587b4946721bc0a8813d146528f64fb8052939b27340314a3b809a11b40b58137003e11bc143824a94730e244e44a0d850211b40b58a0c946f233c43488cb061e094446444bf897e018a443c887061e22123d1c30d0f4528d625a80629467075c0d886849463018c25a858f0a0605ea4e4c9c9024528be09c81328af7164c2bd842493e3018c25c857f09d627c2515c1c9145528b6237871d03961dca0e2c1c501f905ee0eb817a93e301c4035846d138e04844f8889a91ef09e447b4a2b88de070c3844a2984e2018a513c1a311012766007806313b2126227bc55109ed14ae28f852a93ef27dc0314a258362230a511c1b10251288602281288a2f164c28b454589ee154425844a1894214fa24ec5510939129625285448b0b161c2c244bd897a018a2a0c5930a8128660c08192934f07542368a1d143113ce27989a702e9287e236877b143b072c2368a1b83861c923a9c753063a1cfa507c1c90ef506a65078475086a10b4238846d03ba06a43bd8a1983921c4250bc29f083928560c081909427012c23681350266006c03889b2942311142314a0f8396070c23a8435085a11c423681a903be1c92506c4170809282e1cd840890e721cc058887c941301cc503c409074e1012502c12b00c6276427a48a78b1e13ca433c8a710ce21a2501c57f09d5229e0a0813d114d22e6237846d04e609dc45d89a91171280603189df015927fe4dd846290cf04ec43349bd937a118a255c5910955274621289d10aa527f6022810b13de04ac274859109e927ee23a80dc93f3018c02a89f7896a163c25449f588ea00bc01880de8943018c25084be93e712e403145278afe149a4f8c105026d27be085812293db11bc236827304ee235c4d488d48a13142403149eb80a605d44f4c4ab13cf164428249e593be018a4f1c57f09992786236880b07de201a4efc4cd0afe12e2284c4bd02f2127e24f850893bb163c26444d78ada135a4edc59109a914962c7852493b3164425b49d7896e018a4eac4dd01fd27364e684bc8aeb018c2ba84dc93a70484267c4cf0ada13b2261c4df0b22130a4e8c5970af1273e024804b01b9273609089cb893e13ba2b2c5930ac927262778063093e12f24e3c10b024127160ba80630a0615d62c784b4892f11bc23681750a06125c25a806304ce09a42ba48f788de11b413a82710aeb23dc4d488fc8947128c2ba49b388de165602580d08b170a241a7451593661452252c4a50b15129e253859480af015c13149c3888e11824e0c181137f11944dec1931377160c286c5930a19129e253858108c926e60dd8482936f114c10982c8936b111423249b38b2e142a4d8c17f032511ae21f846a8afb15f421245498b2e1522287c5870a1d0de600d801d06f126be02b80dc935b0f4c123825a9357121c20785950b2e15ba4d4c04f050607e412541b5888606d40cc49a78b1e140a4d2c529134715b42674397843e0e5c1ce843c93430a0c10e499f84ce0a6216ac27f05490b4616a842f05a10d2e1a58482933b09f419cc1f1043d0cd619c80730669266e03e803e933309f410e4997837a120a4cac1b90905264e0b581329323118c1bf898f8b0615562c98554931b165c2ca498b88920b9c232441382e6104a0a1c1730285) (q (ReplayFast.packedGroup 6 0x1142c9487f888a0da4123831310fe0f12440c48f090521fe1f08321090d21f6123831890f714642878a1890ef0f941de487580b2097a439c369078921c60218045036606040e185bf0bc606ec435c49303bd219e12383128f6b110419247a384020df22fcc36d06d600822f8c57d0be517b602380450779165e0208045037206f42f185b30b2705cc0a245918be20c742f6458f830206ca2c3c3d307b617e42fa857f808e01142ba457d863e17b22bcc5850acd15de2c284648aeb0d741df456d83e208720edc36f0789074e25e81db03a515a61ef82608a47014c29180fe8ac703cc0d180a68ac30abc19783128a430f44290455f8086059407789cc86ef017c06e423986ee08e22aec1fd03f610f22acc1bb0331155e13e821e8aa309ac271412d87a60f2a068c1b102c603444538551001604b22a8c1b101de030a2a7c3d70905152e1b783ca8a7f0d1414b453583d2085a1fbc3f700ed14be07f852d80aa148e25584de8a430da41e544c5898a12b228fc3cf0795147606880c488370d1407f441988361064241451388e203fa263c2bb0125053e27189d4801f131c007414d87aa05320a5c14f0902052a284c3d3090504ae022813b021204aa283c15b035b00940a08506834b069421881ac825705640954507808227aa056c041015914060208a3c89ff0114511417b82ba05ea27dc16113f9030e02180c2818b010c06240538082014a11ec047047908ee023823a847f011c11f405580820152096c045025913d62c3857c89e7161c2af44ef8b0e152a275c5870aad139e2c984fa898b15fc26244e38b1e28d226ac58f0a5d134e2918520899b148c28944bb8a46140225cc5770ad112de2bb8560896b15dc296449d8aee1562204c5970811126e2cb85628933165c2ae44978a3e14fa23ac56d0a9d11c62b684e287eb16441fa44258b22139a204c5790849003e24d800e87eb126400743ed934e287a1e3c46d078d04de0268136826301340984133809a04ca09ac04d02690c562378314879711b41e5431788de0c5a18cc46f06310c4e2378312870f11041c343c988da0f221e6c46d07990f1623683c48337110c0cd419d888606720ccc44303310ede0fc89a0825713cc095432587b6120a11cc375004108de28881e38aee13fa0f0c9e709e9076e2a8851c8353078c23d81da81fb147c29a40d18b1e134a031c06311c901ae140825e80c7018c03540c980820504012805280c711c423a81e1086a10b40d780470352290c515823704720edc07980d100e2018c44c81a313e1018e0798a430192034c03140c9819203f40eb8867138903f643588a9118604fc52940d194860edc025846f01a201fc04480fd1132225c43881a3020e00a4090800f093a13ba07ec46f0096034404480f31486018e19281d700c6271425a81390b1e284c26e80fd016221cc09d8874864b22cc43b88a9144e041c4e98324876f21ec440887d01d2075c4e281390276284c43f4325810202c4053426583e208320b6c04d132501ae035888e825300cc4cd40c782d61022056c141138901ae25c8a4301de010c23a8435085a11c423681e1015a01ac03880c71176235c47e88a303ae06bc4428a1f03461c040d883f507ca23245178508818f10d421681af08e211d40f084d4815b12e452180ef008611bc05688d711fa228c0eb80c7025223ec4fd816d067612dc271856d0976141c03183ed02f505b613284cc8253228c077804308ea23dc03184b50b1e13744fa80dd01fa01e424b40c791ae228c0eb88fd08e211d40f0847308da05b446488c50362012401780790ef60c9403b83e504fe10743be40ad88e211d40f084b9018e02b409489fb076e228226ac30d14550ede52180ef008611bc0eb83b7118222e426a833b0aea12da26ac8c1086610b4238847304fe0a2420e88bd073e1ed21dbc1d701de010c23783b704e6018c25a858f09ba133425b833a899b01342368075026604e44e243b783ae03bc021846f076e0cec19e82c1096e13842bf84cd1112021c52444b7867e01e40178103092f02bc01f43b7809a11b403a8a0d026604e424b412982522954452412988e211d40f08435085a0c3450540ad948603bc021846f116627b446e848511b604a419e82c1076e2204513808713a602b21dbc107115104a6026846d00ea0a2409b8a3f11a90326026847508e611b40aa8132818f11c423a81e10972290c0778043086610b4239816d09d6031c4fd804900f201dc13f8289083a0e7c44381b10f46296425b859109aa13d4094800b061a0322094c129025a04ec1db88ae910f234444d88cb03ae1ed620689e08f471ed447a40c788e211d40f088ad1486031a275c46f08da292c51287a28973221c0b5846d009a04cc09c8125148603bc02184b911ae228c0eb88f3138912e6236888702d62824239847508da01340b58133026e055408284b9051a01e403b44b988e211d40f0846f113a01e403b828106aa12e445e889914ae22fa25cc04301de290c47f84b90afe13ac25a858f0a0611b409183890802102c52a817b114922762378471113a236c03c830f00ee0a041aa88d906821fac0e1879c910f221c039846d00e2281a443c8b1119206c445d88d707c2290c077847508de11c40f088a303ae231403c802f064a0c84146833b067a0cfc4438357051e00fc057810309c2) (ReplayFast.packedGroup 6 0x3ee07d81d885db0bb4329481d85d60bbc179864e902f223c231474f863a0c7c3a74811909220ba178c36107de0eea176c2ed05e2207237bc75f05d21cca252c4a5057d1bbe3e982f50f7d199e39c82ef0e59194e333865305d2197a376c6ef0dee0c6c37642e186c20f8c51d42d9902e0b6440882e0902f207c40b8824903f207c41a82e51025205e16e82ef102d1bbe37b86ee904b207416d884285c32094170881486db0db41c3464d86c20f8c1dd42e385f20b8c17a864c8cc3198417382fb102d198632782e50cc1297e22584490e35092e125826080f7098403d82a494bb024c26180fe94b70f9447d49a7934e26d252cc32711f5295e4428a1094ab0fa42074a5385160872527c327090d065e0cb84fc9497292c415c31f063620aa525c847106529261098890948704644c8c44513222842520c98f08c11cde39b831b0e71227644e88d4905f20bc18d88349063209c18d883084f7024413d4847863a0c7c42349e9853e27a251fc3ef089a121a424c31f063a212237bc31d063e1bda0cac2f1032928ee10982e51476119251ec4990b0128ee2c484b7071922f608c835b117a28ca51cc36107de26824c8c5830a1a06442108990835711740d54a37863e1ff251ac119146705fc0c84a2f86c20fbc1dc4a2d9432064c0bf870c91fb119c2c1850d1432064c0bf871084f723f4232424b849609ec1314577888a15da515c56709d62352513c01b003a04dc03a824a941b01c40398a0c944b02f42c74a23803a005c04f4a1f887e122c2414a1d853e123c20e452986c2111c29449bb943226ec5084a0d826e007c12549f1888e27c446649ff908216162c2859a93f711144fd856693db15c42074841889a0fa4243483b90820fa441d41978a1e065a42ac3e507de215241ec3e507de20f2408c2e305ea204247ec8fd0b05211618e884493d3123c1aa43ab887e0eaa28ac58f0a2a28524d0c21307190f061b083ef078122561f284a68f67070c3d9489384160e1a2c2c585142120662bc887685b30ba417582d9103110160b5840480070574001487f87a621fa448c44d1341223622489ec9117099c4f4457d837615f2216c04308da11bc023889313522244022888d111628ec44a8433085a27fa439c3d110e5282e245852094131744503c043008a163a500c16b00ed27fe1c5839f03c915b614482cd0ad927f608c814693f7161423145bb8b760c742dc49f58026007410649f18af211924f7c28702d60f0c20149ed85ba0aa416544cf899e02aa1b9c3730041129e22284a693d707c44cc4491892210724f4c1eb0475030e1cd80c288030f4c1ba824507890f660de848f07b10ffe1ff80750801279e019803e8a5314a423144d9871613624f0c47b01c1129e25384868a5f008c29749d589d204821a6c34d0905228e51084f71145241e0208047120d274e217843b035d273607a82c7015126fe0b981d89373008c02a44c5804613124d5c02700a9269e2fe840e88eb0cb423a8a468943128414c49a187d20e32252c4a508cd22ee0d181208a0b123c1a9438391760e0a212c4250a090f661ec8482933727fc4d849939202018a484c3a3041914a62048580800f14a429389a313e6001c05448ff8a6213a247ec50d032d23ee222848691ef091c1e248f587be017c13148f3820e13fa472c1ef047523761ad837c9187230c23348db82320e0a262c055098a024a46cc2a9136d221e44485968beb11341f489aa8a8f17d40624545837a16ca2a1c50d03250666443819889ff056c4e444d982ce048a017c02f00f200fa061c28b043d000e0d8813d0006030c000800b0a85000e26c84d709ee12bc27f800300a5150e0ac85448a1702f411a8316899b126c2854423891e0a7c1ab441f88b211aa0cac207032a0afc20f8423070222ec0c941958a86151c24e84cd0329235e10388d586ba0df2467c24704c123361f18361077105460de83df00be05422a5c04f009a152a465c4eb0ae5231e1ae837f111322242ad48c582822422025c04f00960c5a45fc1ef13b1148617e81dc8023013c02685210092006400883d3117d0f361e583cd079e101a461c5830a1a2862460c2f3012226fa458c3d7116122fe1068260917b0dfc45dc49d0a2122e60dc89ce9167160c2868a149163013c024829f04bd0e561ca843c915f049c0d983bb0972146a456c35d06fd077e0dc81de9153120406e48a7888626e20eec45708d506de0db81dc914b0434087843c914701140ac84bc91430a2c111489d931e118a44dc35d0701223e2bc83ba910b10442fec4a30b1117ee187823a8a8b04f40298545144117d626b84af00a905de0128176898f00ac26345f187a60f1a0f0c15902ea078451041778282014c4f481768bc70b342e9c289044516fe141888e8b67017c070459786b60dfa2c8c4990aa5161e18183528afb026c0cd43ab891a120a0f2c5910afa17f421f846f075607942f8848283cb0f7c2d9858708f2165c2fd83ab0ad612ec44281e50bc5165e1d5846f0afa17f42a7c43f0912153a1d5c57d0bfa010c0208045037a06ec2d985bf0ba606040d9851b03c6165c0a385fb02320eac2fa4899879e120a44bc28d080d17c624585f0911f07e410f4195832a10841c04889899a0642443c439070d21c612385608be7160c508457d9422160c28b857d0be621c42e948858082))) (q (ReplayFast.packedGroup 6 0x76e1fe81da8d73070c35c4abf8a2e06ca544c0810989058e0b28163128928ee07280fe9403113455f48bb82ca22ea001c0ef0005239613788e4873309a41cc454d817228da202c46d0a990a1e1438404890f23ec24349ed889228ea41ac47b106922161db89eb04bd210e1e283cb0516280237ec311108503b60768a888ac70d5c1f5c47904b5002e4f18a030016158a0b8c17107d61042378c0d504bd1b4e36986f10df91b8e44284628da71b4c0e181df0dc5115622a846a8147028c05089d890cb0b9c4f64863841a00dc12f486190c2218c1f7886490c30f941f48860957f0d841f7838e957b0f2c1e2816b080d232e1f488ca940b01145024a5787d2295a201c3d108052aee0c1857a857304642aa850d05720dfa43ecaa9086e21f228fc2390a3d141e53985068f5f1e6c18f87ae9573039c07f438383020e0a511c039144608322aec051027a204a1b8c55d0439025e04e809706e1130e1f28196816f02dc20d84c3098d17ee13885fa879b011c1e64ab7824e193244cc48f11312ad637b871a82a70f2c129815291ef0f4c47b4ab3803e04c409a816b0801151e0138546956302e4374488187ae220244cc46d11310fde1fc83f6955f023c2a2484381f2210a353c0f90b290e4e109839283bf124c0ef46a58d4e0c6c35248cb86b6232a11bc23703212ab61f1840e95570f741c34aa9848e04b23fec3df0ff92a9e13580f709c520760e5862490130e6c45047b380ee006410f440386d20e1a061c39b0672030c20183b303fa0f441c3465783e2030a19bc27f068e0cda29fc3d303b514d6134853e800f001c10b44fb802e00fa1ccc2270a6904de4528136847b099c0f5823c872b03a40ae84e283f307e44cc400b8016048217cc13b09f50bd61cc839485db0bb417c881d05f60bd432b47798f66200a3bbc7790e42072c3bb477983921c360e1870c8e1f1de40e481c30e1d1a16404867303961a12552c71f1547072c3ba4a9b93be001c520c00d042d22fe361867d02321d5a37ac1c303921c2a374c07d146d193e0e4864e8cbf005400f820c879b09bc45f404d80de01b4027804d07991966298823a8aaf16fc2ab825e8c27290446a45b3873e0eca23fc08101ea02a215cc421032102ce15c8a9b087e110c05986130dd21bd2059ca9b011e02cc21f865f0882196423f8a430b66180a059c0b3110527464e8837c954304644434a9f820e048e0ad8122953b12ac4dc4a9b85ae023c05d4a998066099254bc181024e06ca1e3c36f078d205e1b083e3102d2a5616683b695270a3414281da835b075c0ae81ac94bb02040738a5c83e7264c0f980629523235c1778a40951f0f941dd4a8d89d212ac06447798ef2072c3914a8b84fa088a544c08701512a1e4528130950b08d418941e1821204ec0f049c5808a056409d89c48a9b06f41ea8a1e8507122c1ab409f8062027a112c28303f2089229fc22b0a7d150e0488542865b0cb406289db0a992a0e23683d307550dce1f283731159232e20788cb06f92a063d481cb0ead0926124831294ff045c50a4a7d84d627123fac7f5063e1f5253dc26f03de085a53cc08301ca0312087c1330262043c1e244058786101253bc1a312a1047e08f838e85930aa41644a758716129a534c0b114d115a602f85688f8706ec3e148cf87a6233a2c3c48b0b0d265e22c848b132d29a60738666946f00c401f4997860611aa4b3c3df132d256601b803901b1141e4b38943121e141c4a840498092013c13046ef83861b2a330c6610ddd24ee01c809e918b29a416e82ef0f81133626683ba906b0cbc1a9481392b2231449d4729809e1ca2404c1c9038619c21e0c695063e1a6a18ac1270781033606683148e5307cc0104667810202a2330c66705ea198238ac289043d1986395872d05d61cca17bc71505ed193e0e187028c9728dc3ee42e385c619820c6c097004106260c381890041062e0c5818d00410be6327864b05f2204a327c2f305d6193a243c487089a1edc329c1c310110bde3bf81cb0e510bb6176865305ee20d2155c2ab064e26da3fec05f04bd1f0e04d819c8def070c0e487068ddf1bdc3a142e98dde1f343ee82e90ff91bbe37782ef05d61f0a539c96703ae24da538c76f03961c6238ac1c903861c52046c08b011a10f2537c18102fe1c2a459c8b314210c56159831494db1aec0e586c88dff1bd418f86fe8b0b161447d465d85ce1972535c6130dd30bec374460194d60bbc179860094d71a8c17d860294d31efc17287ce94cf093c241438387060642052c7250c8e02943f24a63824a298a532c40d0941298e11a83be94c307c41104a2b86ba0ee24f6c0a5124926860b9889a8d670c7435946f9863a1be244dc3e5110a26d2444c3e313410dce2aa89ec86e30dc41b948539112226a41cc853063e20e24c7ca2b032d228e0ac88a28d6311844c788ac832b02440ca46ad8d620c7435648c780ba03820c9c17f0122064a447c30103b903ee0b980fa8d570c6c18f86aa832f0d741dd41478232065c0a3455b8232236c0a384bb0ab5209e18f88269093046446346f1863e1bc200dc0150036027a413c31b104d210e1428336906700d404f42e188920b82415c82b10650bde17b8814905f0f9452b4825846a080412d456f82e6104224cc4990add207e1f28451090d17f61f2817314ad076652a85fd1385) (q (ReplayFast.packedGroup 6 0x63c2a1c2e308ce160c286855508a2235c36a42e38d7a1cec5218676831f119c2c185650aaa117c183817508a2063c46b86c50c3a02442a189190842288c171418f8e6a1af439d8449031d18ee1f789ec8c271d2c3a38acd0cf1109633e87810cf506861ae837d0c25063e23385830aca0d743098a4304020b8c33b41758392047652f84610b06155408e87190e2e235c39083a30e2e1c6c52f84610b1212dc391861b075a1c9a08ec45f14be11842c183070aaa04741d1845102ea21943e788d70fc105d631d88d70c85047622f8a5f08c2160c1838589096e15540d087c10f9e1f8c46b87e102ea063c1d687e7023a250a0d0ca5f08c216042a48589096e109431d86450c720aa41b0852904260e440d0888c884b117c183886487e31f5c3ed861b0f7d05d631e86ad0db904761b0811f0f160f8c5658109102e05d4212811c842b0d841f882150719047e1b083f3023d1cb61f4856e8d3f11842c484a315b91a3e01781548ccb2b24369448d8eca1d843b1861b0e890cb62378508836f12340db40c38516030a078c0f10659154607585508c37114c44444cf8fb2150c32342b594860ad434f440988ce160c2b2855506ba23541bec20105c50d7e3b18a430d010b8e0a88a630ad10ad634081bf0d1d0816102835f06f9078647e86d2836b1fe418f87d8812f2b1c04b418d930625a42068984812f0e8c1d387c3031a025c0da82b505c60c7c0ef81e0856b111426782e30f620ad4393830983861c4a15ac61b08c2160410d818303921df210dc35d113a0ad420441b588be19940ef88b908b6027410d83090369199604b844508be0b8c3d8872d15221dac30dc1cb0f710b8e332874083c31d740e587ac812f025c0c6c1850355025e3e1809705c6117c39681df0c360784399861b03c2063230dc2e505f618ac0e5861a85c7025c22f872d05c6111423085830aca15543c881d510561d6c3ab889b0986235c358813b0ced20ae4158adf108f0c7c0e587aa90572a3c460831f15011e460f0818d0e6517f60e5877a812f1f0c04b41e1936a160c2b2844507ca226c3bb8685032e1ac40b9812703c110f6177819b81f61c140e18718830f07243ec40fb839229c204bc09708be1cb407d81df136a160c2aa81870eee1ccc46b85fd0ced061e4da85830eee061c0c6c1cb141d061e2aa88d70fa103ee17782fb0c32072c31440978f86116c22f8309012e22e404e821b0369025e0dd845f06120bb422d872d139e03ec1578097030e2b6410d818d118e062204bc46f0376273c221843d012e066a186c039033903ee39b86ab089611842c1858d0aaa145c2b284d31056292c46b830d0ede18a407d879090571fd40df87a906361e7a16fc2df0e67286c38842df888a117c16f84610b0615944d087010e661c823e8c1c9150917f62fe8718861b060c0df812703660c343e847398e72186438c80fb0ced1e3e355878f108e049c3ce478f9056049c3a7c78f06361e4239bc74f0e6d2a3e22584610b061594358835d11362a3c0e581e095bf072c3cb4add87ca15ba56dc44511392a5e39f86bd0cee2a5c38247578eae0c7c39d41b595b206d2411c75d063e1d02332c1cb0f31133e267882305e61992175c6c305d61af2516c4471459207640e86148eb71d6c18f873e95b310ec169409d837615640ce809d03112a160e5876e945b1124225874690031cf418f87588f631d943d881bf10011c363868720932b0c8414783508afb110c2be81bb086a2202460c1cb0f251b56362861d0e76024451646ad889605fc46046ab8d561ab2285c6d503861b921dec127152e142c1de43c989262652151c32115090a76151829d00ed0de61bc808c86771fdc18f87d6821f043c1e4406580ca01a419d4ad183e2294a3cec31d063e1e72308c2f305de1842557c7db063e1fea52ec0b114b921ae18e847486ef02f40de83768f070bcc568478188de2202399c12709851cb6399845188a221ac22881cb063e1cb40ef864e88a31e043c287030d9611440bf8a43137a2abc34347338e66072c3c647818f02193c3c1886b83961caa3c1c1bb063e072c435872c8f0306ec3c0831f0f0621ac32743fd8e560bcc30b43fb87f60ff403b464f8c9e1c5c32781cb0ed92296452813495af049c0cb430d861a15d21c1c11907052aee51180e095070ad455d45978a2212742cb486386060a0a1cfc36f073d03060dc8a82817f02fc06089d88567218c4d642498ae215ba010c2b30492008256ac3d50905063604e818c91130d844444ad389260d5a568c09113812b3e093898e959b0f8c2b74acb888e0f8c3714ac9955e26c2563c1bd14ef017c1ef8154924b29dc49249d186b60aa4229820713a12b161ad821306fa16444484ac391ee10dc43343cb878a0f2c0b58a86953703dc23a43e787ce0a4420749c381c226262408262920709b413c8273131122ee09d8902801323143f482db0fb9001e54d8009000d21560e5877c85670acc158802083b70da40ed8abc902f118c2c185650dc604ec1dd478b888e205a3a6c4470dc519760e1878a8c9b075c095462390aa2162267c2dd0cb903ce07981a3099e22ea2bcc06500e60a92173c9c30af2193216fc2e705be188c16e861a85bf0b7c179874c85cf186439a82e70e85240607c8285136600744804aab84022aaa560c3e111ed162e23d827d0b15) (ReplayFast.packedGroup 6 0x36e1d6809a812b15140de808f012a02644e785f9088a118c2c1850d01b6045435f8a190e0d045616e82a91556129206dc6bd14321c1204dc1930136003c386409b801e026c1718451040e2b6a04dc445023d024e04287c3001e117c330800f08ce160c286809301360c7c06d409b8d7a28543824093801e026c0428ac70e6e0c2c23385830a2e14340578093063e1b0c3858a6f14320adc1d185290eb1024e33b87190d7a1c1454b81171432020c04940db8d862854385409b810a1f0c0078ac701361d5c17582e302ea264204dcac7001e061a049c09303820682007c1c90bfa072404287c30306026c042800f05fe112c23180db10a9003e0428183022a02bc08d800f0896118c2c1856502e20c7c34d87fb0eea0e8c55b87f682e3112c23185830aca0e8c0b8400f8896003c231858104361fd208ac05f037a0384047844b023626f4536400f8db605fc22584630b06143436d87d50fa626f4519800f0229060e1d6809b089602140908463023616043fa821b1509048617f842281b716044c6858909460f9440f8995081d02f641888271089026e0e4809a81471b3418f86d0813702143e1809b0146112c46284610b06143408d80bd0a520e8c38740bd856e0aa44d886dc81471f3c22583ad118a11842c484b707460fc204dc09b0896231423085830aaa114446b877681370214225809b014606ec06d80bd0a8a2314230876f0242160c0c18abe81470214462844b0136151423085830a1a028a04dc44b011e026c4cd86da8343147426041938f86021208ac44b08c2160c2b2850d03420c7c0514097863e1b6a042c097010a045430c82ef0c2d045604b82fb07fa02160e4881d0392025c1798a84801f00a423185830aca0d742bf889d022a15ec04281ed001e131a08fc4630b06159408ec35d06fa227208dc17f0239028647a87290ff9025e05087330142047c04b8193158e046c0cbc30913421a1208dc6730e4e1c8c08d870083270eb4050811f032e2b1c04b8193063a073c2bb8566839f0cfc0dd84431102109423780630ea21c2411a8314832719dc39e873b0e0a119c09385830aca064a0cbc11f012e02840cb81d10226119c2c4858d0946134c0e7831f0cfa1d74566875883a3047c0dd8a76832f0eb40508ac7023e025c23385830e1a15940cd831f0cfa1d64385812703270fbc0cb411f8142047c0c981e10d72119c2c484a303a2070c56e867083a3188438981d10e81078635d86150e320244461870083a3024446141cf8e721d020c9c3ad0142047c2a1418788ce160c2aa875705c622b40bac31f117d047e0de811f07ba1a3a08fc0a108ce160c28684090da9044e38f831f0e3102963cb831f0f5502860e48113014a202c2f28647089611842c0898d0b12128c05082c1023e025c40287d902ea0cfc4208a55039e0744135886a82eb0c7c3fc411f8da61ab43ec4113814a047c0ba81130376110c1f688808227211c0894175823e025c05288050fb20eb422584610b0615543ff835b11ba2a0c3bd411f8896029423085830a1a1b4c08f81bf0c66064c3cb411f8da6191c0c987d8814b0724225817508c2028416080a5012e061c19f8a8510aa1c3c18e8589094612dc2c1856508960d841f189f1023e2ab41c6838f0bda099c54d8a74830f2a1418f8aa282e31a543ed87d7156e1dba052c175014a02840b883a3089611842c0898d0b12128c2c185650a1a080c0f08561046a061c466870e84071f6c36d87d71136296c0e8817f03220b9c556826b138905c622584610b0614340b88a8483c30c7436f81930c7d05c618f81710dc1063e1d187d6830f192437287830ef905d61d680a482e3064c32041218ede049c34a411d83061b2208dc12705cd02963bb87d1089611842c1855511ae1142051c7d50d2a28d436d40a18142028c04b80a50e4a187c3a4876713161624251811b158e1a0439683ad0ed5046e05180a5014206ec2218ac70d021d4c3ad846f11020b7c3b540a58142046c0518097145a028423085810a92061c0e48097014a201444682130f91046e0e487e4822706fc3cb40a381421b4c051873f0c3e1d24048844913821c42051c0a10da6028c089844b02fe11842c185890b02163428684cf0946152426983ad0746046c0c986510b4e198c335866d0c12084c0b889bf082615bc164831f01d609b40a7411b88be0c1c32d88651041044e05086d301460d7c369844b08c2160c28682b5106e064c33440a381421b4c051873f0c3e02440f040a38142119c2c1850d0cc9028608e81750146025c51684610b12128c0508ac7075a190c51684610b12128c30981130ed2268433f411386c218ea050c0a3012e28b423085810a92162425b85830aaa05d422f8307031e2b1c22880a111ae1d143b082a9136e0c842828756814328b423085810a92162425b85830aaa18642e187350e761cf433b86b106ba08144f682130236044c1f98391024213a41fa82ad01420b2a0c7ca2d08a2123454882e0814705d408e84670b12128c0c783a3075a28b4170861d0c26190c10186c70c42028c13d420388ce162425b861b0d3e19fa051c2a908ce16042a48589096e160c2a086c70c4217143b4868301220d8410a89ed0426044408b82bf07e6223410180a28c871cbc33a8acd0e6118761ee81bd0d1d0b8639587350e7a0b843a0418f82ea)))) (q (q (ReplayFast.packedGroup 6 0x4e3008a4303b5004600881a908be0dec0e084508023004c00c81a9001e004400e805f037a151404cc0dd0112027a00ec01d0026017c0de8139021e0cfc0d4800f07a611b41bd80af0132151406e808904720284147829b05421144475834b08ce032c2c48595096a038c48789370a46009c11940a1837a0f4c47a815301410076009805f037a00642a280dd0112086c04f40138352004c007837b08a20dec0cb819b040e25bc019820c802700640c480130352117c007810f03120dec2288203060e006422284650b12128c25a8871030e116c147840f07c20e7c107801d045d004e0d4800f032e043c22f830710e20f4c1bd802f04c60814511820d08f6036400986a706a9081655d8262819f00640d4819b0d0a0c7452180ce8313043c0d4800f06f606241238011032e063414d82a1040a0dbc29f80cb06620fea0c6c24707a60aca0c4c1890352003c00c8205030e119c2c484a3051e103c1f0853f04a2090c2834189848600641bd84510352003c0878205030e0d5c1a8847b01320624199827b0802083400e818c84f70f4c2a5803d07f50626087824306ae11ec04c82050352003c1e98351152600640c384670b06139c19e80f901ba01440d4800f021e0dbc1c4837b08a200640cb820d0312158a121c37b08a200640c384670b1212d4121828f0466081c122c1a90335090e08782ff06f611440d4800f040a119c2c184e706de0e241e9824508f60d540cb8a93067a03e41218959041909160d4800f06de0e24122809903520dec0078197041909161bd8451048700640d4800f07a6096c1318051031306a4222800f076a06241f082870dc6007449f894905f2256a0c4c1a9001e17c4092819b0d0a0c74521814502e61b7a0c3c1871486062211ac3e1090d05fe0bf83c4821f06a40cd831f021d086e05c8544842b1aac52186ec80430334010420588be080e1bd83b28133026446340cb87a6091c47b80cb07f62af2065c24701960c5a0fdc68d063e1a220a4c0cf063a1b6c0e486bc819f1b040e486de80b322c414f848f07a6091c0fd89ad04be00dc02c8149083a21f428f80cf07ed07fe10181ff0ce9080e10282e50405081634b81c90cf1080e10181c90d321a741558696840719ec33f82ab0cf107fe0e48692812b0f8404a41fb87be091c196842b08520c4c18c88f701f20fe41fb829d10e907de0c0821a83eb1b6c521869483e70d6c52441db8c2229aa0d1c3d103b5002e0d1800a817f010c05f41ed88da0f2a0f0ca13150d0086025802083b701d40ed400b82ca002a0e9c0e50a8d06ee0af8a64835704340d541898df21bca0c2c1cf0c9e084c3874183820e2a3426c4153825e054a042c2130109006600c81850ab105fe1468abc826f0c7c3d441238f5a0c7c3cc41178eea0c7c3b7410f8dea2a9206dc06703a2043a05ec62d013b0c74314401983760062031c58b04450136394825e803b081c0cd4019803a00642be804d07620c1c211404d8352007422180191132003c50582f68033156400e804d14160ebc00c81a902fa066c3bb870f039e2744327404d83da156400c8439009a027400b801d00c610140c44063803210e4026809d022e00641d940498dd20d5a00cc55903520ea43e18019013a00440f04019875206a40f08017003210c421a843b026e062200ec063003a01240d483b105ee1004007408586b60e342c8837e803f20f441d401d8092100456381d30352003c17b83af003a08040fa801e803b06a40248401001e0bdc32783af0eee2b1c0e9801d033607ec103801f83361ddc38788dd0aa6263424d801f063e060c37a80850ff1007e18f817e803b06a402481d3080207b41d787770e1e193c0cd8207003a036c2ac401d802e007400f82350486048c05088dd0aa6126c05e41d383520124200800f03a5036e21d80da83db06a40f041d387520bda031c9cf013901260e9806300920f5c20a88a68093074c0f6804907520ffa024c3af00920c34106801f03ee2b1c08f404987a601242b4809d032f0dd4559819683db06a42218495033a078600782f683a7074c1d8804f013a06a4122800f048620420e9c1a9009e0274122800f07fe0ea40d482f683a3019c0348406839f2ad40e586f70ee1070621e82f6823f0f4c096811f07890686245846a833b11b4284414b8bc60d5209bc443029600bc0338136831306245598439032e06220ccc4eb08420dfa0cbc2450259064e18f8856817b02f43c785751495061e35986ae829700fc018819c826f052c0aa83d5026d060e05e878f14960f944c7417f90a2188c3d686b7159e21620bac47303e6098a0b8c9230346253a0b7c743063e1d7a091c579003a090c128859501b9047e0b5813082370e741b8411787b608240cc4115820e2a3409140db887207fa04dca3d08c502562aa856511aa20945154093888a0f9440b4085945e0a8c51f400f810a003c399408581360e8c5638093010a025417f800f01b611141ff84630b12128c08a898107ca0fbc3b44115822a045c17786430e2d045e38c8677159a1cf208ac74105de1cc204ac1930136003c042809501b6045422284630b12128c08b871b0cf22b743a5411788c616044c685830aca145c18e800f05ba065c2e086bb0e4e19cc38e8a5b07ca226c190832b065205bc1de81d2822b1c6439a87410cee11240b983e50dc5) (q (ReplayFast.packedGroup 6 0x2da000c023001a2524012894f0002241449780d31252039402d833f01fe139424b84df13b6137406b88b5116e220401a89510ac608b429a8297129609b44aa8287128a03440d883b5148a0c2c4d44035800a1532012c001120a034c49480d700b62ac44a8891b010e0cfc45a88b704a209644a6834b12a60c3c161827101e10036000890504ae253c012894b04d224bc02d833f0046001402b895104560032012c001120a00d402d800503e2015c1a8871507460992006c91b01ce2ae4162800d09b9000602d805d1292001402b8951067e008c48d892f157213844f18001129607c401c80530049000602e89491236008c02d833f125e2ae426f84ab09c2278c073800500ae254416280a90002015202ec05b1236009c19f8023125e14b455c400d8a4a277410b800d0151015e05c89e6807300e413281f107b6034c1d1855680a70b04161821d0512254a012c0ed1251008e497891b015e02c448a8031007e0016089800512a624bc03e894f06820172002c00500fa008c03c88a900ad008e0028949125e032403e894f00f2251c48280271356022c25784b108e2127c0eb815d020205e41498500800b001449780c700fa253c03c8947120a00944a8856d129609a4030891501b2008c0458053023612a2012c02500fa253c05a892f0192106c26f84ab022d009603c8905004a24e205ac0b5125d028e4a680470729022e00284310876019c45a8139027a07844a240618032022c130400580f2241403e894f000a25240518951125e0d1406389ab095e12cc2388497052e018420d80b5816a246a002c0051296036c03488b5116e07c40ed821c800b01f44a78269125e028c4a880c70a6a14ec29c85270956045c0028217058a246a08bc07900aa2412051c1170145046e0eb83950352176a08bc0db00d222d445b82cd0236174a06dc11712a601f44a78341125d0176135894701b614e4255805c82470b1c48d411792a601f44a7826b01b614e4255894700f20174482411380f2241206dc0c700fa0a5c4a740c780fa253c0638951128e08ac4a5822d1292195c4aa815f04da24bc1a28079120a0104206891b01ce1282063c0a300fa253c03480db0cae20241cd8949059a16fc4a98079129a241c4a38905125e017425484d50aa208f40ac83b5018e251206dc95501b62554242895281b701f44a7826d01462a544a6804700f224bc4a38905123601740af80e713ed028e051894a8193039c48d40a3928e01f44a78269125e01e4482804100ba0e5425440978816267a02ec0c91271016e02e81cb00ba06a402d405d80ba083c0a680db00ba025c41181730e6e06a4089816f001e0044123875710e60e8c1f0874d0145044e08983a90145044e02e814d0536060455083af0ead036e02e81a90225028e02e8800812f01741d6875700220ec40b7405d8352064c09181fb029a04e404b824700ba0dbc55481ab023d01760fd8097048e053409c83d30352028c06d8247029a04e40cb83d300ba0b5415282811585029612383d311ee02840bf8abd08560c5c14086f10339028e12383d308820da41d7817f157a125418b806b01aa067204bc14d03f600640d480a3022e06d404b80a5026e0ea432582e9029104de0d4833a814b06a40a6813903f6028c08b8019012e06040da83e5024e11bc1c4844d06c22adc3c583ff02aa159c21f845909ea257c15388a48147053400c817303860294051882f07ca1ebc11283af026d06d60d481b4832706a41d883ad00320e9c150814d053a1ebc0c9822f0dfd0a863fa81c3026d05560d48154853b053452180a30386025e0d48096841f0064107429b8e0a0c7c38541fb834a1cdc0e5829a826704cc03a8992826f04dc3c9414d8352053206fc0df024a28920aac64b03861eba0a6cac70782070c0fd405b8392045a00ec3d5037a05540a6805b0039048e55781c302450a6e3ce874e84830b6c46c406b848201ac439428d954e23e213dca0d136509de11c80a084eb1edc0c9c1930ca5054e2208152832720fc0ef819284c7113c1f28a4e84c302e449d4097812e1b8212fc30b0669092632e81a90f95090e2378561065e20d4533834e82c311040b04233824e133450c422f8232165c50a42258572092210dc7cd03861e3210ac6ef0db1083e361831f0d7908364ab82c31239082e1c5827709fd0816023826f13e5080e0ad8a5081330264070406585a60b44157806480bb097c12d805d041907fe0d4800e83b70b3c1cb4095853e123c1eb8095083907064ee8525058e09d452089cc8343088c110806909f5062e22c81a0831300bc04c416183720c92085c10b02c228120c3c2251516298412d415388da0f441e44149936a160c2b28517112a0f9419083bc825f0da447b41218412082c0c5408582320212087c45311ae164451c40dd832e0632067c3b7110a0982065c8e511fe271a050c3d310ce091c0bf401d825e0082009c46d15a9004656381a9001e00440098a110b061554067824708da105c47b843706b210a418c841901aa1e8c467401380320074009837b0352003c00c8197031a1114230858302920ae4342401d80220e9c00e801108460b5c0d48019001e111423085810a92160c090837b032e06340a482b903fd00760d4800f00320f4c1bd81970142083402e801c814306a400789ad0429007612f82470429) (ReplayFast.packedGroup 6 0x160c2b2855500b218d4011862b0c6e18cc1ae83e514b622b4261841106520cac04981091145002e0538581131a162425184b500b218d4011862b0c6e168404d82e5001618cc52d83e704c6009444d832b02ba12fc07e809511ca222c11840958b42029c2c484a300b218d404d800b0c660f9c2c0898d0c6e008c31582e51136057452d832b097a13dc131862d08de0f6c1f2805b0882160c2b283b910ee0d94510856f07921892005c369076a026c31b80230c560b9405385810a9226342c484a300b218d42d0809d0c5a04bc1238aa910fe0f840d182b1094e18a41838a5306520cac04a823f0a662b1c098800b020a223448f8411042613fa005c0230c560b1c005820c812b261c163892680b30eb402d862f00b20254319405580aa17fa04ac0a7012a160a02cc3cf0c5e029c2c0898d004618ac31b80550bfe01643168a5907c2287202aca4300a9029e50886368047029c31980a90c5e18dc01183ad0c6a18a416085a101360bbc012889511360a4407b815d10d5029e02d862910e2029a054c0190c6e00345218ac70bfd029e18e862c81470ec405181b714160f7c04d83a9030e029c31881c30c89029e053862b038618f2053c05d10820fa41098ac500a60c9c4bb8201040e0a3c1ff89ad0ca9028e24580a30a421812051c09b0762182c3018207158a0ea4303409b835218e40e18626812f0ec4124406b87a201aa045c46f04f5021e0308077875e016c043833f158e077c1d183ad049228442c185890b02145c251898d0116281c1248097038623ec0e687c700ee295204bc24907d2070c3e3408b8eda1a1c0b98a5707461e1a043c81508820f6c18e881b08de0f2410d407983720eaa03bc26b0519018603081a90f8901860e1878480bb0d6c1f485990b3616742aa84f3094623744488227081d00ae08c835d0302049c50a851510a6144401581e3097227f41dd83bf02d209cc07789f880af070c407405580320032029c3e903e61264207404f8916016a006c00d0352183a01cc69103861a8201ac1a90a1500961f289a680470cfc02d400d83861832003c1bd00be037c0a84005888e026c1c74001925e0034002894f0682001c4a6827101d6011c011814f12360014006894f068203ac011816912aa13240008915010200944a4800d004629a44e682c115a2252a012c00500ae2414006894f0682001c4a6827101d6011c0008915004600bc012822d044e25444a5891b128e02040dd895510120b0402a830113be13440ab8497012e030a012c2970a2614f2002c00d01d6000448a8023004a001448289b90a5e12b419189e300a5001602e800d01d6001c4a68001122a00144a5820513c600e2002c04f006a0174003894d001a09c40758047000a22d445b807713ca0152012c007129a00944a481eb001a09c432c806080ef09f412c80d5069a120c15284890609018602e8007129a003413880eb008e275a027c007129a00944a481eb001a000448a8929061e29e426d80fd0bf500e60918052806b0184012c91b001a00d401c8024806b0b0416389eb129500360068007129a013c133894f000200d4030c949000224544a882bb0046246c05d8081005e1314482404f809e01760ae8946809f03a4003894d008e138c26e8023149a251a01ac0bb0251009612b8904801b254c003894d001a252c1378025009e253c11380c91292251c49c8007129a011c01a829502f60e54281404f92a6001c4a6800d129609bc023800504fe0d1c152840b0192105c4a3895502be28c2012c953000e2534006894b04de07bc012805d009e137c2658001122a011c01180c913ae246c04081c5014d0176003894d001a252c1378023067e0d1c4a782970a7a11c455c891a809f14c4003894d04be08ea012c00d1296001c4a68001122a0b0453d807912350036002800d059a00942f183a9006f0b34182400d85120d1c15283a70bc5001e0038905125e015c01b800c800f24bc003895301d609444a7804f000f001c4a58a950019013e497802312a601840434007925e001c49480e5008609444a7805d004623d4027816902c625541e1816c809f09a41a1814e800f022c0518251129e01744a4822704d224bc12a800d009e008c00288b5116e03e403b815701aa120c1a486fd0582246c0738006811709444a7892f0046022a051c251129e24bc01182850117254c03080eb010f0d0407f4079934a29a2030c4dd00c201e426e8061010e008c4a981c11235021e02e8949044e01e61db894a80c30b0402e8949001a14944ee839912960b3402a895280bb094c02e8904801b01e44a7895100c2241412989490002003448a407980c20944482406192a2000448a802300ae09344a482bb1512246a02ec24d00af253c0008915004624bc48d80e7068614ba02ac001122a008c160847f123500e6000891514d22a742654037800224541268251006e252448284ad095e278c2388057125200e402a81f880af000448a8023010628ec18d81d28073000448a803901f20c4419b80558582014e534891a8073252c00089150046254c07581230cce246a01bc001122a09444dc8904806b008c0d681d7120a040c12980a309b9009601281f114c208741448035019e11e41aa403583e200dc48440259292000448a82bd067e246c4978001122a25240158a5c801b246c040892f01ce))) (q (q (ReplayFast.packedGroup 6 0x56c0838269010a227c0738882808301dc4698441087e003402083b3115623841c48001022a2a7c436806309e209440f482290a56238c475826f068e018410c4077853e11dc03c807711c20e6c0a5407791a6239c205833f04d2227c03b829880f3239c475808300f22382041c65711be08b400640798456003201bc43f006d01de05485368083110421f804080c7237c12b886c80c323b4163888280bb1ef41f287ba80270fbc009404f90b60f9442e401387d2217a006c1a9010600343e381c30f0d003602e806100261a1c0318693011e0034027807880c701840098062809f11bc35281c303be1a4a009c3e908160e24047800d087e013c0de801309060ffc478404f809e0032030c07700c200340438aa102fa06043818459034d01de00c86cb038606a436c406180ee018400c88bd0169023e0d4808f00320852047c08f07be06a404a869307a61f2442481810ed90256239800d090202542a78248812b02541ef8062812b08940e183e507a61e22049c3e90449023e1ed806081070ea40064077875e003202ec097001b0174041801900b601dc0308a110b0615542b2808f001a1b4c222835d023a19bc04980b704922b5c0e183d7053e0f8424886d8811f0174041807700c211145218a110b022b1c35486a303ee02da03bc05d0106016c03b81df00322b1c33786d3075a092436c81731596023a041c05b03be006410a805d010601845218ac7016e070c3494083834a020a047c3a30dd5020e02d81530c9d01763c681a903861f32022c813008a22ec485405380321b6c02980050fba28442c1851702a204943b783770b1d001600283a90fad014e00287d70752014c3ea86950fba290c04a4053831e001605d87db07d2001402987dc800b066c50885890946160c28b850d01761f6c4ff80f7033e1dbc0e6805d0d2a295c52a826b0032022c04786db1396135c45989bb030229fc1018111027600140d98363010602fc062405d8ede28442c1851700321b6c02cc0071375014e02983af0fa9014e3df80bb0fb60fa41ad801900ba1b6c42080f700b6014c3ee8a11000a295c521858902ca128c0518a5480a702ec3ed83e90336006436d848b083e0bf43e78ac500a60164100828f11ea1a5205dcac7075a02ec1d887dc817700640fa87d4816f1a1c00c878d00c2290c36540b583961b2a048c09113a902ce21484410b6500d601a820a815300d41ca40a7806a11d2052c03513b1028e01a8a7c813700d44794091806a0fd2047c035148d022e01a84bc810b00d44e44043808623aa031c1c30d0d017e1a3805a80b3114c0424047846e050a022c8130aba04fc49e4043816621e2020c39b076500ae01a802a800f023c0034035808617cc56380590122139c023805f00820114031805b13fa164c00c85bb006a0a7c06e406380c6145c05140598a2e0064052804100be139c022859300be07541d68058808f011c021808b0136010a023c043008e026e508809b0b05011e023805f03aa01641d6805f0386174204dc0190a2e026a052c5ab0147281c2d6409d8792016a02fc1a900bd026e3698a070ba9024628b8019141216f2023c043008e011440c8a1080bf02442c1851700bd02465088042811727ec2bf405f8032017a031c0190b55017e2db8a070b8d01662eb81c30bcd010e02181a90bd2070c2ec404380b610fc2458043080a259c0238041008a11bc216805f10d2022c43740438916011c0208045008610b45098869119209444808354808706a400c80911416026c0218a1f0916016405380a501450166245899710c6161c190806300b2281c28c851b09de078c04e85c3037e177204ec04500820f5c22a81e5013a09042ef85930bdd027602080450bb6164c1244059808e01042e585c90b9a0b6c12782591225010e020804500b2282c031809d0b9617242e682db00860e842e882070ab502762c383210082011450385190a3613bc0f189fd013a177c2f085db0bba09041d081e4813b01040228a070a36078c2c98041008a281c28d81e313fa0272031c5af038616b202cc0590145010e2e485cd008601040f280630426244406a892c813b0ec41d785f681370c0c02c80a30b71016602c80918b6e070c2da40598916011c0208045014e024418e809b0b9e16b42e3809d075a175c2c984f90936016443b85d4814f010402285a30b3e1684503851b03c627f42c985a5075a16a2052c091013616b43da809c8147010c02285b10b96145408c83af0bd5027602080450122051c04d85d08117289c045409b90f6281a04ac0190db501561eb8a16804b26bc01f402392c6075c499401d840e2b12006c8ad0da5002e02d800d075e002a006c019001a009431980bd0c52026c005862f00aa046400e82fd0c56043c1d48630803b002c245843f0486008c3158635021e0072011c0230aaa15c41f283730ade0a3c5698624804b009431783ad0016122c05e805986d20e84052402580aa026c01282070c51015600583b1014618d2012c37b00320034005813911b6065c2aa85710c520c7431680c1031a1894147829f082618d2009c1bd0025008e45680190232003200ec3a50c61002e01280590c6a002c1f4863106de0f8447b80bc8017002c317863700aa18dc05380250b022634011862b14b218b447d832100390096005862f014e16044c685890946) (ReplayFast.packedGroup 6 0x4e1d780048023008c04a8a7280170ea400240098762001602d81df00320154005800906d2012c1e98011010e070c029831d074600140bf89d300ed002656380090026046401c4013958e0024008818100160f4c0438887011a11741b78013063a00144e98060802700440e1805280172b1c00580190022004c043819f009600e402a802100560d74021402b8022004c1f2802b008500860c0800b011a022c1b08ab7115e159c2b2850f09e615c450a8111081e025c2af8a008023006400880850096004c0438079158e0084023805d009e0e8c1128008809f002c042819f011a0d8439685710ae60c742b284f305e228bc44880cb1401011e0108079010a013c0288047011a0fa4112800906d205cc3968571063a139c002808f0289011e1e980850042011c03c404f8042021403c804f07a6011e1d180470011013e1e9808d07d20894004836900d62af418e80048027012c02b80128097016c02780a7009e006402581c300f1012e1d68009009e02840258511093a070c05188db0041012e02781c30142028c01083ad001204640c884210702154c4f4805f0095013e00c8083010a014c050805b075a002418e8a2900c60e0c02740a18152028402940a98142029e0e180108147018c18e8a2881430eb40208008813b24344b281411281026e49180b112690036108800c812f0a44006409584520032049c213001900161238004811f0494096405580f2016c0e181df0105011e08c822507c20f1c0928143008e066427e404387460022005c1a900aa070c02140098016002202ec00b00b9015e00580568073002c01c408d801609d2045c00b10c1021e00582f6810b002c3bf408380161b9a03cc00b0dad0156005880c809f002c350404380161eea010c00b0d21004e00587bc8023002c3cd400f8026013a005cac700b6010c00580550642003c00883ad00410156008800f06d22b042c2400f808600440d2800f09260c74002846f02c1010e0218011075a00441d18a110b12128c0e187950d121cb43cc404b891e0152008c1a50021010e0ef80528043033402583d106d2224c010836d0746010c0908277085e06ba034c06902e901de189800480b30b6c00640098ef220e40ea81df1005001e02d80070012265c0e740098c7a001c245800d00321b7400487e100a6065408c831d0d2e0014237805880130ebc003c00d00321b743f480770b02263400387e1075a2b1c3f3869700a6002418e80050ee205243f2804313a621fa003c7e900ee160c28b850d00321b7452180070d2d01de00687e9001226d2003c0070ee100de01b837880c700dc1ec4061806e07b202cc03712cd012601b808c805700ac119404383fe01240028011158e010c18e8a110b12128c02c87410cee016c0a98a710e5a0e8c39e405980220124002831d00b6054c07d4049888a118c00880590092066a02cc0110746004400682ef00b6054c2c484b500860044123836915522b1c08f810d00b20abc2018201001a06141184059806e23dc23682f50141010e1d68011802200760d4877680170c74002c1a90086003400580790fde0ec43f880590fbe00141d7801d0fd90166006800b00860ec43f88a0b0fd60a5403c87ef000a01641d787ec80b3003410388ca8017006403181c90086002c02c899700b50166005805b0086218c2c383b107520a3c19087550bea1d42005c06100ee002c08c805900f2020c0ca800c810701dc4168093105101e61d480428017070c005406180860ebc03c40598762010e021806100b2290c042405980b20eb40414061958e1a2c0d481c30d31001e0038a1880b306a40218061010a290c04386991422160c28b80590ee5021e0218061010a290c03bcac700ed02160d4801900c61b7a030c061010706a43f6807983861e7a031c1c30d9d01860d480630fe206a4021801907461fbc0068053088e0bbc50881d913fe0fa452b85830b120a4414a80f702ba143425b808b014e0e4c3b980611396072c101406380c6070c3d24063958e0e8c031807783861a2a031c04302e6070c52b87a080c306a436f8a150ee501260a9805a808701244278043075a212a02fc3a7131a0c8411a40498086212c02f8ac700c208241ed884d07ca1ad420587a7024e01241d183ff02662342024c0370091018601b805f109a010c4258ac70d6a0f6c030843306d60d9c125827500a21e9c55b81270ad612ec02d859307921fca030c04310960f6c1c3405f806e11b4021884b07b61e9c024c05b0792070c3f94043958e006437d86b5006e1e9c0c08849038621343f9846d07a60272020c207001900de0068037008223bc469815f0092239c02188e1045201dc20588ab02ee018a021c04911ce234c02088ef008600dc21f827d1156000402f8a8b076e087416c838911c6079c54f827309d214c411d830b11a600dc16b847706a6026c071833c80bf22ac0008107015e0b0407988828093003401b822b045a238403088de808700dc16b8477087e0bb40248042806f23ac01b8079008211dc23e807700be107203bc04100ed00de03c847d006e15b454a834704b501e6220843f00f20ecc020847700aa016a03cc389008222ac477888311da234c000827901ea026a03bc427087e02ca020c04100b501862208a988083234c02088e700ee110421f83b307120e6c00088ab11c2)) (q (ReplayFast.packedGroup 5 0x9c01780190252279c034801b00260032001c001004e00bc015801900060d1c03e8099007e06f400a8017133200cc0188045026a100c00e8001004e24844b882c70071000e0008027005e00644c480988003001401b805b0002001c007802d001200040058003003e2492004c5f506420092000c02d0002002c0048023005600444ce80208023008c0148479001200b4000802b001600d4008803a806b09f42df807a8043008403282d505a1008e016800100162a2c01a8022807725840eb8930804b00941a9400f80b60024005803b001e1da201dc009005600b4000800b151600ec007c1c9001d00ee3a58741012601644ba400f805a00040058009001e016c0158a8b000e024c4ba801f80b2007a016c28f005a016a01cc9e712d500de015805a800b001402d401d848a010400e403583520612002c18b000900ce0d481ce806306a4342402d85060012015ca0b000900a60ee8004804f0c0c002402589160012010c4570009001e0d48006803f06a4029400f8352201a001c1a90e45000600283b1000a000c01089230172245c0408941005224d4073800f12f20004083830112ca056c1d483cd12e622842f1822112fe240c0f380a4801f0014010800306020edc4b989410002041c0058965124624d4073803512fe0ffc4f783b50c9a2572006c9c301c200cc4fa865f09020132001c005075200044a08171000a003401083b1007a00ec00f802712fe000c530896d075e00940074003800a007c013897f02ce294427689a3000601cc03781070b7e25e401083af111e099423c896d03d600b40078091108601fc11c40038006088c3d982c101c602ac49140278516101a012c0210b7e00942008220804b00141f5888e803f00142df802100da01c403a8223043e0ce41d7888f03fa25b423c884307fe25fc007c00f0082007a006c97b12e602544b6800d04a625044bc817112ca0004101815b140608140748934801b00141d8890d12ca250404e800102b6041c08a8a8d14a21364006897f07fe0ed4012816b12ba042c0e3812a804b00040ad889712fa03dc05681d712690086002802112f6002c0128973012a25b401789e7121a0ec40e88965000225040c1897e804b00140058021003200bc0d081dd08f606244f0402180b60cfc49a8021122e000c49180e70a5e00bc4864021800a0064474801b08d200841d783a90b7e097412d83d3006e20ca010c01911d225cc00d896d005e243449a8923128202744b280270002039c0ad8115001a140200dc93b1446001423483850091000e00c809b122e00c40578a37005e019c4868965013e006c044892b004a06f4098800312b9) (ReplayFast.packedGroup 0 0x69402d80030002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15624 : (runProg 6 (evenMask 217) (s15624,get4 s15624 0) p15624).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h3 h8 h28 h30 h31 h46 h63 h64 h68 h75 h78 h80 h84 h93 h100 h102 h106 h116 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u84 (R u68 Z1006 68) 84) 116)
  have u82 := (R u116 (R u84 (R u68 Z1012 68) 84) 116)
  have u88 := (R u116 (R u84 (R u68 Z1015 68) 84) 116)
  have u92 := (R u116 (R u84 (R u68 Z1016 68) 84) 116)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s15624 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5640,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1712,(R Z2873 u127 127),(R Z4772 u100 100)⟩,⟨⟨(R u1 Z389 1),(R (R Z6192 u75 75) u88 88),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z2013 71),(R u126 Z3208 126),Z5218⟩,⟨⟨(R (R Z782 u8 8) u14 14),Z6688,(R (R Z782 u8 8) u14 14),(R (R Z782 u8 8) u14 14)⟩,Z2278,Z3534,(R Z5418 u93 93)⟩,⟨⟨(R u57 Z1242 57),(R (R Z7765 u28 28) u92 92),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2585 u54 54) u58 58),Z3858,(R (R (R Z5522 u93 93) u100 100) u106 106)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5757 u106 106),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,(R (R Z1815 u67 67) u100 100),(R u57 Z2946 57),Z4810⟩,⟨⟨Z497,(R (R (R Z6312 u28 28) u80 80) u92 92),Z497,Z497⟩,(R u102 Z2071 102),Z3328,Z5245⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R (R (R Z7249 u28 28) u75 75) u92 92),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,Z2401,Z3619,Z5437⟩,⟨Z1355,(R u116 Z2694 116),(R Z3995 u93 93),(R Z5561 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5783 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u102 Z1900 102),(R u126 (R u121 Z2996 121) 126),Z4831⟩,⟨⟨Z618,(R Z6448 u83 83),Z618,Z618⟩,Z2189,Z3412,Z5319⟩,⟨⟨Z1088,(R (R (R Z7526 u28 28) u82 82) u92 92),Z1088,Z1088⟩,Z2463,Z3708,(R Z5470 u106 106)⟩,⟨(R u31 Z1556 31),(R Z2745 u61 61),Z4319,(R Z5589 u100 100)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5864,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R u102 Z1975 102) u110 110),(R (R (R Z3092 u52 52) u58 58) u64 64),Z4869⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R (R Z6542 u28 28) u92 92),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,Z2247,Z3471,Z5345⟩,⟨⟨(R u7 Z1141 7),(R (R (R Z7689 u28 28) u88 88) u92 92),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u57 Z2518 57),Z3789,Z5494⟩,⟨(R (R (R Z1656 u80 80) u88 88) u95 95),Z2825,Z4447,Z5619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5645,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u102 Z1744 102),(R Z2877 u127 127),Z4780⟩,⟨⟨(R u65 Z418 65),(R Z6232 u75 75),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z2021 71),(R u126 Z3301 126),(R (R Z5225 u93 93) u106 106)⟩,⟨⟨(R u1 Z817 1),(R (R Z6972 u28 28) u92 92),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z2294 u100 100) u106 106),Z3550,(R Z5423 u93 93)⟩,⟨⟨(R u121 Z1271 121),Z7834,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2613,Z3862,(R (R Z5528 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5763 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1820,(R u121 Z2951 121),(R (R Z4816 u93 93) u106 106)⟩,⟨⟨(R Z515 u3 3),(R (R Z6360 u82 82) u88 88),(R Z515 u3 3),(R Z515 u3 3)⟩,(R u57 Z2086 57),Z3372,(R Z5254 u100 100)⟩,⟨⟨Z1044,(R (R (R Z7322 u28 28) u83 83) u92 92),Z1044,Z1044⟩,(R u63 Z2418 63),Z3647,Z5441⟩,⟨(R (R (R Z1390 u75 75) u92 92) u95 95),(R u116 (R u84 Z2701 84) 116),Z4039,(R Z5566 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5821,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1914,(R u57 Z3021 57),Z4835⟩,⟨⟨Z625,Z6472,Z625,Z625⟩,Z2210,Z3422,(R Z5327 u93 93)⟩,⟨⟨Z1110,(R (R (R Z7589 u28 28) u83 83) u92 92),Z1110,Z1110⟩,Z2486,Z3716,Z5477⟩,⟨(R u63 (R u31 Z1560 31) 63),Z2769,(R (R Z4375 u93 93) u100 100),(R Z5594 u100 100)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6056,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1984 7),(R u116 Z3105 116),Z4890⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R (R Z6552 u28 28) u92 92),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,Z2253,Z3500,(R (R Z5353 u100 100) u106 106)⟩,⟨⟨(R u31 (R u7 Z1149 7) 31),(R Z7708 u88 88),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,(R u121 Z2538 121),Z3806,Z5500⟩,⟨(R u1 Z1663 1),(R u63 Z2830 63),Z4463,Z5623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5663 u100 100) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1771,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4787 u100 100)⟩,⟨⟨Z456,Z6268,Z456,Z456⟩,Z2036,(R u126 Z3305 126),(R Z5233 u93 93)⟩,⟨⟨Z869,Z7018,Z869,Z869⟩,Z2336,Z3568,(R Z5427 u93 93)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2637 u52 52),Z3868,(R (R Z5544 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5768 u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R (R Z1842 u4 4) u52 52),(R u121 Z2957 121),(R Z4821 u93 93)⟩,⟨⟨Z547,(R Z6404 u83 83),Z547,Z547⟩,(R u121 Z2126 121),Z3378,Z5285⟩,⟨⟨(R Z1070 u93 93),(R (R (R Z7445 u28 28) u80 80) u92 92),(R Z1070 u93 93),(R Z1070 u93 93)⟩,Z2431,Z3663,(R Z5451 u100 100)⟩,⟨(R u31 Z1461 31),(R u116 (R u84 Z2710 84) 116),(R Z4215 u106 106),(R Z5574 u93 93)⟩⟩,⟨⟨⟨Z247,Z5840,Z247,Z247⟩,(R u102 Z1954 102),(R u63 (R u57 Z3031 57) 63),(R Z4845 u100 100)⟩,⟨⟨(R Z651 u93 93),Z6492,(R Z651 u93 93),(R Z651 u93 93)⟩,(R Z2237 u75 75),Z3430,(R Z5333 u93 93)⟩,⟨⟨(R Z1126 u88 88),(R (R (R Z7593 u28 28) u83 83) u92 92),(R Z1126 u88 88),(R Z1126 u88 88)⟩,(R (R Z2502 u80 80) u110 110),Z3756,Z5483⟩,⟨(R u63 (R u31 Z1572 31) 63),(R u126 Z2803 126),(R Z4399 u93 93),(R Z5609 u106 106)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6112 u80 80),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1992 7),(R u126 Z3195 126),(R Z5208 u93 93)⟩,⟨⟨(R u7 Z720 7),(R (R Z6568 u28 28) u92 92),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2257,Z3506,(R Z5378 u106 106)⟩,⟨⟨Z1191,(R (R Z7745 u28 28) u92 92),Z1191,Z1191⟩,(R u121 Z2547 121),Z3827,(R Z5512 u93 93)⟩,⟨(R u65 Z1689 65),Z2837,Z4631,Z5629⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5678 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1791 u3 3),(R u116 Z2916 116),(R Z4803 u106 106)⟩,⟨⟨(R u78 Z477 78),(R (R Z6300 u80 80) u83 83),(R u78 Z477 78),(R u78 Z477 78)⟩,(R (R Z2054 u8 8) u38 38),Z3319,Z5239⟩,⟨⟨Z882,(R (R Z7133 u28 28) u92 92),Z882,Z882⟩,(R Z2346 u110 110),Z3593,(R Z5433 u106 106)⟩,⟨(R (R Z1336 u82 82) u92 92),(R u116 Z2644 116),Z3882,(R (R Z5548 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5777 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1888,(R u121 Z2962 121),(R Z4826 u100 100)⟩,⟨⟨(R u68 Z587 68),(R Z6424 u83 83),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u46 Z2149 46),Z3385,(R Z5313 u93 93)⟩,⟨⟨Z1076,(R (R (R (R Z7491 u28 28) u82 82) u83 83) u92 92),Z1076,Z1076⟩,(R Z2450 u127 127),Z3690,(R Z5466 u106 106)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z2740 u54 54) u61 61),(R Z4275 u106 106),(R Z5581 u93 93)⟩⟩,⟨⟨⟨(R u102 Z289 102),Z5847,(R u102 Z289 102),(R u102 Z289 102)⟩,(R u102 Z1966 102),(R u121 Z3048 121),(R Z4862 u106 106)⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z6516 u88 88),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,Z2243,Z3447,(R Z5340 u100 100)⟩,⟨⟨(R u7 Z1132 7),(R (R (R Z7633 u28 28) u88 88) u92 92),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2507,Z3780,Z5489⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R u126 Z2813 126),(R Z4415 u93 93),(R Z5613 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z6130 u28 28) u92 92),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,(R u7 Z1997 7),(R u126 Z3201 126),Z5213⟩,⟨⟨(R u71 Z746 71),Z6656,(R u71 Z746 71),(R u71 Z746 71)⟩,Z2261,Z3527,Z5394⟩,⟨⟨(R Z1206 u8 8),(R (R Z7754 u28 28) u92 92),(R Z1206 u8 8),(R Z1206 u8 8)⟩,Z2556,Z3833,(R Z5516 u93 93)⟩,⟨(R u65 Z1698 65),Z2855,Z4695,Z5634⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5641,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1714,Z2874,(R Z4774 u106 106)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z6194 u28 28) u75 75) u92 92),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z2016 71),(R u126 (R Z3210 u110 110) 126),Z5219⟩,⟨⟨(R Z783 u8 8),(R (R (R Z6949 u28 28) u82 82) u92 92),(R Z783 u8 8),(R Z783 u8 8)⟩,Z2287,Z3545,(R (R Z5419 u93 93) u100 100)⟩,⟨⟨(R u57 Z1248 57),Z7808,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3859,(R (R Z5525 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5758 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1816 u67 67) u100 100),(R u57 Z2947 57),Z4811⟩,⟨⟨Z500,(R Z6328 u80 80),Z500,Z500⟩,(R u102 Z2072 102),Z3335,(R (R Z5248 u100 100) u106 106)⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R (R (R Z7252 u28 28) u75 75) u92 92),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,Z2402,Z3620,Z5438⟩,⟨(R u31 Z1358 31),(R u116 (R u84 Z2696 84) 116),Z3999,(R Z5562 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5800,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u102 Z1902 102),(R u126 (R u121 Z2998 121) 126),Z4832⟩,⟨⟨(R Z620 u14 14),(R Z6452 u88 88),(R Z620 u14 14),(R Z620 u14 14)⟩,Z2196,Z3413,Z5320⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z7527 u28 28) u82 82) u92 92),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u46 Z2469 46),Z3712,(R Z5471 u106 106)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z2761,(R Z4331 u106 106),(R Z5591 u100 100)⟩⟩,⟨⟨⟨(R (R u7 (R Z317 u3 3) 7) u8 8),Z5866,(R (R u7 (R Z317 u3 3) 7) u8 8),(R (R u7 (R Z317 u3 3) 7) u8 8)⟩,(R (R u102 Z1976 102) u110 110),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4872⟩,⟨⟨Z705,(R (R Z6546 u28 28) u92 92),Z705,Z705⟩,Z2248,Z3472,Z5348⟩,⟨⟨(R u31 (R u7 Z1143 7) 31),(R (R (R Z7690 u28 28) u88 88) u92 92),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,(R u57 Z2521 57),Z3801,Z5495⟩,⟨(R (R (R (R Z1657 u80 80) u88 88) u92 92) u95 95),Z2826,Z4451,Z5620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5647,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u102 Z1757 102),Z2878,Z4781⟩,⟨⟨(R u65 Z421 65),(R Z6244 u83 83),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z2022 71),(R u126 Z3302 126),(R Z5227 u93 93)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z6982 u28 28) u88 88) u92 92),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2295,Z3563,(R Z5424 u93 93)⟩,⟨(R u121 Z1276 121),Z2632,Z3863,(R (R Z5529 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5764 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1823,(R u121 Z2952 121),(R Z4817 u93 93)⟩,⟨⟨(R Z518 u3 3),(R (R (R Z6362 u28 28) u82 82) u92 92),(R Z518 u3 3),(R Z518 u3 3)⟩,(R u57 Z2095 57),Z3373,(R Z5269 u106 106)⟩,⟨⟨Z1046,(R (R Z7357 u28 28) u92 92),Z1046,Z1046⟩,(R u63 Z2420 63),Z3651,(R (R Z5444 u100 100) u106 106)⟩,⟨(R (R (R Z1391 u75 75) u83 83) u92 92),(R u116 Z2703 116),Z4191,(R Z5568 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5826,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1923,(R u57 Z3022 57),(R (R Z4839 u100 100) u106 106)⟩,⟨⟨(R u78 Z629 78),Z6476,(R u78 Z629 78),(R u78 Z629 78)⟩,Z2213,Z3424,(R (R Z5328 u93 93) u100 100)⟩,⟨⟨(R (R Z1123 u82 82) u88 88),(R (R (R Z7590 u28 28) u83 83) u92 92),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,Z2488,Z3719,Z5478⟩,⟨(R u63 (R u31 Z1566 31) 63),Z2770,(R (R Z4383 u93 93) u106 106),(R Z5595 u100 100)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z6060 u88 88),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u7 Z1986 7),(R Z3120 u92 92),Z4894⟩,⟨⟨(R u7 Z714 7),(R (R Z6554 u28 28) u92 92),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2254,Z3501,(R Z5358 u100 100)⟩,⟨⟨(R u71 Z1171 71),(R (R Z7741 u28 28) u92 92),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2541 121),Z3809,Z5503⟩,⟨(R u1 Z1666 1),Z2832,(R Z4567 u106 106),Z5625⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5665 u100 100) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1773,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4789 u106 106)⟩,⟨⟨(R Z462 u14 14),Z6272,(R Z462 u14 14),(R Z462 u14 14)⟩,Z2038,(R u126 Z3306 126),(R Z5235 u100 100)⟩,⟨⟨Z871,Z7023,Z871,Z871⟩,(R Z2342 u110 110),Z3570,(R Z5428 u93 93)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2638 u52 52),Z3875,(R (R Z5545 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5770 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R (R Z1844 u4 4) u52 52),(R u121 Z2958 121),(R Z4822 u93 93)⟩,⟨⟨Z550,(R (R Z6408 u83 83) u88 88),Z550,Z550⟩,(R u121 Z2128 121),Z3380,Z5289⟩,⟨⟨(R Z1073 u93 93),(R (R (R Z7446 u28 28) u80 80) u92 92),(R Z1073 u93 93),(R Z1073 u93 93)⟩,Z2434,Z3665,(R Z5452 u100 100)⟩,⟨(R (R Z1472 u30 30) u61 61),(R u116 (R Z2713 u100 100) 116),Z4235,(R Z5575 u93 93)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),Z5841,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,(R u102 Z1957 102),(R u57 Z3032 57),(R Z4847 u100 100)⟩,⟨⟨(R u78 Z683 78),(R (R (R Z6494 u28 28) u88 88) u92 92),(R u78 Z683 78),(R u78 Z683 78)⟩,(R Z2239 u75 75),Z3441,(R Z5336 u93 93)⟩,⟨⟨(R Z1127 u82 82),(R (R (R Z7594 u28 28) u83 83) u92 92),(R Z1127 u82 82),(R Z1127 u82 82)⟩,(R (R Z2503 u80 80) u110 110),Z3775,Z5484⟩,⟨(R u31 Z1574 31),(R u126 (R u102 Z2806 102) 126),(R Z4403 u93 93),(R Z5610 u106 106)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6116 u82 82),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1993 7),(R u126 Z3197 126),Z5209⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z6632,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,Z2258,Z3517,(R Z5379 u106 106)⟩,⟨⟨Z1197,(R (R Z7749 u28 28) u92 92),Z1197,Z1197⟩,(R u121 Z2548 121),Z3828,(R Z5513 u93 93)⟩,⟨(R u65 Z1692 65),Z2838,Z4655,Z5630⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5685 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1805,(R u116 Z2921 116),Z4804⟩,⟨⟨(R u78 Z478 78),(R Z6304 u80 80),(R u78 Z478 78),(R u78 Z478 78)⟩,(R u102 Z2058 102),Z3323,Z5240⟩,⟨⟨Z883,(R (R (R (R Z7217 u28 28) u75 75) u83 83) u92 92),Z883,Z883⟩,(R u62 (R u46 Z2351 46) 62),Z3594,Z5434⟩,⟨(R Z1337 u92 92),(R u116 Z2645 116),Z3883,(R (R Z5549 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),(R Z5779 u106 106),(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,(R Z1893 u38 38),(R u121 Z2963 121),(R Z4828 u106 106)⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u92 92),(R Z6428 u83 83),(R (R (R Z595 u75 75) u80 80) u92 92),(R (R (R Z595 u75 75) u80 80) u92 92)⟩,Z2151,Z3386,Z5314⟩,⟨⟨Z1077,(R (R (R Z7502 u28 28) u82 82) u92 92),Z1077,Z1077⟩,(R Z2451 u127 127),Z3691,(R Z5467 u106 106)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R (R Z2741 u54 54) u61 61),Z4283,(R Z5582 u93 93)⟩⟩,⟨⟨⟨(R u78 Z290 78),Z5853,(R u78 Z290 78),(R u78 Z290 78)⟩,(R (R u102 Z1971 102) u110 110),(R u121 Z3058 121),(R Z4864 u106 106)⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R Z6524 u88 88),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,Z2244,Z3449,(R Z5342 u106 106)⟩,⟨⟨(R u7 Z1135 7),(R (R Z7644 u28 28) u92 92),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 Z2509 57),Z3783,Z5490⟩,⟨(R (R (R (R Z1653 u80 80) u88 88) u92 92) u95 95),(R u126 (R u102 Z2815 102) 126),(R Z4423 u100 100),(R Z5614 u106 106)⟩⟩,⟨⟨⟨(R u71 Z364 71),(R (R Z6176 u75 75) u80 80),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z2007 71),(R u126 Z3203 126),Z5214⟩,⟨⟨Z777,Z6664,Z777,Z777⟩,Z2262,Z3528,Z5395⟩,⟨⟨(R (R Z1207 u8 8) u20 20),(R (R Z7759 u28 28) u92 92),(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,Z2560,Z3835,(R Z5517 u93 93)⟩,⟨(R u65 Z1700 65),Z2863,Z4699,Z5635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5643,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1715,(R Z2875 u127 127),Z4775⟩,⟨⟨(R u1 Z396 1),(R Z6212 u75 75),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z2018 71),(R u63 (R u31 Z3231 31) 63),(R Z5222 u93 93)⟩,⟨⟨Z811,(R (R (R Z6961 u28 28) u83 83) u92 92),Z811,Z811⟩,(R (R Z2289 u100 100) u106 106),Z3546,(R (R Z5421 u93 93) u106 106)⟩,⟨⟨(R u121 Z1265 121),Z7814,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u116 Z2589 116),Z3860,(R (R Z5526 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5759 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1817 u67 67),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4813 u93 93)⟩,⟨⟨Z503,(R Z6340 u80 80),Z503,Z503⟩,(R Z2081 u100 100),Z3337,(R Z5250 u100 100)⟩,⟨⟨Z1023,(R (R (R Z7253 u28 28) u75 75) u92 92),Z1023,Z1023⟩,(R u63 Z2404 63),Z3642,Z5439⟩,⟨(R (R (R (R Z1388 u75 75) u83 83) u92 92) u95 95),(R u116 Z2697 116),Z4027,(R Z5563 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5817,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u102 Z1903 102),(R u63 (R u57 Z3019 57) 63),Z4833⟩,⟨⟨(R Z621 u14 14),Z6464,(R Z621 u14 14),(R Z621 u14 14)⟩,Z2198,Z3415,Z5321⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z7568 u28 28) u83 83) u92 92),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2472,Z3713,Z5475⟩,⟨(R u31 Z1558 31),Z2766,Z4359,(R Z5592 u100 100)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5869,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1977,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4873⟩,⟨⟨(R u7 Z707 7),(R (R Z6548 u28 28) u92 92),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2250,Z3475,Z5349⟩,⟨⟨(R u31 (R u7 Z1146 7) 31),(R (R (R Z7692 u28 28) u88 88) u92 92),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,(R u57 Z2525 57),Z3803,Z5496⟩,⟨(R (R (R Z1658 u80 80) u88 88) u92 92),(R u63 Z2827 63),Z4455,Z5621⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5648,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1762 u100 100) u106 106),Z2888,(R Z4785 u93 93)⟩,⟨⟨(R u65 Z422 65),Z6248,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z2023 71),(R u126 Z3303 126),(R Z5228 u93 93)⟩,⟨⟨(R u65 Z854 65),(R (R Z6996 u28 28) u92 92),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u46 Z2304 46),Z3564,(R Z5425 u93 93)⟩,⟨(R u121 Z1277 121),(R Z2634 u52 52),Z3864,(R (R Z5530 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5765 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1829,(R u121 Z2954 121),(R Z4818 u93 93)⟩,⟨⟨(R Z519 u3 3),(R Z6392 u82 82),(R Z519 u3 3),(R Z519 u3 3)⟩,(R u57 Z2099 57),Z3375,(R Z5270 u106 106)⟩,⟨⟨Z1049,Z7379,Z1049,Z1049⟩,Z2423,Z3656,(R Z5447 u100 100)⟩,⟨(R (R (R (R Z1392 u75 75) u83 83) u92 92) u95 95),(R u116 (R u84 Z2705 84) 116),(R Z4199 u93 93),(R Z5569 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5833,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u102 Z1951 102),(R u63 (R u57 Z3029 57) 63),(R Z4840 u100 100)⟩,⟨⟨(R u78 Z632 78),Z6480,(R u78 Z632 78),(R u78 Z632 78)⟩,Z2220,Z3425,(R (R Z5330 u93 93) u106 106)⟩,⟨⟨(R (R Z1124 u82 82) u88 88),(R (R (R Z7591 u28 28) u83 83) u92 92),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,Z2497,Z3752,Z5479⟩,⟨(R u63 (R u31 Z1568 31) 63),Z2771,(R Z4387 u93 93),(R Z5596 u100 100)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z6062 u28 28) u92 92),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u7 Z1987 7),(R u126 (R u121 Z3155 121) 126),Z4898⟩,⟨⟨(R u7 Z716 7),(R (R Z6558 u28 28) u92 92),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2255,Z3503,(R Z5374 u106 106)⟩,⟨⟨(R (R (R Z1177 u83 83) u88 88) u95 95),(R (R Z7743 u28 28) u92 92),(R (R (R Z1177 u83 83) u88 88) u95 95),(R (R (R Z1177 u83 83) u88 88) u95 95)⟩,(R u121 Z2542 121),Z3823,(R (R Z5509 u93 93) u100 100)⟩,⟨(R u1 Z1668 1),(R u63 Z2833 63),(R Z4571 u106 106),Z5626⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5670 u100 100) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1782,(R u116 Z2909 116),Z4800⟩,⟨⟨(R u78 Z467 78),Z6292,(R u78 Z467 78),(R u78 Z467 78)⟩,Z2047,(R Z3315 u127 127),(R Z5237 u106 106)⟩,⟨⟨Z873,(R (R (R Z7097 u28 28) u83 83) u92 92),Z873,Z873⟩,(R Z2344 u110 110),Z3589,(R Z5429 u93 93)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u116 Z2640 116),Z3880,(R (R Z5546 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5772 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1871,(R u121 Z2960 121),(R Z4823 u93 93)⟩,⟨⟨Z553,(R (R (R Z6410 u28 28) u83 83) u92 92),Z553,Z553⟩,(R u46 Z2141 46),Z3382,Z5290⟩,⟨⟨(R Z1074 u93 93),(R (R (R Z7448 u28 28) u80 80) u92 92),(R Z1074 u93 93),(R Z1074 u93 93)⟩,(R Z2448 u127 127),Z3670,(R Z5464 u106 106)⟩,⟨(R u126 Z1539 126),Z2719,(R Z4259 u93 93),(R Z5577 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z5844,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,(R u102 Z1960 102),(R u121 Z3046 121),(R Z4860 u106 106)⟩,⟨⟨(R u78 Z686 78),(R Z6508 u88 88),(R u78 Z686 78),(R u78 Z686 78)⟩,(R Z2240 u75 75),Z3443,(R Z5337 u93 93)⟩,⟨⟨(R (R Z1128 u82 82) u88 88),(R (R (R Z7596 u28 28) u83 83) u92 92),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,(R (R Z2504 u80 80) u110 110),Z3776,Z5485⟩,⟨Z1606,(R u126 Z2807 126),(R Z4407 u93 93),(R Z5611 u106 106)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6124,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1995 7),(R u126 Z3199 126),(R Z5210 u100 100)⟩,⟨⟨(R u7 Z723 7),Z6636,(R u7 Z723 7),(R u7 Z723 7)⟩,Z2259,Z3519,(R Z5380 u106 106)⟩,⟨⟨(R (R Z1203 u8 8) u20 20),(R (R Z7750 u28 28) u92 92),(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,(R u121 Z2550 121),Z3829,(R Z5514 u93 93)⟩,⟨(R u65 Z1694 65),(R u63 Z2839 63),Z4675,Z5632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5691 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1813 u67 67) u100 100),(R Z2928 u88 88),Z4807⟩,⟨⟨(R u78 Z483 78),(R (R Z6308 u80 80) u88 88),(R u78 Z483 78),(R u78 Z483 78)⟩,(R u102 Z2059 102),Z3325,Z5242⟩,⟨⟨(R Z886 u20 20),(R (R Z7220 u75 75) u83 83),(R Z886 u20 20),(R Z886 u20 20)⟩,(R u62 (R u46 Z2354 46) 62),Z3611,Z5435⟩,⟨(R (R Z1340 u82 82) u92 92),(R u116 Z2647 116),Z3884,(R Z5559 u93 93)⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),(R Z5780 u106 106),(R u84 (R u68 Z184 68) 84),(R u84 (R u68 Z184 68) 84)⟩,(R Z1894 u38 38),(R u121 Z2964 121),Z4829⟩,⟨⟨Z599,(R Z6432 u83 83),Z599,Z599⟩,(R u46 Z2154 46),Z3388,(R Z5317 u106 106)⟩,⟨⟨Z1079,(R (R (R (R Z7512 u28 28) u82 82) u88 88) u92 92),Z1079,Z1079⟩,(R Z2453 u127 127),Z3692,(R Z5468 u106 106)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z2743 u54 54) u61 61),Z4291,(R Z5584 u93 93)⟩⟩,⟨⟨⟨(R u102 (R u78 Z291 78) 102),Z5854,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,(R (R u102 Z1972 102) u110 110),(R u121 Z3059 121),(R Z4865 u106 106)⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R Z6532 u88 88),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,Z2245,Z3469,Z5343⟩,⟨⟨(R u31 (R u7 Z1137 7) 31),(R (R Z7647 u28 28) u92 92),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,(R u57 Z2512 57),Z3784,Z5491⟩,⟨(R (R (R Z1654 u88 88) u92 92) u95 95),(R u126 Z2816 126),(R Z4431 u106 106),(R Z5615 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z6180 u75 75) u82 82),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,(R u71 Z2010 71),(R u126 Z3204 126),Z5215⟩,⟨⟨(R (R Z779 u8 8) u14 14),Z6672,(R (R Z779 u8 8) u14 14),(R (R Z779 u8 8) u14 14)⟩,Z2274,Z3530,Z5399⟩,⟨⟨Z1235,(R (R Z7760 u28 28) u92 92),Z1235,Z1235⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3837,(R Z5518 u93 93)⟩,⟨(R u65 Z1701 65),Z2864,Z4703,Z5636⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5644,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1726,(R Z2876 u127 127),Z4779⟩,⟨⟨(R u1 Z398 1),(R Z6224 u75 75),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z2019 71),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5223 u93 93) u100 100)⟩,⟨⟨(R u1 Z814 1),(R Z6965 u83 83),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z2292 u100 100) u106 106),Z3548,(R Z5422 u93 93)⟩,⟨⟨(R u121 Z1270 121),Z7819,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2611 u82 82),Z3861,(R (R Z5527 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5762 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1819,(R u121 Z2949 121),(R (R Z4814 u93 93) u100 100)⟩,⟨⟨(R Z514 u3 3),(R Z6356 u82 82),(R Z514 u3 3),(R Z514 u3 3)⟩,Z2083,Z3341,(R Z5251 u100 100)⟩,⟨⟨Z1032,(R Z7279 u75 75),Z1032,Z1032⟩,(R u63 Z2413 63),Z3645,Z5440⟩,⟨(R (R (R Z1389 u83 83) u92 92) u95 95),(R u116 (R u84 Z2699 84) 116),Z4035,(R Z5564 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5819,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u102 Z1905 102),(R u57 Z3020 57),Z4834⟩,⟨⟨(R Z623 u14 14),Z6468,(R Z623 u14 14),(R Z623 u14 14)⟩,Z2207,Z3417,Z5324⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R (R (R Z7578 u28 28) u83 83) u88 88) u92 92),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2485,Z3715,Z5476⟩,⟨(R u31 Z1559 31),Z2767,(R Z4371 u93 93),(R Z5593 u100 100)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6048 u82 82),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1981 7),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4887⟩,⟨⟨(R u7 Z710 7),(R (R Z6550 u28 28) u92 92),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2252,Z3489,Z5350⟩,⟨⟨(R u7 Z1148 7),(R (R (R Z7693 u28 28) u88 88) u92 92),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2535 121),Z3805,Z5499⟩,⟨Z1659,Z2828,Z4459,Z5622⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z5650,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,Z1765,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4786⟩,⟨⟨Z440,(R (R Z6256 u28 28) u92 92),Z440,Z440⟩,Z2030,(R u126 Z3304 126),(R Z5231 u93 93)⟩,⟨⟨(R u65 Z856 65),(R (R Z6997 u28 28) u92 92),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2310,Z3566,(R Z5426 u93 93)⟩,⟨Z1288,(R Z2635 u52 52),Z3866,(R (R Z5543 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5766 u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R Z1839 u52 52),(R u121 Z2956 121),(R Z4820 u93 93)⟩,⟨⟨Z546,(R Z6400 u82 82),Z546,Z546⟩,(R u121 Z2121 121),Z3376,(R Z5274 u106 106)⟩,⟨⟨Z1056,(R (R (R (R Z7413 u28 28) u80 80) u83 83) u92 92),Z1056,Z1056⟩,Z2428,Z3661,(R Z5449 u100 100)⟩,⟨(R (R (R Z1393 u75 75) u83 83) u95 95),(R u116 (R u84 Z2707 84) 116),Z4203,(R Z5570 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5835,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u102 Z1953 102),(R u63 (R u57 Z3030 57) 63),(R Z4842 u100 100)⟩,⟨⟨Z638,Z6484,Z638,Z638⟩,Z2226,Z3427,(R Z5332 u93 93)⟩,⟨⟨(R (R Z1125 u82 82) u88 88),(R (R (R Z7592 u28 28) u83 83) u92 92),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,(R Z2501 u110 110),Z3754,Z5481⟩,⟨(R u63 (R u31 Z1571 31) 63),(R u126 Z2800 126),(R Z4391 u93 93),(R Z5608 u106 106)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z6080,(R u71 Z326 71),(R u71 Z326 71)⟩,(R u7 Z1990 7),(R u126 (R u121 Z3156 121) 126),(R Z5196 u100 100)⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R (R Z6566 u28 28) u92 92),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,Z2256,Z3505,(R Z5375 u106 106)⟩,⟨⟨Z1186,(R (R Z7744 u28 28) u92 92),Z1186,Z1186⟩,(R u121 Z2544 121),Z3826,(R (R Z5511 u93 93) u106 106)⟩,⟨(R u1 Z1672 1),(R u63 Z2836 63),Z4611,Z5627⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5673 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1787 u3 3),(R u116 Z2910 116),(R Z4801 u100 100)⟩,⟨⟨(R u78 Z472 78),(R (R Z6296 u80 80) u82 82),(R u78 Z472 78),(R u78 Z472 78)⟩,(R (R Z2052 u8 8) u38 38),Z3318,Z5238⟩,⟨⟨Z881,(R (R Z7132 u28 28) u92 92),Z881,Z881⟩,(R Z2345 u110 110),Z3591,(R Z5431 u100 100)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u116 Z2642 116),Z3881,(R (R Z5547 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5775 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1885,(R u121 Z2961 121),(R Z4824 u93 93)⟩,⟨⟨Z559,(R (R (R Z6412 u28 28) u83 83) u92 92),Z559,Z559⟩,(R u46 Z2143 46),Z3384,Z5295⟩,⟨⟨(R Z1075 u93 93),(R (R (R Z7449 u28 28) u80 80) u92 92),(R Z1075 u93 93),(R Z1075 u93 93)⟩,Z2449,Z3689,(R Z5465 u106 106)⟩,⟨(R u126 Z1541 126),Z2735,Z4263,(R Z5579 u93 93)⟩⟩,⟨⟨⟨(R u102 (R u78 Z288 78) 102),Z5845,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,(R u102 Z1963 102),(R u121 Z3047 121),(R Z4861 u106 106)⟩,⟨⟨(R u78 Z695 78),(R Z6512 u88 88),(R u78 Z695 78),(R u78 Z695 78)⟩,Z2242,Z3446,(R Z5338 u93 93)⟩,⟨⟨Z1129,(R Z7614 u83 83),Z1129,Z1129⟩,(R (R Z2506 u80 80) u110 110),Z3778,Z5488⟩,⟨(R u31 Z1614 31),(R u126 (R u102 Z2812 102) 126),(R Z4411 u93 93),(R Z5612 u106 106)⟩⟩,⟨⟨⟨(R u71 (R Z333 u67 67) 71),(R Z6128 u88 88),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,(R u7 Z1996 7),(R u126 Z3200 126),(R Z5212 u106 106)⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z6652,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,Z2260,Z3524,Z5390⟩,⟨⟨(R (R Z1205 u8 8) u20 20),(R (R Z7753 u28 28) u92 92),(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,(R u121 Z2551 121),Z3830,(R Z5515 u93 93)⟩,⟨(R u65 Z1695 65),Z2854,Z4683,Z5633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5754 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1814 u67 67) u100 100),(R u57 Z2945 57),Z4809⟩,⟨⟨(R Z490 u106 106),(R (R (R Z6310 u28 28) u80 80) u92 92),(R Z490 u106 106),(R Z490 u106 106)⟩,(R u102 Z2070 102),Z3326,Z5243⟩,⟨⟨Z935,(R (R Z7223 u75 75) u83 83),Z935,Z935⟩,(R u62 (R u46 Z2360 46) 62),Z3613,Z5436⟩,⟨Z1341,(R Z2665 u83 83),Z3983,(R Z5560 u93 93)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u100 100),(R Z5781 u106 106),(R (R u68 (R Z189 u67 67) 68) u100 100),(R (R u68 (R Z189 u67 67) 68) u100 100)⟩,(R Z1895 u38 38),(R u126 (R u121 Z2992 121) 126),Z4830⟩,⟨⟨Z615,(R Z6440 u83 83),Z615,Z615⟩,(R Z2160 u58 58),Z3390,Z5318⟩,⟨⟨Z1082,(R (R (R Z7523 u28 28) u82 82) u92 92),Z1082,Z1082⟩,Z2454,Z3696,(R Z5469 u106 106)⟩,⟨(R u31 Z1554 31),(R (R Z2744 u54 54) u61 61),Z4295,(R (R Z5588 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u102 (R u78 Z293 78) 102),Z5857,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,(R (R u102 Z1974 102) u110 110),Z3071,(R Z4866 u106 106)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z6538 u28 28) u92 92),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,Z2246,Z3470,Z5344⟩,⟨⟨(R u7 Z1139 7),(R (R Z7651 u28 28) u92 92),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2515 57),Z3787,Z5492⟩,⟨(R (R (R Z1655 u80 80) u92 92) u95 95),(R u126 (R u102 Z2818 102) 126),Z4435,Z5617⟩⟩,⟨⟨⟨Z387,(R Z6188 u75 75),Z387,Z387⟩,(R u71 Z2012 71),(R u126 Z3206 126),Z5217⟩,⟨⟨(R (R Z780 u8 8) u14 14),Z6680,(R (R Z780 u8 8) u14 14),(R (R Z780 u8 8) u14 14)⟩,Z2275,Z3531,Z5401⟩,⟨⟨(R u57 Z1239 57),(R (R Z7762 u28 28) u92 92),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3854,(R Z5519 u93 93)⟩,⟨Z1706,(R Z2872 u127 127),(R Z4770 u93 93),Z5639⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15624 ok15624)
