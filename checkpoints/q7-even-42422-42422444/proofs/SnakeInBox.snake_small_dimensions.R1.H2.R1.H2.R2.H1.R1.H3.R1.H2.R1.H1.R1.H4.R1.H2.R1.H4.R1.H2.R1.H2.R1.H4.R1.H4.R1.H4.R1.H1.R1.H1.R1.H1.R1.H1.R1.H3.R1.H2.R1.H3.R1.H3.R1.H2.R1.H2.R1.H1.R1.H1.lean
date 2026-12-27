import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s36728 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 7674755353052736733222) (lf 90117)) (node (lf 1035923583015338118) (lf 102261695397928) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964745) (lf 134700509380616) (lf 48933166964745) (lf 48933166964745)) (node (lf 974899) (lf 828755799320117260) (lf 974899) (lf 974899))) (node (node (lf 1946296333) (lf 837764098019508268) (lf 7305793463174249873470) (lf 1946296333)) (node (lf 11879702699) (lf 9150620983040286703660) (lf 11879702699) (lf 11879702699)) (node (lf 5704933443) (lf 134704671424600) (lf 5704933443) (lf 5704933443)) (node (lf 3162371) (lf 7453376399873705295892) (lf 3162371) (lf 3162371))) (node (node (lf 10403111059) (lf 123154362794056) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 1008908577555529786) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 50033349713947) (lf 96760244731912) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260715) (lf 909817295017689114) (lf 3260715) (lf 3260715))) (node (node (lf 990878240020267148) (lf 954848888546983964) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691421873) (lf 136347495645256) (lf 106115691421873) (lf 106115691421873)) (node (lf 56631493189671) (lf 972888576092618760) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391829) (lf 765703207124287526) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597573) (lf 774704906874748956) (lf 7674737340853250474026) (lf 1597573)) (node (lf 90068884532267570048622602) (lf 1117009263874179112) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13826089098) (lf 134699569905676) (lf 13826089098) (lf 13826089098)) (node (lf 1859763) (lf 7674728317161321299980) (lf 1859763) (lf 1859763))) (node (node (lf 647185) (lf 1116987273641295883) (lf 7969903274725300846660) (lf 647185)) (node (lf 11215841098488869093392) (lf 100061598515254) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1531272257522401300) (lf 675616911396012040) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3178765) (lf 792716001010778134) (lf 3178765) (lf 3178765))) (node (node (lf 10256632915856606773254) (lf 1008922874092453972) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105016045559979) (lf 1116994970223198266) (lf 105016045559979) (lf 105016045559979)) (node (lf 12913153249393756454942) (lf 118758262374408) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473717) (lf 7453367395972985421850) (lf 3473717) (lf 3473717))) (node (node (lf 10671579287) (lf 864776896133988380) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 1008922871206723668) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941383) (lf 7010429357724455305228) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539291) (lf 972874287541846064) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630618117) (lf 1008892087498440732) (lf 7674728336952530599984) (lf 4630618117)) (node (lf 11068532859376786292748) (lf 819749697295401004) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5436465223) (lf 1103490770423824406) (lf 5436465223) (lf 5436465223)) (node (lf 2023607) (lf 7674539170375017906196) (lf 2023607) (lf 2023607))) (node (node (lf 1302663) (lf 100064618692662) (lf 8191291228506517274698) (lf 1302663)) (node (lf 12550856883) (lf 100062672371766) (lf 12550856883) (lf 12550856883)) (node (lf 48934106587159) (lf 747678904554258440) (lf 48934106587159) (lf 48934106587159)) (node (lf 3227927) (lf 7305676347593705472022) (lf 3227927) (lf 3227927))) (node (node (lf 14497022100) (lf 136348502523990) (lf 14497022100) (lf 14497022100)) (node (lf 12953559197) (lf 1008911876090413120) (lf 12953559197) (lf 12953559197)) (node (lf 123710025212113) (lf 972870983906312200) (lf 123710025212113) (lf 123710025212113)) (node (lf 3350935) (lf 891803990382395424) (lf 3350935) (lf 3350935))) (node (node (lf 11208532131) (lf 1008892084881145884) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 126450683035734) (lf 125908377182341) (lf 125908377182341)) (node (lf 1941613) (lf 6272586616372495335436) (lf 1941613) (lf 1941613)) (node (lf 3457383) (lf 1071965573972082758) (lf 3457383) (lf 3457383)))) (node (node (node (lf 40134926016521) (lf 116553870016523) (lf 936856486981271620) (lf 40134926016521)) (node (lf 8707709976289488486564) (lf 94564040491052) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972615) (lf 134704671260760) (lf 14966972615) (lf 14966972615)) (node (lf 2007277) (lf 7305658332095684329492) (lf 2007277) (lf 2007277))) (node (node (lf 5436219409) (lf 102261695397899) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578662) (lf 864793387868880954) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882133) (lf 882787994900283400) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244321) (lf 7674755344256643710998) (lf 3244321) (lf 3244321))) (node (node (lf 1286173) (lf 1117015861950873696) (lf 1286173) (lf 1286173)) (node (lf 12953575607) (lf 116554004594760) (lf 12953575607) (lf 12953575607)) (node (lf 15504007331) (lf 891817184522125320) (lf 15504007331) (lf 15504007331)) (node (lf 3424585) (lf 909831583300042784) (lf 3424585) (lf 3424585))) (node (node (lf 1026915284114751620) (lf 94563771711528) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630687883331) (lf 125351439925338) (lf 56630687883331) (lf 56630687883331)) (node (lf 13503516619794991923246) (lf 972854491231813644) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3424627) (lf 936849888703545382) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286727) (lf 3539325) (lf 7969930279830390702118) (lf 286727)) (node (lf 26940786663433) (lf 105558888153128) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933703852041) (lf 16443179016) (lf 48933703852041) (lf 48933703852041)) (node (lf 811091) (lf 7305703363693911605260) (lf 811091) (lf 811091))) (node (node (lf 3020136461) (lf 94567060389932) (lf 7453376422963449479230) (lf 3020136461)) (node (lf 11745452199) (lf 837769592289312822) (lf 11745452199) (lf 11745452199)) (node (lf 6107586627) (lf 1103492972534120516) (lf 6107586627) (lf 6107586627)) (node (lf 3285391) (lf 8781541973183208931348) (lf 3285391) (lf 3285391))) (node (node (lf 14161240211) (lf 126452897726536) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 1116994970223034426) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696388194831515674) (lf 108856349032456) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3440941) (lf 6494019610548032061466) (lf 3440941) (lf 3440941))) (node (node (lf 990895282651824268) (lf 1116978477548240924) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 106115624304824) (lf 1035953265466703944) (lf 106115624304824) (lf 106115624304824)) (node (lf 13208400242012121219110) (lf 999913472794427400) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539285) (lf 936839992964677670) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1204363) (lf 837755296490422283) (lf 7969903260431649685546) (lf 1204363)) (node (lf 6862972516324592599178) (lf 125351037190184) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7315529803) (lf 1103490769752735756) (lf 7315529803) (lf 7315529803)) (node (lf 2007269) (lf 7674755338759085572108) (lf 2007269) (lf 2007269))) (node (node (lf 385055) (lf 100064618414134) (lf 8191327254005001420868) (lf 385055)) (node (lf 11879702701) (lf 100062672257078) (lf 11879702701) (lf 11879702701)) (node (lf 121510330785941) (lf 765688905285599240) (lf 121510330785941) (lf 121510330785941)) (node (lf 3293453) (lf 909809593067241494) (lf 3293453) (lf 3293453))) (node (node (lf 10671546515) (lf 116555346771979) (lf 10671546515) (lf 10671546515)) (node (lf 105015911276699) (lf 1008911876090298432) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321375) (lf 855775192826560520) (lf 15101321375) (lf 15101321375)) (node (lf 3408183) (lf 7674737332057157451802) (lf 3408183) (lf 3408183))) (node (node (lf 14966579351) (lf 864776897476165660) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 8412724220483030745172) (lf 15235342531) (lf 15235342531)) (node (lf 16711999717) (lf 7674512144379207122956) (lf 16711999717) (lf 16711999717)) (node (lf 3408225) (lf 114361558663248) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221601413) (lf 85771235967004) (lf 7674737344151785357360) (lf 13221601413)) (node (lf 97318390292621) (lf 837764095804915756) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 134703328296992) (lf 6375989323) (lf 6375989323)) (node (lf 25233924214) (lf 101165002129428) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695903) (lf 102263641669690) (lf 1695903) (lf 1695903)) (node (lf 12550824083) (lf 100062672404534) (lf 12550824083) (lf 12550824083)) (node (lf 52232641470535) (lf 891794094777597960) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162395) (lf 7453277321781414592534) (lf 3162395) (lf 3162395))) (node (node (lf 50031738740763) (lf 125351037190155) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244535) (lf 1035933474257322048) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709958095064) (lf 891809487940616200) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473729) (lf 909820588183601184) (lf 3473729) (lf 3473729))) (node (node (lf 11476983971) (lf 1116978477548650524) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276495052932) (lf 123152416637014) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 893029) (lf 7305604284502109274124) (lf 893029) (lf 893029)) (node (lf 3441003) (lf 972891879727890512) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9740205152083120300038) (lf 123151745089547) (lf 909835988728627270) (lf 9740205152083120300038)) (node (lf 8707709976289488437388) (lf 94565114232876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 1103490771497566246) (lf 1712209) (lf 1712209)) (node (lf 1941693) (lf 7305703368091958116372) (lf 1941693) (lf 1941693))) (node (node (lf 114361021636748) (lf 105562176553024) (lf 114361021636748) (lf 114361021636748)) (node (lf 101717107957927) (lf 102260353335354) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 972859988789870600) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211559) (lf 747682203089240090) (lf 3211559) (lf 3211559))) (node (node (lf 18143888187405) (lf 125353654567012) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325111) (lf 1035944469373550664) (lf 12819325111) (lf 12819325111)) (node (lf 195720318328930) (lf 891820483057057800) (lf 195720318328930) (lf 195720318328930)) (node (lf 3195211) (lf 999906875724562464) (lf 3195211) (lf 3195211))) (node (node (lf 30239724216359) (lf 1035922479140667432) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821735768226848774) (lf 136347495776346) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958125) (lf 101166076755980) (lf 1958125) (lf 1958125)) (node (lf 3252619) (lf 7305766428382346068006) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 102263909990407) (lf 891813892698193962) (lf 286739)) (node (lf 1400875) (lf 1116998268757737512) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 111058929401864) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 891813890684928012) (lf 2023669) (lf 2023669))) (node (node (lf 95118293049477) (lf 94567328858156) (lf 8781541996272953114686) (lf 95118293049477)) (node (lf 16040452263) (lf 9150422830154240180278) (lf 16040452263) (lf 16040452263)) (node (lf 116562394103954) (lf 1103496271203270726) (lf 116562394103954) (lf 116562394103954)) (node (lf 3547567) (lf 693636808134836246) (lf 3547567) (lf 3547567))) (node (node (lf 10182981046450943836164) (lf 136348502523976) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711688377) (lf 1116994970223067194) (lf 16711688377) (lf 16711688377)) (node (lf 14832803997) (lf 91270471270408) (lf 14832803997) (lf 14832803997)) (node (lf 3178801) (lf 909828290133966874) (lf 3178801) (lf 3178801))) (node (node (lf 4228128799) (lf 8264961085922410414108) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 1117019159478976584) (lf 1597507) (lf 1597507)) (node (lf 15504007335) (lf 5534689831825006821388) (lf 15504007335) (lf 15504007335)) (node (lf 3490135) (lf 909820594223661098) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597587) (lf 954848891969896476) (lf 891813893100847152) (lf 1597587)) (node (lf 837765199679471754) (lf 1026943867054456872) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7315480589) (lf 1103496267310956556) (lf 7315480589) (lf 7315480589)) (node (lf 8121147479) (lf 7305586274501646270484) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187979) (lf 100064618528822) (lf 8191264204709729747014) (lf 1187979)) (node (lf 11879686289) (lf 8412670160794827784246) (lf 11879686289) (lf 11879686289)) (node (lf 119311307415701) (lf 891789696731021320) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260687) (lf 101166076837910) (lf 3260687) (lf 3260687))) (node (node (lf 12416376981) (lf 6040502283) (lf 12416376981) (lf 12416376981)) (node (lf 855787295844221082) (lf 954868679890862144) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690018337) (lf 936839987327189000) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440955) (lf 8781559990880253329434) (lf 3440955) (lf 3440955))) (node (node (lf 53328528777233) (lf 1035913683047874588) (lf 53328528777233) (lf 53328528777233)) (node (lf 1613893) (lf 8486529211176512684116) (lf 1613893) (lf 1613893)) (node (lf 59930564976683) (lf 5682272791614206427148) (lf 59930564976683) (lf 59930564976683)) (node (lf 3375461) (lf 909831589339938878) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1105927) (lf 94567060045864) (lf 7674755358550294872112) (lf 1105927)) (node (lf 130303739125901) (lf 1026915279751938092) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449862223) (lf 16443179172) (lf 7449862223) (lf 7449862223)) (node (lf 16712130745) (lf 909808493555613716) (lf 16712130745) (lf 16712130745))) (node (node (lf 1140957193) (lf 102260353220619) (lf 1140957193) (lf 1140957193)) (node (lf 20669939732) (lf 1008906379203444790) (lf 20669939732) (lf 20669939732)) (node (lf 65427317907479) (lf 999880487445102600) (lf 65427317907479) (lf 65427317907479)) (node (lf 3293467) (lf 7453340372176197894166) (lf 3293467) (lf 3293467))) (node (node (lf 85232590957989897477251082) (lf 136347495645195) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11732417495893935505438) (lf 1008911876761583680) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1859683) (lf 107764488110088) (lf 1859683) (lf 1859683)) (node (lf 3457347) (lf 909823886718533664) (lf 3457347) (lf 3457347))) (node (node (lf 15235113123) (lf 8486529180390187106332) (lf 15235113123) (lf 15235113123)) (node (lf 43435608825923) (lf 1117018059967332438) (lf 43435608825923) (lf 43435608825923)) (node (lf 1941677) (lf 8781343810401557757964) (lf 1941677) (lf 1941677)) (node (lf 3162479) (lf 7453250308979743342630) (lf 3162479) (lf 3162479)))) (node (node (node (lf 352267) (lf 9060565032) (lf 1071965575314260038) (lf 352267)) (node (lf 4228259887) (lf 94565114265644) (lf 4228259887) (lf 4228259887)) (node (lf 6510223433) (lf 1103492970789290026) (lf 6510223433) (lf 6510223433)) (node (lf 16577847487) (lf 936849887495585812) (lf 16577847487) (lf 16577847487))) (node (node (lf 3422724115) (lf 105559156588555) (lf 3422724115) (lf 3422724115)) (node (lf 135802505339063) (lf 1035930175722291258) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691792317210438565960) (lf 882790193923571720) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3326247) (lf 891797393312579610) (lf 3326247) (lf 3326247))) (node (node (lf 1279039888305586188) (lf 126453166194790) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819292319) (lf 123151745466440) (lf 12819292319) (lf 12819292319)) (node (lf 15369789637) (lf 999906875724562440) (lf 15369789637) (lf 15369789637)) (node (lf 3457357) (lf 972886377069330464) (lf 3457357) (lf 3457357))) (node (node (lf 56628540137507) (lf 1026920777309929512) (lf 56628540137507) (lf 56628540137507)) (node (lf 126457193447558) (lf 9150621011627589025888) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040730801) (lf 909817294078165004) (lf 16040730801) (lf 16040730801)) (node (lf 3449251) (lf 7674728331454972461094) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 9060401163) (lf 7453367404769078444074) (lf 1106053)) (node (lf 58827831894059) (lf 7114129448) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829174300739) (lf 134705073340424) (lf 58829174300739) (lf 58829174300739)) (node (lf 2023651) (lf 7305766414088694906892) (lf 2023651) (lf 2023651))) (node (node (lf 774704907479523466) (lf 1026915279751708683) (lf 7969885260326791331908) (lf 774704907479523466)) (node (lf 26941189365801) (lf 8412580088802280210486) (lf 26941189365801) (lf 26941189365801)) (node (lf 1531272257522516036) (lf 936859781422514250) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227913) (lf 7305604289999667413014) (lf 3227913) (lf 3227913))) (node (node (lf 14295408773) (lf 116557561380948) (lf 14295408773) (lf 14295408773)) (node (lf 32439015923739) (lf 8486529196882861523002) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034767) (lf 107763145932808) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309873) (lf 7305766421785276301338) (lf 3309873) (lf 3309873))) (node (node (lf 6375596059) (lf 837755298369716252) (lf 6375596059) (lf 6375596059)) (node (lf 6644359235) (lf 1026937269984608340) (lf 6644359235) (lf 6644359235)) (node (lf 16577781959) (lf 6124985642184786214924) (lf 16577781959) (lf 16577781959)) (node (lf 3391835) (lf 882802294994272304) (lf 3391835) (lf 3391835)))) (node (node (node (lf 872488965) (lf 85767678558219) (lf 7305766433879904206896) (lf 872488965)) (node (lf 59926403964941) (lf 1117019159478976552) (lf 59926403964941) (lf 59926403964941)) (node (lf 1495254454881517580) (lf 1103490770289606676) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 7986667575) (lf 7010456383720266088468) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695889) (lf 1008906381149601846) (lf 8781587036667273412678) (lf 1695889)) (node (lf 450611) (lf 100061598629942) (lf 450611) (lf 450611)) (node (lf 9002984002601856041108) (lf 675621309442588680) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195157) (lf 7305658333195195957270) (lf 3195157) (lf 3195157))) (node (node (lf 12349259924) (lf 126452897726550) (lf 12349259924) (lf 12349259924)) (node (lf 12953559227) (lf 8486457142587358347328) (lf 12953559227) (lf 12953559227)) (node (lf 1585320401457315872) (lf 882798990016725000) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211583) (lf 114360215797792) (lf 3211583) (lf 3211583))) (node (node (lf 10625756967207516225552) (lf 1026906483659030556) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 6778593349) (lf 9150621005030519259220) (lf 6778593349) (lf 6778593349)) (node (lf 109412288176133265261609002) (lf 7305586270103599759372) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3506533) (lf 909835987386449990) (lf 3506533) (lf 3506533)))) (node (node (node (lf 581639) (lf 102263641554984) (lf 909831590682116158) (lf 581639)) (node (lf 130304007577741) (lf 8265096202707324796972) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 134703463301190) (lf 16040730831) (lf 16040730831)) (node (lf 1007707) (lf 909817294615035924) (lf 1007707) (lf 1007707))) (node (node (lf 3288473609) (lf 1008908577555300363) (lf 3288473609) (lf 3288473609)) (node (lf 30239992635415) (lf 9150611981338590085174) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511405016791359471638) (lf 90170019987464) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3490077) (lf 8191237156723686408214) (lf 3490077) (lf 3490077))) (node (node (lf 711654513434574986) (lf 1035951068658057312) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691405487) (lf 9150611986836148224064) (lf 106115691405487) (lf 106115691405487)) (node (lf 6913024067) (lf 118759604551688) (lf 6913024067) (lf 6913024067)) (node (lf 3260743) (lf 111063023042592) (lf 3260743) (lf 3260743))) (node (node (lf 94569074278532) (lf 9150620974244193681436) (lf 94569074278532) (lf 94569074278532)) (node (lf 56630151028807) (lf 1026943867054456922) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030076833839) (lf 882782497342226444) (lf 61030076833839) (lf 61030076833839)) (node (lf 3342703) (lf 855785095410728998) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1400971) (lf 136348770959400) (lf 972891881070067792) (lf 1400971)) (node (lf 7449468971) (lf 9150593961442522431532) (lf 7449468971) (lf 7449468971)) (node (lf 123159329751184) (lf 107764488560708) (lf 123159329751184) (lf 123159329751184)) (node (lf 16510730430) (lf 7453367392674450538516) (lf 16510730430) (lf 16510730430))) (node (node (lf 10134659219) (lf 116557561364552) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841239) (lf 8412670162993851039802) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885013) (lf 972862187813158920) (lf 16711885013) (lf 16711885013)) (node (lf 3522857) (lf 747687708432056346) (lf 3522857) (lf 3522857))) (node (node (lf 121506572230797) (lf 136347495776267) (lf 121506572230797) (lf 121506572230797)) (node (lf 175926223028272) (lf 136347495612488) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369543845) (lf 972886377069330440) (lf 15369543845) (lf 15369543845)) (node (lf 3260753) (lf 972888576092618784) (lf 3260753) (lf 3260753))) (node (node (lf 88859811120685952352403462) (lf 102259413696552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 1117019159479009382) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857723101360) (lf 828753600296828940) (lf 130857723101360) (lf 130857723101360)) (node (lf 3187075) (lf 7674737338654227218470) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 7969903258232626429990) (lf 155653)) (node (lf 1035927981061849222) (lf 1116994970222805032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852101) (lf 16441933832) (lf 48933703852101) (lf 48933703852101)) (node (lf 1007715) (lf 7305676342096147333132) (lf 1007715) (lf 1007715))) (node (node (lf 3020038157) (lf 864785690750451723) (lf 7453367415764194721854) (lf 3020038157)) (node (lf 11879702695) (lf 1116987273641803820) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 1103490773108179006) (lf 6107619411) (lf 6107619411)) (node (lf 3187075) (lf 7674737328758622568468) (lf 3187075) (lf 3187075))) (node (node (lf 12013723795) (lf 123154631229512) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 1026922976333447226) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696389844703002698) (lf 12348293128) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3309867) (lf 6272640667264605274138) (lf 3309867) (lf 3309867))) (node (node (lf 990895282651873428) (lf 85767947091996) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115691389105) (lf 1026943867054456904) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808136231) (lf 999910174259494920) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 101166211170342) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1204359) (lf 774704907143184412) (lf 7969885246033140170794) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 6040502312) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13624688778) (lf 76974068596748) (lf 13624688778) (lf 13624688778)) (node (lf 1728691) (lf 7453376395475658784780) (lf 1728691) (lf 1728691))) (node (node (lf 253963) (lf 1116987274916986924) (lf 7969930296323065118788) (lf 253963)) (node (lf 11215908654132681342992) (lf 1008906378532159542) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307530437) (lf 693631310173929480) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195149) (lf 101165136347158) (lf 3195149) (lf 3195149))) (node (node (lf 10256777031044682629126) (lf 1026937272333533268) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105016045559963) (lf 954868679756546112) (lf 105016045559963) (lf 105016045559963)) (node (lf 12913153249393488019486) (lf 130852890460168) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3506485) (lf 7674728324857902694426) (lf 3506485) (lf 3506485))) (node (node (lf 12819095707) (lf 864776896402423836) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 1026937269984641108) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 7231790286609372577804) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277151) (lf 107764488896580) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630683653) (lf 1008892084880637963) (lf 7969876242132420296752) (lf 4630683653)) (node (lf 1351139264859291660) (lf 9150404810258172526636) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 6376005711) (lf 134701181517850) (lf 6376005711) (lf 6376005711)) (node (lf 16577781943) (lf 7969687075554907602964) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433735) (lf 100064887128118) (lf 8781587038866296668234) (lf 1433735)) (node (lf 12282388643) (lf 1116992771199778870) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721031) (lf 792714901499052040) (lf 52232775721031) (lf 52232775721031)) (node (lf 3277079) (lf 7453250300183650320406) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 136347495612427) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 105560230510656) (lf 12684992669) (lf 12684992669)) (node (lf 123710025179345) (lf 101166881308680) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375425) (lf 909818389160312864) (lf 3375425) (lf 3375425))) (node (node (lf 11476967587) (lf 1026906483659063324) (lf 11476967587) (lf 11476967587)) (node (lf 125358554259650) (lf 7114276950) (lf 125358554259650) (lf 125358554259650)) (node (lf 7315742821) (lf 828747003226963980) (lf 7315742821) (lf 7315742821)) (node (lf 3539303) (lf 936859784173977674) (lf 3539303) (lf 3539303)))) (node (node (node (lf 9740061023700435124228) (lf 9060401192) (lf 972885284000301124) (lf 9740061023700435124228)) (node (lf 8707655931444491223180) (lf 1008900880974135340) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714439) (lf 134705073913950) (lf 16040714439) (lf 16040714439)) (node (lf 2007261) (lf 7453232284685629177876) (lf 2007261) (lf 2007261))) (node (node (lf 11879456909) (lf 102263910383674) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 7822284280641524072506) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348809) (lf 891795194289242120) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277089) (lf 8781559988681230073878) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236565) (lf 1117015860944044043) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575599) (lf 116554273030216) (lf 12953575599) (lf 12953575599)) (node (lf 1035953273856082082) (lf 909831583300042760) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457353) (lf 891820483057057824) (lf 3457353) (lf 3457353))) (node (node (lf 125355869642884) (lf 94564040146984) (lf 125355869642884) (lf 125355869642884)) (node (lf 56630687948871) (lf 1117018059967332442) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958119) (lf 747687707492532236) (lf 1958119) (lf 1958119)) (node (lf 3473779) (lf 972878685722574886) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 828759099868315690) (lf 155659)) (node (lf 162730942472230) (lf 105559156588584) (lf 162730942472230) (lf 162730942472230)) (node (lf 12101460473106039095364) (lf 134703328296968) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 811059) (lf 7453277316283856453644) (lf 811059) (lf 811059))) (node (node (lf 80999653353768227677749252) (lf 94563771711499) (lf 7674737351848366751806) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 8264979114614571089974) (lf 12819226795) (lf 12819226795)) (node (lf 6107586579) (lf 1103496271069052996) (lf 6107586579) (lf 6107586579)) (node (lf 3318163) (lf 7674755343157132083220) (lf 3318163) (lf 3318163))) (node (node (lf 7748434236364146507923) (lf 9060565064) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 1026922976333479994) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825607806998102042) (lf 111055640723464) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3457325) (lf 828755800259641370) (lf 3457325) (lf 3457325))) (node (node (lf 1302559) (lf 774704904928591900) (lf 1302559) (lf 1302559)) (node (lf 106115624304816) (lf 125351439925320) (lf 106115624304816) (lf 106115624304816)) (node (lf 13208400238163494748198) (lf 1071971067906097160) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359063) (lf 972868789983707174) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335435) (lf 837755301926486044) (lf 8191264189316566958122) (lf 1335435)) (node (lf 783720904639398026) (lf 126450683035688) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436432397) (lf 891789700288266252) (lf 5436432397) (lf 5436432397)) (node (lf 2007253) (lf 8781559983183671934988) (lf 2007253) (lf 2007253))) (node (node (lf 647199) (lf 100064886849590) (lf 8781623064364780814404) (lf 647199)) (node (lf 12953460911) (lf 1116992771199664182) (lf 12953460911) (lf 12953460911)) (node (lf 117112149942421) (lf 792710503452475400) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162383) (lf 999881586956828694) (lf 3162383) (lf 3162383))) (node (node (lf 12282159251) (lf 1117009264881107028) (lf 12282159251) (lf 12282159251)) (node (lf 105015911211163) (lf 1026926274868215872) (lf 105015911211163) (lf 105015911211163)) (node (lf 123160269275294) (lf 882796790993436680) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522871) (lf 7969885237237047148570) (lf 3522871) (lf 3522871))) (node (node (lf 14966841503) (lf 85767678918684) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 8486511196778003169364) (lf 14161633475) (lf 14161633475)) (node (lf 2040039) (lf 7969660049559096819724) (lf 2040039) (lf 2040039)) (node (lf 3440993) (lf 118759605174360) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074183301) (lf 1116978478555529244) (lf 7969885249331675054128) (lf 11074183301)) (node (lf 103915460059301) (lf 8412580083304722071596) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731147) (lf 111058929401888) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161176) (lf 855765297221861396) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695919) (lf 102259413696523) (lf 1695919) (lf 1695919)) (node (lf 837769598262853778) (lf 1116992771199811638) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 47834326425623) (lf 909808493555515400) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195163) (lf 882806692101259286) (lf 3195163) (lf 3195163))) (node (node (lf 50031738707987) (lf 126450683035659) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576148527) (lf 105560230543424) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709958095056) (lf 909823886718533640) (lf 123709958095056) (lf 123709958095056)) (node (lf 3506497) (lf 101166881308704) (lf 3506497) (lf 3506497))) (node (node (lf 12013854883) (lf 8486511165991677591580) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276495052932) (lf 1117015860944044118) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693613) (lf 7453178237092054122508) (lf 7315693613) (lf 7315693613)) (node (lf 3457387) (lf 1071975469576732760) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1138699) (lf 125353386082344) (lf 936857586492899398) (lf 1138699)) (node (lf 1433647) (lf 1116987273641639980) (lf 1433647) (lf 1433647)) (node (lf 5436465225) (lf 1103492970520854566) (lf 5436465225) (lf 5436465225)) (node (lf 1810621) (lf 7453277320681902964756) (lf 1810621) (lf 1810621))) (node (node (lf 1204243) (lf 105557948629003) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 102260621770810) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769429) (lf 999881586956746760) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227943) (lf 765696601867157530) (lf 3227943) (lf 3227943))) (node (node (lf 1279039888305635348) (lf 1117018059967332363) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819325103) (lf 116555346772040) (lf 12819325103) (lf 12819325103)) (node (lf 195719848542276) (lf 909834881834975240) (lf 195719848542276) (lf 195719848542276)) (node (lf 3260747) (lf 1071964470836232224) (lf 3260747) (lf 3260747))) (node (node (lf 56628003282983) (lf 1116987273641295912) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217821735768159698950) (lf 8486529217773582450784) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960209) (lf 855774098549620748) (lf 16040960209) (lf 16040960209)) (node (lf 3375481) (lf 7453340380972290916390) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548883) (lf 105562176487435) (lf 909828291207708714) (lf 548883)) (node (lf 32438747504683) (lf 116553870278696) (lf 32438747504683) (lf 32438747504683)) (node (lf 6107553867) (lf 134704133701640) (lf 6107553867) (lf 6107553867)) (node (lf 2007267) (lf 909828289194442764) (lf 2007267) (lf 2007267))) (node (node (lf 6346382602072256233604) (lf 1008900883591462956) (lf 7674755366246876266558) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 864791188845625398) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 1103500669249847366) (lf 1744981) (lf 1744981)) (node (lf 3383707) (lf 738675011350642710) (lf 3383707) (lf 3383707))) (node (node (lf 14295408787) (lf 136348770959432) (lf 14295408787) (lf 14295408787)) (node (lf 136352328261814) (lf 8412724206189379584058) (lf 136352328261814) (lf 136352328261814)) (node (lf 123160135106716) (lf 93469494558728) (lf 123160135106716) (lf 123160135106716)) (node (lf 3211569) (lf 936849887898239002) (lf 3211569) (lf 3211569))) (node (node (lf 6375612447) (lf 8412535038512355262492) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 136347495776328) (lf 4765294659) (lf 4765294659)) (node (lf 16577847527) (lf 5682263784414951669772) (lf 16577847527) (lf 16577847527)) (node (lf 3178841) (lf 972870989006962730) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597603) (lf 954848888546885643) (lf 909828291610361904) (lf 1597603)) (node (lf 1417261) (lf 1117015860944044072) (lf 1417261) (lf 1417261)) (node (lf 7315529797) (lf 1103503963892465676) (lf 7315529797) (lf 7315529797)) (node (lf 8121147447) (lf 738675011216424980) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187975) (lf 100064886964278) (lf 8781560015069509140550) (lf 1187975)) (node (lf 12953460881) (lf 8486457137089800208438) (lf 12953460881) (lf 12953460881)) (node (lf 121510330671253) (lf 909804095508938760) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293455) (lf 936838892513525782) (lf 3293455) (lf 3293455))) (node (node (lf 14563860629) (lf 9328869462) (lf 14563860629) (lf 14563860629)) (node (lf 855787295844155546) (lf 954868680159297600) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332689952801) (lf 972868784883023880) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506491) (lf 93469494558752) (lf 3506491) (lf 3506491))) (node (node (lf 53330676293661) (lf 85769021095964) (lf 53330676293661) (lf 53330676293661)) (node (lf 4899512387) (lf 1026937270387376212) (lf 4899512387) (lf 4899512387)) (node (lf 61030076604459) (lf 675616912067182604) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391845) (lf 891820489365307460) (lf 3391845) (lf 3391845)))) (node (node (node (lf 73735) (lf 94560953106443) (lf 7969903263730184568880) (lf 73735)) (node (lf 103915728511141) (lf 94565114118188) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448523) (lf 12349374587) (lf 14027448523) (lf 14027448523)) (node (lf 16711884985) (lf 936830091722489876) (lf 16711884985) (lf 16711884985))) (node (node (lf 2214731789) (lf 102263910219834) (lf 2214731789) (lf 2214731789)) (node (lf 2523156) (lf 9150593966940080570422) (lf 2523156) (lf 2523156)) (node (lf 65426780905495) (lf 1071938082556772360) (lf 65426780905495) (lf 65426780905495)) (node (lf 3375389) (lf 7305793441184017317910) (lf 3375389) (lf 3375389))) (node (node (lf 85232590957989897410068490) (lf 136348770959450) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732417495893667069982) (lf 9150593972437638709312) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6913040483) (lf 108863999754248) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 936845484885409824) (lf 3162439) (lf 3162439))) (node (node (lf 8338730055520019054755) (lf 1026906484061798428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47833655337027) (lf 126450951569494) (lf 47833655337027) (lf 47833655337027)) (node (lf 15906676909) (lf 90169348980748) (lf 15906676909) (lf 15906676909)) (node (lf 3244399) (lf 828759099599880230) (lf 3244399) (lf 3244399)))) (node (node (node (lf 614411) (lf 9329000488) (lf 936859785516154954) (lf 614411)) (node (lf 7449485359) (lf 1116987273641672748) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502259728) (lf 909820591472197674) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577716415) (lf 7305766418486741418004) (lf 16577716415) (lf 16577716415))) (node (node (lf 5570207763) (lf 1008911876090232843) (lf 5570207763) (lf 5570207763)) (node (lf 101717107859607) (lf 102261695512634) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449987498056) (lf 891797393312530440) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3408169) (lf 909811792090497050) (lf 3408169) (lf 3408169))) (node (node (lf 86322065875085) (lf 1117019160485757030) (lf 86322065875085) (lf 86322065875085)) (node (lf 7084410014100092207262) (lf 125351037157448) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15369789605) (lf 1071964470836232200) (lf 15369789605) (lf 15369789605)) (node (lf 3490125) (lf 999907975236206624) (lf 3490125) (lf 3490125))) (node (node (lf 88858040197222780681601030) (lf 1035927976698888232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 126457663250566) (lf 1117015860944126048) (lf 126457663250566) (lf 126457663250566)) (node (lf 1941713) (lf 936838891842437132) (lf 1941713) (lf 1941713)) (node (lf 3473785) (lf 7969876236634862157862) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138821) (lf 123154362793995) (lf 7674728333653995716650) (lf 1138821)) (node (lf 58827831861283) (lf 136347495497768) (lf 58827831861283) (lf 58827831861283)) (node (lf 58829979639883) (lf 134706147213320) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023635) (lf 7453340366678639755276) (lf 2023635) (lf 2023635))) (node (node (lf 774704907278172292) (lf 1035922481624170540) (lf 8191246189211708604484) (lf 774704907278172292)) (node (lf 35737416622121) (lf 9150449851752004452406) (lf 35737416622121) (lf 35737416622121)) (node (lf 1531272257522515988) (lf 1103500669920936016) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3260681) (lf 7453178242589612261398) (lf 3260681) (lf 3260681))) (node (node (lf 117108525670533) (lf 116554273030155) (lf 117108525670533) (lf 117108525670533)) (node (lf 11585104751532957909034) (lf 1026922976736215098) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690001999) (lf 108862657576968) (lf 53332690001999) (lf 53332690001999)) (node (lf 3375413) (lf 7453340374375221149722) (lf 3375413) (lf 3375413))) (node (node (lf 4228112407) (lf 837755299711893532) (lf 4228112407) (lf 4228112407)) (node (lf 97322144410151951708749891) (lf 1035944469373567060) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16577781927) (lf 6272559594774731063308) (lf 16577781927) (lf 16577781927)) (node (lf 3440987) (lf 891809494249029680) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409359877) (lf 85771235803164) (lf 7453340386469849055280) (lf 1409359877)) (node (lf 59926672416781) (lf 136347495776296) (lf 59926672416781) (lf 59926672416781)) (node (lf 1495254455284170764) (lf 1103496267847827476) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 2040055) (lf 7231817312605183361044) (lf 2040055) (lf 2040055))) (node (node (lf 1302667) (lf 1008906378532012043) (lf 8191327255104513048646) (lf 1302667)) (node (lf 483379) (lf 1008906378532274230) (lf 483379) (lf 483379)) (node (lf 9003002017000365523092) (lf 693635708220506120) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227925) (lf 7453232285785140805654) (lf 3227925) (lf 3227925))) (node (node (lf 14496743572) (lf 126453166162006) (lf 14496743572) (lf 14496743572)) (node (lf 12685107373) (lf 954868681233039424) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401457250336) (lf 891806189405683720) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244351) (lf 118758262374432) (lf 3244351) (lf 3244351))) (node (node (lf 1335331) (lf 1035913683047989276) (lf 1335331) (lf 1335331)) (node (lf 55531042054213) (lf 1117009263874359380) (lf 55531042054213) (lf 55531042054213)) (node (lf 109412288176133265261412394) (lf 7453160222693544607756) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3539301) (lf 936857585150722118) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1237127) (lf 102263909990440) (lf 972881985465417790) (lf 1237127)) (node (lf 103915460010125) (lf 8412670155297269645356) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198023) (lf 134703731736650) (lf 13893198023) (lf 13893198023)) (node (lf 1007675) (lf 936838892379308052) (lf 1007675) (lf 1007675))) (node (node (lf 5435957257) (lf 1008908580441292858) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 1035927976967716918) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 747680004065902600) (lf 1777753) (lf 1777753)) (node (lf 3522845) (lf 7674737329858134196246) (lf 3522845) (lf 3522845))) (node (node (lf 837756402579759242) (lf 123154362876000) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 106115691405471) (lf 1035933474525855808) (lf 106115691405471) (lf 106115691405471)) (node (lf 7181459523) (lf 122058139484168) (lf 7181459523) (lf 7181459523)) (node (lf 3293511) (lf 118759604551712) (lf 3293511) (lf 3293511))) (node (node (lf 125355869642914) (lf 1116978477548781596) (lf 125355869642914) (lf 125355869642914)) (node (lf 56630687899719) (lf 123152416637018) (lf 56630687899719) (lf 56630687899719)) (node (lf 13503516619794991923246) (lf 891789696731185164) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3482023) (lf 882806693175001126) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1663115) (lf 819749693805658123) (lf 999913478834339920) (lf 1663115)) (node (lf 4228243495) (lf 8486529189186280128556) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 134703463465030) (lf 1728595) (lf 1728595)) (node (lf 16510599358) (lf 7674728321559367811092) (lf 16510599358) (lf 16510599358))) (node (node (lf 10403094675) (lf 9060401224) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 8486457139288823463994) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950553) (lf 11006115848) (lf 16711950553) (lf 16711950553)) (node (lf 3162411) (lf 765702106941571098) (lf 3162411) (lf 3162411))) (node (node (lf 103914386137229) (lf 136348770959466) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926223028256) (lf 123151745499208) (lf 175926223028256) (lf 175926223028256)) (node (lf 9003074083391570215076) (lf 999907975236206600) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293521) (lf 999910174259494944) (lf 3293521) (lf 3293521))) (node (node (lf 127005338427555) (lf 102260353220648) (lf 127005338427555) (lf 127005338427555)) (node (lf 40136939708425) (lf 134699569741832) (lf 40136939708425) (lf 40136939708425)) (node (lf 1007735) (lf 7231871351402665394188) (lf 1007735) (lf 1007735)) (node (lf 3219847) (lf 7969885243834116915238) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3473789) (lf 8191264187117543702566) (lf 286725)) (node (lf 1035927981531652230) (lf 105557948629032) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120437257) (lf 16443015176) (lf 44535120437257) (lf 44535120437257)) (node (lf 1007699) (lf 7453250294686092181516) (lf 1007699) (lf 1007699))) (node (node (lf 1946263557) (lf 954857684640038923) (lf 7674728344649111994430) (lf 1946263557)) (node (lf 12819243183) (lf 837769591081353270) (lf 12819243183) (lf 12819243183)) (node (lf 5839151171) (lf 909831586588475454) (lf 5839151171) (lf 5839151171)) (node (lf 3195139) (lf 7969885233938512265236) (lf 3195139) (lf 3195139))) (node (node (lf 14161207443) (lf 125353386082376) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 1035930175722405946) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765696389844703002650) (lf 104457765650440) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326251) (lf 828753601236353050) (lf 3326251) (lf 3326251))) (node (node (lf 990895282651873420) (lf 1008892084880736284) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557171377) (lf 123152416637000) (lf 106115557171377) (lf 106115557171377)) (node (lf 65427854647335) (lf 1071967769371164680) (lf 65427854647335) (lf 65427854647335)) (node (lf 3473749) (lf 891803996690890790) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335431) (lf 819740897712504843) (lf 8781541985277836836906) (lf 1335431)) (node (lf 102816082665643) (lf 125351037157416) (lf 102816082665643) (lf 102816082665643)) (node (lf 113263322349706) (lf 134701181403148) (lf 113263322349706) (lf 113263322349706)) (node (lf 1108019663920054450) (lf 7674737324360576057356) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 385035) (lf 837769595577647158) (lf 8191291225207982391364) (lf 385035)) (node (lf 11215908654132681310224) (lf 1026920777310076982) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 119311307530389) (lf 76967961526280) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244301) (lf 882787994900365334) (lf 3244301) (lf 3244301))) (node (node (lf 10256777044239291965446) (lf 1026937269984591883) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 103916399583387) (lf 105558888218688) (lf 103916399583387) (lf 103916399583387)) (node (lf 12913148743045081579550) (lf 792724797103849480) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522869) (lf 7969876230037792391194) (lf 3522869) (lf 3522869))) (node (node (lf 14966579355) (lf 8265006121918684200988) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 116555346821204) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 7305577262904345001996) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 108864000524358) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 1035913685262712860) (lf 8191237171017337569328) (lf 10000375941)) (node (lf 1351139265060642828) (lf 837764093523214380) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 7449747535) (lf 909811795379175450) (lf 7449747535) (lf 7449747535)) (node (lf 2039929) (lf 90169885851668) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 1116992771199516683) (lf 8781623070961850581072) (lf 1695879)) (node (lf 12282388627) (lf 1008906378532306998) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 855765297221763080) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293463) (lf 7231916392896497319958) (lf 3293463) (lf 3293463))) (node (node (lf 32437673631771) (lf 136348770959446) (lf 32437673631771) (lf 32437673631771)) (node (lf 864795044787617948) (lf 1116998268757917760) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123709890961617) (lf 855780690384781320) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408193) (lf 936839987327189024) (lf 3408193) (lf 3408193))) (node (node (lf 12013838499) (lf 1035913683048022044) (lf 12013838499) (lf 12013838499)) (node (lf 116561454579844) (lf 136347495645270) (lf 116561454579844) (lf 116561454579844)) (node (lf 893035) (lf 7010456379322219577356) (lf 893035) (lf 893035)) (node (lf 3359083) (lf 972888581193007178) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9740205138888510980100) (lf 9328869416) (lf 999906881764573252) (lf 9740205138888510980100)) (node (lf 8707709976289488486540) (lf 1026915279752052780) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040845519) (lf 134702523793446) (lf 16040845519) (lf 16040845519)) (node (lf 2007229) (lf 7453250299084138692628) (lf 2007229) (lf 2007229))) (node (node (lf 14026940557) (lf 1116994970222805003) (lf 14026940557) (lf 14026940557)) (node (lf 11437512780695877238806) (lf 9150449853951027707962) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769431) (lf 909809593067159560) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293473) (lf 7969930271034297679894) (lf 3293473) (lf 3293473))) (node (node (lf 18143888236557) (lf 1035953267681312868) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575583) (lf 1008922871206674504) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 936853181466918920) (lf 1876069) (lf 1876069)) (node (lf 3490121) (lf 936856480001851424) (lf 3490121) (lf 3490121))) (node (node (lf 1368103) (lf 1008900880973791272) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 126450951569498) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958095) (lf 765702106002046988) (lf 1958095) (lf 1958095)) (node (lf 3506547) (lf 999900283486847014) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 286731) (lf 85770966892555) (lf 7305703380186586021930) (lf 286731)) (node (lf 162730472685576) (lf 1008911876090232872) (lf 162730472685576) (lf 162730472685576)) (node (lf 12101460469257547055112) (lf 134703462531080) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 679987) (lf 7674638245168773726220) (lf 679987) (lf 679987))) (node (node (lf 95117487743109) (lf 94567328825388) (lf 7969885257028256448574) (lf 95117487743109)) (node (lf 16040452267) (lf 8412553067204515938358) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 936856482887630916) (lf 14295916739) (lf 14295916739)) (node (lf 3350935) (lf 7969930269934786052116) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 7114129419) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 1035930175722438714) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305045) (lf 114354578259976) (lf 15101305045) (lf 15101305045)) (node (lf 3506477) (lf 7453250302382673575962) (lf 3506477) (lf 3506477))) (node (node (lf 2214846491) (lf 9150359765465805717532) (lf 2214846491) (lf 2214846491)) (node (lf 106115624272048) (lf 1117018059967332424) (lf 106115624272048) (lf 106115624272048)) (node (lf 16040911075) (lf 999917870841004040) (lf 16040911075) (lf 16040911075)) (node (lf 3408215) (lf 792727003911815210) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597579) (lf 85770967253020) (lf 8781559999676346351658) (lf 1597579)) (node (lf 837765199746654346) (lf 7114276904) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7315480645) (lf 1103492968776024076) (lf 7315480645) (lf 7315480645)) (node (lf 2023543) (lf 5682272796012252938260) (lf 2023543) (lf 2023543))) (node (node (lf 647215) (lf 954863182198259723) (lf 7674755370644922777670) (lf 647215)) (node (lf 106114751766673) (lf 954863182332723254) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510599237829) (lf 101164465094664) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211535) (lf 747687708163620886) (lf 3211535) (lf 3211535))) (node (node (lf 12282224791) (lf 1117009263874179083) (lf 12282224791) (lf 12282224791)) (node (lf 102816351084699) (lf 1035933474257174592) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 891803990382395400) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 7674755346455666966554) (lf 3359035) (lf 3359035))) (node (node (lf 999903581552459926) (lf 1008892084880998428) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15235375299) (lf 1008922871877861460) (lf 15235375299) (lf 15235375299)) (node (lf 2040037) (lf 8191020978444014092300) (lf 2040037) (lf 2040037)) (node (lf 3490145) (lf 130854233079918) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221666949) (lf 1116978477548142603) (lf 8191246178216592326704) (lf 13221666949)) (node (lf 95119232770189) (lf 864785693569187884) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 134704133701664) (lf 6375989319) (lf 6375989319)) (node (lf 25233924184) (lf 882786895388737556) (lf 25233924184) (lf 25233924184))) (node (node (lf 7600842271574581133446) (lf 102263910105146) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 2523186) (lf 8412724203990356328502) (lf 2523186) (lf 2523186)) (node (lf 65427317907527) (lf 936830091722391560) (lf 65427317907527) (lf 65427317907527)) (node (lf 3244315) (lf 891813891356016662) (lf 3244315) (lf 3244315))) (node (node (lf 85231410240267290920763402) (lf 7114276875) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576148511) (lf 1116998268757950528) (lf 34638576148511) (lf 34638576148511)) (node (lf 123709958062288) (lf 936845484885409800) (lf 123709958062288) (lf 123709958062288)) (node (lf 3522881) (lf 882802288551657504) (lf 3522881) (lf 3522881))) (node (node (lf 15235080355) (lf 1008892085552283676) (lf 15235080355) (lf 15235080355)) (node (lf 125358554259588) (lf 1035953265466703958) (lf 125358554259588) (lf 125358554259588)) (node (lf 892973) (lf 7674539165976971395084) (lf 892973) (lf 892973)) (node (lf 3506539) (lf 828755801064947750) (lf 3506539) (lf 3506539)))) (node (node (node (lf 106507) (lf 125351036780555) (lf 972886383511928902) (lf 106507)) (node (lf 3288719403) (lf 1026915279752085548) (lf 3288719403) (lf 3288719403)) (node (lf 6510223439) (lf 909818392448942118) (lf 6510223439) (lf 6510223439)) (node (lf 134156258083004) (lf 891813891221798932) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1543675923) (lf 954868679756480523) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 1008908577555415098) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865737) (lf 84664543035400) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260711) (lf 855768595756744730) (lf 3260711) (lf 3260711))) (node (node (lf 1279039888305635340) (lf 1117018061242564708) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819325087) (lf 1117009263874179144) (lf 12819325087) (lf 12819325087)) (node (lf 1603340847750594628) (lf 936856480001851400) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3342667) (lf 909835981346619424) (lf 3342667) (lf 3342667))) (node (node (lf 56628540153895) (lf 100061598367784) (lf 56628540153895) (lf 56628540153895)) (node (lf 113263053914246) (lf 1026943867457142880) (lf 113263053914246) (lf 113263053914246)) (node (lf 1958097) (lf 882795696313892876) (lf 1958097) (lf 1958097)) (node (lf 3408249) (lf 7305793449980110340134) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548899) (lf 9060286475) (lf 7453340383171314171946) (lf 548899)) (node (lf 32438613270563) (lf 123151745351720) (lf 32438613270563) (lf 32438613270563)) (node (lf 6107521091) (lf 134704670638088) (lf 6107521091) (lf 6107521091)) (node (lf 2007251) (lf 936849886958714892) (lf 2007251) (lf 2007251))) (node (node (lf 702640716170477700) (lf 1008900880973791243) (lf 7453376426261984362564) (lf 702640716170477700)) (node (lf 8781505959783715651750) (lf 7822284278442500816950) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972369429) (lf 972886379418288198) (lf 48933972369429) (lf 48933972369429)) (node (lf 3178761) (lf 6272586621870053474326) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670547) (lf 116557292945492) (lf 117108525670547) (lf 117108525670547)) (node (lf 1531963) (lf 8486511182484352008250) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 96768029491208) (lf 1826911) (lf 1826911)) (node (lf 3244337) (lf 999900282681540634) (lf 3244337) (lf 3244337))) (node (node (lf 2080595991) (lf 819740901202378780) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 116554273046612) (lf 5033746499) (lf 5033746499)) (node (lf 16040911047) (lf 666609712812425228) (lf 16040911047) (lf 16040911047)) (node (lf 3277145) (lf 101166882258992) (lf 3277145) (lf 3277145)))) (node (node (node (lf 7158066364012550996100) (lf 954848892238331932) (lf 972878686393663536) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 1035953265466703912) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436383245) (lf 134701181468692) (lf 5436383245) (lf 5436383245)) (node (lf 7986798679) (lf 6125012668180596998164) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302673) (lf 100061598367755) (lf 7969930297422576746566) (lf 1302673)) (node (lf 864788446912544912) (lf 954863183674900534) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002018649834406084) (lf 936825693675814920) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326223) (lf 999889287296827414) (lf 3326223) (lf 3326223))) (node (node (lf 14564139159) (lf 123154362794070) (lf 14564139159) (lf 14564139159)) (node (lf 846779546229620890) (lf 8265096213702441074752) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332287299617) (lf 792726996127137800) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522875) (lf 108862657576992) (lf 3522875) (lf 3522875))) (node (node (lf 10625612834976808796176) (lf 1116978477548503068) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 46734143692867) (lf 9150611997831264501844) (lf 46734143692867) (lf 46734143692867)) (node (lf 58830516477995) (lf 738672811656265740) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424613) (lf 936856485639094340) (lf 3424613) (lf 3424613)))) (node (node (node (lf 188423) (lf 94567328481320) (lf 8781560002974881234992) (lf 188423)) (node (lf 97318390243469) (lf 1116987273641525292) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 134703329083460) (lf 14027448519) (lf 14027448519)) (node (lf 1121531563521802424) (lf 972858889278324756) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3288473613) (lf 102260621656075) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 8486529194683838267446) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 693636807732150280) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3440925) (lf 7674728322658879438870) (lf 3440925) (lf 3440925))) (node (node (lf 102815008792731) (lf 1026943869403299936) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732412989545260630046) (lf 8486529200181396406336) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7181475939) (lf 111063023042568) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 107764488110112) (lf 3211591) (lf 3211591))) (node (node (lf 125905692565667) (lf 9150611967044938924060) (lf 125905692565667) (lf 125905692565667)) (node (lf 56629748359235) (lf 1117019159478976598) (lf 56629748359235) (lf 56629748359235)) (node (lf 1957999) (lf 747674506507845644) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 7305703377987562766374) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1155211) (lf 136348502523944) (lf 972888582535184458) (lf 1155211)) (node (lf 3154468903) (lf 8412724198492798189612) (lf 3154468903) (lf 3154468903)) (node (lf 15101206735) (lf 1103492971191943216) (lf 15101206735) (lf 15101206735)) (node (lf 16040845503) (lf 7453340371076686266388) (lf 16040845503) (lf 16040845503))) (node (node (lf 1812127763) (lf 105562445267008) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669479) (lf 1116994970222919738) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930389) (lf 909811792090447880) (lf 136904298930389) (lf 136904298930389)) (node (lf 3424553) (lf 936833390257373210) (lf 3424553) (lf 3424553))) (node (node (lf 103914386186389) (lf 1117019160754192486) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581121) (lf 126450683002952) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 909835981346619400) (lf 15906676933) (lf 15906676933)) (node (lf 3178833) (lf 1071965570347876384) (lf 3178833) (lf 3178833))) (node (node (lf 88859811084653856798556166) (lf 1116992771199516712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035941177349128326) (lf 9150621013826612281444) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941681) (lf 972867688861466636) (lf 1941681) (lf 1941681)) (node (lf 3506553) (lf 8191237165519779430438) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 85770966990876) (lf 7969876238833885413418) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 1008922871206674472) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233317385788735498) (lf 1103463281961631756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 7305793435686459179020) (lf 2023603) (lf 2023603))) (node (node (lf 139275) (lf 94565113888779) (lf 8781541999571487998020) (lf 139275)) (node (lf 35737416605737) (lf 954863182198407222) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544182333624451366932) (lf 972891876976427088) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3293449) (lf 90170020069398) (lf 3293449) (lf 3293449))) (node (node (lf 954848892909928580) (lf 116557561413716) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11585104751532957909018) (lf 9150611983537613340730) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690001951) (lf 111061680865288) (lf 53332690001951) (lf 53332690001951)) (node (lf 3391797) (lf 7969849208440028119066) (lf 3391797) (lf 3391797))) (node (node (lf 6375596055) (lf 9150422815860589019164) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 116555346788436) (lf 13356277955) (lf 13356277955)) (node (lf 15503777959) (lf 6493920523659648335884) (lf 15503777959) (lf 15503777959)) (node (lf 3473755) (lf 909823892758544432) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630585349) (lf 85767946993675) (lf 7305793455477668479024) (lf 4630585349)) (node (lf 1351106279510458380) (lf 819749696221659180) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1695823) (lf 134701181485078) (lf 1695823) (lf 1695823)) (node (lf 16712130743) (lf 7305604288900155785236) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433739) (lf 1008906381418037302) (lf 8781623065464292442182) (lf 1433739)) (node (lf 3959873587) (lf 1026920777310191670) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834291348) (lf 81366008102920) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162391) (lf 7674593214670058078230) (lf 3162391) (lf 3162391))) (node (node (lf 118759605059732) (lf 7114244107) (lf 118759605059732) (lf 118759605059732)) (node (lf 12685107357) (lf 9150539929242110165056) (lf 12685107357) (lf 12685107357)) (node (lf 1585320401054597152) (lf 909820588183601160) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277119) (lf 101166210138144) (lf 3277119) (lf 3277119))) (node (node (lf 2886000675) (lf 85769021210652) (lf 2886000675) (lf 2886000675)) (node (lf 6778691653) (lf 123151745499222) (lf 6778691653) (lf 6778691653)) (node (lf 109412288167125515646877738) (lf 738675010679554060) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359079) (lf 972886382169751622) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1368199) (lf 9060286504) (lf 891820490707484740) (lf 1368199)) (node (lf 130303739076749) (lf 954857686116761644) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 111061681266762) (lf 14966972619) (lf 14966972619)) (node (lf 1007725) (lf 828753600833699860) (lf 1007725) (lf 1007725))) (node (node (lf 3288604689) (lf 1026922976333217803) (lf 3288604689) (lf 3288604689)) (node (lf 65425170161703) (lf 9150620988537844842550) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287348821) (lf 792716001010696200) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178785) (lf 7969885235038023893014) (lf 3178785) (lf 3178785))) (node (node (lf 837755303000948874) (lf 123152416636939) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12953575611) (lf 9150620994035402981440) (lf 12953575611) (lf 12953575611)) (node (lf 15369789635) (lf 130854232637448) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 882809985133166624) (lf 3342663) (lf 3342663))) (node (node (lf 1026915284114751620) (lf 819749693805658152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 47834057990211) (lf 1117015860944044122) (lf 47834057990211) (lf 47834057990211)) (node (lf 1648378493627121710) (lf 909804095509102604) (lf 1648378493627121710) (lf 1648378493627121710)) (node (lf 3359091) (lf 891813892429758502) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1155085) (lf 819749699509993516) (lf 999917876880851032) (lf 1155085)) (node (lf 7449468967) (lf 1026915280154820652) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 108864000188486) (lf 5839167571) (lf 5839167571)) (node (lf 15973728446) (lf 7969876226739257507860) (lf 15973728446) (lf 15973728446))) (node (node (lf 12013707411) (lf 9060433992) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 954865382698156090) (lf 135802505322647) (lf 135802505322647)) (node (lf 136354476007636) (lf 91262015504392) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195179) (lf 792723704705843226) (lf 3195179) (lf 3195179))) (node (node (lf 121506572181645) (lf 819740897712603164) (lf 121506572181645) (lf 121506572181645)) (node (lf 175926222913568) (lf 125351037190216) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 1071965570347876360) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 1071967769371164704) (lf 3342673) (lf 3342673))) (node (node (lf 127005875298467) (lf 102260621656104) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852103) (lf 134700106678280) (lf 48933703852103) (lf 48933703852103)) (node (lf 974947) (lf 7305658327697637818380) (lf 974947) (lf 974947)) (node (lf 3375485) (lf 8191246172719034187814) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 548869) (lf 3506557) (lf 8781559997477323096102) (lf 548869)) (node (lf 8486322024707295297670) (lf 954868679756480552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 134701583253512) (lf 48933166948361) (lf 48933166948361)) (node (lf 1007667) (lf 7231916387398939181068) (lf 1007667) (lf 1007667))) (node (node (lf 3020005381) (lf 954857688331354156) (lf 7969876249829001691198) (lf 3020005381)) (node (lf 16040468655) (lf 837769592020877366) (lf 16040468655) (lf 16040468655)) (node (lf 5839151123) (lf 1103490773510832196) (lf 5839151123) (lf 5839151123)) (node (lf 3227907) (lf 8191246162823429537812) (lf 3227907) (lf 3227907))) (node (node (lf 12013756563) (lf 125353654517832) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 102261695627322) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696389844702937114) (lf 107756703186952) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3375405) (lf 7453232287984164061210) (lf 3375405) (lf 3375405))) (node (node (lf 8117414155484147122316) (lf 1026906483658653724) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 869299194305118384) (lf 1117015860944044104) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13208400242012121219142) (lf 972891874627551240) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490133) (lf 909818395200405542) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597575) (lf 819740903416971292) (lf 7674755355251759988778) (lf 1597575)) (node (lf 102815948431523) (lf 136347495612456) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436432453) (lf 1103489670241091596) (lf 5436432453) (lf 5436432453)) (node (lf 2040053) (lf 7969885229540465754124) (lf 2040053) (lf 2040053))) (node (node (lf 647179) (lf 864791188308672523) (lf 8781587035567761784900) (lf 647179)) (node (lf 106114751783085) (lf 1035927976699035702) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510330785989) (lf 90169348816904) (lf 121510330785989) (lf 121510330785989)) (node (lf 3260685) (lf 891795194289324054) (lf 3260685) (lf 3260685))) (node (node (lf 84023517546408279781031942) (lf 1035944471588290644) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911276715) (lf 105559156654144) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321423) (lf 101166210138120) (lf 15101321423) (lf 15101321423)) (node (lf 3359031) (lf 7453376403172240179226) (lf 3359031) (lf 3359031))) (node (node (lf 12819095703) (lf 8412580074508629049372) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 1117009263874228308) (lf 14161600707) (lf 14161600707)) (node (lf 1892581) (lf 7453151215494289850380) (lf 1892581) (lf 1892581)) (node (lf 3342687) (lf 111063023779914) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074117765) (lf 85769020735499) (lf 7453376415266868084784) (lf 11074117765)) (node (lf 97318390292645) (lf 7822257251347178405932) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 16443015200) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161176) (lf 747678904554356756) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1433759) (lf 1116992772475125814) (lf 1433759) (lf 1433759)) (node (lf 12550824099) (lf 1026920777310224438) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 882786895388639240) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326231) (lf 7305703369191469744150) (lf 3326231) (lf 3326231))) (node (node (lf 50031738724379) (lf 123151745499147) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 1026926274868363328) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764496) (lf 882802288551657480) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440961) (lf 891806189405683744) (lf 3440961) (lf 3440961))) (node (node (lf 15235063971) (lf 85769021243420) (lf 15235063971) (lf 15235063971)) (node (lf 125357547602052) (lf 1026943867054456918) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315742765) (lf 7231817308207136849932) (lf 7315742765) (lf 7315742765)) (node (lf 3391851) (lf 1071967772995338314) (lf 3391851) (lf 3391851)))) (node (node (node (lf 79791760605864921497911300) (lf 123154362794024) (lf 1071964475802632260) (lf 79791760605864921497911300)) (node (lf 8707709974640019669132) (lf 1035922479141011500) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125297862) (lf 101166210834470) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941725) (lf 7231916391796985692180) (lf 1941725) (lf 1941725))) (node (node (lf 14027202705) (lf 1116994971498381370) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091763) (lf 954865381221662778) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426882121) (lf 936831191234035720) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162407) (lf 90170288504858) (lf 3162407) (lf 3162407))) (node (node (lf 15944730714125) (lf 125351439925259) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911309471) (lf 1026937269984591944) (lf 105015911309471) (lf 105015911309471)) (node (lf 1603340847750594628) (lf 972881979022753800) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3162443) (lf 972885277557686304) (lf 3162443) (lf 3162443))) (node (node (lf 30239321546787) (lf 1026915279751708712) (lf 30239321546787) (lf 30239321546787)) (node (lf 98531217785703672605851654) (lf 1117019159478976602) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958063) (lf 792723703766319116) (lf 1958063) (lf 1958063)) (node (lf 3539315) (lf 1071957877524906022) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 548875) (lf 9060024331) (lf 7453277332776530870314) (lf 548875)) (node (lf 162730942472200) (lf 1026926274868150312) (lf 162730942472200) (lf 162730942472200)) (node (lf 12101460473106039095304) (lf 134703730999304) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 13651140118577370775602) (lf 882806691430170636) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 95118293082253) (lf 94564040146955) (lf 8191246185913173721150) (lf 95118293082253)) (node (lf 12819226791) (lf 837769593363054646) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 1103500669115629636) (lf 14295916691) (lf 14295916691)) (node (lf 3449251) (lf 8191327227616722354196) (lf 3449251) (lf 3449251))) (node (node (lf 5704491029) (lf 9329000520) (lf 5704491029) (lf 5704491029)) (node (lf 16711622839) (lf 102261695660090) (lf 16711622839) (lf 16711622839)) (node (lf 15101304989) (lf 118753161641992) (lf 15101304989) (lf 15101304989)) (node (lf 3522861) (lf 7453277323980437848090) (lf 3522861) (lf 3522861))) (node (node (lf 2214846487) (lf 819740898920677404) (lf 2214846487) (lf 2214846487)) (node (lf 106115490054320) (lf 126450951569480) (lf 106115490054320) (lf 106115490054320)) (node (lf 15504007367) (lf 1071975465952673800) (lf 15504007367) (lf 15504007367)) (node (lf 3424599) (lf 855777398695116842) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335443) (lf 85771235688476) (lf 882806693846089776) (lf 1335443)) (node (lf 837764100167843978) (lf 136347495645224) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5033730061) (lf 909804098797781004) (lf 5033730061) (lf 5033730061)) (node (lf 8121147495) (lf 7231799298206673846292) (lf 8121147495) (lf 8121147495))) (node (node (lf 81605370723245044590002182) (lf 954863185889493046) (lf 7969903275824812474438) (lf 81605370723245044590002182)) (node (lf 12953460909) (lf 8265096208204882935862) (lf 12953460909) (lf 12953460909)) (node (lf 121510599237781) (lf 882782497342062600) (lf 121510599237781) (lf 121510599237781)) (node (lf 3244303) (lf 765702106673135638) (lf 3244303) (lf 3244303))) (node (node (lf 819742003734659206) (lf 1117009265149542484) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855787295844221098) (lf 1116998268757803072) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690018385) (lf 909818389160312840) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391803) (lf 7969903251635556663322) (lf 3391803) (lf 3391803))) (node (node (lf 53330676293663) (lf 1026906483658915868) (lf 53330676293663) (lf 53330676293663)) (node (lf 8338874188302428700867) (lf 9150593983432754987092) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16644882660) (lf 8781316788803793485836) (lf 16644882660) (lf 16644882660)) (node (lf 3514795) (lf 891817190830424126) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 1116978478823964700) (lf 8781541988576371720240) (lf 13221798021)) (node (lf 103915460059277) (lf 94564040376364) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731143) (lf 134701986906160) (lf 7449731143) (lf 7449731143)) (node (lf 16712130777) (lf 891794094777696276) (lf 16712130777) (lf 16712130777))) (node (node (lf 1187857) (lf 954865381221548043) (lf 1187857) (lf 1187857)) (node (lf 20669939732) (lf 8486511180285328752694) (lf 20669939732) (lf 20669939732)) (node (lf 52232641372183) (lf 972858889278226440) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277083) (lf 1071957876451164182) (lf 3277083) (lf 3277083))) (node (node (lf 85232590831888008332066826) (lf 9329000538) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96111964126363120197550110) (lf 8412724209487914467392) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709823844560) (lf 972874282441244680) (lf 123709823844560) (lf 123709823844560)) (node (lf 3547567) (lf 891809487940616224) (lf 3547567) (lf 3547567))) (node (node (lf 12013887651) (lf 9150593952646429409308) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 125351439925334) (lf 1630279) (lf 1630279)) (node (lf 1941733) (lf 7969687071156861091852) (lf 1941733) (lf 1941733)) (node (lf 3539307) (lf 7305676356389798494246) (lf 3539307) (lf 3539307)))) (node (node (node (lf 221195) (lf 126452897726504) (lf 999907981276201030) (lf 221195)) (node (lf 3288719399) (lf 1035922479141044268) (lf 3288719399) (lf 3288719399)) (node (lf 53331750412361) (lf 1103503965637296166) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577847519) (lf 909828289731313684) (lf 16577847519) (lf 16577847519))) (node (node (lf 1812111379) (lf 105558888153099) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 1026922976333332538) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769417) (lf 765696601867108360) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309863) (lf 882790193923620890) (lf 3309863) (lf 3309863))) (node (node (lf 1279038238836817932) (lf 126450951569419) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819292335) (lf 6040502344) (lf 12819292335) (lf 12819292335)) (node (lf 195720318328900) (lf 972885277557686280) (lf 195720318328900) (lf 195720318328900)) (node (lf 3391821) (lf 936857579513495584) (lf 3391821) (lf 3391821))) (node (node (lf 30239724199971) (lf 1008906378532012072) (lf 30239724199971) (lf 30239724199971)) (node (lf 1035941177349128326) (lf 9150612004428334268512) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1958065) (lf 891802895568650252) (lf 1958065) (lf 1958065)) (node (lf 3424633) (lf 7453367402570055188518) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557292929035) (lf 7305793452179133595690) (lf 77978150488493595035746308)) (node (lf 58827831877675) (lf 125351037042728) (lf 58827831877675) (lf 58827831877675)) (node (lf 7181393995) (lf 118755510910984) (lf 7181393995) (lf 7181393995)) (node (lf 2007219) (lf 972878683977744396) (lf 2007219) (lf 2007219))) (node (node (lf 774698310208405636) (lf 1008900883859898412) (lf 7674737355146901635140) (lf 774698310208405636)) (node (lf 1450033) (lf 864791190053584950) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 1103496271471706186) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211529) (lf 828747003898052630) (lf 3211529) (lf 3211529))) (node (node (lf 14295474325) (lf 116554004594699) (lf 14295474325) (lf 14295474325)) (node (lf 34638576050203) (lf 9150593969139103825978) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 12349374472) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260721) (lf 1071957876719599642) (lf 3260721) (lf 3260721))) (node (node (lf 4228112411) (lf 9150404801462079504412) (lf 4228112411) (lf 4228112411)) (node (lf 5570617411) (lf 1008922871206690900) (lf 5570617411) (lf 5570617411)) (node (lf 16040911015) (lf 738671712144621580) (lf 16040911015) (lf 16040911015)) (node (lf 3359067) (lf 855780697230000176) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1089541) (lf 85770967367708) (lf 1071957878195994672) (lf 1089541)) (node (lf 59926672416811) (lf 1117018059967332392) (lf 59926672416811) (lf 59926672416811)) (node (lf 1495254455284219972) (lf 1103489670777962516) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 7986798647) (lf 828747003763834900) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433745) (lf 100064886997046) (lf 8191291226307494019142) (lf 1433745)) (node (lf 1466419) (lf 9150539923744552026166) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 972854491231649800) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178773) (lf 828753600967917590) (lf 3178773) (lf 3178773))) (node (node (lf 14564139157) (lf 123151745466379) (lf 14564139157) (lf 14564139157)) (node (lf 855786745484361882) (lf 8412670166292385923136) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585320401457315920) (lf 101166478606344) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162431) (lf 111061680865312) (lf 3162431) (lf 3162431))) (node (node (lf 10625756950164884652048) (lf 85767947468828) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5704851525) (lf 1035944469642133588) (lf 5704851525) (lf 5704851525)) (node (lf 109412288176133265261609034) (lf 7231799293808627335180) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3457381) (lf 972885282658123844) (lf 3457381) (lf 3457381)))) (node (node (node (lf 319495) (lf 100059182333963) (lf 7969930285327948841008) (lf 319495)) (node (lf 103915728511117) (lf 954857685043019820) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966989007) (lf 107763146383428) (lf 14966989007) (lf 14966989007)) (node (lf 1007723) (lf 891802896105521172) (lf 1007723) (lf 1007723))) (node (node (lf 2214731785) (lf 102263910252602) (lf 2214731785) (lf 2214731785)) (node (lf 34638307680295) (lf 1026920777712959542) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038939215151126) (lf 82465519747080) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3473693) (lf 7969876227838769135638) (lf 3473693) (lf 3473693))) (node (node (lf 6862900449933387776138) (lf 1026943867054456843) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405495) (lf 1026926275271098432) (lf 106115691405495) (lf 106115691405495)) (node (lf 7181492323) (lf 114361557975048) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 108863999754272) (lf 3227975) (lf 3227975))) (node (node (lf 125905692565637) (lf 1035913683316555804) (lf 125905692565637) (lf 125905692565637)) (node (lf 47834058006599) (lf 136347495776342) (lf 47834058006599) (lf 47834058006599)) (node (lf 61030076833871) (lf 855760899175350284) (lf 61030076833871) (lf 61030076833871)) (node (lf 3309935) (lf 7453277330577507614758) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1269899) (lf 136347495235595) (lf 1071967774337515594) (lf 1269899)) (node (lf 4228243499) (lf 1008900881645305900) (lf 4228243499) (lf 4228243499)) (node (lf 15101206673) (lf 909823890007081008) (lf 15101206673) (lf 15101206673)) (node (lf 16510730462) (lf 7305793440084505690132) (lf 16510730462) (lf 16510730462))) (node (node (lf 5570256915) (lf 116557292929096) (lf 5570256915) (lf 5570256915)) (node (lf 135802102669463) (lf 8265096210403906191418) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272277) (lf 936833390257324040) (lf 15101272277) (lf 15101272277)) (node (lf 3457321) (lf 972862187813208090) (lf 3457321) (lf 3457321))) (node (node (lf 103914386186381) (lf 136347495776263) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356162593) (lf 7114244168) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676901) (lf 936857579513495560) (lf 15906676901) (lf 15906676901)) (node (lf 3244369) (lf 936859778536783904) (lf 3244369) (lf 3244369))) (node (node (lf 88859811120685952419553286) (lf 864793387331960872) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535120453701) (lf 1117018059967381604) (lf 44535120453701) (lf 44535120453701)) (node (lf 1712305) (lf 1071946880663797772) (lf 1712305) (lf 1712305)) (node (lf 3539321) (lf 7453376409769309945894) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335429) (lf 85771235426332) (lf 7453376411968333201450) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 1026937269984591912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113263322349706) (lf 666609718919331852) (lf 113263322349706) (lf 113263322349706)) (node (lf 1859795) (lf 7453367388276404027404) (lf 1859795) (lf 1859795))) (node (node (lf 253969) (lf 94567328989228) (lf 7674755369545411149892) (lf 253969)) (node (lf 26941055115281) (lf 100061330079798) (lf 26941055115281) (lf 26941055115281)) (node (lf 1531270608053633044) (lf 666609712007053320) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326217) (lf 747680004065984534) (lf 3326217) (lf 3326217))) (node (node (lf 47832446984211) (lf 1008922873824018516) (lf 47832446984211) (lf 47832446984211)) (node (lf 11585104749883086422042) (lf 9150620990736868098106) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909938767) (lf 114360215797768) (lf 52232909938767) (lf 52232909938767)) (node (lf 3424565) (lf 7305793443383040573466) (lf 3424565) (lf 3424565))) (node (node (lf 6375858207) (lf 864776895194464284) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 1117009263874195540) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526599) (lf 828743704692031500) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490139) (lf 936845490522816560) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409392645) (lf 85771235835932) (lf 7453367408067613327408) (lf 1409392645)) (node (lf 1351139265060642858) (lf 8412535047308448284716) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 5436465227) (lf 1103489670912180246) (lf 5436465227) (lf 5436465227)) (node (lf 2023655) (lf 7453178241490100633620) (lf 2023655) (lf 2023655))) (node (node (lf 1695883) (lf 1035927978913873974) (lf 8781650087062056714310) (lf 1695883)) (node (lf 3691405347) (lf 1035927976699150390) (lf 3691405347) (lf 3691405347)) (node (lf 48934106587207) (lf 90169885753352) (lf 48934106587207) (lf 48934106587207)) (node (lf 3211543) (lf 828755799991205910) (lf 3211543) (lf 3211543))) (node (node (lf 14497022102) (lf 9329000534) (lf 14497022102) (lf 14497022102)) (node (lf 12953559213) (lf 105559156768832) (lf 12953559213) (lf 12953559213)) (node (lf 123710025212121) (lf 936842186350477320) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309887) (lf 882796790993436704) (lf 3309887) (lf 3309887))) (node (node (lf 6644129827) (lf 1116978477548617756) (lf 6644129827) (lf 6644129827)) (node (lf 125908377182403) (lf 125351037190230) (lf 125908377182403) (lf 125908377182403)) (node (lf 109412288176132714901618730) (lf 6125012663782550487052) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3408231) (lf 999907979934023750) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1630343) (lf 116557292929064) (lf 909834889216999492) (lf 1630343)) (node (lf 6936768500368374268044) (lf 9150539918246993887276) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714443) (lf 134704134389840) (lf 16040714443) (lf 16040714443)) (node (lf 25502367852) (lf 7231871355800711905300) (lf 25502367852) (lf 25502367852))) (node (node (lf 5436088337) (lf 1035930178205564986) (lf 5436088337) (lf 5436088337)) (node (lf 65424633159703) (lf 1116992771199942710) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603593) (lf 101165136265224) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211553) (lf 8191246163922941165590) (lf 3211553) (lf 3211553))) (node (node (lf 837756402512576650) (lf 123154631311456) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691372703) (lf 1116998268758081600) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789603) (lf 882809985133166600) (lf 15369789603) (lf 15369789603)) (node (lf 3408201) (lf 891817184522125344) (lf 3408201) (lf 3408201))) (node (node (lf 125355399856260) (lf 864785690750451752) (lf 125355399856260) (lf 125355399856260)) (node (lf 56630151012419) (lf 1035953265466703962) (lf 56630151012419) (lf 56630151012419)) (node (lf 1648378493358686254) (lf 936825693675978764) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 3391859) (lf 909828290939273254) (lf 3391859) (lf 3391859)))) (node (node (node (lf 24740957921293) (lf 837764092583575563) (lf 1071978769453793374) (lf 24740957921293)) (node (lf 7449600047) (lf 9150611975841031946284) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 111063023444042) (lf 6107603027) (lf 6107603027)) (node (lf 135255903944894) (lf 8191237155624174780436) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 14161191059) (lf 6040387595) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 9150539925943575281722) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 93461307195400) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244331) (lf 101166076870682) (lf 3244331) (lf 3244331))) (node (node (lf 846763051944411276) (lf 864776894657396764) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691421881) (lf 7114276936) (lf 106115691421881) (lf 106115691421881)) (node (lf 61029808365639) (lf 936859778536783880) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375445) (lf 972891874627551264) (lf 3375445) (lf 3375445))) (node (node (lf 819750800901554310) (lf 1008908577555300392) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453641) (lf 134700240912392) (lf 44535120453641) (lf 44535120453641)) (node (lf 974931) (lf 7453232280287582666764) (lf 974931) (lf 974931)) (node (lf 3391869) (lf 8781541983078813581350) (lf 3391869) (lf 3391869)))))))
set_option maxRecDepth 524288 in
private def p36728 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49a62ce83f2a4cf001c03246b58d6a02ba932c0530245498e2d9841ca1f314cc87c5261846e43a292fc6ab015d49762d381daa32b46540fa47df90021f7c307525b838609a292cc52d08e5495e3f486c1245549561ce84b10789494e157838aa4a30c5c1a7524fa3e21c52926c52d08f1492e06b820904de1bba924c0d9248f0ddc152519f8a6611ca377c05323961e9437781f3002200148cf51cb80a61a7436291caa37f46fc0fb524582c206da39ec7d50e79469605791a50371490e11982b4a48303d40ca8071062e0b6c0a6922b247f470c36651a9802e02bc8d48684a47b1e9438151ab80f246aa91dc1c304c91d763a0875c8d1b1a340575239808e09340e181d8a46f1ab405750f9815e11cc87c86aaa46b038c15a5233a3e606d2918c2af04c946d60e091b4a45f014c068808b00ca48b68f886a4a45703d4090421d862e0872914c4830a2e14128c5c05d2315489e038821c8e3b200438e5225853a0df2911c10d09b604ea397c8010e5d488602980d7031e06d4090921fa3861b8290ec7d50e01486e15781d8a433017c22a83ed873a0fb290bc7030f4a1aa290ac0e304aa0ad28edc07501c609548ed52138fde1d1a908c28303fd483e324920d8cbe1fb440087fea4171c8437bc7db0ded48263ea86b0a40f45cc167518b8506462a902c7ab0a711e664008798a40718cc32447ef8fe21fba900c6b3015d47fe18583888f0320043c0472d85760b3a374c1bd0dd2464a349c3790d261cb28fec2bb059947ee22c80cca3d30aec8f451f9815e46a437e51f78ff21bea8fac7e90dd547ce37091f18fd21a628f7c1630369477e02b820923bd47b61ba82a4a3d7015405791c1024d47a616691570639479e405872ca3cb01ec21051e3859a45ce8b98648a3c301d404b51c98dfa472415051df8076018a38ec71d05991a8e3fd86a2a323464415050e98c1e197c87487dca3bb1aac37d80af0292088a8edc047012547660388057037a473c374c21f0dd2475e3fd86fca37f46fc37551bb80ae473a346c6ab0ff21a82345c75d015e1a3435a46838dce1bbc341868b0d2a1d6c8dd51d58d5e02ba8ddd1bb00cd474e3f48756a3a31b9c8e7c1bd03e947361ca84cf07d5472e0318003024147263fd8712a38f01ec22980cca38b470405746898d1202ba8e1c7e90d81470636091bf8fd21aba344c6890d6146f605786b305461c663458718a377001c1f351b9808e07628dbc7f90d79463e03180af231e1a528dac28f00ba0bb40ff46c38faa1b3a344c6890d86048204ac0750129466e8cd86e6a367065409051b18ff21b9a8d7c30b071d46b63fd86caa357070c11847538ff21d4a8d4c7fb0d59469e36e81b6a34b463c36e415b80ee056a8d1c0b50569468636187d50dd9467e0908063233b1af48cdc7f90d29466636f86b98ff61ae20f1c07903c5440603d9100a32f1a2c37747c790021f1a8cac6ef015e1a2c35941e3851608b20edc1db003e078a0afc07702bd464e0de81f282bf04040af5191815e1c448c7c7f90d55463602e828f231707040ff518980ba0a3c0e08200a30f017c1ce83f0a30b008401981d88ffb1ff432f518380ee057a8c0c4610a8d1cae2f186788d231a443955157a2ae1cb20e5c1cb039a18928bfc63b22fb13e48bdc627062219528bcc62f0c8d45de0a3816aa2eb043409d51738fda45c6400871c8c971fb4325468f8d1e1fbc323516f8fde1a3c3a38378a2db0edc24c516b8c6a0f6c26a51698c7a459e313830f0ca9457632f853b22ba1ffa3a1d10300691a4e3498742a2cb1e0c24d51638e861c9e4058726a2c314dc8afc78122bb20043d4515b83660dea8acc11703051c7e38f837b0d1e1d1a8abc80b0e35455616791058cbe441438f5153857207b417047e18fc2183a3c1c7f10f051e5e3cb880b0da5454631d8678a29f1e7c3d78732a29b1dfc8a5c80b0f2d45263cb880b0fd5451e26a877f0f17202c3c5514586620ccc163822aa27b44f431251438daa45063f8871ea27f0acc15580cc8bd317a4336513d805e00c42b1513b83a20a341155139868219b289bc28b045144d6144822aa267191c898c5370f571fbc3f887aaa25f137c896c47d093144ae00e8031078944a61988335224f01e40e1828b045544960e1824b0451448e1ae8330a24301ec22d83a50849447e19d8334a23b02d405c852aa23711840d4852aa23309c415183510e221cde3fc8736a22f0cfc336511580be0fb2889c75922231f54361510f87de44362c785990c49442e0d48641025d442605f80c50069441e32f87b5220b1fc44015103838a071c312510188ba109287fc465019943f6535833b161143ee313863b0ca943e63fc8774a1ef1504336441f80f60e7c20f50f588aa43ce02f839d07dd107e229841ea1e311541f650ef8cbe0de43ff88010e8943b632c84170b8a140c875c65f0f2e43a640587fca1cf0a3411645bb8cb2171420b85baa1cb19242b487ed0f6720043d950e38cbe1c2c3ed8804a1c3196420b8508a1bf04240ac50dd89de193286dc6330c954366246848f0069435e32590d58c020b32869c65b057a0d2418d50d183920a2410350cf8cb2145c24185029683138c23890c696532d0427284e716512d0659284ef168143368668a9f09de2aea866c4e509ce2a8a865cb4516a6138c59750c983da082a863c3db0815) (ReplayFast.packedGroup 6 0xd74118513b80ae4a2289bc0f500aa46ca89ac51122b11bae0c686eaa24b115493450f180ba484286fc6592451434603c913aa0b301e489a503b80f244da73ac07922491c4e02f90f0813701d404d41ff80ba07fa211c07b0845081e02e820684070174101420180ba0802102c05d040908c603c8230845301e4114422b80f208aa116c079045908be03c822e896f18ac25b412f80b604ba049c0750125026603a80988af718a42bd44bd8c5612f225cc62b097112d631584b4897718ac25d46558c4e195237dc07721bd056603b815882af01dc0ab415d80ee05721f8c05f07e10fce02f83f28dcf01748684351852647ea057c351015e3fac81d8f611e3640546428d630d9239d409890588d93082406e818d037a01bc137805701de058c01d91df0d2a1fe434086c90dce1bec00b86eb029e473c8c9821f0ab2122418c863724c11c2e91980628e0708cc0ec46d180e237fc731823501de059c110921d029902be1a880af1e1e3f5c807806f032e0c5c13d81bd04461c0c3d286d120663d4437581311cd51bae03780ef02c60532057c351015e3c347e88d3d032e3d241bb86eb1cca04c480946fd8a6a102494046eb81b2058c91991de8d5b090c34cc72107df1f6c38540af86a21a640578cf51de60fbc71f81311e2102be0de807104e2016c18b80af04461bf43fd87130d5a04c47ac8d55255a4922356c27123b91a661388d2f1e0e3d0c06c8197062e0ddc8dc8e6302623f7a1f7c20901b209c48ef83d58d321fa438a9246815f09c403881bd062e088c37e87fb0d5a1bfc3f486eb0d321a1c0cb805701de1b040b18d0b01b2082401d80af239e005c033843d0afa0e441ea83ef1ed947766658e5101b247461049246a373058c768c3f503691ba606c91de83030cfc130417f830219ac0bf46cb8d9605940b18da68d9737740b38e508d5301c418b82230e061e9435486c10006022a360c071032e0c5c959814c87eb01c437186df0faa1fec38086cb24f50fb60cb83df243e06d21efc19700ae0b6c91543518dd20d447f5903b1e3640546b18ed10d8203640de806f041209bc1fa83df1cea011406c81bd00de08241378057190a05847b086bd00c601a41f68fb1007a0394841909307fe422439cc39d0d9f15e41e346bd81ea065406c806f0d2a1a643fc87e90d7a1bec3709265043e06dc11b90eb219d0fb606c92b7012f01d4119809687bf03d406c81bd00de082413780570076477c34a87f90d021b9c8ee801703ea10f41c883df2112017c1f646c181b206f4037820904de3d84360816107eb4adc03a823324fe3ec21f6c05707da0fd434a857d0ff247421f6c063007a0fb484146c181ea06540378057029e1b3436587e90ff61a6436086eb0d5a1b7c031806924ca07d405781b7007a0f5c2be846f25690d4637492511fae3f447838ebb04e201c418b819701ea1b3c0a68f4306ee058c73191b90dfa1fec39c8350a37301140388271044608840dd823303b23e1a367c31700e209c436787d50e02088c11081bb046646e47c3525184f6494416d8e9b1d923394761806f0412036418b81bd04461bf43fd8713248e3aa2928c27b24a233d47878e9b01b208240cd86eea4a309ec02b806f032e495c18b81bd04461bfc37e87e90ff61b0437587392326494495e922b1d91495e0cb827b2562403a374d2b90dd2495c7eb8fd11a5e3c1c6ff827100e20c5c06c8039046a088438187a50d52022c957c1651e85495e16d92af1d351ba695c86e9257201bc0cb92bb1fae3f446978ebb1bfe09c418b8053046a088492b86fea577065c037805704f64aec6a5900f1d92382c18b81bd01ea034401c82230dfe1bf43f487fb0d0e1bac356801703f202bc1c883df0afa10f482392bf80be0fd295dc27b00ae065c03792bb062e06f411186ff0dfa1fa43fd86eb0e72464c92892bd84120ddc68552bb84f6065c958cec31a7a0824958473ba3861cea95ccfeb20763c6c80a8d631c3609bc03781bd0412036411a92b7a392087a95ad083211243d484946e99e0e33d47878dcb1e1a015c13d820900da08d437452b3a43a088a958c0d90ddd487690e86cea55f01bc13d82db1d9233947618dbb0412036418b81bd046a4724111473f8f4a1cfa956d033041235523b6c7410ed94aae3fc86c8a55303b409052a780620f2a952c077034a4a62951c1c105224a5602e9294a54304ac08551f9a3f2088a873c07921cd140628090e8a41302bc90487a2a53f115c2fc46b18d6202ba920c05724814a76073845501994a6e24190eca533039c22b80cca52f08cc15052958b2e0802949c07123d54a4616d8688899b133426490e8a51f1d4c34a468b80a601cc3459270a51b46b43aa526980ba49a2945c5870fbe1efa931c39524c546fe8df80aea51309d48c947698ff61da2943c07905020332355c053015e1aac3fc869500ce00148ca5285856203328e0c04f078d1d5e05791c102451abe05786ab0d5e1fe43f486950eae019400383e4884b01ec212528380ba0a0c066528180d247cc0dc526780a6499a93fc0470135108603d845d084149f616d86eea4f7088c008814ca4f3114c8f252778b06177a359c0af0d6649d63d287d70bbd49c621f8053072a49c2939c05324e30ffc1f3526ba4d602ba937c079051a08c4019845f084949b603d845f084149ae35791f100cd)) (q (ReplayFast.packedGroup 6 0x3aa40ca81371ef21f8411991e101ca3ddc204851f00d21a548fb81450445147e07a8195081201a434a91b725561ebc091851f029d1f860de805700e21f8410f857d0dfe475c8f8923700d210f420083f31ed9147e28f844524f5487618a8c4b829a48741114559808e0252240cd0b1e6e011c62580d9001206f402b826d00e202bc72880ef0dd200ec34a8697236247dc34086b903e646ec10f82230ab218dc1198319090205160b0814501261ebc0728f77088a110c93dcf7d0cea3dea240c481022149a604b821ea39703643748063007a39e262ec1bd00ae09b40388e5918ba03bc374803b0d2a1a5c8d891f70d021ae40f991bb044615640888637063212068fe848123931a1c38d5195852619da636c455257d098e11a81be84bf098c334825e98d7441c2b643b585260332110c1bd037f09b48e44009815e3d0c8e58d2f1fbe0374636826d068e06fc6ff8009046a059401c813101163aec350822124f506fe6978f8701ba31ac1368047037e08cc14e83b51cc6076c2bb809b02f605f433643b580a60634038816301de00ec8ca81b5042a1b8436e868123e21aec1c8806502220ed42498fef24af15e41e441bf9fbe3e1c1a39269037e398c0988ebb24ae49ee09b9002a4af063463682210dba06dc29685350a62400480280e52423115c23c41bf9f0e49a47ef8053031a31b403880ef24ae400c09a86531d76484493d91b7255647dc3d791370fe21bac0a7821f0c720f5c28f8483063206fc26a927f8f221f7293dc03b01de063435b86dd022206dc249852d09f949ce8a58502a42300ec0c680650d2a1a6c8db86e3242206d41ba8312a4af03bc023818d24e647dc10f81bb24f6101c92b527b807603bc03286970d72077c0888579092e3fba939c03b0d2a1adc36e8065022213a40db5269808e3f7c029818d18da31ac038834702c2058c73181311d7603d409b900304421a549348005007a087c7f786ff23ae15e48e1923703be1fc421e802f00660714263811d1fee12ac8655269a4ca01942049000844346dc1109136a4cb011c931c0e50129497e07a818d0d4a1a8435391c325561b8c090814d036a0b54368c31506ea0dca004c26d01ba37fc11a8165031a01c473186d101de00fc04586a50d421a9c35d92ab23ee1b8c088814f043e06dc23f91fd00121c6c3d7922fa296146428151cb9e8603740578d2f239637fc11a81650072022c35291f100c5472e7ef80dd04da0d1c9178e63008a04c475d81372006472c1198f8724be018c01e8fef24c315e40ed525f846631b48cf86bca397063463691cb1f0e088434a806300d200f492bc4011fde1ce47fb422181ea46dc8fb87f10442087c31c84c1063206fc17086910c1d494607291e0a49710241ff90031fee49262588579248f0e741e446bd81ea063413686952556053c0a682150d7948ce022809aa45f014c06e818d18da09b4038816301de00ec03186950d2e1a6c34e92ab0f5e1ae43718719029e04440db847f0a32140c8a587fd046e0a82915c46f036d48a60459217043d484616a82ef226e3aea8fdc65f0e9a0dea8f4c3a3074218928e5d1cb226e48f4888821f0d36001403151df80c6467489b51dd82c202528ecc7270e3547268e4821ea373059c8dc51cf8ffe1eb429b51cd88fe45b28dfc161012546e607786c08ddb44ec3769111226d0bfe17f861d060d467e0b0809aa32b06348dc46fd80a61bf2354c2770d51443e02b9194a217015c8df50cb80be443a345c4470d151a0e02c86828d8309dc360421d80e20872405c443233d20261389246900f01cc931480588924732401c06d245d200659490ca8ff7063c95447f980be4a723f8c18f24c91fa60c7924a8fcf110493947e184ea47623edc65b23d11f6602581d88faf016c885406780a6019a031c05300c50196029806480d3014c03445bf8cae16fa2dec6570b7916e632b85b88b6f195c2db450b8cb2142a283c6590a0d140e32c8502829b01bc0a641f380ae07ca10fc071043d053e037814e82a701bc0a943e780b20f9a045c06d01150f9602c83e487d701641f543e980b20fa20a8c06f02a107e602b81f883eb015c0fa41f780ae07da093c055024d048e02a8122824b0154092412180aa0482111c07104451076039841c8637196c18d45098cb21422282c6590a090c7e32d831e863b196c18e422180e208823eac7f10fc11e3e3f8878e8ec31fc43b046f58fe21bd23dac7f10f691f4640087e68edf20043b740178fd2005a35dc7e90d751ebe3fc925e8d031fe434047678ff21f423a7c7f90ecd1d363a7874c8e6b1d3c39a47258e9e1c92387c74f0e1d1be63a786f88db71d3c36d47ad8f5e1eb23cfc7af0f3d1e463d787908f0f1ebc3c347738f5e1dca3b2c7af0ec91b663d786d887371f6c1cd47cb8fb61f2a3e0c7db0f811dc63ed87708ec71f6c3b147b78fb61eda343c80b0d0d1f1640587c48f7b202c3de47418e821f623d3c7410f4d1df63a0877c8f4b1e943eb47a38faa1e8a3cac7d50f291b8e3ea86e28d0b1fec342465f9012197a3ffc8070cbd1f9e3ff865e8fcb201432f47e39006197a307c7e70c1d1f763f2860e8ea31f8c30746878fba183a1cdc7510735005e34380168d0b1a1400b46818d02005a385c0d700a61c2a8d9c317032e09dc1a7519380a6063406c82090076058c38551598516) (q (ReplayFast.packedGroup 6 0x1bb2622c39d0da3118488a422198fe1b247374097815e0d1c04b82211fae3c3c8078c771c1609d40de8f51031a05940698f9d1a9600e41ee823304721b4473581db0af204dc81f9053080e30bc03246d184ea06f40b283dd047200e4069818d00de015c63b834701de312c18c8a010d021ebc1c8843d185e01941e886d0985f034c34d86e30d7b43bc0da43dd807203449144221812e02bc004826f07ba03741108f0d1b9606f411a821f0dfe47c467a8209047700e40314221988a0884702803902ca31cc104818d01ba0d1c38580630d2a1a5c95586a3011608ec32f87350d7a39940988ec301ea1fa4869814c8d7b1bac1f1c2bb0635088613781bd044200e435e42218412063403780dd04de30bc3648da7026236ec07a8df107c600f470f857903b608cc11043e3837a015c0318695236e46c43d786810fe246ec21e839107c649ea622cd3d18ba31146598ce5007e04c46654c5d837a09bc02b80f500de0374659823502ca4acc10f4c45837a09bc65986bd81ba059411a922887bb3bcc6ee8f48846f013492a40099e0e00247e84097815e0d1c03a80971fae3c3c8078d4b00ae06f413a806f1ea2063406b823720a203947ce86bd07ba3b2402d81a7026239ac077816318960c6450087af0d0210f41c880cd0526415422786d08d7b011c01e903f0af20f1c01981de87bb03d406b818d00de1af40328695236e1ebc3408123087a0e441ee86d08d7b01bc0c680f51f3a035c1a386bd20a604dc735816318960c6450087af0d020e4438983d1208d280636e81b50fc30b348b8874506f11af62038401207e411c0238738846f035c0c686bd1d9204c4735803b02c63e74023823700ca1a6c09a86e320a614d40db46bd80de09d40de805701ea3e7402382370d7a00f481f857903b6077c1198033043e475c91b843d08821b4688a90468d7b019434a87af0d0210f422084450722411c82a85778b2a4afa11bcc75080a0ffc204903f208e414c2bc86530b5e491c2cc84a32206077a0dfc45508f105162f9866c812f02bc04b8fd118e234f402b826f041203640a28e65008a06fc81380e50a3e3e4412e81db012615dc0bd866c837f04c47618f0d032a011403781bf088a110c8168675205506fe3d786951f22018c034803d07fe102480c901f249240a20a2c0d91e1a01bc1378057068e03bc01d8f49031a058c37486950d2e1a6c95587af0d721b8c375814f022206dc15d831b08fe1464399879f0a05025e057807104da4ad402b81bd037e03940a282091a3a33d40238ddd01ba08dc28f80970d7a087a04bc04701ca025a35eccf50262339407a8047181e097404981612565097612e825b0cd9147e072817d012908de1368cf51996058c07780dd1a3a011c072807124d105160df80e5256a02bc1a38145046e33d495c851f1c7d08de0df8145256a1b4411b804501ca1bb211bcc5d008e03943f041bfa56a06f402b80af237e033c0df82091a3a33d46bf8d0b031a011c13680712562087c119919f04da01c4958821f053a06d436e929d0f5d06fe8df80cf256a06f405783470d7a311467a82371c7e01140df8f0104661f640e2809b02f644a43ed8a00846f06f413683470dd21a548d891f703e6087c1118237057a0c748f387fc8d7b46fc0a280cf016a02dc95a826d015e1b447408131026e088411986bd23da018c034803d081242849308fc48d7b0884119804519323f0c77081db0af2026c84f8161007a1af40314e81a3263a0495d46fd8dfa10241ba91cb00d13a060c68e80a32702d405b826d23261ba41ba91cba5121a52740c0cf0172015c13680711d021a548d887af237611042be92ac9d03033c05c806923960ffc74092c1873a445295ec2d5062549163a085dca3df00cc1e351ed8d2a47b434e51bfa56a06f402b826d00e201d405792450412347467a8d7f008e37740c680e1076a46fc3d792011b021b7491e8137043e332c14e91eea48b4ad40de80af068e051406e92bd19ea3cb495c8e3f008a04c409b8e9b1e5e063c2048535037e01a4119869b01261b8c92252bd828a4ad436886ed008a011c62e52bb99321b247454145828a3bca95cc1bd04da1ba434a91f70fb6088a62ecc5d02c6396295bc6270cd94ad60048f06a553133c093521d8f5e469a376c0970443037411046d19bba03740c68009037a015c1368071015e487495480b7016a03946bf81370dda360429a929d24021ebc91e86dd04461b440dc51bf80ea01c41da853524021ebc91e86dd043e06dc11991bea55302bc0048ddd243a147e06e80450a3d0ed621e8443088211146c18d751b0a06ac02f83b4a43b06340de826d256a332c0b180ef243a4aa295ac0dd037a015c13680711996058c0778d1d008e49a69599268a47f048c91f814ea567063438091d70d861b8c91b814f036e10f428c852d1b0606ac29552b1a3ae48dc94ec443088a4a72956c3f31d014aa605a80b701ba0634376837306ea4aa40da46ed85aa0bbc3768ce4a55302d405b826d0dca1b748f6c71923da4a228cad19506e54a766c186751b09377600481450412342a131c02503b1051600481bd1a1603640a282631bb94a260de91b123ee07cc11182d525030c541b9527b8afa4afc71147e181b2147e04b822089030c6487441459a16002405784811eb23cdc02380d9037a015c13680710262) (ReplayFast.packedGroup 6 0xe40b28c4b07ba019411c86950d3647dc3718223036a196c8774c7f87060a14038920123aa48f43d291c304460c5428c837305aa44dc2ee85ef1dc5312e60880e7017202d41c18285052e1c04638816507ba08cc2358c7f190a03bc7708c4b062a1462642c34701ea312c18a831906e6280416a91b70ff531fe7e18e8b0bde1f64861803303b6113c2d392bf215931c60738f77088a17bc7be4c1187060a1403882b50466087c37f91d723e248dc380803907ba019423581650e7317dc7bb47018bee17bc71484451c551aa622187ae87a3016c0d380cc876b038c14283b50706387c7d343b581c609d40de807100ae485415a82330bee17bc10f8fc3076a3f1a12cc2591e36304407b825900121a9c35483d11e3511b679683ff080a3c9c39c8f2087a33bcc6e5803904ea06f4038805707a2019434a869b23ee1ebc371821f011206dc236870087a33c4478083d104ea06f40988e9b05b631c410f823303b615e47908137080e3cba638c275037a01c402b86ff23ae470c8fa9237024a07e421e83d70afa0fcc79343d19de63c446e5803904ea01c402b8e3f02d20f4474d8c71036e17dc7968535026a3cba638c6dd0f5e11ac38043d184ea06f4038805705b603b409086bf0d8a444434291970d620e441e881f9087a31c47934c1183223bca354c0e30d511c062fb8f2c8d970e1433646a99c3e3c0212cc0f70d4e002412c80e301ce1aa470d8f612126059421a9083037a09d41ee823324c23ec2354cebb04ea06f40388057062e088c37f870123ae47c48e186c30dc648dc1ef86a91c16000c07780650d9630440988f59245641ca608cea924563b82365ce5124563a2a354c6cb0d5236ec0b28ea884b33aec12c46bd8812019428fc69f0efa11ca12cc0f70d4e09d40de800904b230447d88e1b00723d840b283dd046608e40ed857921061af437091f100ca101428f46bd990a0a5c35e4c778bea19b2608c0090d4e03dc12c8275037a01c402b831704461bfc38091d723e2470c36186e3246e0f7c21e8c1118ee1aa4705800300ca04c47ac81b708e214b423c90728d5304c43548e1298ef10f46dd8ea9007205940db80650a5a11bc23c8ee098231b2c705800301de019472881b708e214b423c8e8a84b3096413a81bd00e2015c18b82230dfe1c048eb91f10d861b8c91b8c111c16000c077806518ee011463f8f37036e11bc2fb8fc298ef39440db846f0bee3a2a608c16123b63cdc0b18e811cb1147e2fb909284b3387c7d84151808a478207bc6a7001203dc67a8275037a054405a80e301ce32cc6858d7f02ca063412c8ce51aaa04c428c8ccb062a03bc6254259831a0a1413a81bd00e2015c07a8c4b062a09641b982d5226e444494e86b084b30e0c6aa415184ea06f40a88ce504b235521dad1d7088a48da12cc1310a32332c18a82230e021b0c3758d0a82a3355407a828504ea06f40388057070609646598d0b02ca054212cc38301ea0a1413a81bd00e2015c685825902a34acc0a842599a1601d40ca8c0f04ea06f4038805718ee058c119825904ae332c10f804523ae48dc1da8d7f0a3e19b20a8c15105691b068db91a68d5305947ac4519834e0a141c182ef06e50fd60c681951d510546119821e81ef1a9c13a81bd00e2015c00480f701c6039c67a8d631a1632cc75d8d7f062e05941fa8223036e475c236923681ef33d43538275037a01c402b85191d76360c6088d631a160c5c36086a907ea088c07b8239036e1c048eb86c3246e1ff491781509b07059468545198d4e09d40de807100ae00247648ebb1ac632cc6858317248201d41fa822319ca06dc38091d700b614b4361923702a210f428c8d830352446c0668d75050e113c6c24ec98d4e09d40de8d631a160c5c0b1822319961bfc8e183df19ca04c46aa4ebb832e06347b04c7782c2024c685804502c6332a353c0091fa23b240048f071a5e3f5c6ff8f43031a4abc068803900a601bc7c386a701ce400463b80650d2a1a6c3d786e308da06da63bc40507fe3fbc7fb8739809e1ce2353c0091e0e34bc7eb8dff18ee3d0c7f5818d255e0a14068803900a601bc2f79007056a08cc04586a10d4e1ebc3718451089e06dc8028ff70a5a06ac88d925f1d753fae1c18fde9d9309e42f790069cc709e48ea4c779a5e3f5c6ff80d100723f4478380091fd609dc18b8197201e3b241fa8f870d421a540458065046640b4731903f2002039c7a18c77036e0dd429682b520a3032c23c503f809610149258feea05b3b2435b80ef237204440dd83b703b2013c7f7500f9e0e3f5c9578dfe9faf00240718e1f1f0d3f1600c80949ea311143d74ed183560dca764c31704ee4aac8fb8e0b0022088a740c045012939ae0718e1f808e31fa705c317032e05326eec3430ba2099a64cc28503564a6263fc25523c108860d5822098ef0634768409787260f92004c097001240ca63ac0f9025d0d460d3805b06a131c62be92be98bb1a8c36f4009812e002480946fd88c24afa1cdc39b0ea1088614990fe815f11841f94009812e3c4400481bd04de02bc11a80971bba05941ee8d54815f025c78880971c2637740048097015e08846aa46eda3e606da110c221008a08240c680dd04de3e9c37680b7016a039483986fd20ea31740318069007a0ffc82f924920d1317606e826f23d91bb611080450412)))) (q (q (ReplayFast.packedGroup 6 0x19ac333807500f248c2979c147129d375e32d87d08637196c18d4dc580ea01dc6eb8dc49c9718cc9804dd7a5e6392c0b38dd69ddb1cbc3944dc59b8a3bb2980c2e30c8e4bfe34887f6a5fb00a400d811ca5f71cd418e52f98b8e230a8aac2bb22a94bde45784eb11794bd603a80770a1e06126e6c16902c637328b2d1650fc538e68cf84989b8b38e40b48dc4a5e7058c0b28da09bc3059c6f052f18512072410052ef85064baa509ca1f0772284a18dc5c7042e1ff48f3831a83a3073c0e88624a5db01c41369200a5d7070410052e9a4a20d0c04a52e788960e542c183eaa5cb03d43ab52e380e611243d752e181aa037465252df8a6214d46c452dd81c609248f052db83460cac0ab52d988c60fca96bc28104554b561408247038608a2969c5550ad94b4696180cd00ee0cd2967c3bd076e2412966c42b084e368a965d20d21b54b262a9855715ad31c663883e4a42f06f40459217244d05360ca80f5029948b611a86e9245a022a963c7ad0ffd4b162d985dca58701e414580cca5770a3c0ff52b981da03d46c952b58ba24782959c10723054ac634286968eaf01543ab52af846a4ab60de9226a53b013c942c57903bd49ee0278034a4d30684080812ea3e7116c8f951c5831e4714092526183460cac1458372a4ab0cac81d524ba2821d1a924c35705820cba922c5530ad148be23e84dd093548ae3de87b0a45313ec2878548a427143433651f98a1a12d28f9c3a5257d47b636d816ea3bf1ed43e451cb8b9e19b28dfc627079b0d0c2e8866c87870f0c01083cca3730ae48d3c7250599467e3c387fea327043c25050ff8b863b22861c7810f66159c3048498a1830ef421c50a180de01b47bd50938fca1f2c2de50838f8a1c1a82ac73122821cb2821c4e1207f406424d502d80de01c478050298f5214da80cc787202b1fd4323500f8abe157401a50078c3215ea802c2a92509400619d866c9fdf179c2f280cd08ee152a7f5c5e701993f5e909837a9fa313dc2a34fc789b63f0e08b84b69efb1b647bdc10f02dd3dde38782429ec313847614f598f961f924b7c34706f5252e4a585c512dd252e4b7865700de01cc03887ff0ffa1e7c3e285bd0c1214244a54f51826e060a7a1c65f0bf6191a798c7fd0576479c18f4f2f8ee21e72790c2af0bf13c0615d831e9dc70a34770c1c304553b2603980711d353b0e90686469d7701bc03681b302d91a3e347879a9d53115c23b80cc9d3715542de4e6588fe1422728c0570eb6474c8cb8e3fa3aa00340fa4e2b80e6112c3d74e29803a076270fc04901290d5618b83549c37012c0ef4e0d81b6034406c8e0c9c170f9c94780669b77015426788052226049a350c03f00aa034c6c187fb236e1a826c1c169011533961388377069d332e31481de990b09c41bb92010e7e0d3a63fc50f031131ce01e83fb07ce31c6947806498bb312c82584072079312e1fd8401208530be71585831c4530460458c5d036d1c2e1bb81910e151ce60cd82db02411c061048275037a1ba434a91b123ee44ec11182db0fb51a9e02491e08b431684221844d2159168686084412161167e2cf85a10c491a3612b866c88db144433643f58c8219da1d4c3a9074e18921dac07104ee0c5c8fc4131a33607d207bc7a30a45002607b81310012036c06b8738847347a41e2413181ee002468580df0bee35fa07bc6a7001203dc1da82390262404a1efc5e50ced0f7623f850282630a1478683831f2248542fb8e05204e00e40988e6500961a3421a90190af2076c0ef82330066200c20483c9096240a2098c383050a3e4490a8e05007217dc8138f0d02ce04c476183f50d9a46b47a491f10dbe06340328471036d04c60988f9107060a1490a8e050bee409c7868167086a40642bc80ef07ba01bc02b8195226e07a4236823303b504c61a38f0d18e60a5c1ef8e6502623b0c0ca87011c0a00e403186970d461a3404585cd185e3d221efcf0d0076018c34a92ab0e0238140b383f51d86477c16c83de8e030e0c14292151f210fd628c8f49062a1baa1efc03b00c61a6c3718695255646dc0778347032a048c0a6814f06361ccc3cf8f49219e06da11cc0f7202603dc7869015032e1a9c13d83b500de015c0048f911cd638141fa823907be04c476142398072444434d86b104720192346c1651e910fd67c88e6b1c0a3c340cb827b00ae3994077816707ba0f7c1fa8ec288db00e4401808b08d61a321facf0d1f2239ac7028e6502ce01bc7a483f508da06dc2fb90270a6a04d4814446d82ce03bc01c806f0dc21b7c36e91f10d7646b43d780650222053423591fd0b9a0edc21b87730e450fd601c880301161a843d7823988d608e21eec0390d7e444435186b90d36022c088806504660edc0ed857920310ed607b8d3c84b31a6411f42398bee409a07bc6a700ae002403881bd04ea03dc12c8239076a372c01c8f011e223bcc2fb8f2d08da019434a91f704460c5428c85ef1d363cc40c78f50876b08e47888285070648547804239847206347ac8239031a06640558275037a0fd47bd8519062a19d41118f7d248a1c1211cc275037a015c1da82391c263e9c38080e71eb241cc0b2843507ba417c11992608e030a14038870124021ac491e86e3043e08cc15a83751eb205940da47018bee17bc839844520ed08e61a38297182202d463f870118e2) (ReplayFast.packedGroup 6 0x180498849218a1e152a48ec64106c219ea48cc3b90acd05463348667030a05440c149038ee61ee2452c7e50ee210ea44bc01d254d2236024809a9103419c6ae83fb20e1216e6938fdb07f63f7241fcfcd1fbe16cc7f3483b91b601fa41ac7e322820b3240fc4f90ca904c60988066902313bc761407f903e01fc452930f017a01d400d802b03fe216c41a81e903da237c2d381dd1a2e37a40688eb100ee3bfc03d8fa711be204403581950bc625c47d64835910201ec03a801b00f200ac7e68df91fbe08d47e98f830bee07742bc8fe10107109c7ed407f903e020c03f863b104d01fe0418deb00fe207c451884f011220d410b897a906b01d403c8e00810701fc40f807b00f2020c4518953107e25ea411c6370aae43a2395c3470a7718fc39540838106208c29d865b111a24642e6883b106a11fc499483b903e136c87d483580ea01dc3ff878702fe043424d4823906a020c40f883b017e02ec03b89330a56208a41ac083103e20d44818933112e01ec03b8079001213fc03a8dc3111a022441d49039266223403c8077042e20ec0a38f0a906b0d0440f863b0a2a20d245ec55321d1020e0418341103e02fc05d863b0a5620d633b85ef071d020e31d881f0caa13e440f80bf017614ac03b8083106a2484481891c9047051c78a4083a61e207c411865509b611f404188bc912f02f4448c02b03fd208e05f80bb0a5601dc44b88231122240e0a385171e2922f6481865b0b9a0edc71c4083817e02c403a806b005a006c03c802b00ee445423c83c5010620bc04485ad120e07741de8dec81070edc2388f231daa406c84b8e21032a03d402a8213042a0f4c1eb8087010646a244fd2c70a7121f687590de904f13ec32a407f903e21f403f889f117a36c44134e378c623d826d8c8b7028e01d403b80891b8522f6987881f10fa18cc2e6865b0cbe1f4439287ed0e5a191c08684db027922ce2ea867c913f37ac44f88bc915f1f7444dc787093120fe10b8417202501fe43e807500ee01fc44d883f06823bf241fc87d00fe20fc32d88af0ffa452c424883b082e433a457c5c71091226e44d889f113618cc41a84eb1f2d227e15e865b00ea01dc0bf810d059e1c94989489b8a5a196c03a807725f2209c29d92f7115e1ffc3c3817f021a3a4229dc3411e6501fe43e865b00fe4be43fe914b116e051c86f88b280ff4c3c40f807f10f90d36295867c80ff18cc32d807b00ea01ac03c80770b9a1ffc3e887ad0fda191c272893f057a085c18d8f0b1d7e3804809834d069601fc0b292e5087e112429d48878baa0d1c33c487d903e21f444d8887113e208c03a8029003601dc08e810f1c9238dc0b28d9e913f18cc6f5889709d6191c3f6878125f9226e43e881f261e02f403a802b00ee22440ff88551d2e36c443e807b00f201dc0a38f0b1e223c140f6889b0bc63c5c2d9889e9d2f224415e865b00ee1444411814725e63a5c782865f05b64bea716c7ed22e21cb26d8c82306823bea40fc3111c5a207c6d888db10fa18cc32d92f3241d4bf603a807702fe043477c8890a5e7171444f51ed80ea006c03c802b03be099a7c6c07500f2099412f85d326013e062b48db58f6e1c826d8c81f1102236e19f807500f20abc98248d785720b3a40fc3111c5a4c3c05e802b103e22940ff88d71bd6236c6da8db10fd93cce03a80771dfb144477dc117030d37ae1a092f49b6336c46f54eaf821a061a46bcdb111ae236c6da87ed1bd71f446e2c65711c536d686d84e511a536c62e388e291af20ac46b92fd0466006c015808903b201d403b8dbd1b2e058c6e948d7846601d400d802b0c56143446b8dc50cda0dfc1c281d91b6237ac0448db505b6378a6e2c23300f601d400d802b0b9e238c0ee8089082e37c24b8c44b0d6521ce3d2920090cb39140b28d96903f4c3c03a807900ee4c544398971103e21940a380891b8125c601582330036076405e802b03fe01e47c08dc512e23e326e2c07700f23bec05e802b03fe0e0c7574db180f201dc7998efa92e308246894873a61e4c5405e802b03fe085c43983830cb6230c42492f312e204342e6808923da197a4b8c07500ee36c46e24873842e4c5405e802b03fe08cc00d93191dfa07743ec88c310e6212498581ed0b4e25c298cd31526314c6e88291fc9d5f3abc7998826a633085c9794f978c8e1fb48b891fc9bd737ac11a8f96a62f15542b44f3380ea01e46f281651e654bce9798848a62b01d403b817f021a1cb4392865b26253e3e20b85b69d5f3e3c75782db1f014c4e2e6865ea463105c2814ef988fe126a748c49b08fe22da716d30f11ce38b4748884f028e254a748ce911df24c4c91888a2a62701d4015807704661f640bf4e919d22228c4a9807b00f225ec10b84171f214c4624d82cf26131c943c44efd80ea01e403b8dbd1df608d477e4ef9868201d403b81849d230d0403a807900ee099c33381849c5b1f6c74888c7017a00ac03b8ef903fe38b277cc2331d27006c01581d89d23231c05e801b0056228c3ed81ff1d22077c2e9923126113a4603b8e2d9df20b6c7494db1a6160b6c7168e9102d236c2987c0bb005204ba986c5150a0916362c68624a61701d403b8ee91c6a05a46df5309867e01d400d80790056445c983cccb04cd4c162e88264a607099c980c01b0056077a7accf590b714bfe97f8648a463)) (q (ReplayFast.packedGroup 6 0x169240cc05b0276150c666935309ee009c00c83c901be0fdc22084fb09b632e440c83db0b4e127240cc05d1982016c65c805110324d3433a8cc4893b25cc49389390996134c80c849ca70f3344738c0c5018214aa4adc3b10aa215c44aa895b0b86159a4a0c0c5016614b42388e71128211e466653858eb2474c88891d50016048a4a0c52d12814e0623c8d86a6f315542e18568928303140598e7108f225029bbc7650fe92506238811f26ee25046c3537788e24dc609b8d569ce34dc49bb81371ce14dde2389377080244c49bc537f8fd20b64167537d84f649f29bcd37708020fec9b88471023e0174012937f12e64de49c0937d270715e470d5381a14617b4855537f80ba00942d38e1b26fb21d49bdcf8b1f9208242fb8fa0a6f3100406280b300ba160c23c9008a6ef047c4a08471023e017c02e90b51ff617dc825820926d94dd623c90b4a6e745c4169537188e20314059805f26e211e4741537188e20fec992936f9cf64dbc9968e5aa6df15e472d536d90ea44c6898864ca6d7009c00c862b0c520f2461b53698072463a738c471018a02cc9b484791ce14da602d813f023e13f4258805f08e24c949b3d06b26cb0fec8305363841240ba92bc0270032495a998c05f00ba3f742fb9330a6c3044424984fca6b715e49964fc581663f126e4cdc91de2059c6ed4dc982d2058c6e451cb8c52472a12bc25705694d3616d827b2389250627784e312814cfe08f84fca563009c00c85749c5b128c27e4d43832a4b9245fc05d1a66016c67486410cde18fc339934d117e359a38ec71d0fd93296716864c9103205465e8c9f02ca32ea40ac815194a059c676481582d2058c651464f8b9615ba2bac575078d0c1e13e826f1aba17bc6a1411f860e2204329811f09f2017c01380190c9e4d6c6a9464f804e00641ff83f7267d0f86329805f004e006427c89350b5616b44ac83c907b60afe75e8d52823f220432788a911f618e427c88f708fa24043299361102a0c1c02f805d00b60144013801910ba16ac2d68909120a0f240f685531fba349c75b8c671fb60f8406d811f0fba00f415f92b100c9193e02d88810ca6193c02e8305056e240427c88f711f64d84391805b26be0b3a8afd15f0941382e00a80051c154d8602d8787245e4d7e0868138a6bb11f48b5535b87fe10142d683c920b94d660c787aea6af016c09c533fa67e35429a9c05f26a64d561ff84051ced4d4e02f934599920fdc6634ebd87fe101482e48bf85b622fa458c5d30cd92206458830700be43ec187888110c616b475e93451af13af600c802503be017c7de83ff10b9220602f8019004a220475e83ff0b5a077c7de4ebd803200942d681df1a4122062d6805d003200940ef88811f1522c645891691d791f8615c87e09d7b3af4183805f004e00642d6888107fa102420183c71ad14cfe2d683c898e70e4c639533d80be01747c24ebd860e21ac02f805d120214d47a0805d00b623ec2638e9e90d7017c02e83fd081234b2183d33f061e0c1c458886b018a02cc23c805f00ba016c6988ebd267a3fe29a8c05d1f114d3e9a7890109be24d29a7c4dd09d223ea45cd1c9059922c6433885d09c6218a435c8810b5622e427188b0860f0c1c43553499b6a0b32435c05d003200942d681df1f16006401285ad03be16ac4358d211f9208249a4486b90d621ba9a6c05f1b1e160c6bc486b803200940ef805f10d63ef29a5d24f05414d2600c80250bee16b40ef8fa0917322e40f68958a68f016c66c53458b5621741ed886e910322a42d58880a68722e44ac81ed10cd4d0616c87e0a67f0c1c87d533d8802131c47d48b1927222c40f68862a67707e48d08126a67314441e25337868e454299ac24705694cce1ae833907154cbe984872ca0f7017402d836905820c224b2c2091f2922060f68908860f18ec26d84f90ca60c1c83d486b90c60f6c42e4307a65e18ec2d585ad10d64cb40138019079240a41838909124e25941dd8fa2860f009c00c83c903da2204183502980be3e92440c58311010c1e02e805b20520c1c454488180be017402d888107b619d418388b090d7009c00c83c900be218c42e885f10de21ac1ed83bb20b94cc602f8d53041240c2814c05d00b623ec47b89011212241431a847d03da154c4548369060a232415b865b0fbe40a2997c05d0b5a3e0c996c019004a077a995c63524fe45aa994c5ad03bd41ee33b85ed20f54c9e02e805b06c20bfa992c0c5264702cc23c5321818a009c212531f89ce2172983c665260d4c7634d875907fe499c1f24ce58322339298cc26f221d1a0e34181f4a62b0b04989c33b06614c3e1c983f907c94c2e13e81f4a213442495f530588c64afa97ec59d25d54bee1cf8424a5f3190433c52f784e603548ea52a7839607fa924c4ff02a548fe038806f1a7e0cac67b5067832a03d4093501b875a1892809c27503f13f5e082812e9ec3065407a8163247d3cce02c858300e616cc0de8f3303ea176e2ed86f09e673ccc382c21f0e0a176e3a085da9e670a7c439c8730bb53c5e1e0804b0af53c567eb864c9e230d0c0c28c7f01f6460a77fc7e50f9616da77ec7cb0f393bee3e2871a9d7f0ce49244eb1804e00641e34e9780b604ea748c05d040200ac0664ded8f3e14126e1c3390cd936c62f1863f0ced24662e4891892e30eec96949338bfe) (q (ReplayFast.packedGroup 6 0x14542a4485990b217dc40cc05f103221d474284091d0521d620083ff1d19206602f8819199121660208515004a21d42fb854710b233a424e857509860ff4688c9350a623432674c05d00b633a420083ff1dca4dec267886299d3017c73f4c4b87fe41e24adc40920d521d602f8c7726e24e1c2fb885107fe0fec20090a290a332442028c868aeb016c6878d8719d2134e29984cf1269127628a805f00b634246bc92df19c6131449a4041893a134c4ad804110a20ffc1fd840110ea15d42fb854e90eb356c8548541214515d6269895b0a9e134c4ad804110a215d420083fb0186030402e805b0a9221d47b390631dae3fcc62580d7031e1fa4104826f24fa0b54843837f06e619d4191832121563c9480e844f0b0601bc65bc1bd221d21d624e895b00822144200802510ea4e0c7d04875893a256c020885108020174012887527063e2a43ac95b008221441048874928336d42b748758802009c00c83c70bda169c2bc886f0b063f2a2bac3fb080221d40a2857490eb4dc4647457588020fec1ff80270032326c85185750cd9214624e84d312b6010402f885110ea101c2048cb7212d21d602f90b5080a32dc84c487184ea46ea42cc2530fb12146020895b00be2144269849d1a223dc406b805d1ff6250442c9099007a21c403182090bee3172438c05b00be3b747b8818f01ae01747fd80c500a2009c34a869b0dc606e42fb904b04de0ddc8468675217a38ac21290ae90b3256c02d805f10a23b740208f7100ba3fec23483b108161d7c8b885f726fe412a428c95b00b604fc020840709a612744ad8d110a8200946c6885110b24e0c7588d230b5a21d498f886290b303642f68541018a030c060805f00ba016c0138f631da63fb4643909d0fd20b6c104826f2032051416a90811c3a0dcc01c832100c6109480b8695212a16cc944485180be017402d88511ec63b4c7f68c870fd20b6c0a2837f210121462f980c300be00949b89383203205146e191171a460d04114885910a220740448871042e380a6c6c5f700be009462e93831f35348e104933c9a23017c85d840720f6426a020c95b09a6127402f80411a2235e46bb8403196e35a2688cd111b0e0fdc65b8d6e9a230ff41fc8d6d196f356c2a7404189a612744ad8d8d1282010249cc33b02ad010665b854100be010449c9387203232c41fc8cae927300949b890192706329a020ccb700be017401280411a5a0fe469593831a21010665b805f004a010449c93831a3524e600c8027078e00949c185ed0b4e4d1c26389390b06348a020c05f0bee17b49c280411ad2160c6b9404180be0fe40208d48a70b017c2fb85ed270a351c9c7c3f91a914e1603e806d00be016c028826f25c201046b48ce11a0e35cc263818f089e1d5c9c2801307d5010603e92e100be016c01283f90082338c684818f271e304411987d91a354e3e060805f004600640b08165023a33cc37d91f8996f03142a08027182a406465b938f1ade10942178d80a71f00949c18d20a03302cc00c9018a71747d40fa538780be305460683f918154dd60618025046608a49ba8ca6a70345cc46b5375846a344a9b8c027003218ac31483c89b1b017c6c68d7b07f235c483dc5491ab7009c00c84b30789256e269849d12b641ec2a181371ab541ee24e84d312b641ec9b8813709ee0fdc45f8d50a6e312744ad9370a6df35fc2178cb492474b3c1dc8922a0f7256c9c8849ca0cb190483d495b89a612744ad83fb080a0ec402f936f0a8641929b7c05f026e4d9a4adc4d3093a017c4ad8543026e13dc45f8ebd20c14d8e7b183ff1ec9419609b906e92b713dc4ad50458bee41124adc8bf026e419245fc02700320f12269c94126de134c9c5895889a7250424e936f09a622fc4ad85a7265a345a4adc4d3026e127245fc027003222fc25885a7079122fe1fd83ff00be0174433813726ce3f6c2fb936289a74dbc4a0849d09a60ffc200938f26e9134e9b78941023e258402d93871b1a33a49c0938b12b224d426988bf0c8e017c02e87ed0f66256c2f185a4a7170f6c49a5381818a02cc6b783f727014dd61fd83ff00ba428c7f985f7269a312a9b7d393093a4dd426d936f1282047c4b0805f00ba016c09b8ebd26ce3f747668f57126a17dc31890310c8e4e2c3f45393893a4dd49c8c05f026e354a9bac05f26ea4e1c6bc5375a6de0314059805f270e42642029374a6df250408f896126de12729c7c05d004a4e0c9bd8866a71b180416753879282047c9c38960a7171fb48b888d6a7130b6c845536fa6de4e1e2738934a6df03140598479004e00641e284b100be00946bc8e87a70639fa435c05f00ba3fec4358ff89cff3ef42048fba893b017c0138019093a39fc74193531caf0f1c2bc8e569cff017c24e8e8700b63a3c73f5019a5d2051273fc941093a017c664805d1cc217dc9a68e68893b127473f932520314d361048866a0330fec1ff936e9cff12741fd840107fe39fc80c8e7b1d1a13dc92b8e5aa033016c747c543027539fe7478e7f19a7009c00c8cd189ee0f121ccc05d198209f41378cd30bde330a1cbc58304fa47548e983eb00260e641cb91eb05be0b64662c6470d0e1faa40ccccf07fa333224eccbd00ba3304668805b1972017c01380190276136c9c3854309f613dc666935307ee0f242b8881919a6160c24e89738c7e) (ReplayFast.packedGroup 6 0x32fc7cd45f384fa09d48124257818602cc12b44d19a46017c7cd446f80821344237810d00b617cc09d86df8a8a40622f9c05f003200946658c5888df0104234810d00b617cc63f846f0276136c27b84fb106220dc42586310c8e1fcc3b183b7081517ce235804101ae00ec37091f100c61b7c351805f0cd2199433585f31b0608cc9988cbf04c6348c7cd42638032098a65fc0c301661b2c15a45f380be01746fe86e90bee3822268c52d08d6035c0db846f81820584011805f008211bc0ac8dc888df05847e2446b80be010402d8c0d19c603b423584d11af234240c7812323861b8423785f31aee151466080d3197d33062a2852d00be016c671818f181a06dc0b48cbfa03232c22f9c52d00be016c671818f01da048c8e186e10166006406f85f288df017c02d8ce3008211ac684818f01da048c8e186e1264a35dc06f8471036e05840b48cb100be02cc00c8093046611bc65f8d3a88df037c02f805b19c6063c076812323861b8435f91d700ba34b4060802300e209d40de8757244e11bc18a81b702ae058c6794cbf80be346c656c0b300320934049468580e206f434244d180b6488a235c05f09a232b46bb846b1af2100c6b48cbb0a9d32f635d86cc9977009c00c850d078911ae02084d1195a13dc02f846b1a11217e00c802504ba0762235c05f1aee037c02d8ce3031e03b402e8d2d004e00641e28d691246169c028846b076e205c493885f03d607b43444cad89a2017c6068041021a031401380191d2e151427b83c5203235a4658842512ab10bc6ba45f3836e05840b480951961134606280b308f21342269c61f0975134602f8d5300b6338c1918d790ca6017c6bb804100b6338c1918d090be614cc22184d101be063c076805d1a5a2584269881b00a20ee44aa85a712b24d0c43382d503d61a222f9c05f018a03042958d7a89a7191c9bb840c8647131427184e7023e2582020c0c50166010423c832309a6017c2f98d531aa20fdc6ab45f389a60c8c2f94c3980be21d66838d0d07ee34222f9cd11187112761fb8d30860f32d41fb8cae824b351c1fb8d4c80830c8c24e8041024a04dc65e412580820c8c681404190ea0c8c269849d0082017c0c981251812354c6a8844d07ee0e4c6ab85450be60c1c80c8cac860f014403680d3060e1ad22f9c05f1aa6016c66f84cf089a1d741f585830bda3572092c323093a017c09281371991049624e80410a2a134c1918cbb0be6049265dc545026e30e265cc05b19c222261fb8ce6824b0c8c24e8889008221d4092866c98734d4c6664889826e2ff22f9c6670be6152a1ccc05b17fe33841fb8ce704b715140a2412580b6049409b8cb8824b133c22681931112096c33586650cd2014400c80250ca604dc64f839903b201b406991170d620c4c88882d50249096e00c802504b60762444c4cf0a2a19ac2a5844d032602cc00c92e90cd6152c44485f7026e330a444c0dd04de30e4060802311120d0c19d8e3102ae327c65d806d25c930e69ba833d1c6232fa43ac323093a0174693813719810c8e24e805f00ba21d41918fdd026e3982191ce2f007a21d424e804100be396c7338e770a8a39fc0c983231cda31ec3368c391c63008c00c84f7023930e600c802506860764814432381ae1514296805f00b604dc61c8e310cda3a1c73985f71cd208243768161064539ce61c86cb06fe39a472f8e728647017c05980190126369402d8e311cfa035c2fb83451cd20824376927d02ca39cc1918e3c9d0f017c02d8e311cfa30e406b80c30182445c19d85f71cd208243f4927d05aa0dcc7394e7f80be393c09b8f569cef03149918e679c5e101443a849d00be41ac09b8e829cbf0b6c3f446ed8dda018a72dce2f080a21d472d8d1100be17cc7414e5b9c5e1014269805f0be64d9a717c87509a6127402f905d026e39da6adc7f30c9921d6020849d09a60fec1ff8875026e356a43ac05b1c5e133c43a4d5b87fe0fec269804100be017402d93671d963f6c6ad85f7205d21d6226805d00b601449b58e7b1c5e397c992819d0a8a17dc80c8e671b4601b46c644d3893a009c00c83c509620f1c43a8041018a02cc02d857909ee11e472d8cb9197a134c6664e5b87fe396a72bc05b0326067466b468d818602cc365868d056921d643a805f004e006472b4e7d80ba017c730826f04fa39a42f78e8890eb21d4688c137093933a66699324999f03040119183198f0cf40ac4875804e00641e2849d09624d5a42cc0270032206625683c48aeb15d46a9840720b915d620083f91aa1127642c80270046006424e850f0a1a0f1440c811d0ae921ae31886469033008c00c811d00be206466484071ced206620083f9198d1276992849c8aeb017c6678e8507f639f224ec8590082145402f8025103215342ba849d1d0e017c02d934f080e102484b8edb0966131448a45758a2a15342ba934f08020ff426183f9122a12cc6b64575804a15d41fd83ff21464e0c7e448598082145442c8875103221ac6748d110a8e15d2688cce90a2a0ff426185471a2133a602f851500b635dc6bc8ce30a5e13142a3893490d7017c02d8e7f10d63a342048edb209213146744e8d80be0094743d0b5080a3a1c84c4e7f80ba016c20083ff20123b946ad90569b1b0364104826f0f5e1d5c34a800300c5356e2678ce98412218a43ad3250082))))) (q (q (q (ReplayFast.packedGroup 6 0x1aec0888f350926495c2fb8f63080a3dba191c05f1bb6016c75380ed00ba3d0401d80c3018202cc01181611b92055c18a839b1ebe066c13d82db0e721b1439f8f35069e0dd415a8233048e0c8c7a3439b804603040ab8315018602cc02f838325b63d1c921832380ba017c7a081bd04ea01b402880270032489c37f80171e6a0ecc3678f6285b3010402f805b01523a9c076805d1e8211ac06080230dd209bc34a91f7236e1ce47af82d902c20c8c6ed8dc925b6055c7a38315255d0c8e020846b0152017c16c816100ba3d04374869d0e3209bc10480d90166006494b809285b3017c02d8ea701da01747a086e90d2e1ae401d8111092622fc1db8f6281530104235803b00be017402d846f05b20e6c19180a9031e06447668eb91db63b1c202840908e21ba41048ed31dba1a5434b865323621ae445f84930222004407881f31c9613dc4b0432388d6010406b803b00be017402d83e11ff23b6c82480ed0dd2082413786950dda46dc29687f1064642d440782de87c311ac02080d70076017c02e805b080a11c40db86e123e21aec03184d108321ba475c83e11fd9106602f805b207a3b1c1f0d25701da124c088439b99820e6c238846b0812101420c82d9103a010406b803b00be014401380190ab603b40c78485070606dc37086bb238604443fd849305aa0f14189909909f60f82242c81d083211ac1cd84050a3601042ad80ed05b200ec08680c300be12141ba86cd0926144408881890d6e48548db87391f5d1b36020846b05b20e6c202846f103a106428d855b01da12141ba818f01ae017c06180b300a2009c00c82b50ba217bc1e2885121024274336827b05b61114287868908e2206a28dc05f00ba009c00c8c690a363fb22adc05f00b6009c00c8c411da6146e99c8c76890b035c01d805f031e48840da82db0dc2420435d8faf0222124c92b439b852e0b64237846b0082017c02e805b00a241ac7fc8edb01da146c1cd837507064e24910439b80be1214794805d00be3fe406080230bde42e413e9183062a0e6a242c05b00be3b6c0a683150ab5106614b82d9103a11bc235804101ae043402f805d00b6014409c813b083212147fc8edb1e52146c0a683150ab60dd41c183ed2115156e01d805b00be3b6c02e8ff901ae030c06080b31f760ad412a92d504663894810808b2482497c845451b831e03b406b86cd2556470c39c87fb05722802242c4db101a11ac02080d7007601442028e2f0a5a13dc27d8791106220dc4258193088611f431881b70c8e1b8436e87eb23e2470c3d7878b00c613643fd81e909091066406846b0082035c0288419080a121428d8e2f0a5a1e440c984432439121602f805d18d212147f6451b8046017c13d851b25b617bc2f9451b80be320c840848590b231da20cc0230182055c18a805f00ba3fe41cd827b04ea422c96d90208737017c02e8ff901ae00ec00c80251f7607641198255048e389490b902085bf063c07680d70076014434a86970d3646dc3d786b90dc61fc408881b7092614b428d933e85b311bc235804101ae02cc02f805b003205840b4816305b23b6c7128f29031e024c11982df23b63eea16fc0230182055c18a805b00be3b6c02e8ff92092217c374820924fa1a5484591f725b64ab481042d9808205a40b0805f0166016c00c82d9012a36e216cc161008205a402f80b300ba006416c80951bf90b660c7804101da0584011846b080a2084204816302d2207406b803b00be01447e28c2b1c3a30a4713885918ee382442f86e904121fa493e86950d2e0b7c16c8e19236e4b6c3f88e0300e21c0434287af090a10642ad839a90bf017c011826f04f609d481c92db201920860b0805f01660064688481d88de11ac020805f01660064335881d0a9e2084449816102c6339c202885f1a2302546e44ce780be389449c8f28912711bc335881d0a9614542a7852d08d6010406b803b00be016c3c88ce71db6224c0c786ec99cf11ac020881d08de19ac2a7854b0a2a1e44410852d01ae00ec02f805b080a217c44980630d361b8c0db818f031a3a62449c3410686030c0598ce690bf017c01380191272334470e482188de19ac40e854b0a2a153c020810d0182008c03e81690f220cf48c1817e8f23136c27b84fb106220dc425847d0c6213543c89014903b11bc235804100760434660882110be01f40b4889302fe3444238805d00be3fe440e8d230412098c129904890bf11bc66088210082043402f885f02fe37247128e2f88e2210242fc66b0cca19a4235885f1a4611c443384d10d96095a691c05f1f752086235805f00ba24e44108e251bfa11c4691934d1c11348e02f866b0cca19a406180b30d960ad41298dee998301040869356904301040b48939112619a4235803b0182017c0118d1108e2348c0ab833b064a208466090209a47017402f8ff9018602cc012833d06860d0411490211a460ad48244d2382d2035c01d922c9a23063c06b80c30166304442086ed04660d04673c2b504c61342449c04100be016c7668edb1b7211c44494939818202cc011801902ee24e404948938cd2030c02f805b004a05a4420833d068608a44498ec1198308d4660446f88de063c02d805f03263b7c020810d1d1e4c92237c0c5016611bc23c4cdfa38603b43fd81e7002d330e95e86a0998319ac332805f04c6) (ReplayFast.packedGroup 6 0x92c12b804101da0174028814d05be111c1ca80171a56341c6a38d5f04de063c06e9290802f03b402e80510086005c67e8d011a0a09bc0cd873905b61a2435f92e10d0a33fc91c8cfa802f010c076805d00a2063c00b8d451a4a1ce416d827b0d7e1a2434280d31a6a32ac91c8d14802f063c02180ed018a02cc02e805101ba005c694837704e20e1492681b8802f03740c780ed00a209bc8ea868919be005c0f8853b10dd0b7e02e80511a1634bc6a58d63031e037413782db0d12113c2f68d84829b02a41f081e7024a092c12b804101da030c02e8051004a0c1c6858d2f1ad6352c0c783930086037413782df235a1a8c3428d3d1a3a121492a822919ea0c540b1814c890b08cc1268d8319650c961908e74860f02a41f081e7024a095c02080b30032111c18392e9049603b406280b300ba11e42a184f7064a34ac6a38d7104de133c683846f831e03743ab4325999e0c921e9c1d90af50c96086881502fe0edc418430787c2079c09280c5016611e42a284f7028a18a44918c0a854718ac31384fc8497092c06280b308f213dc36f8817076e302a125c07300da4c8465940c180de01b403880c30182008c01281e9194632a419282290686055a0f4c0b300324ba2092c1e701520f4c092806d00de0c1c49c8cf707ee33c2092c3d30152079c0f48257024a09bc61c80dd031e0104076805105be0a8c6b6824b0726010c342424b9a7e347c125826287a702a40f381e904ae04941378c3901ba063c02080ed00a20a8c6b6839300860f4c237838505be06d4342816102d234fc1838cad1a3d11be0128071102634fc8ac838a87a707a413780dd018600941bb8d6507a601c491f82311a7d0f4e6b680430726063c0f480ed00a20b7c35c86851a7e0f4c1db811085bf1afc16f9236854702a40f381e904ae04941378c3901ba063c02080ed016600641fb847105460dd41bb8d5f08de06dc0b08169012a0c1a151c26f01ba063c028802503721b84372838523861c64038806f0e720a8c69c8cf11abe08cc92a446f831e03b402886e1070a470c038806f0ff634e467883d785aa49821e9c02302c2058c96d8cf6872f03b43d786b726c10e1637086dd23861ebc16fc3d70245095e0f383e1198202a402085f71872194c16f85f50cca19ac1c28257197e121418342df8152079c2fb85ef072e113c0f485831872063c00c82df1ada037c1e9807100da34e496e8cae87a709f402886b285bf02a40f3804119820f842fb85ef072e113c0f485830ca630e407683f70726304c63b83d305be133c191911307d50b7e05483f703ce0f8426d8d890a7e0b7c9b6886687a70064038806d1a7e4b7465a42df808202a402882de872f362c1fb8d7285bf09f42c1844f0726010c66f87d30bbd07a602e849d1a55079e0f481e701520fec1f0805d05be33a479f42df83ce17dc0f383e119d207a405483fb008203b47a686e904de1a548db876706461ce47b48f5d0cea3dac227927683d3079c05483fb00820f8406280b300a207a416f847901ae03b401380190a5a150c27b8397078a063c07683d323861b840db81690bee381a1cbc52d031e035c059801907360e5c1e9c32320890e6e9b8839a83d3063c06b81e701520fec02083e101da0174992854309ee07a41e9832318de0e6c7fa43d38a5a035c0598019072f470c37091dd036d07a61f085430a5a063c02080ed0152017445f8dfb1fea05a4360832283cf02a41ff83fb00820f84660805d072e11bc0f381e91fe24d6c9a841e987f60ffc268805105be07a41a78f9e85bf063c06b80ed0dd20824137869523e246dc8d887f107b60f5c71f41e9831e035c1fd83ff09a203b4028935b069e4104374820904de1a548f8880f23aa46dc1eb87f083cf0fec1ff851b03ce4d6c71041e787fe0fec02e81e726b63fc20f3c16900da035c01d80510032009416f806303ce1afc35187030115079e0c780d7007603b43fd87f103d2079c1e983d72351146e28d83ff1be5146e1ff93510ca60fec1ff84d105be1ba47cf8c770bea0e1465f84858466330a16fc16900da063c06b80510d2a1a6c16f91b70dc609bc13d87fb268206d2237c3fb07fe017c9b1935b1e710e5e02080a919820f8423783fb00be009c00c839710324d8a1cbc3e110b20f846608653072e144427e439787c2330405483fb07fe194c646805d1fe2063c06b84db008202cc0288019012a388403681691082212c32687f50f5a14dc22684cf1b1a0e5c82085ef214d11be1ff83fb018a0304013802308de32ec287853f02b210947b290a51e46427c26784ff1ec111be27b83fb07fe134423784850a3622fc2ad932d1f69156e06180b318ee169c15a83430ab6043c41b83db1089156e48a83db124d121626884850a37410492b8f9e89a34dc46454485870a31da237c4f707fe0fec237805d04124d4492b8ff088df036401d80630d2a13dc1ff83fb00ba0144237935b101e218c7f88f6507ae09bc9ac446f917e0ffc1fd8fb488d71244312441982d2058c6e743e18082043474b43b38c36188c184439ba5620314059801908f24ba465d866c86470674267812285b3067409040a988d6010402f80a91eae0b647a783230736095479a439b816600648f0434f8bea1a32191c05f0076376c0688323069e1a94045823304c63cd21a7c32300be016c75380ed0076)) (q (ReplayFast.packedGroup 6 0x336666c86469ad701ec86c84b5096e0e7c08a80349ac71fb43cc8b4b219e2d0a6a5c4ef09ce2f226a2c017122123a600b88e89a7f005c4854d3da29e0c7a69cc631117d34d68678bd49a5f08444934d298b863a6a692c4dd17a119fe1b4867e9a4740142fc467f8c8219fa68ec65b22a934463c387b89a0f3bf428448198ffa30a48a588189a0b13842768b769a0313845e44cfd8572472446b4cfb860633de0d0810102b133c6984849a99d71f443f187ed228233a69c6864899cf467c24f4cdf8e360b3266ec5571851336e27284ef16c133669b987ec99a718ec1ef4cd188fe39948a68498999f043c4e34cbf997e0f7a641c47d19052d6e5a88b3b16be2d2c5ad8c111cca45248bc4cc3a2821e6a660c02103bd32fe308866c9977117c2fc4c7788fa31da65cc68d027d32be1568268995b0ae44114cab9e0232a68ab91fc9947155c31a86869943070c2bd4c8d821e48ba061c0c30069320e0878c778c62410a637c4e909ba2dda634c7890e4a235a620c1d70af530fe30582ce98731f8c8a088d6985701548e24c298cae424a608c4e909d62e4a416c0171059280600b88f692e32e642718b6692b3138c5ce495783920a24118493d8c7619ea49cc4e909d613745bc49278cae170c49349358cb63cc2493c5552125247e906864c921b18c476148bf89ca3b0a44ec1b30495224e1368f3290df143c78843b5832e0ed21f0c0db07c1219e330930690c7036c98e485f80da4bda42cc0e10549212e06b81b6908b06746dd435584ee0d52345c0db0d1521060cc9248906f170c4b8483181ca4ad201fc03f1b05087613b821c9017037c405480981ba2022403c447100d201602c8804900700e440143cd809e0f32410c1a502b107be07181ee903b170c969481b81b24b8240ac0e525d11fee19c912287eb06941fa425b8b22096a192c28b06491e462e692f28e07196c6e246a5834a1bea0f0c6a503c201b403985d10b9e076c6f841e183c21a9403680710ba2173c0ed8de483c3174433486670cc21c0c0a281e08e07007c010822b019610920f0c5d103c200cc3818425019608b20f0c5d10732173c352809d014e0294036822b03c2032c1468281084a0e946f98def1bee329c6f18de707fe160c10486828e071e44352806f00da00cc0e1842508be36f4195867c8dd3160c34146a58f22205435280e50cce152c07187030ba21704039806d00e2173c3fd902b204e3d2429988950dd2255a3fdc0b70e060e6411581c30ff5206630485088d4b17448f0804700e601c47c891e1008a011c00f8099073208ac145828102c201cc7ce8d1d1cb23e1c7d882090d4a3cda40ac815102f02e48f248158ba220548f047038b8201cc03680710e06173c4b382430e1a1dcc21c83b9121920560108422902708ac01984248f231704037807300da01c428a87910e06090c383914b0a0e25323c8c5150b8201b403886570cbe3ddc3c847fb8b9e17043fd480d88ca0a3406647fb80e601b40388f870ff621b437488528ff734741048f9c8f23170403780730ba2173c44c8ec90f9a1e7c283888e8e17045c25d47038ba22272380c073127a433c4a646ff8c3a0cba376c1c103fd1ba612190831d911b9616083008dbf180c32f468f8d1e433a367c36125f11b361a392f88d83172c92246bf8506081235dc02f003a077a357c6af0002003c63846b98382080a35bd19d00c91a9601d870a8d1b31d40a0468581ca0262341ce0b0d05156e0de90128a37012c08e44d18832378477b449d8a1a12da242c335048e44a2237cb67021e26ba1fac10923050f86204853508e50f361238579038607721cdc59526090e660e49058872f3e141048f9a870b0fd41b9434f8a1e0f32183c3410711096e30c86130c3e072c12bc283040107be12481258092024a062c5c90acd0306060891f09ca2452060c4eb09c224d2054c2b921d101462e490e48083160c985401787c2010400b80a9018a02cc02883b107f611e465c40518082016c00b80a900a2338400b805b26b63362028c05b07fe4c940f7935b1d65010600b8cc10152010412b80c107f604943348050824b096c02d9371187d01461fd854300b6014409281931db24d6c75a412580b63a949ad8e9c80a30fec01d854300b6017402881251d4a3a7c755839b0bee11346d98ea100da034416fc20904de463a0f4c69500c504961fd81250166016c00c92e919a636da092c0d70cca00ec2a2852d00b601740b481b718221b8411991f100c632fc131812504123ab2092c3fb00b6334c76240c184ae016c00b80a917fe0b7c09281e90182328402d801704ae02a42a18ceb1cae113466b8041007e034c0b4805b00ba336c02885f719ba09bc91b86a301163364119826285bf19a4958839884af02a400b8cd303df016c65c83fb07fe3b520a6c3f71b11009e23f8498802f0f8400b8027003233440a641e7a2de19320a6c041015233041f081e7002e4c840a68027003211c449a83db12b2169c1e3414d81da0174028802700320534036803f19d235fc6988d0d088e0e540c7816901a60f1424984f709f204441cb86b7236e1a040f787fa84974b1c29e414d99d205320f8c5430a5505366868cb5029a353442c9371069d05366bf844700e6017469880ed04de11bc2678d8919a639c200bd321002d04962a2866c802f02a41f081e7024a) (q (ReplayFast.packedGroup 6 0x30a42e8911f0bf20844123857b0b8a249a614c2e31b72358a493c9271852155c5fa4d638cae29fc56c8d2f8b8e39c265fc0e30bf12ca68678bd0934b171490749a38a221c2a4d0c399065d204619a8331051608aa347cf49264202a440891e5084600cc0108b2907be117c33e83470c5a1a3c288833d1ad632fc26d85c11c311a3e2088d2f134a268c34789a09a5f195c6b148118822058440891e50846032401881591b760f7c30e8d2f223d36ee211803102c247940648159073e0eac01980a9019620442e1865704560f7c30e862d066a19ac73e4b518fc6450425a84bb09b604349c68ec29023058420891e50846032422f8031075a0e7c0ac88110ba20cec6d883df0cfa32ec30e862d068e0a5c88f8485042215ec5a88cdd16a92ca62868dba9023108c018816123ca03240ac8033019602a4208822b07be39fc30e85c5066a19ac6dd86570fca1f2c3f187ef1b623ac459485d50b6e17f42ab881117112ca632f874d0cfa19dc1a3862d22b62ca47614eb19d1e2faa650d1410f6a0b44650856c9cfb3ac425a4e61809a0f1a6ddc4531fa132861d8810d09752d6e2728b9c85c7173c1e940a981520b8c5d291e508be19645ad8bb30b5a169c5dd8bb70c5e19243f691711cb219fc55a4b5b8b922d6c6698bba96b71f8c3f78e8f1b622eda171d1e519a60b8a599d1411cb11f86650822a8fbb173c8f2842308a6117c79083d28c1f0c2c37242e39e920b8a262c5d11e410b8e05487e1167a02a46f88a95057236c459c85570cae18cc599841123ca117c33e83471662120c3ee860f0d0e1e7c34887eb0a060b8c26286468fc337c40548b5b0b9e479422f83df0cfa18b41a38cbb052e1f846928ab696b702a46f891e508be0f7c33e862d068e195c5ad8d639a4a17049074d2599760a5c5a84b5b8cae2e9c2e28bb5156e2e7c2aa8dba96a345bc3244b4385820cda347c4e50d1d26e62418b9e935318bc90740a9882236c47a480a9135218a42e78e7f067640048f284230192117c1ef8cd3197600c41d6839f0cfa187431682970af60d1c12384851eba050c4dc8b5a93533d340548f491be2479421180cb0192114c22f83df006600c433e861d0c2218b41a389a904562d0c7ae854a968737c47a480a923ca0f7c30e86110c5a117c33e83471352399c2118033019608ac2088b430cd20cd40a18b5100a22fcc5eb8be909ba39f2028c6490fda1f44301805096a32f8432c8d24968737c47a480a923ca0f7c308862d08be19f41a38e611353479420885d1200232ec14b8b510a1e358c5af8b43190626a26b1c3790e8e1fbc32487e115bd2d4614b89b916be2d446b1864893730de43a287470f321fbc324881397e62f5c8678be881533d244098f4d015218a42e78e7f067640048f284230a1e03241ef8cbb00620eb41cf861d02b212142bd4837877620dc44dc89b0f7102a6409927923ca108c0658033137208ac0544f5d8cd6143c0ac83349e7f11fc74dc47d178902a61ef862d0c3a104405486670cd2151c19a84db0286171432b8e771e7d02a67ae8df11d3602a27aec33d0a1e32fa4dcd1e508460f7c308861d102600c4064927908221744800850f02b2447c10889271e2226e273fc5cf1cfd204e4098f4d99a64792409c8131e930d7479cd26d0cf9204e6f891e5084600c418984fd1e711bfe19c835d0cfa1bfc22f85e7102539f61de8cd09a4b3cfc73e8d249e7f1ffc3e8879f0fda39943238be29e7337c4064812f027d32862af8ca09e6f1c9486a4f35877a38e2799c4e907761262798c7b50e8d3c4626d854c9dff171c3ff4ef78c5e3b0a772c5c5076e13a476ec47f1c71331615c8cc49db332ec8f24ed78b921f42766d34924893b2e6d284cf1b5934a61088d289d930b0475f83570c7a0c341cc83009d8b0f6c2738ec499e3137c23e8cf09d8b191c3f987c10b0d3b062a9863719f93ae615c86370d0d31a6634922e96e313842768b709d6b3964569471d8e3a436a759c3990dc93ac626d8ec29d5718ec33b4ea59f023962750c2b91d3f3a7439082cc9d3b15543db85689d33175477f4e7f87a639fa24ad3490ad902a66d880a90b8a36c473a865713a23a644ea40a98b8a39dc32b89d11326155c31b82b90fc602a47619141092a0b3a74dc5c50cae197c3ff87250ee639d40878e9b011210e41db88d715493a6e46b8a3e9d33155c3f2863b0f963a5e33b85d50b6d3a3e31786489d1b011c04d4e8988fa126a743c3ab203539fe73084249cfb13842758bc687a700cc01083d29cc3032c05c8e609cef171473ac3bd1ce7155432b8c6a9ce346e432f4e6d86720b041ab83309ccf17242e68a7c9cc30ad465d43d3875a0e7c1e94e5b878a15ea72cc2b90599395e2e28e4b836647ea71fc3bd018938be2e28c389c43008404a4e198cae3b0a705c5c5123d381e1a3867c9bf7043c6fbc93319b132ee2298cba9be30da46f7c6410cf533762e28cdc937337c432b8def021e27544dc85c5121937be32b8def17a217146f9c47d22c934966928bee9be32fdc5e78c8313a537be32b89330b8a3b0a125c4710495379e1de912c9bcb0ef42e48e389bc30eac2124dcf8cae17143e846ff8dfe19ea6e2c5c30fa136ee15c848321d136e632b8db78aaa170c6d9d1070ad11c7615c871c9b17195c2aa85c31dfd36162f686769b072f6c6bfc4e51785) (ReplayFast.packedGroup 6 0x50c0c1526d8eca1ee292fc4dd1bcd495e15b8330a49b0ec42b652498aaa16e2920c4dd16e548fe32782430e1e1eea91cc6590cae29c2916c6590cae2f82913c28d22a148860f685889f03437c3cf8efe9e9b4544232893c9dbb11742954e759d0e109262bcefd0b6d061e19e8f4d153a480c3a3818718ae2b5c738865917c1315e0c38c57153a1d1c32b8e7524061ffc3b284711f022e8c76e8bbf0b560ec427190c717bd3e0632b84710ffe1dcc20b843707623b7432b8e71156139d69018e74892b3e04166418798ae2a749018747067a36e49108187244e180c30383b90929489e3f187b50772193c53841878cb21ff43f1914b0f6a11c41dc88a500fa193c52e8511022e29a40c392238286437a910d223212719645bf496f8a2a25bc49e4d25882e10da62bca9d2406315c6928b8b076e13a45948be09a4b315c90187470cae34943f191411cb22b1a73ace71154934965508b511549315e24983c324061d1c69292211cea0ef462b84e9212629c262bc7472446076c62b52218e8e480c6928db91695349632c9221077a3494911ce711551488623f86590ffe1dcc1de841721da2ca429784369a53105c1de802719a21e140a187cb1a520cd25b2c3bd16c9485e2419020a407171473351f787524afa77fc6571dfd47760648478a38b175428a8eaaa377032c146834ca373175499b519f828644a28ced14b0a0945861db847109d24584013516f87b63e92849d09316fe1d143d484710a6e145449e8347209628b286dc02f006612423a3c3690e8d2a762d68a9ca0330d7480c50d7876e44ba74bc5151d2d3dde0e192d699b7145433d4cad8c3a19e254ed11315392a8623f841709d20edc2388499086e1dc43c24a9d9eee2a746568aa11f0e409c32f872518523e1c32f87251eee24e459483b71cb22aaa550c4eb19b63da484987ed21b613ac80d8aa10ffe0edc3c38499208b17fc7614cdb89d6336c32c84eb2126197c3f6872521ad336e38e9198995b429c66d904517ba2fcc65690ed0a2a36c266dd0d5214e197c392916f1cb2336a54ecf77233a459483d8a9d156739c455b4a9da2ca41ec3e887ed156613bc9018a9c95671f443f692cb22f2169c559519da2ca41ec5d78aaf0c66483a8ccc5cd0b8a29028b7c7ff0f0e4b2c55191cd158945962e685c514b945168759144a2ab0edc594514588fe1412894c47f21c1448e00f80330789183e75f83990c82183a889c33d21a336240aa90d0a1271e043e886590c0a195c8498498a1ab196432b8bdaa1a30da46f892f92177179429550a98bfe38e2300cf430e4a18041664f698b8a3da2853c5c50b9a29da852c5c51759427e30382cca1270edc5bf46ad8d5a0b3283dc6590cae2e92656d02715a62fc48228cad17e5416615c863305c1412e14e8378a08b2f7423f8bae99b72abc2768aa296cb11f471c493996ca24e466d904496e30b1c1974b6596ca2dc48254b65972e2ebc2738b64a0af01dc0158810a0972e1c26f8bcaa08b2e7c2718b6c9e9b18ec1ae8fb122a2119429580bb1e99410e8f2903988ba117c755502f80ee01e419942c98c1a0ae481242c7858e0b2401a501986660cc403c861d203140ae1ae8388a0530cf489a50278cb2195c5f4502595962b0c56f90218a2e43b280dc6590cae2b227a1c7f71e85180630386011d853d360d28f4ca0330d7480bd145066640561468678a02718c43198aba9feb0b041b4864113420c227e8c0cb0a553f2e19790d10c493f160889199036d3ec61ae867a9f5f195c5628f918ffa452c8704edd8a223b727c3c5c50b9a2a0a7bbc5111ed70cf48e54f698b9a29c27b0c2b705993d760a183308c1f0d5c3074f4d818e06ac8a24f49868e1d1a790c633117d204e88181d88e8f18f4160833d1025090619e87090e8e0de41a3832f0312084403e82409dbb13e47584eaf8fc61f948a083ef05a2090c03e8eae9d67050c6c4c2c106d20cc26b5c2c106d20cba692c4e91653196476e49278fa21d141be4813865e0e64594468f9d7e0d5c75944d5873e108a1d6c4d50f1e1e6a1d5c601269102a6054892723ca1a3c1d683ab19a6204a65dc79f0b921ffa409c41117ee2fa42e4865910250eae1d691e508be114c1d584c50ba2108c01080330d1e191433f83df0cfa18b41a38d2503be0c4c3248cbb18a6483265dc5c916ad0eb61d5842323ca0eb405443d3a14a42dc1fd8d88875b0e7c2e883ad0af603241ef8cbb0c3a091c1e943ab88461a3c17183ab1cce47946698df10dff2fa45a88ade87571bfc1d54cd99cce2f6c5688b518cb239c21d5c68f08460b8c733803323ca032c115839f075600c422f80c901522d440ac83df0cfa18743168347066a19a43358d25096a2d2c26d86591d852d467338423073e0eac0108033264214446b584bb09b604345a885fb19b1204e3fe914b10253ac608b84bc9cfb17448004e198daa1b6c8a0865f0c0e0b3a6ddcdb52489358e27284ef16ed1a3e7a6868e9943120c2814b29861e1b92347c0a90d1e249e28692791fa10f4e018862b0b9e0f4c88f90010a220562347c42323ca37c41ef861d1b621a3c1d58033015218ac20889270a220cf433685c10ba2173c40881430cae1f8c3fe914122962ca42aa8c290a1218346504c299cb22b2a594cbe316522fba493c42323ca0e7c1d6803108be114c064841102b2)))) (q (q (ReplayFast.packedGroup 6 0x3b5467083ff1da517ae35689a1030e143c315833d0cda29042f5861b1f8517ae0c3850f0cf217ac2a74a41867a2904194913494830db41b581870a1e18ac19e866d20ae29042a4854f25623aa2520c1870a1e3ac24d0c18709ee1ab245fc47508ee4b423a3c5550b6d1ab645f86ad056e2f1c3a348bf917e1d1a3fdc51512411ab63a389a10ff61ab4956871d14811ab64d0833d1a52155432b92ad0d591fee4d087470ff61c7455a49a196ca061c19e90570a1e3fd4320836920ca37c454e8a4313411fee3a392910aaa1fea43ec36925f11d1e3a38e370582409c614887d17d22b7c1de8d8290fb155443e83bd1a5d21f65e2847d10f930a68138b9f17762adc5d38483185138de0c3833d0a1e13ec30b89b89b0739646add309004d34be7a4802699b346743fe4cc589f645ea614c55504b12d9619e836d02aa0cc2521cea914852a761b585e70cf1290e09a854e90fb2b2c94b8c288e8f21f43a382c90cb2480c19e8a430aaa1f8c69482c90cb22e7c3ea8a631d662ada521cf3517751d1e3a386592406197c3928db9148611fc79a4a439cb22ad251bc5150c1d21f6901887d204e2e9c5b28bc490fb0cf431381870a1e21f44dcc1450a9d21f627d81868c1f143c7f78676859311fc4dc424186d6405419741878482061c54e8bed14ea0b248898acc8593195c69741878482061c54e82c917ee183c2728bce8c1f2a7412082c9179e2a740c3824105922fdc318922d1cce3b0a164d1130b8a2a7412082c90cae183c51f8f2114c9183e1648a9d048221f428886570cbe1c943078d39157a4b4c15c84db059e043425b902908f6050c531460f977e139496942c9953a09040c38a7f0b8e195c19e90eb153a09040c38bd105922a74120818714fe171c32b861d0ffa452c5f1896d21be28dc0a19016859309040c38a9d14fe2f8c19e86570b8e1ff48a58a3714862f42120c2410c4621f42888fc70482183c16482b7153a2f1e73391a71e850b260c3824114fa21f42888623204e0b2253bd13f071d24362e18e9e8e1716dc77e85068c1f0904311887d056e144416687210f6e20741d8870a848309044868a770b9621f454e860f19b1298e32b8f9087570eac2b4490d921a09042e18555178e40945314bc7921a15542e1887d0482183c80990e495771454876490d8482061c43e8bdd14f215542e186571796120c3078aba866b170c32b87e322821ed49394241978e090448684e5066a196443e8a690b9639c42e5860f15812f1e2e1890d09b60cd443e85110cb20cf408b9135096e050c23d8f9094873d7486f490d94860cd41208a9d0cb24ab45348e671219290e12088bf8b8618023fdcd5b0ad11ab652b8a3d14c211f4662433584823da419a8a71258e298219ac87d1ed20cd4307c511067a0da46b58ff50c82045c10889a1031204d403e84bd04861ab41d887090c162f1a19ac2411ed238dc19a9239117e298219ad2ad09ca360c5598ab885931f8c3da914105a60b34086860b249a12ea12cc2b9256909068898241030e0b240a182588593196453e87e316663e0212cc241067a0cd4108865910fa14440c38a7d0fc6450412c8e591485096619e82c91d5d0906120818714e629f419e87fb06ba183c1978acb05720962120c87d022e090277fc3690c82268271bc6310c662ae25e3c7b50ad909060c38be914e62d3453e8511145e0a7412087b5262d0966108832b07160a5c12c82cc94fb172c2e18a8290fb488c43e8a7d153a2ea453a8bed0b8e195c71b8bc694fb488c43e8a9d1dfe4af453e865714ca480c71b52bda4462a7443e8eff245a4af4965911315ad4b2e275920325954af62e392bca5a7195c2e392cb121a2af277fca5b17660cf477f879f17464b4c5588d890286437c5cc52d39766195c6978a5aa44721f40c38a9d067a2fbc53f8bb517ee195c2e3922321d740640a18be321d6437c5e85223953a061c53f8bf70b8e195c5f7833d0ffe1e7c5f192d31b12488c5e852d394fe2fdc5f1847f146e195c2e38ad90572208c29d8bf4a02f0cf480b4a3796b2171c32b834721de0a7451b52ad8b9618026adc7b71ab533163198cc49d6b08442ea85b895772b4c94b8eb490fb21f40c392d3255a444c96a86570b862aea96acbc915a2138438e4abb8fc638dc8a08e5915754ab60c38bf317964ab48898ad2a55b11f42aa85c30cae4ab2969cbad175e2e5c94892c78aaa409631890e490fb2a74901887d204a4af62758600a04b409443e5273903a125c1695025830e444c81387e3228230a423f8e59204921f60c3887d2522444c93952918b96170c52e52738c0213945ce8aad1567195c738487d867a2e7c52f8bbb0b96195c43e8d89156521f60a1887d174d3e0656f8a4315863e0456550c9a612127a7d7d19d0e351be63dd86f921913d26688881c9e5f3cbc21b4ec9a4e61ec20c3ca9d030e3ebc5f68a750cae171c7a48ec91ce22b327a4c187153a3ebc5f68a750b8e195c5a7929114620a747a490eea5233ebc0c38a9d14ea2fb42e38acd16a22f627d7c1871f5e29dc86a85cb0fc6450472c874715a1268616089a10dc922e615c88b89f5f4a440a18747030e170c32b87e322823964166860d1f5d4ad631c91c91cb14abe49e8f4d0a554ab63ea87e2a52f18e415c91c8a52340a40c387471cee170c7508aae8fab0ae431c87d4a513) (ReplayFast.packedGroup 6 0x5a40b18dbe8dd3113c3744eef8322037c35a4e55851a08c26ecc45507e51a4e86983490d25206632b88189b8f371c0b381631bb1371e6e381691ddd38f671e8da49c6b38d46cc4e439b56390c0b28e549c8f38ec0b28e4c9c7b393c0b28e3c9c6b38d40b28e46a6b716cc4874891912203329acc20504020bd40e553538d9604fa045c0390115048e07a8122a6a30d040c2534f83a208a28d2c27123494d362c88624a697131c2785349872a111c1f353478072019254fc6330c622a7a9a1c50d09ee05042a4813b096e0c2c0d48fd69dfb143477e533d803a4cf29a0c2bd06394cfe038806f1b814cf601883c69c6f00cc0188e3693971b3c03f4985932226140f689ca8393072414481fea67339441f38015801e0054887533784b64bbc2bd5331873e44020c0c5d103010eae148820480a301442fe83aaa65b03649a58066a64f0d7c1c6532586160e32929c33f24a5453e8a78504a64713fc78253218b922fda98fc17302b149ae029926aa63b072c101485580f201d412f8854a62f1674879530f807603bc0b180d7029e46b4032530b889a4c3a983c447072a0f92425c0ef031a053a298c5310326212a97bc10110414aa60ce92a8a593150c908525781ca114c924c09500421092917c4f921f51d7e3c0875ea39b1cb48ccd309245d45262e8911699b70d1c66d4fc380b604fa26bce591151121e076848709ad2b6e2888fc291fb23f456d8901229218b432086470fea1eb429b871d08e222a286fc14721bd452648084e51a8541062f7838a91fb240447e8d42a037043c46b48fd8a2e005c47e4d43802e23ea642c2bb063931c615e82e095b718ec6a24ad7898e3e2a4b0c51122711a1e32d82bb0d0d240600b890092570c2c99344d389a615ea060c0c1125613744b04ab58b463aba42cc27310b10d560cb8354951f145482047478b861d1a4cac5c3249100fe069803e926718f418788269047195c41145018cb21402344c0550d11230e0c88c8490c7101401e80648fe3218c1ff91110fe2004c0018c70855b01bc6a142a7855a0a9c06648c18c7619dc149893c892b125456f925712662aa48a4864d0fda1e044618ac11182435c8cc8ab5132a18ac0a248c38a1a2b248e68ab49183406c3e844959266230c460863b0bda16ac2d6867715b62b5c96485291d52172424a8a9d05762a3a92bc4fb24ae2b7a96fc3db20d945262738ac0932b19ac1a1833b0a922654547851515822b243188483028e19248a48504a4af24cc26d854309ee2ad497b8aa8a2db043c39649339582495c499854f09ee13ec5648ab515be2aa4241863122da192a8bcc04d078924ce287899515822b24241850d156a495c087849b12661e143bf87890f0e1edc3c587250fea0b3c3058aa922f2191c56f51798a1a2ad41db917915822b2424192571d5614548b580c515b616a456b52579582136c2a7850d25be2ad28bcd307158245e456f893d09f614542a78ac90cd614342878483156a2654087925709364b7e26f8aa8a4af1dfc3c4914b0e4a141439682cf0286495c5475179958245e42a7854d0a1a143c28a8ac9156a4b7c4ca848326161e043cc80270936141428181631eff109c7bf530b8c62192a8bccac109b613dc55a8aa908fa45b43f685e322f22b6a8b6c78122d94c1e33a854b0a9a143455484db09f62ad456f92f795820edc89787870fea45e46d88adaa5e745dc8a1d1430e59090633c828d04820ccc0838158893b13dc24e4feb8bca3faa974c52707bd4b961b28363019940ae19c902aa5c306cc29c52df956a13845604caf811e32ba96dc049009a05fa061c0bd018546b68d68696a5af11fc24f52d586921c7a969c2c523054b462af90e4a597099c13482a904614b1e08b84f70a9205fc1fa84b6a57b085c11f52b589ee1522958c21723fa16e677d85b8a55b0cf461452978b9a49ce32d931aa49b17343f150e58b9e439291cd19d0bf1092e2e6824aa22701ec8894f9383560cc26facfa11bea08d47c95223816202f415a51dd850208b28cec0cb2339469e05a91dca347031c8d1519d81720ad28bdc2e3084908be0e1822ea26b414c0bf4e9f816e032c74f50538346460a655c217195538a60178e28a0072f1420b8bd69b03400c6c0820920a5444e1cf8034a1d7108c2ae839f0af5439600f80331cb5416e50e81ed1755415e1578268a08311242d05035851608c210fc5b3043d40a630f857aa04b0a74517471f8e3e0b3280bc965143540566ac903504123f8a809c33d1852061a10ac21523513fd6180813506113f1e14782009f23133c6a14e9ba096492c8fe4d4d9a9a41041fd904885930b2474d8ba69f03286c51084e914653da650d847114653d763218eb10c493d6e01d80649e93173412249659a2e25947c14f4385760c6a79ac305020a1892790c4fd02813bf627b854e9d630b0c7584ed580924942769c1a9027d3ace189812b02753ac616280349d5f0a441004d8d80ae363229ec4710a793a7e23c85f8954317145504e73825a04ea733d05b206a0ddc7ad4e37859647a2357c0590d5d360e33a81a905fd34be28792b69a5303f407f86249a0b0aec15c8a8a99c328cc0f68bf090df0334047886e9853143c3364bc7811e09925cac343011e0ab41324a439a0a2dac2738b9c9483290427684e116dd29065ca84e716c526861dd8e728d5b)) (q (ReplayFast.packedGroup 6 0x49c41f48c0f1b4e14741c88dac8e0b09e438243df8c36378422e83de98c70bb46cf4c6180e232da62dc2d518b3366c628d2611b25313e0c581931b5a313622b81f0989307dc88591b1000207a2623c209193d310e64f881181c209f410483ff0dd10c961378057221e46440dd81bd1b2e08cc6cd832524aa40ec1938810826300040068130987b44846d34c3ba4fa36421c8c44118761f4c8e9839107cd30ee13984410bbd30966c98c1b831a36521c8c3912201303e1ca8da70726368c007827301c2110402c86b50efa303c9988dac98334bc46cd4c0f90163652604cd9f180f04d464f84011b55300e6ca818d24d2364a600c5830726113c1f54593a0aa32122c6c5930b192ffe825924b05992ff60668feb253e0f7a5fdcbfb1ade0ffc8514bfb87ee0fec6c346158cae1852401cc5f18aa10d461246a181ae06d230ac6590cb62c3a1e5d2cd1cf50c161828e8b085e36a2182c43504ab109c6d341cd8066073487283ca8253200c6018803055e04a416a93be8253200c1198c0917fe04a45fe86a117f609546024129855e200c6048bff0bee304c9df8c3b060a017409486110c2e199415882a90ba204dc18186150b3a4ef41008c01006610f495f46158c22185c60482af10064efc61d813706062ffc2fb8c13060a017409482b1181a1104600830510062fec2fb8c131876017461e81ab0c2a11742158c0e9803063c06f862b00ea09244338173180e0584600807101ea44dc34491c304f21b8460d81b7044214cc60c4c3d8cc6189c9e24c099876200c6044c3b8bee198c2a78c3b272a320261dc305100618a431382af06260bcc09d8e1b18092ad62318ab50b4600cc95f430590060c1461d8c09826a302261dc8030c4e18ac60a893900b6198c2a7854908ea06a430a4c37888214d41fe8472860b30dc40186630c4e18ac119830517fe2fec3508bfd026e30542fb854f127130de12a880318090c1640186110c2e0abc18293be986b03b43444c3380e238ca616d39b1935309e22887ae9843117c2124897888614bc35e4867808a0472401c2a9055e200c06b80d1188e485461048038bee225c401886704aa315462f8d0718b1219e9dd8c8b07fe3222401c897025218ac1198c2d1866219c6248c27100605840b4851b186d219e12388670c5218ac02783ca986718ac6238c55184a200c0b08169186a30c6026811c985b225c12a93bb18a9225e2fb82a9055e00f444b8c2d04aa317c20280650d3e30c42138c5a9863095462f877d101610846314c2d855e0aa42fb8897007a30ec6188c25080a091c43380650d3e1df44058c332202109c6164c3b825208cc61d840507f63244890842f192d30ee61d843518bd30ee315880302c205a428d84351875225e6238c4d242a10d461046158c52199415885d1200a4a1c03a9302825318a431382af052e1aec9e0812901f203ec30a831305aa30f4621913722221a6c62786290c56225c9dc46158c521aec62841298bee3acc30b86150252042c31381a518c2198c9e2c62b24b3152c27e4eb38c521aec9e08c61004600a48028eb3278a00c400e8c5f087a18a4313862b0792315420288630d3e1df492c84fca78b036c06b8c4c9d67189c315847509f9318675986290d763182759c2af1d651af606d86bc9d67136c31486bb0c4e3acc62853c389c22dca9e0c6290d7630129dfc627062630229ded2f125de099a433c0330042219a683c0491a0d4eee314862b078532266138c87224210ac64453b981b6218c62a52c584f24b129dbc01307c94ed60d2815aa76717341214a638b8a298a8bbc1b322ed22e631988b899d3043c6744ee7828e3c6a4b4c5c90b8a25a20b8c089021e05c2722c47d09c2126a721c21700f601d403c8077011238146e08417028e238a268c4d11c85377603a80791bb9339e2e48ce698af105c2e28c570a0538ce13b868890cb21947194dd39ba63b9c0b38e44a76306cc4934dd582ce375271ecdc91c79344e03a80790ba64ec2653cd13194e08d468a53b1867609929d7c0bd017601fc1b953ad80f201dc1b48b42a75705940db53a9805a006c1e353a7907601e403b93a6866701e403b833b06654e9e19c8332a51b20149468840a74b00cc01882caa747174495b53a18b8a195c24184170faa1f242db4ea18b863a82620c5d3078231029cfc267273b038c04a4c5987fe31629cdc3ff19254e6606c8064a72f493c1524c4f98be17dc62753958c4e18ac49c53938c6645cc72c53918b9201429c6c60b05994a3e9479306a713172c02853878aa631aa9c2c0db10c5491e08789b4a44311dc2a74d078c5218ac92348a58b9222922ddc70b082e16ec3048d068e17171420b870a863f0aec10b831ea41718dc9104fcba416082a3dec32d0d4a3f2a2c4c2b90c6e07b416685890f7a1c6a9c1c0fb1041430e047826888db18ac1a1846c8c97430c325537f9a3e10047dd51ef803e47ba9bdc1470fb53e4e0d28f9298e307b4638537780a64dda686c0d901ba0384686537780aa01646714cd7832a063466b4f5381b6035c7a9537580a6036413686b09c37070470d537386c20e329b8ceab19324542899c6310a2e44ca9b6c4f709793f16076818f1f894dae2878158a6cf199c3358264a6c3011c9284ec988fe15541de80c5082e3b228a3d12d08fa451a918c4832461434e28884ba9b7f) (q (ReplayFast.packedGroup 6 0x44046d341538062028450481b10202364c037827b032e12146cc80570206041438b9201247a167c39e86c3068e03ac0178c1d27ae366c33781bd062e0d5410e8625076a054c16e82d70aa2171c2804a098202364c01881030b3e1b0c1a380eb005e36b4212814f9b4e210418b814e8e2f1c5c6d6844d0ed74c146d24717a60a369488084471b4d167e05081b10202364c0cb84851b32015c0378105020609ec60e86b10e2e110421f8da51b4e167c8f947178062040c08280a10202364c0cb806f04f612146cc805703621ac401480230d561dac6d687171b524a646ca8d9d23a2327a3b5cc1d089a36942cf93048363008c01486ab019e4f9406684591b5102860808d93032e0d1c08180eb004600a401786ab1b5e282406793e5019a36a422a845708a636946d68da709fe02843b58807029f4f5c6cd40a1a7ca36a422b8dad08a6369c27f80a10d861e8c0a78521036236528cdc44f0896466a504cdaf0202364c0cb8347090a366402b8103005e4f5c6cd81bd141208741198e291b2d2826037827b23ae282491b53d784624c4c115448587d212129e5c3150461121601781fe84f709ec135802f03fe09ec2428daf04fe4f5a94ac3ff193d121613d826b005e4a521ccd31307320cda13dcd9904ea366c135802f0462008c13a8d9b04de367413d8da10062007401482c706560c842428d96a733067c60182ef1b414cee01983f0a0cf064c87241fd837600cc2be906705aa07f46cc827d03f2327c8d886950e2636a49f288631b46365c2bc91eea0cf00bc355812e983309f4267858320cd2ad6222844f089636a46d28da700f61fe22d1c2910b2e4f42009c19b00aa4f942d193990d2a47c43a991b70242002c009933b1b5e2ad46d284410fce386c2be8c18a7334f9460e88631b4647a403283ff1b4a16741f845a3833601549f28001000e000c0908d970d8e470c977875d0afa1f9c6d285a31b5e4cee222827f23a94bf66d081911b29499e01e8393089e0fe42be83e70eba1a7c2fb93991b39309e06b80648e7343e4227827900e2309c39c85831b3232de9778d968e7301c413c844f00b24f9435a875d0f5e1a541ff8738984f01649f286b50eba1ebc34a83ff0afa1ce693387e6843f09e410f46b7a32e156a355cc9f0d56309c6d493cb1b4a032420293de8d57309c6d486ab279632da355cc9f184e36a49f292fd1b321aac03780010016364c0d081a31b22368435b8738a6071a7c3be880a8d574bf46cc93e91b5e4cec9f48daf184e36a49f293e325fa36640c586ab04124c0a9f4cc271b524f949e58da525fa366402b818b019209f48ea91f110c64f7a9f3cc811b394f9606f8d94a7c715f49e58da501920fca9f0d2cd1b4d4f2e6138da925fa366402b818b279636440d381a1035236846c98dad1b2a09ec03780df193e0ffc87253cb984e36a422092fd1b32062c6ca80df27c2133c6d681ab034a36846c992b904f60b6c9e553e1984e36a46ca844101be1fc63f88c9e9b0f11346c38da4984f327c97e8d9900ae062c6138da1034606ac6ca8d931b5a035c03793e11b4a361c2fb92191b3a368c1378209007a463a6c3c4510892361a9f0cc271b42068c6c9806f035636b40d38d9125fa36640c5844d099e36348514c27a1464f846c88d9501ae06846c9806f035236b497e8d9904124bf46cc827b00ae062c2f688091b5e309c38853e1a5fa36649f0820921454f8697e8d9903164df406c90a2a7bf4b046d153dd83a208c29edc69500d14f6606e8d94a7af318c6d053d58b3a08029e9c0dd21454f469758d96a5fb4bf46ca53cf89864c2c29187a30eb12826227844b14114f362fb8da8a5fb4bf46cb53cb80de1a229e4c00f1b360fac2be92f0a5fb327c06b80c703824bf49758da50afa165c6d7844f18e64a746d153c78be236729e2c2d503fd07a688787af000a07a29e0c6751b594efe0d3812ea77309c413f8d9d1b5e039c22c9282a73730dc6ca533b84de4c0e2f78d9ca5db15f41448d9b050636741488daf00aa09ac93a92eca53f066c02a82db24fa47548f591f5002207e293ec00b001a4cea93dc28f18863662930c26b05060a146cc8da1037a0b6c833c1f92342419a39fc3770f5e1b74900873f05aa0bcc67291b31b220c546c986890d4203ac7455255831e06446c882fb1b41485629681b8a337369c8f98da4a217133c60750f983263652872c44321f1255e1958956a14717dc6ce504b9b2a02b402980cf1b56050417982ef1b32368413d81910f5e000435e503b87fe10046d485431b553ace18a8e8b82c2055a719c19104e21eba70dc07104ee4752056cd6f0159361e6d38daf0b2a47ca6b7c1351b3d32de21f8a09987a3692056c43d183a050417b82eb05de36840568da9088211146d28daf140b16548fb40ad9b2a36ac05680e71b3a327c0a0837705e60c2c1878d990412284450484e7140902b6096805b05aa36ac60e8c9f02820bcc17b82eb1b3202b46d283a90e2502b605080ad087a1004223844f1b4e36bc03d80cd051a0a1c6cd8d9d037a082464dc1f3233601a264bcd9f05e63662644d1e924f532062f78dae981f04bc6c847d381b6019a3b3c0e108e50e466218d99038203843b387750fa6474c3d2844f00b20ffc23983910afa4bc49758d9b051e4bb46d0819b1b22080c1f4c2f31b3d0e461ff844f0fce) (ReplayFast.packedGroup 6 0x1d5c264c03100e630846d34321814236440ce800d1b4a133c13d80eb27b236542648daf0eae00bc0388d9b06423952264d3d9014236440ce800d1b4a133c13d84858b06311c00a4321820a364c0068da50142364407583150656368416d92a90e76339212bc0a11b2209ec0ce800d1b4a133c0758756802b394400a83ea820b00346d280a11b2209ec03781051b3a4f6412b8dad089a3e4216ec5ed1b51095e12b8daf064a041416e8d9c820b095c6d781051b3202846c8819500de00346d2827b01d6008c01486ab050e06c419080cd01ce36a42208f910d1236b416d83258cea3682190c2571b5e02846c8819500de00346d2805504f610f422f846508b21ad46d38dad1b521d741ca84cf252a0f9216ec1051b3202846c88c9f1cbe365212bc1051b3202846c88195001a369413d8583089e095c1908d9d27b20b7464f82db099a3682190c257019600346d281051b32160c0508d910d560a041428d9b1b4206f493082db1832131c16e8dad1b564f940f88da884af00346d281051b32160c0508d9101d6008c01486ab04ae0c8406793e527b207cc0668da91b3a0b6c22b84531b42367c6d68da707064a049464321814236440828d99001a3694227819504f601bc02a92010f4a49da16ec00d064a369212bc00d1b4a113c0828d990b0602846c8819500de09ec07582d50d1207ce0068da501423644075802300521aac06793e5019a36a422b84531b5a21146d34105805e07cc08293d904ae3672082c1f305ba00bc082832085bb00346d2844f0b4636ba0f9c2dd0afa165c0f9800d1b4a36bc192c44f064302846c8806f032a03ac13d868883e700346d28daf089e02846c8819500de015413d8031005e0b540a78d9d27b207fc0e492010196366c3d284251b4e16cc2f0400d8142364411180a11b2207cc2648d991b3e0b6c6d08c9f090a0c842be82d500aa09ec018801d004600a43558c1d099a00346ce87f9070636a41b993e50c7e0b1c2c785950c4a36bc0848d9300de1aca006c27b27b21214190857d193e08246308d9b014236440f982db1b420b54192800d00de0dd4628400da7b20c94152800d27161c52266c285051636746cd93d904123182264c59d06411216018843d22290f560508d91004600a43558c9901ce368494182db1b310c8601883f083e707cc2308dad0142364421e819d08aa36a49f280eb04f6116c6d380730d1107ce018911480cf019c00281f28447063c6ca421da342156a0a7c283005e4f12082c2d504050286018814f1b5e04143b580a1029e36bc1438d9d0522366462382931b424f6413d8d9f193e301c03483d51b2904160a78daf020a040c60e858c829f0c8405081011b2601bc082810304f630740a78d9d050608741118485221a3692242cd9900ae113c91b8317a7ca4f32111c21d0142053c6ce82831b32015c0808d93064201bc13d919b05ba48da10ec1011b2602840a78d9d050a36841408d9b062e0a0c6cc81bd019609ec01891d7044616cc10e414f829e36640178103020a30746cf82f30406166c9a6414f988e00c40a78445089e36a43898da4829f015c9ec8321014204046c9806f020a040c13d803124021c648cb814f1b4220246ca414f81960a2c6cd81bd0082053c6d24321820230920a7cc1d219502860828103006230740a780a10641054e6d3857d23e502860508daf02a600a401186ab029e033406784851b3204046c9827b0b06113c60d8c09267102860a9802900461aac0a780cd019e02846d084851b32015c0808d9300de09ec0758031005e19d46d68199084a369c22492e30d62480438886c3232e210418a82311b3644ec16a837306ea44fc1528d9c82a7053c0828103006230740a98321a19636920a9c02900461aac0a780cd090a36640808d9304f600c40a98daf0b06311c6ce80e7193e36546d4818d0d1608720a9c029029e008c35580cd0142368460e81531b36040c082858d006200bc3388625046208ac2b18321056217442b9826882a700c40808103020a053c01480230d56033460e84851b32163438b80cf0142368402b8d9300de09ec07586751b5a066435886b50d861e8c3b6815304390d561778d9e82a7066460f839509fe210420e83190b6a16c42668524829f02846d084851b32040408180b905ba053c0a98c471b3a367c28c8383223e0ad20a9c2dd029e366c0808d9302a63694230845b08c636b46d38daf09fe16cc516415386aa36a42428d9905ba053c6cd81bd087a015c0808d9300de09ec0758c1f02a636bc232845f1b5a369c0cc84ff252a0e5435891d50d6a443c36191d30eda16042c28841260e107418c84c90b6243a20a9c1bd087a04046c9827b0082160c3788c610eba06640a98dad072a0ed622e8da686ab0b740a78d9b087a02e40508da1090a36640808d9304f600a422a835108ae36946d78dad0b06066463042dda7ca36a49e98d94829f02846d0814f1b3e0bbc601414f829e117401780a90461054e3f38c9e829f04046c9806f04f610f42428d9900ae1ac4361814f1b5e47548e980eb005e369c1188315108236b42308da50b060e5460483e6829f03ac017846508be36b46d393cb108102860808d93020603ac01783470142167c361815308ca117c0a78dac82a702840828103183a16340a942d7888e08762128da682a700c45048153032f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53a03dd0a31b52367400a805f0d56087c0f88445087e36bc6d3828700f603320f8cd9d190236740f881f31b3609d48518da927ca327c029825700e247548fa855b05aa087c00a805f001a1aac1038da700f60334142825b1b41081e6ce81f103e6366c13a90a31b524f9464f8053040e095e10f81f31b3606f46cf8d9d002a017c0f886ab01564bf41428383019a17bc15a807b1b5e08cc6d385b30e09087e0f98d9b04ea327c6cf90a31b524f946ce801503e2014c21e846108b6118c6d68da71b5e081c9cc819d1b21081e2d9807110e507ce64f8d9f1b2e428c6d493e51b3a005402f80530d564a1c0f983cd08c2116c23183831b4636b46d38daf1b2a3684202807304fa064487240158bee36a41038da7002a366c96683cd1b2d00566d281f1193e36a41038da724e21d6c8cb821f002a366413a855b04ae1a2c082c2d51806364200ac21f042236940f88c9f1b52081c6d392710eaa1da400a86ab00ba0a0c448810525063afc6d7807704f216cc4038d930d160524471421f840e369c6d28c9f1b520ffc00a86ab043e3664082928326b636ba10fc1f1193e49c43aa91d7037a09d434585ef1b5e4bf410f82852485096e16d8c0e84af110464f93e500a6367c1c18da125fa0b6c10ece1b23ea156a103c0150d5601ec6d28d97040e0abc131913e840f17bc6d78da9193e365c0f98d9b0e7236b422093e503e24cc46398da283e70a0499a40159b4a07c460e81f30cce19ac10e85ef0bee36bc6d482071b32096c9de82570b36169c1338da707be00543124267993e4f9493891d30eee109c6d183c3095a4e6c6d54207846610f464f8d97048e366c39c81bd040d095e0e4918b04cd08760f885ef1b5e17dc6d4919d04ae366410e8d9684af327c1ff843d04fa367c1c18d951b4206443458da708ba36b440592750ef5087692e92ee83e7307410e919d0bea07ca10ec5f5183a19b41298d96840f1c146d685b3076907ce3658d9e83e34f342f78daf03e236642c18da50afa47cc6d38427230e368a0f8c57d196d06c60e58200832f09cc8ea40679b4a3664137805927ca10f400686ab188636bc22f84651b4e36b40398395252a43e490087af23aa465c34a91d307ca442c16a8067193d053e99d93d4824f4afc1ce83a527c1004e6cf81271b3a0a0c13b807124aa035c16a805d0d560bcc0098d911b52053c6158c33257201dc95287f91d95053e07382830d5610f455a928300aa36ba093c27700e2495406b82d500ba014c00686ab1b3e365c39f81c1087a049c0d88065029e368c0278196836310f402e800d006e00f46d18197a2264c5c6d384471b49049e1bb8695024e1cdc18a8ce4829f0fec6c38da51b5a16740574127801a1aac34a869b0e6e1b8c8d986a11d16364a084cd9f00270b5417982ed05ea0ba46c880131b41041e6c8819b1875041614885971d2102861ce839a8047064c971400f9b2a327c011800f278d008e02a86ab00460a1c94c4055801a00ac00d802d00f6369c2238da50b2a4422007c05d001e3662011cd95193e367400785a31b3100561748d9e801f397c192400d806200346d2800f087a0b5a007cd95024e00546d784c9001e36b408380550142364413d80eb031e1d5a00ac00f1b5a049c0838055020a364c0068da50142364401180151b3a4a946d487f11b2900560068da5021236642c1800f1b5a049c08380550142364413d8c4704460052093c055021236640068da50142364413d8127029e36bc2c1929f1b420a141458d9d1b36311c93d88711b521bc43ae92e71802369c20f8da2824f032c02a81091b32003c6d6800d1b4a02846c880eb013e4f949ec8da91b3a0f541438281024e36bc6cd86c50b061ada0a7c055021236640508d9104f603ac149828d1b42366c0cd82db252501560078dad001a36940508d910d56131c6d5805527ca041c6d480cb03e101560508d910446053c0508d91021236640cb81b11b4200346d2800f1b5a015413d91d50d6a47c43a081f30cea177c6d741f383da0f6c0348c9e836302846c881091b320b6c0cbc0a11b2209ec075814f0d1104260078dad02120a246cd807104f60a0c6ce93d90142364402a828f1b42066c3d786dd01961aac6ca8377033648542954109820a364c0848031003a008c014802f183a07fc10085911eb9053e0078dad006201cc0cb4107804600a435580cf27ca033422b8da8801f00bc0d88d99001e0a3c9e281b11b32003c14780a11b2206740068da5099e04146c9827b01d6041c8f5807112ae366a083c02f020d003e0d88d99005e053c00793d91b3a0a0c083c1f30afa0802007cda1043a00346d280eb014236440a792a90d8e1d748e181b11b32067426781051b26041c02a827b005e47ac70d800f1b360fac144857d040e1904181421d801a369407580a11b22053c95486c70eba470c0d88d99033a133c02a827b043a47ac70d93c8843b04146c98109183a4f646ce828326b215f40f9414f836236640a78d9d27b20b540508d91033a00bc10192ed03fd06c61908d9d001a36940d88daf0b0608740508d91033a133c0828d9304f61aac12b8071013a49f46cd929f05aa36846cf838306560dca10ec00d1b4a02846c880eb05020a146cd8da105b6087495442578642367418b825683630c846ce80a11b2206740068da5099e09ec07582870362) (ReplayFast.packedGroup 6 0xe0018013019e001c6ce800b06ea4e5c0018013019e327c031801100020012005c003001a00546c8800b04460012008c01504463642002c0071b3a000c00a8d910026033c05c8c9f00a61ebc8ea918f1b1a1a548fa800500d207d41ed857d07e63692005c0151b22004c0678c9f00e201bc0518d9b1b260f5c37740078006003400a8d910026033c64f8d95031e1bbc6cf82d50706001c038806f18b1001e00a8d91002636540c780e71b52033c05c8c9f00a61ebc8c78695007a019c0344003801a00546c88013019e02e464f8053041236746cb8d9f01ce0e0c6d48d95031e002c3d791d50d2a474c431807b1b46001c001868903da1f9c008400b802a36446ca818f00e201bc62d800a80f7004c06780b9193e218c03280679b460ffc008d2c11b49003600a8d910026033c05c8c9f00a636840cd800d1b3a039c6d480671b320b6c0088d9680ab462c6cb400d801a327c03d820900aa365c0e08d9880f7004c0678c9f002a36446d0819b00ce4df46cc4067801a365c0e08013016e07fa02ac013016e327c10481ff1b3100366d080551b3200340398da700e2366c00980b9183a4bc46cf85910c860ba46f08624801b0b5400a8d910336004c0678c9f00a61ebc8ea86dd2386019c00a8d910336004c0678c9f00a600343558da901ce36546ce913706ee230c6c98eb30d41019e009846901d2042464f405585aa00546c88da10336004c06780b9193e014c9be82091b2e36740738da90023002c3d791d50d121a548fa80030022218c03281f91b460ffc2be90f31b49002e00980e71b5200546c880cf193e01c40058d9b02420f348888da30d36218a00ac00d0d5604bc64b8055002a36940098067020a03a2033c0551b3a09bc64f8209002a369400686ab025e02b400980cf18121a0a02ac00d0d5604bc02a83551b41015600a8da5001a1aac09780ad05aa01546cc80670b063202033c013019e327c6cb8d950322014c6398da3079a08746cd4055801a1aac1f4812e802b35bc00686ab025e02b416a8013019e02e464f8c1d002a36a40738d950282367417982ef05ee0bac6cc8da123ee082413781910afa312200ac00d0d5604bc00980b9183a00546d7814105ee0bac5024015993e36ac204800d0d5604bc00980cf017202cc0588c1d1b2a050429a82f705d6412c8fb83a90d2a07f401a803700c9004e0338da500aa004c23090f91b59004e0338da5193e00540098d990412015403d8d9103363684355805f2586366c13793d901561a5434e91b10e3221c4150857d0466365c8c292be80f701ec6d480671b4a00540098d9904de327c104800d0d5604bc16a80ab0d2a46c40fb857d024d02ae03d8da900ce369464f801500263664104810727bd015603d8da900aa019c6d28015002636641378c9f04124f640558da3007a1014935813100e6054a055c0671b4a0e740338da5222a019c6d2845b1b4e01cc1f8857d0155041e01e84050fa501ee2f680671b4a041c03d8da71b5e019c6d284550d56017c0a792fd2586366c2d980131b32015400a826f193e08242ed8870829f01ec6d380730156019c6d281078afa3762055c055002a004c6cc826f193e08249ec805303d101ee03381f080ab019c6d280551b5e112c61e4055815636b400a80131b3209bc9ec8c9f041201ec0838da100ce369402f8055044102ae00a80131b3209bc9ec8c9f041201ec0838da100ce369402f86ab088611442248da91b5e369c14991c680f70034355814e80cf00343558067015601ec0a7c0ad025d019e0098d9900ce36a40828c9f002a0824137814f27b21a0c2008dab189e36520a7c0131b32019c6d48105002a09bc64f820927b20034355807b025e0b5462441058b06041203dc0671b5201ec082c5ed1b5d01ee03d857d193e00540098d991b22019c6d4826f04124f6435586e9089e121400b8c61099e366c6d68457258614ea03dc015002636641378c9f04124f64029807b1b5e160c227894b03d101ee16e8067879e00540098d9904de327c10493d90d56204403383ff088236bc03d8d9b00f20a34066805b1b22088c407810480f7004c6cc8c9f002a08244088daf079e019c03d8da10526053c1118d9107a201dc6c981992781053e0098d9900e2110464f83ff002a09bc10493d9020b014c082407b802636640de80710882327c1ff801504de08249ec805300f604163d793da80f7327c1ff801500263664137820927b2326c0cd81048027005464f807b04d60a446d7814f1b5211140f98da51b2e0e44009857d0bbd07ce0a78da900f6032c98b859d1b4647cc12a41f1a24236920a7c14f224a36920a7c14f0027004c35c8d968027327c03d82891b360a3c6d080131b29053e03d82911b5e0a246cd8071051e3684135801503f607c46d3841f1b460e4c0a741f19b5e366c0388395029f15f422793d9193e014c6cb8d9f253a368c1fd926707ce36ac8e9813523aa066c6c8407b80ba00549ec8c9f00a61aac60e807b1b52471c6d38073029e369422383950bda365c6cf8daf25d646d437682f305d20bd4139857d0b2236846c88625033647548e983e7100a10041fd8dad1b56368c81d86531c59053e03d8da900ba1aac22a80cd005a1674636407b802a327c0a78da508824f442be85971b5e09cc6cb83910bbd00566ce801500f63664141814f8b3a)) (q (ReplayFast.packedGroup 6 0xfec7b7485d89f63f0a3aac34f23c112860c0915924a5017e2e9846c80bb060c40a817e804b17242b44019894200641878017004a169c4828db91215009600b8d4512123a3c3f6917123fa41944644019802e1d5448888a9002e006401288fb26521284329801710ba017c02e805b0b5624240f68f8515ae3ab2474c6590fc50f9627283e49047171c41144cd8b9213323aac755094120b60c981b689434d5c08684a11a8a016c4168a01027e136c6fb482d91d212846a28c0912024d5c00b805f00b604fc08b84db105a23ec0d983e51d46133c7ab4c0980b613dc09f491589ee47e247bc8f709da139c48a48f791f6138447b492398123e92250d0fb09b6016c2d684f90272043449184a11401248e967892311ed128625087850f6e005c69f881d1209303e6a3938f1a9d30262c18fac8e1f195c70540938f621eec8f3870f0e4a024a196c625065a4d3a603d2f10dc9300e7ca86531f41300628884bc97f718ac69484ab032929f68ec82e48e8f20748ef874690cb29f4432416797f6059c0b28e5297f7000c0b18dde956b16cc8194a7d9ba605a40b18dbc826301b40398dca820f041c0989182865f0cec1974a1380e201b40398e04914b0ef44524a09823212e2222c441088a10fc8594a05888a11ca40fc51b186215ea31ec30f0c7a207a4d0c6690b820da46b58eb50cf1266e02381de92af11dc2fc4935870a19f2461c3db1c7922c62e4893490e317848d688709127335c676818f19a904c60988336901b01e4406456b8aa615aa448c35d10e70ce419742359bfa3f5411a8fce90e300ec06b806290c701c40368e029097035c0688dda908b0d74005484194fa29fc2e38bf6902336ec8fe475f98ba353a205c4df225e1d7c205480f86860cec4ce82bb0cb627244df89db0b8a1ff4241914b246214546d88ca313b1202627184830a2e4caa403c5c513b50a26144837a900b4c2477c47f9a28645da3f8c8d722ae1c5a3f4c67b0f5a145497047e799b63c523e9c55724151dee03a825e8edb19ac22a91808ed7172413a47698062008408e42958d720a523aec1471f5e1cb23a1c7430dc11d6e8a793408eab19141894743a386048a39fd12b186108ee068823a8e7b4cbc77c416b821e38640b547398cb60d248fd47378cb6247a38bc34926811c467848eeb1e063a543f48cee8e0b2ea42e18bac8de30eec03d46ef9336043c57e46ed8c3a185c31193dc8dd3040c9df46c795962fa47508be28d8b145c35bc483075a48c208cc113023200d2069c18d01a51ace0c6930e8d57112c96246a981be30da350c5c725791a2e03893748bd70d04657458d8aca17aa28cc0c70b190bee309851883fb0bec0fe468981b23d4a341c0d1268d060615781808c97130c98545e182c6212a2edc30b264d16062e885808b6b01b499f415f8342057a2d8c0e51c3d09061b582408b47143c7f7459f858a3cd22cec5d12595166e2e78e5a8b2f18c476245918a1e4b1a2c7c5cb247d090e2e582428b1b0d8c8dd4585889e224a2c0c33f20ad15de19c9018832b012c3a140d381a64eaa091c1950245022e11a808a8ac301241cf83c68ab7068c9614381870219b2059c0b317f610041fe83f91ad902ce059855b080e100c6bb455ba12e10246b440b38166426215fc2bf20d5146630c862103e50a3e14782048a030e741e344cd877a13ac32544c9a4da2d02242c5d108d9118e31b8c7088bf178c36743e9868e494a1f2d20510d50f7e8ac8b9487af154c48c43d5868247fa1e8c6c11e6248921e6c933025d0ed628684f512660ea67eb8c75096d0e4e27b8ada8723051c66c43878a1e153a1aac47f1df21414192c10d25110c8631488b0863f0d1c6f743178aa61724181d10712310bd628692b485e718ac90942e98aa6161a059c0b32169041619f810482d7043c0b542df80da014c068936885bb0224871824485af158411842d184d2097c19d8e54852338a428d428d890610a42198503229a44b2144d16305c10a1e379820c84f7196c15e87de84eb1f9432f87b70e4a09d213bc5cb0f6645c413ad38d0ad1099e272886a84c7076c0ef85d12475096e23e8631207d095e0c781b684ab170c4d042238b2e0eaa10fc3a9222908761478ed0840f284c10383b7142d081e1de8a1283ff465433d41fd834e0a3c1b94185830a01140c141fb80a60b7a0fcc7e30c06159a0fbc0fb02b107d6022926283e70ea41f841f18b9a172453641e98b9a29ca0a7c14f05a505462e88150833706ac29d419786ba3d320a9c6310c5e2f040a985a7177d054e31880510b862f0a0a7cdb50ad504c6663832e824f0ce41c44109834a3b72083c2c125a50416157838681672fec2028d78815b171420b8f2f246102ae97492210199024e15d85c3063e085c121816705a101ee087932f0941019e11e8699059901562708de6802b039404940138cb24512008c6210c320c02007c0fb263d003606e819680170d041c5400781be1aa2002c3130ca604ea001c003000a3664137827d27cd001600180130162327c35580051b4209c49dc8d9d1b52042402a40038006003400980e9000e369c00581f0800f00546c8844b0892001a006c0030016369400980b9016e1aac0738ab51b5210fc6d78da7074a15da005c0151b221104227844d1b52001e6d7800f1b59000e00680031b320016631918d1b2d) (q (ReplayFast.packedGroup 6 0x18042d586931712060c6308aa683072b8454289f9148a060c5784693971201543008b2b15de294450b8c59053a1a4c10b8b8a971301543008c3b171107fe29581fe987718f461d4c5b8b923b3261dc5ab1876316c630c5c918c23a845c74c61857a3b3262dc11f15d22bac5788c3f890624aa61dca85154f2a9c2e4881097130154242860116562bbc4d785ab171230ec5c181b316e630fc62cc63d154930fe31a82bb06920a240f68a169877015424289af0c0213d431e8c3a8f7b0d7419c8641123a1b3c3de8ebe92c318ac4b04b8d882e120c0a38d3d0a1118060608481987e12045c680550c02047c3fe914b17022e1c5bc851724622e4a300c913023e143427b8c5116f22e04623810d0906190431f860098a3143427b849d0c36311a61fc481171a172461f8af4989f12140c34c479886311a240c0c10901312629d85ae81831724060448180a21202623ca9d0155310e29485488b230cf42c84c3f823e4c6a61ec8a9070d26563d887c51329120608f8481241d30ee02a850d15de2dcc5528b7d0a92120c1a481470eb714543ad4c3788de12da619c14721c130ae0d58fd106e5268632089a0984b3d9c7bf8f78983f03a455d4c199832307660e842b084e383a60ed05f086a384a60dd36f084e10d46594c199c2a41cc217906098130d849d78aba97fb14a433d448d8a2212dc25e848d078e01240c44bfba4a2153a2c8c1170a2213dc0c4854f1daa30021c9d3a5043d017628885910726045c27b8c010a9e152402483f500b90cd61ae83351f612dc633c861d1121015602a876b16cd2406318920e8df3038c04c41838d820a7437c405580aa060c3b5924117051dae08f876a830701540c18b71023e240423e8de496e32e0c5b9847d171640845be4017802e2fea406c0171019282600b8a08832b005c0ca4119802e04622adc0170ab502ae00b80aa96df005c8e34b69802e32225b1c01717f92d8600b900e9653005c9b84ad7802e2dc2153c017054d2aee00b92e494ef005c7f5460f802e183a45fc017117d28de00b8eb090df005c43749b9802e29da163c017058d26ae00b92c29353005c80245a3802e168a454c0171d51088600b8220914b005c64c44cd802e44fa066c017019900d600b803488df005c86c418380aa24e42668182866b42ec33c418380aa2aea060c5c51715015602a8335018211f423f8b6e81830ef4087849f0f0a1e243db8725187e38fa02ac335018201540c189ab08fa24cc2d589a9131d0cd606080550306047c23789330b562a945b98b890c7211f467e85571715060e313833d0a1e060c45284db1371060e00b850f0c762a7448384fb245214a40554055866a0154454818316f118065c88ec11555060e06088c908fa127c3bf878922961c9446b8aab1be214545c992311701015619a8183023e17243e887e30fda45043c18ce900aa26aa19ac18301820cf419a8f3f0c0122961a7858c8c031724464850f023e28dc71c810d09b631fc2a7807d08d2229219ac01701820cf497a850f066a185c3088b65153a02ac26d85c90c010cd61a7858d066a290a51bc11f1192339a435cdf11555060e56b8017171a241c060811f067a143c5b984e10c6237dc761886b021a17043f6818318521e043cc8b7d02aa184451b835492032ddc4808b6e95cf1a1465f8098899b0ef42e4811f0fc638e43c185ff1d86133256bcb8d16e611bc63b4abb823e2e345c18b8b0b8a34e45b94a01802e190433d83710c1d226e8228e38899b2e1c92f8b78818b0ef426685fd0bfe226c06249a9823e26c4495c55312230ae475c8cde91f708c472a828b0cf11d462e585c314a51d1e1a48e9a890318c45b94319802e4ba47548d22818303042408b6316ce2dac18c8abb082e1d1c7554481818212043a88e7716fd1d461de85c9120223ec2d58b8e8a07136c8b4448196fa11fc2408db10a2a43b45c5448196fa11fc5c48b8b0aae120455d8eaa8903105c2e2811f1d310c662418b608183047c0608b7d16c62e042e487e30f0601545b740c18182047c24085c906322dac5b684170ffe1e7c4888b691b62145428185ff241d0c6618c8db10a2a0ef42e48ec91726290c59447478baa362a18cc47f077a172408f892b082e1554764881d0e8e14543d887b70baa19dc8a587c50c5a44a42de83190ea124ae08f9387171d1d1e20b87469223047c4d444818182047c5b38b8d08fe2e2c2e2841714c643b428a8db1171218bc2ab848119b903065778af515d62b9c1de85c901822ca2480c3bd082e3b248e2874691fb0d1c18e48fb823e4e1a47bc10f103e000a464cb6d077a2e32454d24716d9217671f8d111bcd135e188902a823f195c84940c195d21384573405b89f6152200cc32b02b5005e00c80c106220064060805b10ba240408f851511fa005c8be893d06ba280447d88c926be473224dc3fb1fe10c1e2fd8605207d0b3e0a18f50818303046a24267867e0c82060c0c1122223dc00c801711f621ac3f6917104ce3f0c9ab8e31021a0c1c39688c906ae0b3c15c88a884cf21ac3f69171002e006418584d68183244402d89011a86030427e826714021fb423e878122ea126a488cd430c62244400c8c0926860c2c0868017270222a2488c019002e244449588a892232404272871c921717147c7490989ca44ca39dc10f18d10d4e39d8352920b) (ReplayFast.packedGroup 6 0x4ea60fcc1f071533360f681471e0d2f266a68ccd179115a61ed85689adf2e7c5dc83db16d923266ab88c89abb35745fb4c2b9d5630ac8a84d6d92f6213c47388a31c86254a001cdc71c8e000a6b3c1f50a9d35966c2854a83c7439c0f186789ac7056c0d181a50cf535868f4846a90eb21d4482d363080a24126afcb93082e2e023b6c76d07e5353e6af8d611a9d357e8408d5f0802421a65cced31971358620383f91ac1357658e821714fd35466818d511ea915a62a98587245615a252fcbbb14be2bfa1d7c623075d35669cf82609aaf0ee41db8bb49aab228c10b88e69aa30fec7ab4d4f9ace0fec8464d478cb2196c5884d458b9e15ea55ac3b7175120fe55a883e9a8715e42d74d3f87f63eea69ec0891e9134de5548a3a9a6734cc4adc95b07f610148454d33a10a357c1ff90809a5738f444083fb1b8e000c69581651c7534c69aa8e7b07f63a0a666c40507fe40f21e5d34519990c1618283cb1cf134ae72683fb1c9d312e28883c295a3173c2af857a92b735841fb8d649113256c62542ab8556349a356c6ad15a222246714a9f8a1a445a2bac575153d34a669683f91a55312e8368c4b1ab10aae7ee83ff1fc105366b8814d1af508ae1558383045621ca691d0f125760e2a68fcf8b1a4208247d04d119a423f241ff8fbc99f70f0c0594cef8af202ca676c26f0549339e7d283ff1f512e3e1b18b62956b2ad41048b8e956b402c55a903698df339c69942a581b20824152924f00c516665218bd71776137c5c9449b893631ba1c4cc7f0711087e2cc821e99d331741048ce79fe60fec7fd4247848e3dda672cd1b1a3e0fdc68c4c6f9a6234ac1fb8d2c8937126c20283ff1fd9126e24d8ff89793351c1fb8d48970b035c0dc4ad1880a0fec76d4ac9880e2a962008fb2857f0afc55293651aad256e4ad8d5707fa354a4adc40112b52b062679070875f18841d74aad815e4b647554aa9882e28ba54fca9f20c5297e10b8a5e954b3af41fb8d5092b325645bb8b6b09ba2e124acc95918de137c5e4495992b22eb254fcd5907f641b2379c6f3041d29a63f287b70776159c3048e3894bb0edc20547ab876e0f6c205453d89de14f43d590dc84ab09549c9849504aa4e4c5608aa915a211c44848ac885630ac404a859c84ab095432b85c5241e169c61f4255a72629742e28657241e247c5528631153e09545564a5d94ba13dc2e2850d0cae33ac0868a6909792af68fe8a8894d30ec455e4a5da726171432b90cd123d294e52e8a6921ae294a0fcc6490fda1fbc3d981f8893f182424f4cdf8ba247b266cc1ed17bd335e6ee89a92186033266acee30cf9134e335866909a52e3e6aa8d5d0b6634da060cb8f0181331e3e0858a997f0cf402e4cb7803a04ba08dc6bf075617e208ac11b022a2d82659c6bf040a0eac74f4c738a22472a604c20918e529262ab827a8563174405b82b10dda098244dc5cd076e226a502c5cd14911a4e185937286cf0d9c34944eb86ba3022062c4eb01891ba60708a048117034404541cd8382073200cc1a3003104c6037813085f30be437443918cb60e42657c6571eb1328e029918e83f703640fd4241818e090264fc0dd1c65001e0c98006839b007c0e64c9b889a4f3a56bd02f15ad326648f830720f5325e30a891e991318948f484ab22f12af63f1920f0f6a17f431886330ace2af263fc13f18fe4efa640c45708b219da63fc14101f204fa63bc377223131ce137932c8217187c31086190216069e0d481a70cf52b56319862f15a92d6e2758b5a97db17145f64b67867e17445b3818098e338d46df8dd51dd1318e294867c987f18bc61f4c6188fe30ca62dc5cf0c5244e262cd29114b6171c5d94c3f8c6218cc55f4845855e211261dcb6704c130062e685c514a5226e44d8bfd8c0a12625c7c4e709da2e62552caa509da2ac25c6c36f0c82143459584f701552e2e32d865714912e261a18320860319041858300854f0a9c19f838a9417011c025818893ef25fc4fb8147141529362e685c514990dbe1b785e725f12e0e287913886ff02dc70f435f86fe19b2096c30b06be04b417f4b7d836614f25b3c55904c92cb62af8118965719041b88bfc964f1434315811709ee0174600854f067a39f476a8188964b175497c4b1ba5c2336c8ad41dd806600840ee42158cb60852578cd6317092bbe315862495c304ec177814094c7051c531428b85160b5a553c04702fd2a4e1b780cc933709844cd8264950b11d40664a51803a024489a4a45a4061f4250bc1ab019927e648e84650d9d26be160835719f639b216ec5cd05b9049e1ab8126931f0d848ff42158cae2c6a109c2130429249e23e810f2621241e23f90c90e5918062e4865e81834f0c5b3405580aa18048bf80c091570d747d88335034a494c2bb4751842e2e32060c60100aa18f40604693858206a40d283990611060e67b8308818303040c18751023e09d20c1c0c100aa060c3498c4f023e2cac5288a17135e2e0c5c5829d0366171c49346938c02015427c81830c761434623890711563a8448740c18c0201542d58183023e1744242833b05e603044fc898f164a2c9c3498a92931f0cec2d5811f131e291472587e5068e24f49578f931d3a0adc62d8b8e948b2a8c7508b84931f263c75089b293f32df45c18b8b242e2dca349cc3f1659060e02a86010c7a)))) (q (q (ReplayFast.packedGroup 6 0x16ba49dc8db055e1744262895708ea2aec62446338c660454028d20300a118ce08a86330b3a480c10a88f5a41e3cdc32f4633822a23d408a893b0c6628fc94b8a8c927704549018c9c91eb0d7429d920315aa48b490748e389060e4244dc5570f23120c62b46ef8c8a16ba327d2ff08c51676185812689df0cfc15791ae885b36d432742b59a2e0fec7d2425b87722ad2116c02f02b107f69d28e86822b169c12a842d04b619142e78115090a2e2496881fd0af6187c310855d1bba0d0c868859d012205e40be92a1006907f624292d117120d0c2e786410c52434447d859d04c202440be82391e4217bc17392f8827b447440641158b9e10b412d818709de31cc30a813d0af6134c08a810d0f2233aa09ec4ef078210b412d818704aa18541b7822d1bb6173c31481fd09b6374c56d861f0c46226c09e41fd89de096c08b83bf078210b40c382550c8218541b7822d1bb6173c314864d0fda1cbc3778a37027a187c2af8b6115b608049508ff502860d1c48f8c85140904f608b836f0c82366c31284a31ce60ad46f781fd05da04f2377c7911b9513be216825b030e191449c864d09de191449c85c5192d16462c8805c885b10b4593825a885b096c31485cf255a09543208b2b0c2a4b441b7850f1712376c216857b0402359431086ef09b6369444d80aa8ddf185432687ed0dde365432092e906de2cac06680ab1fea0d1c33a81e7052e255a377ca4d0fa113be3f687810c2a294c2e6920c885b096c28786290b9e4ab412a8641165618541b78b89076244ac8c192db078a00b405584db0c9a1fb43c08da70fa10df632c86571afe435212dc25b085a0df412a88e30dde18543fe920f229617fc318862f09de26ec6198bc084b70954595825b0a1a10b426d837d0c820dbc05593ad0e06226e90788498c6218bc49d442d84aa10b4471837d192d10b612a825b06fa2e349d68c9686fb0df4216853d8b8a1bba216c37d04b610b45c68254885b171449f84e7121d106681491f886fb095412d837d11c60dbc32687f70e9a1fd43d685c10c82376c2e685c51136106429e873715a215ec11882010aba04648758d63138e134c0048261085a10a42fb8f651cf6058c791473787820efc25187368a7b257c47a890f0a7a212239bc6410c5228dc2b886248833376c1be85c504b617044e3898b08321cda4c5c95f11ea06cc79d441984b6095432085c106de0df44718ddb0c9a1fd43d687f70e9a173444d898b0cd643ac20c83bf078217144e38d63146e266430f84ab1ce628224e3c9cd138e26cc6d689bc94130df412a864104b618a45048d9b05da4be46f7911d14ed28266ed82550c8219343fa87ad0fee1d341be85cd1136093c26849998c52189459684b693170f0431491cb1ab2129c9ee489b949a226c4c548e38c820da4218cdf125f20d9c85d437d86fa096a20cd075086210a470b85b120f10df66ed825509ee2e3403c8075275a1e4412f82970b8a01d403b864d0fee1d3447188f51092329420c837c91372c6c85347378af62b4430f855d14111bbe6a58af089df2c042778ae88aa3190419d8369180e35aa183c3070fda191c2fd90a8860f1e045fe425b84b6095444d92d106de08046fb86ef060e15445cd46ef8cb6195c57e45518b8a290a183c25511364b441b782011bee15445cd865b0cae1bbc183455184b619343f68de70fe61d8c12a889b25a20dbc1008df7046219042e990eb1ac617142a8842d001115462e28bb7001210a48638b6a84b7095444d92d106de08046fb825b09c215445cd865b0cae2c1a2a8c4e11b7a154438d872522961fdc324862f02a62f4c63089ba8aa317148b689bc84b7095444d92d106de08046fb825b0aa218c432387ed0f02391448f865b0cae1bba2a8c7371331096e12a889b25a20dbc1008df70ba6096c32687ed0fd61e046f2863108fa44b41d8857b0aa21a1a6fbc64105820da40c14de79b9e2e726f2c5c51bf626f26dec5c5160d333e23e868684b7266412d8c998b8a1bba4cccdfb13312e6e90786310c5e26ec6de8b9a9137191444d8da50b32195c90786310c5e2dd42768b9a9137226c64c891f0cb2195c667907a91374594600864d1bf61fb44c58781113537861ed8ddf872e346a08ac61f022a434a17fcebf1cda4bc417f4ddb84aa1b3c1b085ef264937568c384d508cd374e85384ef18010bfe67b82fe9b971c0c48f4dc7868231ca28cc519045936fe1ae9252931717144c54dbd821e33aa6d7c10f2192406a6d6c471121136ae8b88e58993b19243f69171059a181c9074c958aae472260bc11f182e32541ff8c9c9b5319ac134453d836614f25fecbfd0fa1060e0c1931286ff0dfc1184da78b9a459401385c514e1369660084ed22c9368e2e48da2940b17145024da38b9a279a6d0c4171dcd367e2f680b29b3b0edc8a3485580ea347c6fa88549b2317bc6c84d9b8c4a074c2374a9386e22a4a6ccd26526cd0ad688e852b056a02fc5b14d978d0a153a6cac791123d364e4c4808913d536462f680e914ed33568938cd49b1b2f8c20b8bf6932b26549bc46738ba219cc33a8318910f2d7c20b8b4c8637085c18d8887195d335e2e88cd69b1717149904d87a4b623ea260c4c105c935c66b88ac30c6a2b726b8c6370c722f52680cd01175913765eb8bf309ba2eea183c65b0cae0c1c57e4d4d825e) (ReplayFast.packedGroup 6 0xc941a393151bde35ac5f381430a2a08442dd43e980fa0c9415e8b5d12ea2c7c1a48add0bce17945958be717f22f54437848314c6276203ec325068e0af45ae807d163e0d2497c8adc864b123c5dc832500fa2c7c3c2877113b10c962478bb90b46276419283e90cea37c45fc8add021e195c71745a3864a0cec2e883e912ea1dec33a8b650b450c9658f865b0f120d0c2878b8917ea17243fe865f23ce1c941924789891e2ee44ec8b1f22da1fc438d448f8ba218ac2869001163e0d3c4ec8bd517ce051c2418c850e661e7c8708bf887d317441f487710f122ee4315850d20022c7c4ec87f10e361cb40868bd525b213dc24e8be708f6123c0a3815d190a3c6478e8733098637b23f8d1e7190a051c5f3478997221dc44ec8785163e043c5f3847f076e36bc96b8add0efe4c548a5919f17f11e16087849322da1c8c3c38bd5150a3a223b8c3430a1e472c2d743e98cfa14a42d785d107d217e403e8629069e27645fc8b1f17ce49e40ad8da087d304a4154807d163e0af45ae8975069e276411289a9165614a456e86770c362f9c0a387f1021a127432142258192149c49a407d8ba20af419d82f3177201f405c84750bf204a46148be713b211fc974852717f219040548643082e2b741898daf20e639bc1d88e81183901f64ba807d13520db4631407d8ba20cec1798bb912ea17e44ab846917220edc6988a4d0f0a1e243b88725087601f41328225019a39645958adc857b0af458f835d24a62aca15ecd551566352c4ec85d3067e0af45dc82f317e22f9c0a383e90e661e7c6bf43e987d2321215ecbe71aaa276468a8add20361c8c36c871b23ce043c15e814711f935fe86f8bd49aab2acc6a585d312c22ee419f862918522fc46a9cbe717222a845fc4d4b97ea35062e492729277195c5fc449f8f0e127a136c26d12752ace5408d1515ba17345598bf89a6317145fc4d158b3a2c7c2778a810b9a196c882859d23fa2c7a47ec8fd02de02249298a8099f7035c90e4ac1a0fe2b047674c5b98b616ba4cfccfb00a90c165918305133d3296600920c96f315e41e1492f932e043c55b484f803600a4427892f023a0c16087830496ef190412a4a1788ae285a529c48314a52dd60388e6285ff0d5c18582fe85170a2c69b4127861a049a53ec2b903da29f472c4b7383da269672c829d1f95262e8b8898a8ed7171c958464f8c6e0d1c3274105994a0412350cb770ed62dcc3508b75023e16b45bc862f134916e62dc872c9a230a7434c46a18b4e015234cc6a10d3247f2687c3690cf13406688937f08120ff468d4ceb9a2a3e6c2008fa0998334cc5e4837710e932be2e289b2994b494c1894c9d83ae075401a4c978b8a49ca16cc0ed05b1324e06b806898c3289c2718a3298af108479c4c498b06113c98c422380b201cc22391d4843b088c10e4051890a15940284c4397ce2b2c0f68a2e98830cec548833f0626203c1a18c41224237641f9918707e202e40648acb0042056c0a38095183a3c4a620cac315ba2aac1ed89f5067e0c4c7d282530d7240c47ee82091aa50e4e1c99114986747bc94e45958b2a4b62603c5ad00a90ca619492b297fb46dc3a984cf089a4edc1914bc3807a01949c280d71e892e6e86d910296cf350481183fb203908768a8821d1d552d6e7b38f7107f6343a594c5f116512cb688e9210963702dc8284651816619440f94881851e0eac8a841679102059c1ff8e3c95e3014c02c8d5295d302bc96c8676856b0ad47d14adb858a44f256acfdd089a3f9255acd5512f51eae4da87ab14a92a366ec83f325b248e23d5c29d05b9134623887aa8007000c71e83f702cf059c77a81671b9a39021e9c00309a20fe471e414d87a605341ff84052135157e2e9855f03aa15ea30fc61f188211ba3b2c7650ffd2a165c884df1771294e28b8c56839b173c99b81cd040129365c88bd521ae2ee2504c55718ad27362ab8cae8fcf080486d81b0838307043f346cd867636221f1d379042e1ec44ca91e70baa1b341f149af93b6043c5dd46439772043c4ec42ff85fe190c4d749c79a620f2a4b4ce87084522be4fc852b12390ba61dd82e889930ee426483d6906f137c457460588fa137c41b42e987b618d489691470f0a14543e082e90ced159e3028566915f11f431a88ae8c0b18144b487b893773ecc7da83ff19c91b9632086e483970b0c32081cb060126660738a8485d3175417449698f0e3cca3f3ceaf25de17e23bdc61718511b961b486e48c6701e43bd45fd96b63402272d269027112063198c9287cb00cc66043258e5a0c94642415384aa12041f2890102a5120624081152459054e1f28481022a2f3c32b87fd241e1f142fe815287cb0454145848104aa25a42e28b5713a62f3c5f68641036613943f383e492d3045424085c504aa2f3c4b489d319062e345d9498b821e0b4a240c5c9022a19140fc83b9090117fe32c86571785054e2ff864102a6105c74b90ec83f307e42fe85fb18d525ce32c831692bf33ac2fd8607240d24fe4ab85f908ea13aa18cc5d1063102ae62180aa854f02c4153448d86861232404c659101124ee06f90668f7b0abc5b3430186c20c02377c7bd1cd918ce1fd8c8e8313062407d9052851718cc27786450c66045449f8645022a24ec0c081c90b0236fc26280e5037e1bbc29d828b12e524ee49d893f8bc6)) (q (ReplayFast.packedGroup 6 0x48447f2417382a200040fb8e811fb61bb47f04151845207dc7ed824d1fc21bb4000817b02e60542126c229000209b4126817b02a305f40a892b6849b07dc1268fda865b06fc42d426d83ee3f6c0b9824d9bf2000421791a716362dbc7ef4229843e020c27e41f783ee087e0418fe321f624e20fbc08309fa07762d683c2827f16bc2fb87668107077409f81dd1fc6020c7f081f70812349a0fbc1dd1fc6020c7f081f71fba446c7f2852f022e44847ef8fe516f633dc99141f783ba3f8c0418fe107fa043435084c3098e12fc7f28eb7022e06a463a8f3d0a6a26b45bd86e50eba2bb20eec4b11fb6020c7f08001022e073e74086ec8107020c7ed92791fbe000408b8e81037310bc6fc4083800206fc7ee84b11fc612cc0268c65234e2c6c9088b6f1fca3f7c2618145102a37e46938401251e1a0a00bd2191fb9000632f8df91a4e038c7e9800f1fca3cf400b8fe10c86020c7e68001049a25949818c928107014c038826c8003197c6fc8d2700a6038c7e9800f1fca3cf40c980171fc214cc22180010c42187431180cf016e31940e78229065a0c9c7828fd900de0ddc8d2400f8002190c00b80cf1e7a06bc0078fdb1a4e2f0c34d86e303ba003c7ed8643002e349c5e1869f0efa1a6c37180011e7a06bc7f080cf010637e40718fd3223a14b437481b91fce0ddc38c40839e7a02d404141dd843e06da0e2c42b073e3f7a0d7c191031e3f6417c8eb6810705a40fb400f8d3a01240008f83038a4a12000c1af1fc6349c32f8df91e7a005c7f0853501c63f4c0298643019e02d40ee8fdd0882020c7f382730dd21af43ba800100761ebc72e818d001e3c12041c0171fc207747ee84410cbe37e40d78fe31a4e3cf40718fd30106190c1f08c27000215b438cc6751fb115b60298c9f0ad90f8600b8fe103ba3f7422081af1fc6349c79e869f0efa0f8232fc65f010507de0fb8e5c835f020c0d7869d9bf2197e00b8fe1086a3f6c1d2c42b26623f7a10fc52d223906be0ee80830c86033c693821f1fb606bc7c180650076197a0d7c0171fc2020c0ee8fdd043e3f6c2208643019e1a5434e869f0e321df42398f3d01c63f4c00b8fe10882016432180cf074a3f6433a8fe7035e3f7c2b08579022a16b480b41af84e6016471581af10b201543b3c57912c90e961a38377193e0e34475421f9a4e3f7432180cf007a019434a869f23e21df400b8fe11e7a038c7e9844100b2190c067842708e63f7c29681091e0a01bc0c68c9f001a3f6433a8fe683bb020c05c8c65043e02ba041c083002e3f847f285331e79020e00b8fe1010637e43bd80171fc202e421a92fb1fb5020e0418fdd102e3f947ef80731e7a038c7e98059002e3f8432181dd04da3f320eec0b71f06093477040839fca1dc40418fdf074a07746fc80e30ecd07767f281dd1a4d1d9e7e9827318423f9a0eec0171fc2110c32180cf0a3e190c3414083802e3f8422186430ece1ddc8f880831fa6038c050c1dd1bf1020e00b8fe104e63f9c05080828ecf190c00b8fe1085637e407187671fa51dc600b8fe11fca110c3b88df901c63f4c3c08d271e7a005c7f08643019e001e02987770eea47c4003800100c91e0632180170ece3f823bdc42b1fbd1dc600b8fe1007f10ac01f46438c8602e43b892c11fb51dc600b8fe1080a349a376c4351bf11a362138fde8c87005c15541f782c205940fb8f04802f005c2f68fe681cf2084782404f97fa04cc75b40179a4e03946fc8039019e005c321885b00ca190c7ee844f0d1a3f940738fd304e6349c02980e51bf201b479e80cf0d2a013c3d7818d1e09190e00b8fdb01ca190c6fc468d9e7a064c0728df91a4e11440738fd3002e3f6c029885f23e2077442d8643a24216ee2178fde83bb1a0c693404f8d2e1a8c34a80e71fa609cc693805301ca37e40368f3d019e013c64f87af1fb2063c75b92f702be058404581c786563f32027c44f08963f7401fd1211fbd005e0738fd304e6349c02980e51bf200e40368f3d019e319490c8fdd089e00fc7f18401184e1a5464f87af1fb206340c78f051d6e3e0c0a08101016a02c434682f905fa2da48f481c72206005c86d403fa4323f7422780e71fa609cc693805301ca37e40368f3d019e16ec91b86a30c86013c2bc83c703ba08cc01f865f9cba12c45bc464380da349c01c8965194516ee79e80b5032631347f245a38c763aac76886788adb1dd41f04499a246157a1f4c4df26b90c96192878d22d601ea192c78109322eec55b8a4915fd01ee5cf807b16110b764d5880d0cf10b1e16386ec857b09545af8adf06922c820b5c2bd16ba0c9458f83e913b20b742b68bb900fa2fc40d986431a6205ac0a186cd15ba24ec61c407d80fa0b722b6c325163e0b7419d8be70cb215b428682f3064217045ea8bf917ea23a43fe84830aaa1f143ea89a115b915b65f88be70cb22fe42e284170ffa452c69a448f8a1a4db216eca3915020fa44ec82bd16ba0a745f3865905b90fa61f48bf1064a2c7c6278d5317710fa65f3865907d22fd42e4865f0fc61c943da82cd0c1615b41dc8b9087d3143c1928f6b163d0c9664b8bf880fb01f456e8bf907d2174419d82f317720c941a3848f0cf618743088331069e050c4ec8be72252330c80d448f97aa17441f4833b05e62ee423e8bf90a2a43b45f3407d80fa2fe41f4833b0baa) (q (ReplayFast.packedGroup 6 0x20c40df8095102a30a2011c0451cba005c7ed8043001a001c7ef80231e0a03bc0b184ff009a0442011c0a10046022c75b852d0076001c7ef800d0892064c0398d2700a633ec0b08cf68117008c296803b008a397400b8fdb0086001c7ef800d0892064c039800101da3f14217875702c237e42678fdd1c421c4a011d1a7002e008c7ed80071fbe00040ac801d012a06e2011c07702c2005c0008d27065a008a026ccbd0bc100ee2fb85ed043d005e0228139009a001c7ef800d0892064c03980451cba319469380530076035c0458f050342486400b8fdd072a33dc0af833d01a6328c67d82230a2e474c1f5857d027e05142d68c4a81a701dc000826b019a11647f3827f04f2071c7ec4017802e349c0458f0501ae014c0038fdf001a11240c9807324323f7407883db01a648043d285ed0bbe3f9a078c08b1e0a034c0038fdf1a4e035c029800d0892064c03986b50f4e1492069c1a100ee000413580cd08b23f9c13980f48117349c06b80451cba014c02680071fbe0034224819300e613fc43885e10d864aac35886dd036a0a6c07a4017809a022c7828077002e06846938023800e3f7c00684490326011472e800100a600ec06b80650d2a1a6c3a9874f00461b8c13581b7019a116422a8fe71fba0e5498393490a2e176420e4017801a011472e8eb71a4e00ec06b80650d2a2ff400b408b801a001c7ef80451cba13fc3598d26809b011472e816102d216c46fc400d801a01140a0400d9fca022c00682ab1fca0004964400d9fca000496480451cba3f94693803b01ae019434a92ab236e47c402680071fbe022c7ee844700b201cc01f8df90092034c75b80ed031e04843d7800d034a06ac7828fd906961baa069cfe5009a00fc6fc804900ea1a840458fdd000e3f7c2238395008a3974693803b01ae019434a875307ce18d48f8805909b601cc0008c6518ce06a4006818d035e06447828fd9020249a411082fd1fce47a42bf803503761a0407880f324fe121a006c075000e3f7c223805900e600043d7826b001a03347e984651fce2dd496e8fcc8143035c693404d8002013422b84791fb6001c7ef8543012d01367ed80070099022e0038fdf000231147ed809708c2150c23c40079e7a02847ed808b1fc2037c8f2845b08ba3f747f280d307ee064c29981b702c2001a073c06f031a058c67d40d381423f6c37091f1270a349a050c0e701a637e2045c0a12242022a073c04900020254353839f078a017c2b040a1814210847f240a1882249e47f08d2701b60282069d279007d02867f18fdf008a3974693803b0142225c7f040a188a6349c97d8fe3008a397401d8fdb080e019434a87530c960282068c50d078502868908fdc807f3f8469384351fb600fc341869f08561df47ef80a126623f92050c80b1e7900fe7f0803f0555022e79e8d2708a6011472e800101ae022c34d86e3014205840b492491bf10286229800108f214b42a181b703263f92045c0d7008a397401d8065083e216a041c42b078a01246fc404f880a4e1406d851e809b1a347f04045808a01347ed80a101163f7422a911501163f74026804f008a020c1d391f90ed102860b98fe0812f109c7f0408b809a3f6c0278fe3008a020c29683f90116124c28684b501fe025c75b84c726961e4c8db8bfd0246039c7f24097810601340278fdb1fc60fe4022852d000233dc79e8f051a4e00f406b80650d361b8c0698150811700040228e811bf20f3c0278fe3010614b404b8eb7098e022c56a8f3d01424e0c78240a18e86034a04bc04f1fc601347ed83f9008a349c34186950ea6192c7f292f703ed022e022804f1fc601347ed83f9010614b426380970eb244443ca812309e63c140a980fb0a3501360458fdd009e3f8c6938401009e02847f08d27008a16c46fc808b1fba01347f186830d2a1a6c8db86e30f2a0344249811d01f203ec75b8f05098e048a068c04f1fc60114041852d269613c475b84c301f23f9441081328143022c7ee804f1fc6011400083fd01a21ddc8f88e81014104ce0e78f0481a3022c7ee804f1fc61aa479e408b811648647f0408b811600fc6fc404f809e034411b8fda81a3022c6fc80d10b7503d62fb8fd281a34484027408b80020114740404f809e3f840458fdb0962022c7ed80450002387c8bc81c51bf1013e022804f1fb612c439f404f81063cf42a18fe51a4e035c7ee83fb007a01940278694811705cc022cc650106022c6fc8001008a1d52045c08302c214b40bd8fdb1a4e3cf40458fe1049a034434183a50d363f94371882c811703d478281751e7a349c0bd8fdb0106143c0458fe3096208a2045c07701a20584296800124323f7420086830d2e1a6c35186e3036e14c40c88fe51fb2115c2ad88a51f9a022c7e940f59e7a349c0bd8fdb009a020c29680d30dc247c48e18683049a03d47f184011fba43d42d3850081eb020c258854322f23f94099839d1d6e3f7407a8322849b248462282aa8453472c1e1421f9fce09cc7e941f79e0a020c29684070d061a6c37181cf81a63cf20bdc435085e3f8493c8fde80d31bd43f140079a4e202c0c980df0eee1de400391f10dc61a0c0348b851bf20a6c7c191db1fa50036000800d04e23f9c1108fd882e700040e741519d0237e2041c1510002087c0fb80830ed204cc75b81730e263f7442d86a1099e) (ReplayFast.packedGroup 6 0x6840bd86290b9e2e0c29481af0bf224fc33c85430c3203bc40f8d4c82ff08bc0bf41af8a523642099c0bd03421454050817b266618a42e78b83020e16b42d3807d02e619b4057852906ea1a14746809b15ce365c44692330236007401b867509b6134c09782c90266048c4ad8bc909361ab413882a505b624bc1e541a182f61a4a083c255022a041c2878e8d0a8202f4293852906de03340748d910341041e0d782550b4e045405e85cf0c5214a4336815f06de19042a78ee125d6041c33a81a10bf1041e8c28e29020e2d0c7fa83450c4628dc0ca8aa6835f169c08a80bd0b9e18a46e1822f0a4e14a40bd8b831d1a05fc23b80e882ff29dc27580cd0d9e0a520b9c5cf0cd615041c580ff8cea17e206fc217131a29cc0a3870a817f2fa459089db150602240a38dd0817b02c403c8077017a02fc6f587bd0d9e15dc41d40bf8b5a169c00d802b017e488c0ec8172817f16b405e85a70a2a173c05f85f902e63e3468985790a8606ba05fc5a70a2a02fc19d81be817f18a405f834f005a169c95f8075003601e421085cf0cda0bcc87b8d590a7e0f14677884f0d4220bc64188f8817b02ec2d6802b0b4e02c400d80a1084214542e7862901fe19d40ec8333069e02f40da85f104a60bcc03a802d00360f14427817f01bd06d603a807926ce17b42a7417f909245ca06fc2cd23fa182c46688d30b2e237a05ec0bb0b5a00ac00d8515016203fc0ec8675066618a433780bd0b4e08042e784db0a7e19b40bf82550c9a1fb47fa91711ec102862d680df017a00ac2d382010baa01e403b81b501424eb41ae831304aa231c000897503da21e20dac0df036a17540e289cb2445071606f80bf036a169c0169115003601e428a85cf0c520d3c0df866d21ee356429f8cef121e325c46641bf84a604540bf41b581be169c00d802b0baa14542e786290bf216b42a18541028a05cc2bc81d91a2606be1a1802d017e445403a807702fe212432487ed22e20b4c8fe810d10560f4c466417f805a02fc88a807500ee25d44a989451226203c473848307b637243ae4173817a00ac100802d017e445408a8975128a21e46f0891281bf05fc2ea8173034216b42e781b50b4e01f421080af0a4e14a44d481bf0a9e037c2c18001266e046c14187370399037e2ea85cf0c5241ac7ab9069088a037c03981af255a477480882790b661aac4bb8be916421d0477786b502921f6a0d7c6f9035d06fe2d380af00fa143c28686f9037200042c1906b20d206be2158e1082ff06d40d785d502e606842d6831305aa173c2d38629015e06fc0d5828505de0bc418c8369246a03ac57a8b2f172629546888a1a81d7149c06680cf1dfa14b40e28161070e04dc0bf918301d644ac43a86ad031e048490f8256838b3bf41a2866d0a7e04ec39f80b2837f17540d785ad25f20c4a0dcc283039906de1ed84df1b3906d62fb8172835f05ec0b941a1834214a429389a8834304547358297084218a40bd82550c82169c2fb85791c52461437e86791a1e0d1c8298615034214fc8e5834502fe065425284908343153c05983870a1a300414890ef060905ee2938529099905ce2ea85cf0c5217e44ab85a708ea15040b98dc304ce05ec0d0811482f717542e789570bf211d40b985a70c5215046e1826702f60686117852902be13ac14a88a882f7173c2ea85f902e6150413385ad0c52370c2348529115205ec1b186790762401a0bdc51502f602b65908b09015a2c420bdcf8724e505ce2ea85cf0bf2150c2d6817302eb0c4c65c41738baa173c0af85f882d30f6c6748d7882bf14a41b788a882a30b8c880413380fa35c409183250105048e57a8b9314aa04762ab876a822343ac2338dd505f615ea07fc5a70baa29dc08a807d12f6254c44d894481f715742bd40f994aa26d40448b6d0b9e03bc47b40f5936a2bd49bd8b8081e704dc15f40839312020c6ef40f19af611246ba40ef803a00c4714859a81a705ac51383db143502866568336812f06cc78a864d068e1fa43fa408b83da0002041c9bf07b626d2026c5fd09b901160228097175101162b2804d0106011452c85ab17562eb4382890d26f2204430687b115ee452c3668df10286022a026c0971752013455740978b5a020a045d30d1741020e5d68657175e42949078631172d01367508bac808b2eb40268baf008a0aec4868ba90b4e2eac31789391f2d01160268bad0cae011459a8af706720d7429d8bab0aae020c4c78aae81072ebc0228b3506ba14ec5d5862f143a396482d8a7d11721c845cb87c10996162a026cbad008a2cd4119863b0b5a2ea47508aaf061a1a3c1f18af6808b173402680451ce22aba026c657175901165d6804515ee195c2e3804d0b5616b45d58ba90aae36ca026cbaf241e0da429d862f175501166888a1c807f16ac440403b880e10247cc90f51f3d008e5198b5317e629e46888b16802f081431f92a6801b4c149d291f6800f0cac81a40019e7a00040068193002e3f8401f80df0a6637e40118fdb1c3e05840db86e10076005c7f0803f1bf2008c7ed80011c3e01248f08343000e3f7c1ce8083078e1444190403b802e0aac8f880171fc2037c0228e5d1eb6349a011c0071fbe025c00bc0230076001c7ef80171fb6011472e8043001a064c2178df9009a3f74050822323e20edc0328d26809b000463287130042))))) (q (q (q (ReplayFast.packedGroup 6 0x17e40dc80df04fa09fc13c849b1fd23f3c2bc8571225607bc00c881f10c9037e0298073020d00462d685a700ca01f405f800f08d249e42fb80d901be014c0089047209a413c0398d5f1a6e040407792f11faa0e5c0f6827d0af240c48ea8c5d026a470c09b8ec705b239a2077d04f201a16cc077401181be014c2fb80d924f201942d385ad001e00447b68f731eea01cc69b810104e608249008f410f4a4bc43558f468023037c93c80650b4e16b40078011216234dc1048fbf1ffa41bc8c486b90616423c1bb88868023037c02985f701b249e423480bf0b5a01942d3852d02020044859827302563fdc1048a2110ee286c1db840b01ee1ac2095d2f1203e1a2c3718b8506ee3ee48c49088802314b469b820902563f047ff907123121ae41858011110d04ae039805304e6041e90086b10f4a1e8c29084170bb9037e2fb80d924f211a403280bf0b4e16b4007852d1a1235ec6be8d751a92040413980731abe03bc55485b31a764bc46ef8d2d0af2015c6b4921d02c2037a077cbbb076e102c80140d981b2342406e8d4880cb003c0778107025617b42fb813300ca036606c80d71e9d04ce099844908a242ca099d0b1089642fa032c629022a041c095814b0bee03bc02985a7001e14b403281411ee63ff48269189211e06441bb8c9f0dba2e12032c629022a041c095814b01de14b400785790bda17dc099803d00ca04047b98191031e41bc8478edf05de09520a5c06d00e601bc7118f2724ca4d840bc825c80cb07ec032827d209d04062e78629032606640cf819d1de23d7c753810120a64ab467b406580a61ebc0fd869500ca40c462e8137026a09547348ec705aa30d20a0c52d001e04542bc80ef020e04ac2f685f70266169c0a092eb06de1ae20a0c0531fee3d047ea8fff00e6064c1398cfb02c249942178dfc8267014c84a909b207a3d8c84e8073089203740c982731c5633ec36e8161170a49941bb8e1d2102417401c91b503f63fb2095c10701de014c08a8579001e173c2968921028204ac54785f90d124a8c0999095207a3fb47b18073041209bc0c982df232238741198e8c82671a24547803d0266052482490ad1ede082413780730326328a0a4d385080a147a099cff7084e3fe2095c107022a15e42d385ef048e4bbc09585f31fee3fe42138fec825704542bc81070266003c0a081930255050684d90b1084e42da099cf6d1ec6109c7b7412b801e041c2f7812b01de0454735884b048e284c02985790a5a1ebc3ba8133120a11cc7b7413381de014c2968107022a39ac1238a13001e17bc095884b0f5e1b745c282970a9a136c70381e68257111454790b6820f045400785cf1db2108c8f285ef0066008406580c9243602a41c28c5681df04542bc85cf1ad203bc93c8ed91aee39ac078c435196103be08a85791ad203bc2fb8e6b183503be6ba81150af235a46a480ef084e35da077c1151aea342406e80ef00e6003c0788d7b032615e46b4852d0bda15146be827301be058490e8d6504aa2bc417b937681bf499406f40ef801e15e46b4854d0a9211dc287855901bf10bc65840bf801e0bd205ec54b0bda359433e8641051d02b64ed84171391028615980e8810f19ec17c862480f7276c4df89c92742265a007c529001d00467ba83772121003e2d385ad010e02f405085cf0c52149c4d480ad0bf2179c53b866f0cea0a9c00780110cd6153c77e84db0676185405784210a2a18a43f38ff5056e188416280df022a15ec03e82c9101e0ec405f807b07b64cac6ef85571475037e2bc83af1939004631485cf0142021c2d685a70bf2003c33a866f0bce0d3c05780bd0a2a19b4179853f0fce0044075861501be1a840778309025603a40468b610c4a11ec0838631026617148768a411d8504ce5218b6b1bf626ca083c0bf00f903be31082c505d6207c09d40eb8582060a06fc5cf01be361c13240df8c5202346cf85790472448c15840bf972628245c040118a7e18a41a785cf0022167c40f8140801f19d428a825506260eac03e800f01be310c05f866d05e614fc1648e671412166205fc07d1ae219ac620854f03da136c51d8a2701a61ada056c0bd010e16b431485430a82057c8a48174810f16b405f8107017a028428a85cf0c52169c294807d01be03ac2f38a771152033c0438a2f14e62fa4688829d16224ab44e48d3d0e124504169810f1dfa2e9a043c5a700fa03bc2418f870b9e18a4504897912ee28ec541829d026632842828413082a05cc39083ef1a7a08fc12289db085610bc04392ad015a05240a5821282e7173c31482d323fa2c849568efd135d04ce2e786290f361e748a083ef23fa34f459092ad13b503be7c39003178a2f5c50485570c1a16dc77d82cc81d7041c2d3807d017e02f405084210a2a03ac8018bc517ae41dc5048313171a0b22075c5150142041c05f85a700fa037c07585570f2228bc5398d110b122c4443e8aca81d7169c05785150142041c05f807d01be14a405e85cf0c522e4c51d8a8307b60a748388fc1209e0c4c2bc8e6b0bee0b541b786410166343c09a80ea81bf2d7c5a6889b168902fe07780bf0bda3bf205fc0ef026602f40d08515014205ec99986290b9e2e0c08385ad1f0e169c03e93b502e614a429385f912ae02fc234854302fe155c1d4841902760ec408680ad01be16e2077c133017a) (ReplayFast.packedGroup 6 0x7e424b895e833f003c0cc419d8cae171447a419986fa14f447a4191832223d20c9c5c917d906462e285c9179d04f6320833b1b120da46b58df1034a04f433c418392ca0afc05f417f8c7607fa0bdcaad057d05d62e880b711820aa42f385f90a8248420b9c3b90b9215bc3dd8725059a182c3038c6a82bf47f402c40a9884202a2070cc5d181d035670680e101aa32d20a7c5cb0ad1052e2a98ea48293043c0a0c2d3029e127c391413389be0ba2095c1a90275041e08781068223201446b410789d22df41db915e820b01e416341018c562a7a07ccc3f1ae103de0d1832881e301e442a40ef8a5219ca06fc34319ad036e2e28d2481b3043c23f81470eba336c2c940d78bda2cb433b40bf980e28642e28a1b023e23d205ecce115a502ee05d92530b4e16b40b58ad30c6e28cc0f682b9068e0b846d587288177169c05f80bb0c5e494c1a380d7017a21145518a150c9e016206bc991130a4bfc82c40bf8c8a04149c9834706ba01649bd8ac4817b0abc19f91cb0a22002c022835d09da3e5c02c40bba7262b3a04fc5571215021635c86e70301020625683c280cb339c68b4061882e17140a392f30b261cb40c887210e361c8c3e5914b23ce1b6487085071e0205bc30484890916086410d8085010216dc22891a880b32bb44ff80bb162e027c05e8059162a18bc32387f30dee01941078061041607ac3f5878b0fda45c416682d30c16183431782d511b22c041ed916b017e165a032c0bb162e2bb44ff809f00b22c5431786470fe61f043f69171059a182c303806501762c5c576809f00b22c5431786470fe61d8c580891f07b6103c219840c80cb0824032858a817f1364228819d186901662d38058817b02ec58b809f0e3a2a2a05dc5ad00b1027e02c809f0b5a2c5a04fcaed09ce2c0203ec29d04ee1bca032c3db1601016602c8b1715da2c4c1dc85c900ca15bc3dc87870c7a2c04897804480cb2bb45898a8b077217244a08e5880b34e445894053817622bc41d404f9dae1fb200cce371cc10046238843b12060f5a007c00f003201940298115013e38a40ae8cd5009e02fc1488e8d0c2a01f42bc8011079e095402c8d2b1bf62daa04fc00f0032019430a807d00a6045405f81d504aa37bc02c8347206a013c6fd8afd26f62e9203ec05300320454007806500fa136c027854d038617b481a867c80fb1c3c00c40659be2095202cc053003204542bc80110b4e003c6f78641231219dc2f785ed0a9a136c02c8caf1dee26c202cc059079e14b45e48875057e053424d8d0d04de0bbc22681930d5a4874267883880a70064007850f16ee3592013cb9307b62f5a00cc5ad0b4e01f400880190422009c1ed8bd70b5a169c03e80110032084401383db001e014c06989bf128a143c4908c5b140202f493c85ed0bee0c4c41f405382c200442d685a700fa0064108802707b20f6c03880bf00b20f3c00785cf0a5a035c2f78053013e17b46b280650cd630ec13080cf0af221d40a68bc90936064c291826f2411019600785ad0b4e02fc00880d702c20f3c0328df11656297c55a8d91021e48cc44689c680cb01f41ed806481af01f41ed8677013f1904032cd6f05922b0c1db8dae809f16b400785cf09b615342a484770bda17dc33586770cfa30ec320893f062631fa013c5ad0b4e01f481380bf001e173c5c08b9316da155c01389b5021e013c26d854d0a9211dc2f685f70cd619dc61d86190d0a03e2027c47f1df21cf43bf8af51d7221aa013c5ad14362e4c2d385cf0c52013a00cc0bf0b5a169c03e8011001e173c314852d00322e045c98b6d1abe286c2ab85c508fe16f43e487cd0f061dcc3cf850907ba06640138c9b1df2043c4da804f8a1e4ab462d8b8915ea2cbc6888a54804f1714692802708d23c4200cc5ad0b4e01f400883db17ae16b42d3807d00220f6c80185c50b5a169c03e855700220f6c05f85bd0f921f343c1877300320edc5cf4019802202fc2d680190b4e01f41ed800f086e11a4490804f004e2e7a027cba72326272200cc3fd07f210da008c00f002200642fb89210b4e47cc1f8918700424e7460c85a70022003c00c85f707e2173c2ca83f3022200cc010921b019616b4189867f044900662ca85a70b9e37642fc4011801e004421e91e5026617b42d08a8f087e42da008c5ad0b4e019403e80bf001e00442f785ed01b2153400c80731abe34dc0278bc900a6053415f849b020204d409b820904de07b46718c351991014e2d392a325a23aba027c57922463abc6ef4019802217bc06c85cf1db217b42968d75215a052484a85791f71004605f85a7001e173c29680110a9617e40dc801901be014c027809f020242c485b84d50292426a029cff91fee036c0a484d51fd9013e06b804f0af213547dc404f8a5a014c7b7804f1ec5035e13e85f32166091c875405381ae014c29680ef029242b4875842323ca091c735803101923894431936b243a059479440ef8a5a4254875842323ca091c735803101923874431936b243a059478f40df8032173c00885f91aea35dc87584d51cd603c46b440198b9e00442fc800f124200646bb842b084e32c46b480e31c3d00662d680651abe00440078019029a15e47df4019802202fc2d680651abe037c00789210a5a040400c40dfa17210147e08579213900662d68d371abe018405685a70b9e)) (q (ReplayFast.packedGroup 6 0x1c035805d013a029c05180a5001e2264499887b0b560ae4429894b1cb207b431b85530e421c6c3db86f70f821c9c922856b041a162c172865d07f61abc265892a800f02a4036807100be019c0d98869000e1b5c1f7800f048621b2003c0a900de01b40038f7b10c1001e054800700de01b407b4067815201bc036816d0daa450402f812b1cb2215a02fc29d025602a4003806f00da01c411e87090e1a450436c8ebb1ef6019c16988bb00be22b2098c3ef0e924892095c06b0256076c02e807300da0c3c2d58fa71bd247cc2b082b500a904ae2d6805c80cf0ae40368071053a019a084c517219e120c31a83db09c60eb2035c007021201ac41e88431072145c24190ed108d01ae02e806b021203fc098894711e23aec0d986d50da61b648a091e70e9640b446a813d116a235c1bd810d068e13e449e812b255d04c607f810900ba01ac039813111e623bc867879b228218f472c88a68263042402e806b00de01cc0988937090614243cd91410c7a396445d413180de01cc75d81b30da61b648a5874b12de141a035c06b021203fc0aa813d02de043c098821b11a90556035810901fe05540b7c91b008a23b410c87971d750556037806d1ef604c436a88b52282406a098c06f00e601b410f406b8212001c0378073107a20cc732879b0f42450439a902d105204f4035410980ba189c003806f00e60784084850d09ea40042a4851502621e8428388d500be086a098c1e102120174313850d2002001c36d8735205a01bc03680f710510426037807302121b543699141229604c402e8007107a246c08788d7126622d2084c00700de01b4084883d1ef6246a084c05d000e01bc0398933021220cc4128e6516661e6a084c06f00e60424098ce650a12120c48b410980ba24cc3cd91412142396445640f782de017e086805e8153001c02e85ab00e601c44a58cdd108d01ae72c882480bf143477e84f7091e12742d8841f0a921a940984007800e0176037807300e225e42e2881912a1001e07f805d000e061c00386270c76017c81c80a901ee24f446081e300d607f4212406b86e201ac06682d500de01c42da8f0b01c60bbc176871081ef02a402f80070c76189c037807101ee04241878f0a821307f488040f78c76078a054c63b000e078c02f80a9021224f446081a3041e0dca02fc0070c7601bc039807100be078c786405f800e017c054c62702ee05e40f0866c80bf18ec039806d00e2078c702400780e601b4038805f000e02a407b8e05026224f44609053005e08c207bd0390152017c31381550b6a18ec49e80f71ce90556054800724de3aaa054c00700be01bc0368071015206940d581311b8249bc8a840a9800e017c76e863b0c4e04c48c192b307ea00bc312852b00da01cc0388e050196119423082d702ea252a003c05f00da01cc05480711c0a089c098800702aa4aba107c06d00e20c3c7004175985e08046ff405f82ea083c037807300e2017c109846d04a2410c786421380de01c4109822311622352111c06f00e6196465d8e64842701bc03888b1119d017e0ba806f00e6017c46e8949205a0784399846d0f3e3994492405f82ea083c02f84990c7601bc0398071208623ec7864175841e0c5431d808f068608cc04e80a300d601bc03980710ba24e8c0ba90431e1a3bcc1248f0f16c60db463b8f1a841f05e48df405d8a1e46fc27d805d03c234ba02ec06d00e20cf402e82230426233c46588d109be083c2d488dd0776163a111c06f00e6221443f902d0e661e7c732888e841f0cf446588d100de01b44a5876d07b6389c0bb8f2a81ff083c07f822189f606e207fc20f044607844bc820f21fe1f3411088a101fe0404496421f9cca1e5c7bd40ff81fe2134037806d1ef903fe4bc8225043e083c2878341045225ac87f87cf0e6a40b4472835b06b245242e882af0c2e22fc07f89208453003c1074225914225e410782210447003c4b5422180da01c487f90830485087e929821311ca083c0058297068201ac037807300da01c4450823d00ce1c1c30682b722960cc44398155050225444cc87fb0a15084e654902c841f084c107895100e6087c8678942843f084c107879b0f42450439a902d11ca167472c88c484374154816420f83720c4427c820f126223fc48d902b11aa40b4398878321ad083e18881b909f208643d08735205a40ac10c879b0f1e1e0c46788d1119611fc28b8f3307d2083c46e421980de01cc73290cf122d084e4b18947126e120c03780730a121e8439a902d09ae0162107c5a9129507fe1b282af0ba22e3a0fdc8790116231a0fcc313183107de3338d590cce0dfc96540439aa23d546818e491e96010c60441ef937633942028d3e83d728444c481b31465073e10092eb15a1073617688888393048c0b541c783921afc13041c594ee45420dfc42d1cb105261dd814883730c4487d40afa0da02bc83e41b5a16a43142c19008835f31bc694840708023fb20cfc19f217a42ac1fd8d8e833f067c84e84011ae5067e1fc84071af9066667a8f2d07fe3c9a0c8c00f03b503060cc80c10bfe003c0c840c184aa03040cc819f120203040cc85c105e632fc0a9800f03434c045c6419f8cb2195c4a78b8c81830304270907b033e1724480419f8182138483d819f1766171448040c1833e06846dc80c08343067c5e78b9d0b92) (q (ReplayFast.packedGroup 6 0x8842fc8b2d0cee186c25c84db044605ac07a809d07b6085c1138d0500b22fcc53c8751139d085e5888be9188629cc10b8fce813b26fc801809c844f0f6c28b8d7b209a33b47fe4225945e28ec51380d30d8a28ca111c615024508861c1813882cf003c2e789611e2e1b3c2d385ad003a03e46a2804700420fc40ae8615018e073c33c867d0c362cb425c85f909b60a5c06581239f2e281448f40cb82d608440b38c711c7a160c09140c7818e032c1b185e70699087e8fe87250fee017a10dcf610c4905d6274817514d1086647a82138bf6181c8f14211931a267434c89da80c33cac79283fb19f1001e0038060841b001c61a41ff800e31220f1c007243907860039200838f001c8de40c3818608020e2c52705b9065e9da867c82db003c09e413380de05aa052c5a702d5024e53585d30b4e003c0498b0921fa05ac052813d062601bc35c81c68127003c5e58a6b0b4e05ac5e280a501261fe45a241018b4e04cc0b54093821e2e7c0808a6b02da2f442d3816b0d4202940498b44820329ac2e88945001e2f445e285c9032e0404179850d168a43f40a38d1d021a2e3427b849d158611ec1a4875b0a91065e5e2800f17a229ac0b08b9f0592043c1de89071b5e2c2487e8ac306d235ac32080eb0a764bc20b6d2730b862f5a099d2f90baa2f5c0998bd10b8624344ca8811056e08441978b088267003c3208bc5027a2c2406c86a101262e7a052cbc5144e494c1a3836106ba2b0c584814708c63bb4642409f828e32ac9298a6a813b05845e2857d144e0d841b2835d051e2b0c0ad8ccd1611024e2e8846d137e2f2c2388bd7036619642e28e4b0fca45741a387cb0a2a22cc04f407d8abe40d2032c5cb04e900ee2b280a503b616ac01d8093014a488c59480a9155a019459486531a0100ee04e80a5007602a403e85cb248a1eec392856503b616ac0498aad1cb22a5c4f6813315710276281809c82670a741ed8f9a813b02a42d580a5007601f4556856503b6024c6018133013a3ef2099c0a50aca076c60180a90b5600ec03e8aad0126194c7d2809d87b6288c14e8b3e80fb00ec05280a90c7601f48b48653245e295c0998a6080fb02944f1856503b600ec2a980a90b56220451e8dab011618dc04e81ed0f7e194c2c584011f1500ee2d58093014a02a42b28b4914de076c515807d053a3e543298c03007633aa0a7c635029d02c62e58ea4812706e4049836522a217bc0f14093814a088445780b1038a3d343138093062217d41c085ab0c76065c0b684570aca076c0dc81ff12c207820ffc0a91ac61be42898213095e2192049c31101260e3a058c311056602e405889b901270d042d58221115e2204052809326f22f943608a7083fb06e40f1c6530719071627593a70389024e2b281db12ca40ac51689e31306024c4fe41a386ca494a0aac653057d02960fe81550aca189c05284fb1cfa16ac2868aad133d05fe29486530a9902960aa80a9126616ac0524155815205fc0aa81e3061e02940d1836d06761eec49e87251ec23e4a0bfc1ff02fe22dc750894e83ff0c3c0f1417f815216ac55692af03fa18ec2b2862702fe032c05c85e503fe168c0f18e7d0ca6267c24282130432083470f80b2843312cc059420d84324cf4106421980061bec25c4213936e271426489c082ff02a42d58aad03fa15940bf865303c505fe9578627037243ec0bf8e7d0166267c99e84b3277e00120fec56503fa025604a91a70a52083a04ac095165a083e2f68eaa812b18ec31392e909f6209c662834f08ee24cc2fb85ed22a23aac4d58541041e097c6b38095196e0012107c6bb0a3608369df813a83fb174405486270b5618f42f68eab165a43dc19d80a583461eec39280a483c743ec0f185ed22a23aac0d58c4c83c748bc0f0c0a90aca0f0c2d5817a834717241dc881d248a2f920cdd01b021e33c20bbc653000105d61dd86030cba159a054c0a901fd05be5f18be9204e36da0b6ccd309d624f20aac19b1b6104ae5ee93b1169903fe6038b8081ef171c15d831a815b05ac517831301162b2a054c0a915d649cc2e28b7e815302a408f8055149e003c2e68b7b1a721a82054c055001e04f412a40a7a5e203aa052ce59157902760f68dab050d01ce0b58c43017a145c0374071a3320b4a037cac30116289a036cfb1066a0ce47c9406b801e362a008c5c90021019e5c08b9314a62e1a02ec0ad2006230c6af400780d6017403387ed0ede001c0538928800f01ac2e4807300da1dbc00383b10871001e3cc806f122a001a037c05d00de01cc23d85091299001e02e800712ba01c432687ed0f321c0202ec05d00d501c6060800680d7001c12a807300e2019c3f6872f0f8e02a44a5809d06d201ac2ab85c50b790276054894b00ce1fb43e3872f000e0954052806b164a0272052c0a5000e0954320800f08610276039807101390296054894b00ce1fb43e3872f000e0954039807112ce02942ab8369164a16fa054c0670fda1cbc00382550a760da42d380a4814f01cc03685c92181029681688dc8147003c289409d8aae16fa035d02d11c1019e003805f8182193202ed37923be43fa003c00701fe04ac453806b110601b40388e590e420fbc9d94007815201ac003805f112a3aec36a878300ba019c43d863d110a3234445406780d6001c054805f112a3aec59986d480bf) (ReplayFast.packedGroup 6 0x1c00189390c420dbc0d8801b007202e480a82e70a5637ba029c6411b3e15d41738678808f173c003800f000624e431186210c52169c320836f0362006c01c81150046005c1598d1e8037000c00d802d1d26166a01cc36f0c8203345b189f92339001e320800f0b4e2ba4001893906de18a41b892f91bde17bc2f681a90fce0ecc01c80071ce500e60078d1f017e04540334037801e000c27e402986de190448e86cf06161f9c6c188ae804702dc001800f0b5a169c57492d1022a08040b580171f0e24e427e8d1f1f5617dc2f78313182e19e40da887d05de008c09d810d08e22db46f986a0802f02fc5108a271ed2034c52e4015877e03ea001c0370b5a005400185cf001e18a42d38a8d1cfe00a401c80d70bf207042ea8017008e440c05984a5138e0afc5e4849b026a0c4c686826f10ea1ab41d982d5031e083433a8a8f0299011e74981d90fb2011c6cf89c7057e2f2424d8135062609bc6c886ad05aa062c1b880ed024234cc66083528073173c2d38003151a00a401b85ad002a003c08a816b01ae17e40f785d5001100a60018e7f0b9e169c54685ad006e005400783c1077e350c08a816b005200e402e92510d4e014c2fc911d0756175400b81cd0cf501762d385cf151a350c73f800f00b9019e5138a3301a63da427190b480bb04547c3816b0762014c0f292f100ba01a46fa806718c101a67c38a6b14f22a0c32b87651681019e6fa8ca71002100414e8f9a80bb047c05f8b2f14aa0a74034820a80a704541d88053017e2cbc52a829d1abe3e72029c05314d6289c5a2829d19d5014e1ed8ddf147627ac5198b410cae1d84926402982d6350c0158079005201d448988791146251406183db072e329a01cc0150c52128c2d6800f09b6169c6a18115000600dc39b80f906264c744b28224806f0054001800f0bde46748d180278a5619da00bc6a1023e3004480800902d500560018e7f0b9e18fc54686410c760c4c12a861b001e005431f863b02d619042ea866f07560024037800107b601cc83740158b9e2a34189825502d6003c00685790d7238a44d1806f00023a3403981f9234e2cb40978ac10b0641ba006cfa702d6400c8b78d5e80131a845c9855700cd000e00183c10b9e258400786290b4e16b42b88d43022a002430d862300da031c28c8d6d1b36081436788af0bde176a004c0090b4e16b400185711a8604542e789610782026c1df800f0c52031c00686250362041400a8d6302d6461c6a18961002e19ac01386790bde2194041402786be0be409c40178cda12b400b82f90275005e8208678802b0ce41ae8ad6801b002400185cf0c52190400685771b8649a4256813a801b000c004800f018e18a432080170b4e16b46a18115230e173c4b083c1013635b4006866b095a00542f285ef0bda307a00ac16b002a020c2fc91a702b6219200ac641052e08441c48383032e2192006c5cf12c2000c2d683c10136169c6a18115001e002406386290c82005c3169187096e136c112800d002a0a5c2fb86cb09ca032a00ac9650bf20d7c596867c801b169c2d6816b0baa17bc33881c90106377c01383db178a027c58440098b9e258400185ad0ae2169c6a181150c5212cc6e183bf095635b400785190782026c26a80c702d6461c08c80090bda1b3c00b81d30c3a19e41af813f00020a2c6c98c2e8013044c2e78961000616b42b885a71a86045431484b31b860efc6b6800f0782026c2588009019217944fc85f9025e4d4a004c4ab0a32031c25891871a8604640508abb0396005c0e9861d0cf2175468081c8800f012c4094003800e17b400780c7000e17948bd85cf0fc20054029803906ca00dc2d3862906c200344b08d630baa046c2d6807f0b4e000c08a81ef0391000e07c8e8d01e605ac0e4805d000600242ab807a80ff48cc6c84039800e17b4003800f0b9e031c3f085e5002a00dc33d852b0352169c0e792d9223a258404c81511ac617541ba85ad0bde0e341c5866b007212ec25e83b309b603e4111816b0392032c02e86ad093634cc43a8d2b01aa0fb40cc4039800e169c96c800f018e073c2e787e1002a175409b812d016603e407981c8806f173c4b0800f018e1f8400380150baa169c30c862d0ce219bc31d86411a8a4e9c96c8e2902ba3a3407981c90bda367c15f8135035a364200ac8910c3a22aa003c5cf001e031c3f0800706ba2dc2003c00f018e169c0e786cf0b9e1f844b085ad006e03e40b38d45230a0fc400385f9002a01fc3ee803901e7030411140398cfa0d1c367816b01ea02741ed821701e60f6c1ba80391ad22554658403987b6048c01c803d807a3872091c3db044e33b411a8a7881e740f4704842f208d01fe0078b2c800f18a400785cf0d9e01fc01b81671a8a169c8c283f1044238a407983650cfa1f5c00340f382ce35142d3918507e238a4367812f000f4ddc00780c70b9e059c6a28e6b0bee0a5c36785ad0b4e46141f889611c52057407c8615039e048c065810d000e03cc0594007800e02a2091c0c10245001e1088b93000e2bd2110ce290d9e031c33c867710260d949df911d16c60e042548220806f00dc0b3c6190cee054433c83650d9e01fc00780c70b9e258488e8b63142e0e0c5738c18806f1b3c00e8037004216b42e78961001e031c2d381cf0fc20dd478b83f101f21f740b38347277e)))) (q (q (ReplayFast.packedGroup 6 0x342d386b900520c4c12a816b0002005400780bd015a008c2ab802b03da0ae440480be80572aac20b8108802b28ec0458ade8013003c004805f0fda45c40af91fd002a2bcc583847112122c3a00ac19d001316b40048039001e00540158b9316422eec5f491fd18220edc6ad402b801e00546a38c9715ea2bfc7728b10802b016464b8bf28013003400780290b4e16b400a8d47001201645908af515ca267458485c508e2138c44e4009801e16b40149273005600242e28bf2805717145af40098b5a49cc00481b3100d00262d691fd0e461eb415d8641001e169c0b5871f068e19e46f780430baa145429c84e3001100560b586b90626000400a802b1522325c56f40358b2a17e2015c1ed0572284496a8a02802b00d40f5400d8b5a169c007811502d6003400a834318e64b4400b893909fa19041b7816d15d2035c1008d1f0bde4be40da8677005614543508af516da03fc1469272805718a405988890ae244ac1738d60802b00342d385ad022a05ac0078629002a19041b792f902da2ba42ea85ef1a8e010c31a802b14662e1c02c8bf307b60aec2ab928b08f606c46ef402b8b4e16b408a816b001a0054021863502da351c6f7851525f21754014802b165e26d457a8b9303660aec2ab85c51b9e227c87487bf097e161a015c5ad022a003400a804308e200aa021c029137e04045a2402b802a003497c85ef0c6617b432085a715d216b408a816b001e0f6c27190b509fa1cdc0f7401580860d1c01485ad022a0034007864106d201a46a3806d002a203c5978b871cae2e4a00ac0690ae200341b486410b4e174c021801507e2003c314806d005612c464480d705ce2222015c5a70b5a04540b58233101e024c1ed866b00d2174c021801507e20034015807300ee01ba039c3c10e6e30da037c0751c7900ae2d385ad022a05ac119880f01260f6c0348571001a0dc41b486410ba6010c00a83f1001e00ac01782c30e6e055c06b806f039a074a037c24f1c7901b61e085d30c52472c0fb8d59094e0742034c00d06d219042d385d3008600541f88115001e16b406b81ef00cf2e4c64b8af4808700342d385ad022a00a400792d1002e24e427e8fc70c822ba40218d450aba347c2f785f70cee02cc8808b2f170e26d40d98c248087003400785ad09fa1cfc570400d8b5a00a4189800c806b05ac05e81ed153606cc4cb400d8ba6003c2d38cb3001a04542d685a7001e000405e803500860d0c63980168087003c08a85ad0b4e003400080bd006a00a40f5918701a63d5a01ac00102d607b409f8aab08e23ea2006c5a70b5a04540b58029001e08cc2af8d4504061574189800100ce00d40218069001a47cc4914043800217dc63681f512ca07ac02140698bde0e6c0c1400d8b5a169c08a80291a8a0c4c30c86210c5207cc006403580ce169c2d6811502d6157c10180291a8a157418981fb0c3218843148343011e472c048896902f205f401a810b14ee19dc37e800c80cf174c007855f00ce01a42fb85ad005243ac0fc406984be09a419d85f9163608c2033c5ef05a100a6929835d00ce174c014896111b6169c157800f0c5245242d69253008e03e4063815303ae07548d580c108de01b432385730bf21fb433891710435019e2e9802912c2236c2d382af001e18a48a485ad24a60d940b580670bf2175496c86710cea29dc3ee8009019e02740348579095a3402034c8db0b4e174c15785f925b2011c042800f017618a41ba82330abe128430f8573010e4ddc0a68bc909362a3c28e826f038d019e014800f0c5245242e9896124a6031c03691ab0b0216c403e4029855e01bc42280670052002a033c00f018e236c15785d3108a019c2fc85e500162aec0348b9480cf0abc005800f018e211403485a7008e02146ec82af001e06042d685790fba24e427e816b002e36046af8169200500a61a3800f008e02ec2d385d300de04540ea8067098a11a4014406f8c52028c8a4406d855e36640c04069a06a46ac96840298c8a03e432487eb0e4e1fb48b891fd00d2242401489fb22a62a1a034ca8913fa454c586406786ca236c1ef8a7680cb190404b4039890a000a014c02902d6017c3f68dcf17a500a601485ad179900a601c806500520c3c2a88d41160901962e48bc116a22afa014ca6700522f3403381db0b96019455f8e5901621c9436f4065861e314c032406780522f34533938902d500a653385ad005205aa02ec5cd1ce1014e0878110808f13bc003403982d6017c3f687b326f22f4a01bce5924964892014c5cd0431009601b8b370b5a009412a8b3c804b00dc59b802500722ce40038029167a00dc59b805f0fda45c40b691fd15c500de6dc8b3a804b00dc59e805f0fda1ecc0078b3700722ce42a98024806f003c59b8a07007224cc59c8037152900e629d803906d22b8c2d5821f167900e612a85ab167900de2a986371b561ca43df91532372482a014c0450b5a2cdc59184c91661009e15c8557104603dc23f8b1080470c4c099401b97e629e434c8058800f16b401b8641000618a400d80070ae638a48c2846a800f003c00185a70c5200a432080070036003c1b780031272169c01385cf004600e2013c02b1d260804180922301e1006e00786410c42001c2e7801b007202e402385ef004d011e320800f0b4e2ba4023857900a602fc31486230b9e) (ReplayFast.packedGroup 6 0x1b45a68029033a2d2a036c06d17ba06745ed406d810a01b44e48029204e2fa40008a730b8e01fa042c06d204e2f8c5f489c90b86392c1a3853b01520c5c0b5407fa04a04aa036c25500da017c3f6807f006a18545878dc5161501fe10f92730b8a2fa2022c00f161500a60148ddb010900a601d8029024e06e426d809322fe0154022808b0092025c8e6810f00fd025e2d68b0a808b270402280590b5a1bc45ec4093926600a2042c08509de00a2042c02905fe2c440f49272804f009c5f44029805202149c89393158d021601480850d8d0246395816a8053376c0198085001e00a42e78acb03d2023c2898dc31a8e39c2047c029000502160dc84fb0b5a021401d808b177e2b1c39d89c2811745fc2d68ba2810b45fc02a89c1158a01140cd8bbc810716b4563407f8b5a270a024c5ad177d00d6004825506d237bc97c864106ce179429593ad171900ce03f8055006a0124203808308c2311488a80330042332c62a4083806a015402484070105012601a80550c52189c31593bb181603046ab40358092305403f862b0c4e00d460680552776302c1fb808b1825012603f8085011e00d46228c8e806b01fc02486610546150c01a408f8c5618a431380550012355a042c05500fe145431486270c560f0c0428083080a0fec6ab8c910a8644c412d408380aa18a431583c3010a01fc31380830117150c27e40858902101c2008c8680ff18446c2807f009219842fc86630c4e18ac2ca808524b23052042c0550cc6189c31592591859020e6438c8b07fe302a03fc66309b6151c9ca405d9ce227d2024c0490c5204a40ed8c04809317dc314862b0252076c02483c31005012631486270bde16bc62f80e300aa18a430986110cca18ac1ff84050812017442885a5024a012414183c9246a00cc63d838307aa348a02ec0e30c4e18ac3308d07191e478457384fd00421b44490405580aa16b402e40678cd20c3c77f405d80ba01fc08f8ca500bd0176033805d01060d5c1ea806700ba0bfc041c083001e0152041c07f165e020c08f87ab017d020e033818700ff000402a405d80aa2aac08f800100ba2952012c07b001600245da807f198a009203fc07b00122ed427d807b001600245da8055174616ac5d88b9915d20f6c03f83c320862ecc20b90af212a100c04a90ac80ff287c52d8b7312662ac203dc04500aa25c45cc807b1562287c0048bb5001600fc2d58bb115d207b41ed807d82ee3fea03dcbb3008a00245da85ab061e002c5748bb1180e2e641ed8c7d12e2171423891cf20d614541074079801201e40228bbb180e16ac5ce84c9176d01e6004800b00f22fcc5af89db0366262c3a287a906f60d1c33d8515009a4b8203cc565001601e408785ab13ae25644de82e900a901e62b2805507760502027d09f04e90026109804f001201de12a806d8002001a004c05f0fda014c0368009018237ea004cddb0012002c02280250182025a036cdcf13a5014e12a806d0002014a036c05300be1fd43d687ed0f32002409e80c100da0dc46f785150c2a01ec29b804f0fa210a42e28bb307ba2f82036c0530686337c6ed8009027a17441b7805f0fda002c03b80df017201b45b18347052e01e403dc0590326375a03cc05f0fda1fdc3a6861500f203040f380c5004901e63e883790b8a2d5a027c04f00bd01de029834319be002409e836f001646ac037812913521aec1f28b9b00da12440ef819514a101be2e88343178e2d8a029c00900be1fb40c38007148a2e2c9c482148013002412a805f0fda014c1b78b2b00164ba4007850f0686037c1a78cdf02520334505808f04c5014e029800f0182480c3e88307077a48b2029c00f0f6631643e886590c062e8c48c80a88013054c0c8825500be1fb402993ad0e060022029c5d104aa0dbc00592e900be1fb459589a9019a255c2f1815325d601bc075805280df017c3f6836900a71854004c7d100be1fb48b88008801718ec32082550c7e05ac0378017204e0b24488863b0c820954005806f00a612545618ad90c0a2aaa037c00f0015014e005800f0c76190431f8b7702d60b2455b80791769002e5bb800a802f154c2ab8bf6801b2b7c5eb89af18d1002e005863b0c7e05ac3208ab7144207b43168bbb0aae39643908d6f198d002e03b863b0c7e05ac03786410c5a014c000800d002e002c5848a6b17ae29f434c8cab023a0a6414f80738bae0ab2005c2b91a8e11f40058b21192a3962005c47d03da002c52a8a8307b6155c13d87bf0b15002e23e81ed057247f44d289270e421c6c37b87270d0e082c8a98557052e0d1c4ed800b16bd00365618a9115be155c006871b23f9014e03b86410c7600040c3805315a601cc561405380ee00040c3806f0c7601f431d863f02d601bc164807b137e014c5e2407d939e014c5ee407b85721cec4e489b50cb2145c995855713b501de31d8077176a18ec5e8847d17de2f8c28b8be321da2fda03bc0770c7618fc0b585c9029501e6495865d029501de31d863f02d6154c0378641156e21745614073956e24bc038406f8c7624e2034c0e500d101b633d84650cf101a61a0818926a1010e1ba83130086003c01c8a2f1f0228cc51384fd01a6145c0574043817e003c51989890056041c510402b8002000a00accf302ca32c2006c635199d00268fe8c9905a500062d6800902da)) (q (ReplayFast.packedGroup 6 0x49cc01f848517ae00945dd8517005900fe0048007108100d61fb8fa48013002402f87ed22e200fc01a84850082061c0af404180122c9c01ac07704aa002401a81a102a500d601a803f00be1fb48b8815e807f01dc004803f0182017c3f684851b9e4e446ed825513a601945ab403f80be1fbc004802511d2000c901403d8c760f6c2718ae900f900c62d68bea8027004c5f78025007a2f42014cd8b1c9500862718c230495004e00989d50062009401f8b1d176a11fc087800b0cb22fdc6c5802918720082018cbf700622c740128bd10906143427b865912da2e346238c5115b218b431f810d02d6155c67e4031802627540128bd10906298a009c161002600c42c8401392da2ed40098d8d067a002c2878025188e4ba426d88c90786479466882cf20bd004e0098b1c807f2ed400580d8807b145c5fb929b17a100ce0a38024806312144ea402f80da2102016d16100a9004e5da800b0cb60c540168b5900ce17043f187ff0f061e7c02880670b8200940178515002500be28789210cf6320403484ea80270d04287801306aa050c26d9351030a2fea016c375005e0144016402f80a229fc7a18bf6805b21045ac834915b219041a383150cf2175429d8bf71aba27340b540298a7619ec33c816b0a2a1754504402186d22b6200ac4fb0c7606e487d801522d2008401883a1074600a4016850f0a1a15046188087000900b600a9169004200b431d8c47009100a601480148043005401485ed002a00840ee40298b5a00ca010c5ad002a39847558529076a04ea00ac0150c7616ac5744015802a015200fc3b900a9005600a801f1a32346c1fc8d20803f007c20383fb1f79007e5528fb6802b00542d681da802b007c27d81b921f600a400a8075004200fa00ac02f1d5645440d5801f09f643ec2d686bb079a0f9436880290bee46d488091c100aa038400a804b0275005640d8055035e067c13e86bb046614b40ef81bb038601440ac801504120a8438a91f123ea018c11d80410079005640d827d26ee224c022805703c2078c3d292770029015e225844f1ae9011667f8d0b0b0a3422017c5ed005300a400f802f07ca1b441cd8eaa805f16a45564029803e13ec01385791865007e00f863b09f643ec2fb817f0b5a16ac97489a927522ba4013c0b300a9007e31d801f04be025c013805b0a520712013c47701d2007e27d90fb0372007c333866b04c218cc010817f0052009c293854c805313ec0dc90fb0c66007c010817f0cce19ac130850f016e01140148cf7079a00bc08193d6805318cc00f850f0a1a13ec2d581b921f60084046802902750116077854c805343ec31d886701fa0154022808a804f03344d592268043143c31d80e503ea150433d8eab08b20d445498004803f13ec02886330c761524294852700c2021402b8c06803b007c00e8021004e0b2c2488028810b0cec1204061819a03942a7405780ae16c42a74057926618cc31d85490a4e02140dc821d1ac614a405981af24ae039416e80cd0136359c296848f00ae2b2404c8d09199233cc6b4849702c6260202bc02500c22d6c5b389f70ebe06f40c6826b00ae196406e83771a9e0a4c0cf81ff1d0a35e485786c90836039a04dcd1f1bbe2b2404cc3f91a31025e3338da8806703442a7401980660062043c033010d024e01985e8811700cc328408580660e4a041c03315b501fe01981b080cf00cc5c1405380661bba028c033069d01260198e36808b00cc11c403f8066097201dc033028900e601991e8805300cc3124027803e00842b14025804e16b4014802500722d1a014c027005200ec045402980aa0edc249802700520d04188838f00a20f0c15781db1f45009601280398076009a012c027004a020c0148039164e00e401480511452313c0148039022e009c27c848d16161d1c53640398072009c01480a90b5a2e8c01f8bd9245216ac024851517be18e40db403f804e16b451480a900720ae401f8a6d16e62ffc3958bde807f009c2d68ba314520b5404a83c3007e16ac1db847119b23fc201cc0250106009a012c0251266009a012c039004e00a4022805114da02a402484850b5600942688bde80a316b40134045804e16b45ec40398066009c2d68a29046600a45f08d11012e019c80940278052009c0298039090a011402f87ef03e248b43f140458152009c022862f0c921fb43d983d6808b00a4013805300a20114014802700a600e45638bdf00be14ec3f6836922e247f45854045a726009e0b78001006600a42e79013014a00a40228b4d1b8e2e9c53980070016009c5654045800e0112038c5cb1069011658882bb14e62b2c1a48bff145d00a6014800f008a01c45f18a29126613ec04185ab05722f7c0f68637015218ec44092e907e601241ed922d17c23fec2ab858b0f7e1f0c3ef8691098101c603880a9007601144a98029171a01144e48149174d01c601d8045159639648a0804500e2409c3f14071808a01fc01485c900e101fe2d6803b0b8a2f82022c009272200a400780290a1a00cc02f87ed22e200a410c91fd03e239f40224071801e2f8a036c0331cf900a6014806d0b5a01fc4e18bd9036601c456382b90b5a28a42d58bdf0c6e07b4144834722a217545f087d31b9e1efa038c5ad17b218f45d18049021e01c203fc03b00d900a603685ad005200ec5a3406d8052) (q (ReplayFast.packedGroup 6 0x1c00980530012154c6d9400b80560016000800f030d000e000800f030e0032000c013001e000400280170022015400c80030b5a220400f81db16aa2d3c4d38a99149611c404481ed1f121a146f1400380aa001400680170002004c00780530b5e0c4c001800b153a08140118ae909fa24e496f401f803201540088001000a004c00785ad1102008400f8a7b006227440d980368043264c5668a3f036602242e6829d0262091200fc1ed16e629d401e8a64803305cc02a40158f761c9402740118022006400b8001001e00542d68a0f13be25fc01f8a0c802b005c0144011800a004c008804300020014008801700960c4c0ed8c5300ad004600c80050002004c00785ad00aa2ab400a897d13ba27c400889ee802b01546d1801513ce261c51881b3011211c400f8a2507b6008427186852169007e26d865309f222741e1820718f100562a980b10029006600280010026014c2d689e913e628d402a83b9037d005e002800d00020d742bb8017266617bc33c867d0c3a0694116822a802f0014815800c800b00040098007003217bc002836103fa16ba002c0050032024c000800700260d142d78df105820da4000800706de190400980170ca61b941cc86a500fd00660098001000e4be41b480050d9e0d1402a80190076076c02a86410c7a0c3c1e18fa915d200d47d1401187720224008401980a600240268316800b004c0008007000a16ba00bc64122ce16ba002c00f0c7a144a000c0010c7600aa000c01f001a01b40078513003e0034007800103460cd2000c00f003e003401580d700aa004c556806d0002005c2f7867906da006c99e8081096604bc0024017801e174400f800d067600ac06b805500262ab403680010bf2006405a92af002e47bc01383271335009e25380390ac62bba00cc00f0ba2003406b85f90bca0004036805500262ab454e8019019a069c00b8081096600160028654803f00ac0008013001e0154574863d061e43ec1e180d702a9007693980588033000419d8cde801b003431d800f005a30ac00985ad0032007402a8aad0bda00bc00b4019801a48bc00684f9001a18ec007801f255e069c0098aad005a16b400c800f004d007e006863b003e004c556800f0066009e06b80268067003431d802d0b5a4cf49df801980320012016c00d037213e4016402f80920f22016c00d0b5a0f0c02a80130c7606e4007865301ae05ea00fc4f90019006e0aa8026802f05546cf401593c227944f484c913cd0036009800f002a173c65980150002015400780130006005c1db8053001a155c026801f008200bc02c8d050066006c31b88370b1232ac14f829900e629f200fc00f002600540008003002e015400f800c802f002c0298017008a07b4574805109fa24e47fd401f9542009200ac0090b92004c0298dbb1cb247f40164013804a36c42d380550a2a003c2d58009001a005440e87b10f72452c3b9801308e2036a00ac01f0011003e00a800d001e36e4004402b801a195c02a8001001200ac2aa8302802748c402340098012004a02bc00900b9006e004801a8047002401140438012010a029c00902d501460048d6e809b00246a3404b80122102023c009179501160048ab6808300245194033801229e2017c00915a500b60048a9080530024508401780122882006c009005a00a45af808f001200cc00b802f17e600345dd4033801200b4014804716bd00be007802d8012004c0148b5f002e276c015802d164247f4390871b0f6e479c922816b08be14ec56f834700664d02016c00900522d7c00b835d0a7605ac929814b00a62b7a015c0091b1500a6004801713b600b45f981b3005200ac1b4853b02d600bc541800700260f4451d403f811201541dc8010805f19041b48def06ce14ec160931300021a940418158805b00a401583690582190400b853b005a029c197402d801200a401583690a7605ac007801325f217545eb8a83029e0152015c009002e276c56f802b177626bc80d87230f0e00b45f9802525ae002400783bd002500b6004801713b62b7c0158bbb20361c8c36c81b3005a05c4541402d8012005c01583750a5a01e400080128057002456f82b900562fcc0168bd70c7200245eb801713b6009481384830002004c6c58e4b117a0242016c0091506000c00482b90026409c038402b80121434014800f005e002437f4029801200a4015800f17e500ae0048b21002e00ac5dd89af239a2f5a015c02b005300240148bf3001200945eb848300d6002400b89db004a2c840a382bb1a8e1ff41c891e70a2a1c5c18e831f15bd00a60148009002e276c0d98b2115be362c39c40298012005c4ed8d47005a0d1c014402d80122f5c590801713b637bc28a8d8b11c6009200bc009002e2c840208bf3005a00240228b5f002e2c8415d82bd007e00045418bff14750116022848500120114020801712f6002c2e882af24a6068c0638b8f00de46ac2f5404580123e1c00b927316410106007803f8012005c590801323fa1c946a38600802f00fc287806d001200fc4bd801706da0dac00780130b1a136c61e836b06da143c19e860f0c3a22fc2a34017807e003c0048025007e2f5c241850f204e25ec009858d0a76136c0b5801704b22b7c320836f015500fe0048025030e409c0008c4f0026362c5dd83bd08fe013471c402d8012) (ReplayFast.packedGroup 3 0x2000c00385ad2405000600380550b5a000400984850786025400440038002003c002800d189e001c2d68003012a0004002800d000e16b40078c4f0786004c02a8009955a006a002c009000e16b400780050c7a01ea002c0050cb609d2002c009000e16b4009800b000a18f457c8afb148e0054360400b800e01542d68001002612140058af915f625cc012400980aa00242749155004900260078009003a002e007813c8013001c02a800f0b5a001400e817503b6004c02a927316320c3c556916f1605001e005800d0056001c00980530096004400486071d990046005800d0056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36728 : (runProg 6 (evenMask 217) (s36728,get4 s36728 0) p36728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h18 h26 h28 h30 h38 h46 h64 h68 h76 h80 h84 h90 h100 h102 h107 h109 h116 h117 h120 h127 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36728 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,Z7618,(R u1 Z4 1)⟩,⟨(R Z966 u84 84),(R (R Z5111 u84 84) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1827,(R Z5966 u68 68),Z1827,Z1827⟩,⟨(R u57 Z2941 57),(R Z6972 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u38 Z262 38),Z4200,Z7769,(R u38 Z262 38)⟩,⟨(R u71 Z1158 71),Z5305,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2091 57),(R Z6554 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3317,Z7152,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z424 65),(R Z4486 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,(R Z5552 u107 107),Z1389,Z1389⟩,⟨Z2313,(R (R Z6782 u68 68) u80 80),Z2313,Z2313⟩,⟨Z3522,(R Z7314 u18 18),Z3522,Z3522⟩⟩,⟨⟨(R Z700 u80 80),(R Z4911 u84 84),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1634,(R (R Z5685 u100 100) u109 109),Z1634,Z1634⟩,⟨Z2629,(R Z6870 u68 68),Z2629,Z2629⟩,⟨Z3708,(R Z7489 u18 18),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4054,Z7668,(R u65 Z23 65)⟩,⟨Z1047,(R Z5155 u84 84),Z1047,Z1047⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z6042 u80 80),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2962 121),Z7011,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4247,Z7804,(R u7 Z306 7)⟩,⟨(R Z1205 u56 56),(R (R Z5446 u100 100) u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6714 u68 68),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3372,(R Z7191 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R Z514 u12 12),Z4564,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1475,(R Z5582 u117 117),Z1475,Z1475⟩,⟨(R Z2425 u63 63),(R (R Z6802 u18 18) u68 68),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3568,Z7371,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z742 71),(R Z4982 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),(R Z5761 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2656,Z6892,Z2656,Z2656⟩,⟨Z3741,(R Z7518 u18 18),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4094,Z7707,(R u1 Z42 1)⟩,⟨(R Z1100 u30 30),(R Z5218 u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1984 7),Z6206,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7063,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4354 u117 117),Z7834,(R u71 Z327 71)⟩,⟨(R u121 Z1274 121),(R (R Z5477 u107 107) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2193,(R Z6735 u68 68),Z2193,Z2193⟩,⟨Z3425,Z7231,Z3425,Z3425⟩⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u80 80),(R Z4614 u107 107),(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R u76 (R Z598 u68 68) 76) u80 80)⟩,⟨(R u126 Z1542 126),(R Z5618 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2482,(R Z6825 u68 68),Z2482,Z2482⟩,⟨Z3613,(R Z7416 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z840 65),(R Z5029 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,(R (R Z5791 u107 107) u109 109),Z1758,Z1758⟩,⟨Z2772,Z6920,Z2772,Z2772⟩,⟨Z3789,(R Z7551 u18 18),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z160,(R Z4151 u84 84),(R Z7743 u28 28),Z160⟩,⟨Z1124,(R (R Z5277 u107 107) u109 109),Z1124,Z1124⟩,⟨(R u71 Z2021 71),(R Z6386 u18 18),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3204 126),Z7100,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4407 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1363 u28 28),(R Z5509 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2245,(R Z6756 u68 68),Z2245,Z2245⟩,⟨Z3471,Z7278,Z3471,Z3471⟩⟩,⟨⟨Z652,Z4666,Z652,Z652⟩,⟨(R u127 Z1586 127),(R (R Z5663 u100 100) u107 107),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u121 Z2548 121),(R Z6849 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3654,(R Z7455 u80 80),Z3654,Z3654⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5064 u84 84) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1779,(R (R Z5824 u109 109) u117 117),Z1779,Z1779⟩,⟨(R Z2851 u63 63),(R Z6942 u80 80),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3837,(R Z7592 u28 28),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3879,Z7623,(R u1 Z10 1)⟩,⟨Z976,(R (R Z5118 u84 84) u107 107),Z976,Z976⟩,⟨Z1836,(R (R Z5990 u28 28) u68 68),Z1836,Z1836⟩,⟨(R u57 Z2945 57),Z6985,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4218 u107 107),Z7776,(R u38 Z267 38)⟩,⟨(R u71 Z1167 71),(R Z5423 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2100 57),Z6606,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3324,Z7157,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z431 65),(R Z4494 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,(R Z5557 u107 107),Z1393,Z1393⟩,⟨(R Z2320 u46 46),(R (R Z6786 u68 68) u80 80),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3530,Z7332,Z3530,Z3530⟩⟩,⟨⟨(R Z704 u80 80),(R Z4919 u84 84),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5693 u100 100),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2635 u52 52),(R Z6875 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3715,(R Z7496 u18 18),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4067,Z7674,(R u65 Z28 65)⟩,⟨Z1070,(R (R Z5166 u84 84) u109 109),Z1070,Z1070⟩,⟨(R u38 Z1927 38),Z6074,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7022,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4322 u100 100),Z7812,(R u7 Z314 7)⟩,⟨(R u120 Z1212 120),(R (R Z5450 u100 100) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2169,(R Z6719 u68 68),Z2169,Z2169⟩,⟨Z3378,(R Z7196 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z520 76),(R Z4575 u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1485,(R Z5591 u100 100),Z1485,Z1485⟩,⟨(R u127 Z2437 127),(R Z6809 u68 68),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3574,Z7378,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z749 71),(R Z4987 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),Z5768,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2694 116),Z6896,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3759,(R (R Z7526 u18 18) u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4108 u117 117),Z7713,(R u65 Z68 65)⟩,⟨Z1105,(R Z5231 u117 117),Z1105,Z1105⟩,⟨(R u7 Z1992 7),(R Z6318 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7072 u28 28) u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4374 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),(R (R Z5484 u109 109) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2200,(R Z6741 u68 68),Z2200,Z2200⟩,⟨Z3441,Z7242,Z3441,Z3441⟩⟩,⟨⟨Z615,(R Z4627 u109 109),Z615,Z615⟩,⟨Z1554,(R Z5627 u109 109),Z1554,Z1554⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6832 u68 68),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3617,(R Z7428 u80 80),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z849 65),(R Z5034 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1762 u100 100),(R (R Z5798 u107 107) u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6925,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3805,(R Z7557 u18 18),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4163 u84 84),(R Z7748 u28 28),(R Z166 u12 12)⟩,⟨Z1128,(R (R Z5281 u107 107) u117 117),Z1128,Z1128⟩,⟨Z2030,Z6422,Z2030,Z2030⟩,⟨(R u126 Z3208 126),Z7121,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z4422 u100 100),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1369,(R (R Z5523 u100 100) u107 107),Z1369,Z1369⟩,⟨Z2253,(R Z6760 u68 68),Z2253,Z2253⟩,⟨Z3500,(R Z7294 u80 80),Z3500,Z3500⟩⟩,⟨⟨Z663,(R Z4680 u117 117),Z663,Z663⟩,⟨(R u127 Z1592 127),(R Z5667 u100 100),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R (R Z2582 u18 18) u52 52) u58 58),(R Z6856 u68 68),(R (R (R Z2582 u18 18) u52 52) u58 58),(R (R (R Z2582 u18 18) u52 52) u58 58)⟩,⟨Z3663,(R Z7465 u80 80),Z3663,Z3663⟩⟩,⟨⟨Z922,(R Z5068 u84 84),Z922,Z922⟩,⟨Z1790,(R (R Z5833 u109 109) u117 117),Z1790,Z1790⟩,⟨(R u120 (R u116 Z2905 116) 120),(R (R Z6949 u18 18) u28 28),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z3854,Z7598,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3918,(R Z7645 u28 28),(R u1 Z15 1)⟩,⟨Z1023,(R Z5125 u84 84),Z1023,Z1023⟩,⟨Z1871,(R Z6007 u68 68),Z1871,Z1871⟩,⟨(R u121 Z2949 121),(R Z6994 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z290,(R Z4224 u109 109),Z7781,Z290⟩,⟨(R u71 Z1174 71),Z5429,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6634,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3339,(R Z7173 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z462 u12 12),(R Z4506 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u76 Z1439 76),(R Z5564 u109 109),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2393 126),(R (R Z6793 u18 18) u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3545,(R Z7356 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z713 7),Z4959,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,(R Z5700 u100 100),Z1659,Z1659⟩,⟨(R u116 Z2643 116),Z6884,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3722,(R Z7506 u18 18),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4082,(R Z7690 u28 28),(R u65 Z32 65)⟩,⟨(R Z1075 u117 117),(R Z5172 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u38 Z1934 38),Z6082,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u57 Z3021 57),Z7046,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4334 u107 107),Z7820,(R u71 Z318 71)⟩,⟨(R u120 Z1224 120),Z5467,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2177,(R Z6724 u68 68),Z2177,Z2177⟩,⟨Z3386,(R (R Z7205 u18 18) u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4591 u107 107) u109 109),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1496 u125 125),(R Z5608 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2461,(R Z6813 u68 68),Z2461,Z2461⟩,⟨Z3593,Z7387,Z3593,Z3593⟩⟩,⟨⟨Z773,(R Z4997 u100 100),Z773,Z773⟩,⟨Z1712,Z5774,Z1712,Z1712⟩,⟨Z2729,Z6901,Z2729,Z2729⟩,⟨Z3775,(R Z7533 u18 18),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z88,(R Z4122 u84 84),Z7718,Z88⟩,⟨Z1112,(R Z5252 u100 100),Z1112,Z1112⟩,⟨(R u7 Z1997 7),(R (R Z6362 u18 18) u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z3106 116),(R Z7076 u80 80),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4387 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R Z5490 u117 117),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58)⟩,⟨Z2208,(R Z6745 u68 68),Z2208,Z2208⟩,⟨Z3447,Z7259,Z3447,Z3447⟩⟩,⟨⟨Z623,(R Z4643 u109 109),Z623,Z623⟩,⟨(R Z1577 u63 63),(R Z5634 u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2507,(R (R Z6840 u28 28) u68 68),Z2507,Z2507⟩,⟨Z3627,(R Z7438 u80 80),Z3627,Z3627⟩⟩,⟨⟨(R u65 Z856 65),Z5042,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1766,(R Z5805 u107 107),Z1766,Z1766⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6931,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3818,Z7572,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4174 u84 84) u117 117),(R Z7753 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5288 u109 109) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u38 Z2041 38),Z6470,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u127 Z3255 127),(R Z7132 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4439 u109 109),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1374,(R Z5527 u100 100),Z1374,Z1374⟩,⟨(R Z2264 u12 12),(R Z6771 u68 68),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3506,(R Z7300 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4696 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u127 Z1598 127),(R (R Z5673 u100 100) u107 107),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u116 Z2589 116),(R Z6860 u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3675,(R Z7470 u80 80),Z3675,Z3675⟩⟩,⟨⟨Z932,(R Z5096 u84 84),Z932,Z932⟩,⟨(R (R Z1815 u100 100) u107 107),Z5845,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u120 Z2914 120),(R Z6953 u18 18),(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3861,Z7607,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3939 u107 107),Z7661,(R u65 Z19 65)⟩,⟨Z1038,(R (R (R Z5134 u84 84) u100 100) u117 117),Z1038,Z1038⟩,⟨Z1883,(R Z6018 u68 68),Z1883,Z1883⟩,⟨(R u121 Z2955 121),Z7002,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z297 u102 102),Z4231,Z7799,(R Z297 u102 102)⟩,⟨Z1183,Z5437,Z1183,Z1183⟩,⟨(R (R Z2157 u46 46) u58 58),Z6655,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3353,Z7181,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z481 76),(R Z4556 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1464,Z5572,Z1464,Z1464⟩,⟨Z2403,(R (R Z6798 u18 18) u68 68),Z2403,Z2403⟩,⟨Z3550,Z7363,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z720 7),(R Z4970 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1675 1),(R Z5755 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2647 116),Z6888,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3735,(R Z7514 u18 18),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4087 u107 107),Z7698,(R u1 Z36 1)⟩,⟨Z1086,(R Z5185 u84 84),Z1086,Z1086⟩,⟨(R (R u38 Z1949 38) u46 46),Z6142,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u57 Z3034 57),Z7059,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4342,Z7826,(R u71 Z322 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5473 u107 107) u109 109),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2186,(R Z6731 u68 68),Z2186,Z2186⟩,⟨Z3413,Z7220,Z3413,Z3413⟩⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),(R Z4602 u107 107),(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,⟨(R u126 Z1530 126),Z5612,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6821 u68 68),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3608,(R (R Z7406 u18 18) u80 80),Z3608,Z3608⟩⟩,⟨⟨(R Z783 u12 12),(R Z5023 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u38 Z1724 38),Z5781,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2741,Z6910,Z2741,Z2741⟩,⟨Z3782,(R Z7546 u18 18),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4134 u84 84),(R Z7735 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,Z5270,Z1118,Z1118⟩,⟨(R u71 Z2013 71),(R Z6374 u18 18),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7089 u18 18),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4395,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1355,Z5497,Z1355,Z1355⟩,⟨Z2213,(R (R Z6750 u18 18) u68 68),Z2213,Z2213⟩,⟨Z3456,Z7269,Z3456,Z3456⟩⟩,⟨⟨(R Z647 u109 109),Z4654,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1581,Z5641,Z1581,Z1581⟩,⟨(R u57 Z2521 57),(R (R Z6844 u28 28) u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3647,(R (R Z7447 u28 28) u80 80),Z3647,Z3647⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5049,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1771,(R Z5817 u109 109),Z1771,Z1771⟩,⟨Z2838,(R Z6938 u80 80),Z2838,Z2838⟩,⟨Z3825,(R Z7588 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4184 u84 84),(R Z7759 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),Z5296,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6539 u28 28),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7146,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4476 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1379,Z5545,Z1379,Z1379⟩,⟨(R u76 Z2284 76),(R Z6775 u68 68),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3515,(R Z7307 u18 18),Z3515,Z3515⟩⟩,⟨⟨Z687,(R Z4715 u117 117),Z687,Z687⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5678 u100 100) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2602 116),(R Z6865 u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3692,(R Z7475 u80 80),Z3692,Z3692⟩⟩,⟨⟨Z943,(R (R Z5103 u84 84) u100 100),Z943,Z943⟩,⟨Z1820,(R Z5864 u117 117),Z1820,Z1820⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z6961 u28 28),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨Z3866,Z7613,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,Z7619,(R u1 Z5 1)⟩,⟨(R Z967 u84 84),(R Z5113 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1829,(R (R Z5970 u68 68) u80 80),Z1829,Z1829⟩,⟨(R u57 Z2942 57),Z6975,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u38 Z263 38),Z4203,Z7770,(R u38 Z263 38)⟩,⟨(R u71 Z1161 71),(R Z5308 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z6574,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3318,Z7153,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z427 65),(R Z4488 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,(R Z5553 u107 107),Z1390,Z1390⟩,⟨(R Z2316 u46 46),(R (R (R Z6783 u28 28) u68 68) u80 80),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3524,Z7320,Z3524,Z3524⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4913 u84 84) u109 109),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1637,(R Z5687 u100 100),Z1637,Z1637⟩,⟨Z2632,(R Z6871 u68 68),Z2632,Z2632⟩,⟨Z3710,(R (R Z7491 u18 18) u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4056,Z7669,(R u65 Z25 65)⟩,⟨Z1049,(R (R (R Z5157 u84 84) u107 107) u109 109),Z1049,Z1049⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z6043 u80 80),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2963 121),Z7016,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4248,Z7808,(R u7 Z308 7)⟩,⟨(R Z1206 u56 56),(R Z5447 u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2164,(R Z6715 u68 68),Z2164,Z2164⟩,⟨Z3373,(R (R Z7192 u28 28) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R Z515 u12 12),Z4566,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1476,(R Z5588 u100 100),Z1476,Z1476⟩,⟨(R Z2426 u63 63),(R (R Z6805 u18 18) u68 68),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3569,Z7372,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z745 71),(R Z4983 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),(R Z5762 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,Z6893,Z2658,Z2658⟩,⟨Z3754,(R (R Z7523 u18 18) u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4095,Z7708,(R u1 Z44 1)⟩,⟨(R (R Z1101 u18 18) u30 30),Z5220,(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨(R u7 Z1986 7),(R Z6238 u18 18),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3059 121),Z7064,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4356 u117 117),Z7836,(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),(R Z5479 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2194,(R Z6737 u68 68),Z2194,Z2194⟩,⟨Z3427,Z7232,Z3427,Z3427⟩⟩,⟨⟨Z599,(R Z4615 u107 107),Z599,Z599⟩,⟨(R u126 Z1546 126),(R (R Z5621 u107 107) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2485,(R (R Z6829 u28 28) u68 68),Z2485,Z2485⟩,⟨Z3614,(R Z7417 u80 80),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z843 65),(R Z5030 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z5792 u107 107) u109 109) u117 117),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u62 Z2777 62),(R Z6922 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3792,(R Z7552 u18 18),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4154 u84 84) u107 107),(R Z7744 u28 28),(R Z162 u12 12)⟩,⟨Z1125,(R Z5278 u107 107),Z1125,Z1125⟩,⟨(R u71 Z2022 71),(R Z6390 u18 18),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3205 126),Z7101,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4408 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),Z5511,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2247,(R Z6757 u68 68),Z2247,Z2247⟩,⟨Z3472,Z7282,Z3472,Z3472⟩⟩,⟨⟨Z653,Z4667,Z653,Z653⟩,⟨(R u127 Z1588 127),(R (R Z5664 u100 100) u109 109),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2556 u117 117),(R Z6850 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3656,(R Z7461 u80 80),Z3656,Z3656⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5065 u84 84) u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1782,(R Z5826 u109 109),Z1782,Z1782⟩,⟨(R u127 (R u120 Z2856 120) 127),(R Z6946 u18 18),(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩,⟨Z3839,(R Z7593 u28 28),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R Z7633 u28 28),(R u1 Z12 1)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R (R Z5119 u84 84) u109 109),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R Z1839 u52 52),(R Z5998 u68 68),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2946 57),Z6986,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z268,(R Z4219 u107 107),Z7777,Z268⟩,⟨(R u71 Z1169 71),Z5424,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2102 57),Z6610,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3326,Z7158,Z3326,Z3326⟩⟩,⟨⟨Z436,(R (R Z4498 u100 100) u117 117),Z436,Z436⟩,⟨(R u76 Z1426 76),(R Z5560 u109 109),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2321,(R (R Z6787 u68 68) u80 80),Z2321,Z2321⟩,⟨Z3531,(R Z7333 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z705,(R Z4933 u117 117),Z705,Z705⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5694 u100 100) u117 117),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2637 u52 52),(R Z6877 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3716,(R Z7497 u18 18),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4068,Z7675,(R u65 Z29 65)⟩,⟨(R Z1072 u117 117),(R (R Z5167 u84 84) u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u38 Z1928 38),Z6075,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7026,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4324 u100 100),Z7814,(R u7 Z315 7)⟩,⟨(R u120 Z1217 120),(R Z5452 u100 100),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2171,(R Z6720 u68 68),Z2171,Z2171⟩,⟨Z3382,(R Z7199 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z522 76),Z4582,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1487,(R Z5592 u100 100),Z1487,Z1487⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z6810 u68 68),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3579,Z7379,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4993 u100 100) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),Z5769,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6897,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3760,(R (R Z7527 u18 18) u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4114,Z7714,(R u65 Z69 65)⟩,⟨Z1107,Z5241,Z1107,Z1107⟩,⟨(R u7 Z1993 7),(R Z6327 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7073 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4375 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1282 u90 90),(R Z5486 u109 109),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2204,(R Z6742 u68 68),Z2204,Z2204⟩,⟨Z3443,(R Z7249 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z618,(R Z4631 u109 109),Z618,Z618⟩,⟨Z1564,(R (R Z5628 u109 109) u117 117),Z1564,Z1564⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6833 u68 68),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3618,(R (R Z7434 u28 28) u80 80),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z851 65),Z5037,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1763 u102 102),(R Z5800 u107 107),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u62 Z2790 62),Z6926,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3806,(R Z7563 u18 18),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z194,(R Z4166 u84 84),(R Z7749 u28 28),Z194⟩,⟨Z1129,(R Z5283 u107 107),Z1129,Z1129⟩,⟨(R u38 Z2031 38),Z6426,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u126 Z3209 126),Z7122,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z387,(R Z4423 u100 100),Z387,Z387⟩,⟨Z1370,(R (R Z5524 u100 100) u109 109),Z1370,Z1370⟩,⟨Z2254,(R Z6761 u68 68),Z2254,Z2254⟩,⟨Z3501,(R Z7295 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4687,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u127 Z1594 127),(R (R Z5668 u100 100) u117 117),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R (R Z2584 u18 18) u52 52) u58 58),(R Z6857 u68 68),(R (R (R Z2584 u18 18) u52 52) u58 58),(R (R (R Z2584 u18 18) u52 52) u58 58)⟩,⟨Z3666,(R Z7467 u80 80),Z3666,Z3666⟩⟩,⟨⟨Z924,(R Z5071 u84 84),Z924,Z924⟩,⟨Z1791,Z5838,Z1791,Z1791⟩,⟨(R u120 Z2907 120),(R Z6950 u18 18),(R u120 Z2907 120),(R u120 Z2907 120)⟩,⟨Z3858,Z7599,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3923,(R Z7646 u28 28),(R u1 Z16 1)⟩,⟨Z1025,(R (R Z5128 u84 84) u100 100),Z1025,Z1025⟩,⟨(R u38 Z1873 38),(R Z6010 u68 68),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u121 Z2951 121),(R Z6995 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z294,Z4226,Z7782,Z294⟩,⟨(R u71 Z1175 71),(R Z5431 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z6638,Z2136,Z2136⟩,⟨Z3341,(R Z7174 u18 18),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z470 76),(R Z4508 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5566,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2396 u102 102) u109 109),(R (R Z6794 u18 18) u68 68),(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3546,(R Z7357 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z714 7),Z4960,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R (R Z5703 u100 100) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2644 116),Z6885,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3725,(R Z7508 u18 18),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4083,(R Z7691 u28 28),(R u65 Z33 65)⟩,⟨Z1076,(R Z5176 u84 84),Z1076,Z1076⟩,⟨(R u38 Z1936 38),Z6090,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u57 Z3022 57),(R Z7054 u18 18),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4336 u107 107),Z7822,(R u71 Z319 71)⟩,⟨(R u120 Z1228 120),Z5468,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2180,(R Z6725 u68 68),Z2180,Z2180⟩,⟨Z3388,(R Z7210 u18 18),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4592 u107 107) u109 109),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1497 u125 125),(R Z5609 u109 109),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2463,(R Z6814 u68 68),Z2463,Z2463⟩,⟨Z3595,(R (R Z7399 u18 18) u80 80),Z3595,Z3595⟩⟩,⟨⟨Z774,(R (R Z4998 u100 100) u117 117),Z774,Z774⟩,⟨(R u38 Z1713 38),(R Z5775 u117 117),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2735,(R Z6902 u80 80),Z2735,Z2735⟩,⟨Z3776,(R Z7539 u18 18),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4123 u84 84),Z7719,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1113,(R (R Z5254 u100 100) u117 117),Z1113,Z1113⟩,⟨(R u71 Z2007 71),(R (R Z6363 u18 18) u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 Z3117 116),(R Z7077 u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4388 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),Z5492,(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨Z2209,(R Z6747 u68 68),Z2209,Z2209⟩,⟨Z3451,Z7265,Z3451,Z3451⟩⟩,⟨⟨Z625,(R Z4644 u109 109),Z625,Z625⟩,⟨(R Z1578 u63 63),Z5636,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u57 Z2509 57),(R (R Z6841 u28 28) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,(R Z7439 u80 80),Z3642,Z3642⟩⟩,⟨⟨Z859,(R Z5043 u117 117),Z859,Z859⟩,⟨Z1767,(R (R Z5807 u107 107) u117 117),Z1767,Z1767⟩,⟨(R u126 Z2816 126),(R (R Z6932 u18 18) u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3821,(R Z7578 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4176 u84 84) u117 117),(R Z7754 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5290 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2055 u56 56),Z6471,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u127 Z3256 127),Z7138,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z396 1),Z4443,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1375,(R (R Z5528 u100 100) u117 117),Z1375,Z1375⟩,⟨(R Z2267 u12 12),(R Z6772 u68 68),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3509,(R Z7301 u80 80),Z3509,Z3509⟩⟩,⟨⟨Z683,Z4702,Z683,Z683⟩,⟨Z1600,(R (R Z5674 u100 100) u107 107),Z1600,Z1600⟩,⟨(R u116 Z2590 116),(R Z6862 u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3677,(R Z7471 u80 80),Z3677,Z3677⟩⟩,⟨⟨Z938,(R Z5097 u84 84),Z938,Z938⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5848 u117 117),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6954 u18 18),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,⟨Z3862,Z7608,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3947,Z7662,(R u65 Z20 65)⟩,⟨Z1041,(R (R Z5136 u84 84) u100 100),Z1041,Z1041⟩,⟨Z1885,(R Z6026 u68 68),Z1885,Z1885⟩,⟨(R u121 Z2956 121),Z7003,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z298 u102 102),Z4236,Z7800,(R Z298 u102 102)⟩,⟨Z1187,Z5441,Z1187,Z1187⟩,⟨(R (R Z2159 u46 46) u58 58),Z6674,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3355,Z7182,Z3355,Z3355⟩⟩,⟨⟨Z484,(R Z4559 u109 109),Z484,Z484⟩,⟨(R Z1469 u30 30),(R Z5573 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2406,(R (R Z6799 u18 18) u68 68),Z2406,Z2406⟩,⟨Z3563,Z7364,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z722 7),(R Z4975 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1680,(R Z5756 u107 107),Z1680,Z1680⟩,⟨(R u116 Z2648 116),Z6889,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3737,(R Z7515 u18 18),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4088 u107 107),Z7699,(R u1 Z37 1)⟩,⟨Z1092,(R (R Z5188 u84 84) u117 117),Z1092,Z1092⟩,⟨(R (R u38 Z1950 38) u46 46),Z6150,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7060,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4343,Z7827,(R u71 Z324 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5474 u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2187,(R Z6732 u68 68),Z2187,Z2187⟩,⟨Z3415,Z7221,Z3415,Z3415⟩⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u80 80),(R Z4604 u107 107),(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R u76 (R Z594 u68 68) 76) u80 80)⟩,⟨(R u126 Z1535 126),(R Z5613 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6822 u68 68),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3609,(R (R Z7407 u18 18) u80 80),Z3609,Z3609⟩⟩,⟨⟨Z811,(R Z5024 u107 107),Z811,Z811⟩,⟨Z1726,(R Z5784 u117 117),Z1726,Z1726⟩,⟨Z2743,Z6911,Z2743,Z2743⟩,⟨Z3783,(R Z7547 u18 18),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4136 u84 84),(R Z7737 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1119,Z5271,Z1119,Z1119⟩,⟨(R u71 Z2016 71),(R Z6378 u18 18),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7090 u18 18),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4396,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,(R Z5499 u117 117),Z1358,Z1358⟩,⟨Z2242,(R Z6751 u68 68),Z2242,Z2242⟩,⟨Z3458,Z7273,Z3458,Z3458⟩⟩,⟨⟨(R Z649 u109 109),(R Z4658 u117 117),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1582,(R Z5643 u117 117),Z1582,Z1582⟩,⟨(R u57 Z2524 57),(R (R Z6845 u28 28) u68 68),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3649,(R (R Z7449 u28 28) u80 80),Z3649,Z3649⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5052 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1773,(R (R Z5819 u109 109) u117 117),Z1773,Z1773⟩,⟨(R Z2848 u56 56),(R Z6939 u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3830,(R Z7589 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4195,(R Z7760 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),Z5298,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R Z6542 u28 28),Z2083,Z2083⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7147,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4478 u100 100) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,Z5546,Z1384,Z1384⟩,⟨(R u76 Z2287 76),(R (R (R Z6779 u18 18) u68 68) u80 80),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3517,(R Z7308 u18 18),Z3517,Z3517⟩⟩,⟨⟨Z695,(R Z4716 u117 117),Z695,Z695⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5680 u100 100) u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2611,(R Z6866 u68 68),Z2611,Z2611⟩,⟨Z3694,(R Z7476 u80 80),Z3694,Z3694⟩⟩,⟨⟨Z956,(R (R Z5106 u84 84) u107 107),Z956,Z956⟩,⟨Z1822,(R Z5954 u68 68),Z1822,Z1822⟩,⟨(R u57 Z2938 57),Z6963,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3868,Z7614,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3877,Z7620,(R u1 Z6 1)⟩,⟨(R Z968 u84 84),(R (R Z5115 u84 84) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1831,(R (R Z5974 u18 18) u68 68),Z1831,Z1831⟩,⟨(R u57 Z2943 57),Z6976,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u38 Z265 38),Z4215,Z7771,(R u38 Z265 38)⟩,⟨(R u71 Z1163 71),(R Z5419 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2097 57),Z6579,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3319,Z7154,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z428 65),(R Z4490 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,(R Z5554 u107 107),Z1391,Z1391⟩,⟨(R Z2318 u46 46),(R (R Z6784 u68 68) u80 80),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3525,(R Z7322 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R Z702 u80 80),(R Z4914 u84 84),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1643,(R (R Z5689 u100 100) u117 117),Z1643,Z1643⟩,⟨Z2633,(R Z6873 u68 68),Z2633,Z2633⟩,⟨Z3712,(R Z7494 u18 18),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4063,Z7672,(R u65 Z26 65)⟩,⟨Z1051,(R (R Z5159 u84 84) u107 107),Z1051,Z1051⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6046 u18 18),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7017,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z4316,Z7809,(R u7 Z309 7)⟩,⟨(R Z1207 u56 56),(R Z5448 u100 100),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2166,(R (R Z6716 u68 68) u80 80),Z2166,Z2166⟩,⟨Z3375,(R Z7194 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R Z518 u12 12),Z4567,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1481,(R (R Z5589 u100 100) u107 107),Z1481,Z1481⟩,⟨(R Z2427 u63 63),(R Z6807 u68 68),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3570,Z7373,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z746 71),Z4984,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),(R (R Z5764 u109 109) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,Z6894,Z2665,Z2665⟩,⟨Z3756,(R (R Z7524 u18 18) u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4102,Z7709,(R u65 Z66 65)⟩,⟨(R (R Z1102 u18 18) u30 30),(R Z5223 u100 100),(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨(R u7 Z1987 7),Z6271,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3071,(R (R Z7068 u18 18) u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),Z4363,Z7845,(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),(R Z5481 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,(R Z6739 u68 68),Z2196,Z2196⟩,⟨Z3428,Z7240,Z3428,Z3428⟩⟩,⟨⟨Z602,(R Z4616 u107 107),Z602,Z602⟩,⟨(R Z1547 u90 90),(R Z5623 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2491,(R Z6830 u68 68),Z2491,Z2491⟩,⟨Z3615,(R Z7418 u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z845 65),(R Z5031 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5794 u107 107) u109 109),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6923,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3801,(R Z7553 u18 18),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4160 u84 84) u109 109),(R Z7745 u28 28),(R Z163 u12 12)⟩,⟨Z1126,(R Z5279 u107 107),Z1126,Z1126⟩,⟨(R u71 Z2023 71),(R Z6410 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3206 126),Z7112,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4415,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1365 u28 28),Z5519,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2248,(R Z6758 u68 68),Z2248,Z2248⟩,⟨Z3473,Z7283,Z3473,Z3473⟩⟩,⟨⟨Z654,Z4674,Z654,Z654⟩,⟨(R u127 Z1589 127),(R Z5665 u100 100),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2560,(R Z6851 u68 68),Z2560,Z2560⟩,⟨Z3658,(R Z7463 u80 80),Z3658,Z3658⟩⟩,⟨⟨Z917,(R Z5066 u84 84),Z917,Z917⟩,⟨Z1787,(R (R Z5828 u109 109) u117 117),Z1787,Z1787⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z6947 u18 18),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩,⟨Z3840,(R Z7594 u28 28),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3899,Z7636,(R u1 Z13 1)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5120 u84 84),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R Z1842 u52 52),(R Z6002 u68 68),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z2947 57),Z6987,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z285,(R Z4220 u107 107),Z7778,Z285⟩,⟨(R u71 Z1171 71),Z5425,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z6611,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3328,Z7163,Z3328,Z3328⟩⟩,⟨⟨Z440,(R (R Z4499 u100 100) u117 117),Z440,Z440⟩,⟨Z1427,(R Z5561 u109 109),Z1427,Z1427⟩,⟨(R u126 Z2386 126),(R (R Z6788 u68 68) u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3533,Z7337,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z707 7),Z4935,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5696 u100 100),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u116 Z2640 116),(R Z6878 u68 68),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3718,(R Z7501 u18 18),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4074 u100 100),Z7677,(R u65 Z30 65)⟩,⟨(R Z1073 u117 117),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u38 Z1930 38),Z6078,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z3018,Z7037,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z316 7),Z4331,Z7818,(R u7 Z316 7)⟩,⟨Z1222,(R Z5464 u107 107),Z1222,Z1222⟩,⟨Z2173,(R (R Z6721 u28 28) u68 68),Z2173,Z2173⟩,⟨Z3384,(R Z7202 u18 18),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z525 76),Z4583,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1490,(R Z5593 u100 100),Z1490,Z1490⟩,⟨Z2454,(R Z6811 u68 68),Z2454,Z2454⟩,⟨Z3589,Z7383,Z3589,Z3589⟩⟩,⟨⟨(R Z754 u80 80),(R Z4995 u100 100),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1704 65),(R Z5770 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6898,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3762,(R (R Z7530 u18 18) u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4115,Z7715,(R u65 Z70 65)⟩,⟨Z1108,(R Z5243 u117 117),Z1108,Z1108⟩,⟨(R u7 Z1995 7),(R Z6330 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7074 u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4376 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),Z5488,(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨Z2206,(R Z6743 u68 68),Z2206,Z2206⟩,⟨Z3445,(R Z7250 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z620,(R (R Z4635 u109 109) u117 117),Z620,Z620⟩,⟨Z1565,(R Z5630 u109 109),Z1565,Z1565⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6834 u68 68),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3619,(R Z7436 u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z853 65),(R Z5038 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5802 u107 107),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6927,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3808,(R Z7568 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4167 u84 84),(R Z7750 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5286 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u38 Z2032 38),Z6427,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7130 u28 28),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4431,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,(R Z5525 u100 100),Z1372,Z1372⟩,⟨Z2256,(R (R Z6764 u68 68) u80 80),Z2256,Z2256⟩,⟨Z3503,(R Z7298 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4688,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 Z1595 127),(R Z5670 u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2585 u18 18) u58 58),(R Z6858 u68 68),(R (R Z2585 u18 18) u58 58),(R (R Z2585 u18 18) u58 58)⟩,⟨Z3670,(R Z7468 u80 80),Z3670,Z3670⟩⟩,⟨⟨Z926,(R (R Z5094 u84 84) u109 109),Z926,Z926⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5839 u117 117),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6951 u18 18),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3859,Z7605,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3927 u100 100),Z7654,(R u1 Z17 1)⟩,⟨Z1028,(R (R Z5131 u84 84) u100 100),Z1028,Z1028⟩,⟨(R u38 Z1876 38),(R Z6014 u68 68),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u121 Z2952 121),(R Z6996 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z295 u102 102),Z4227,Z7797,(R Z295 u102 102)⟩,⟨Z1177,Z5433,Z1177,Z1177⟩,⟨Z2140,Z6639,Z2140,Z2140⟩,⟨Z3351,Z7176,Z3351,Z3351⟩⟩,⟨⟨Z473,(R Z4554 u107 107),Z473,Z473⟩,⟨Z1447,Z5567,Z1447,Z1447⟩,⟨Z2401,(R (R Z6795 u18 18) u68 68),Z2401,Z2401⟩,⟨Z3547,(R Z7359 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z716 7),(R Z4962 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R (R Z5753 u107 107) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2645 116),(R Z6886 u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3729,(R (R Z7512 u18 18) u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4084,(R Z7693 u28 28),(R u65 Z34 65)⟩,⟨Z1079,(R Z5178 u84 84),Z1079,Z1079⟩,⟨(R u38 Z1937 38),(R Z6114 u18 18),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z3032 57),Z7055,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4339 u109 109),Z7823,(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),(R Z5469 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2183,(R Z6726 u68 68),Z2183,Z2183⟩,⟨Z3390,(R Z7212 u18 18),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z582 76),(R Z4594 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1498 u125 125),Z5610,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2472,(R Z6818 u68 68),Z2472,Z2472⟩,⟨Z3596,(R (R Z7404 u18 18) u80 80),Z3596,Z3596⟩⟩,⟨⟨(R Z779 u12 12),(R Z5000 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1714,Z5777,Z1714,Z1714⟩,⟨Z2738,(R Z6903 u18 18),Z2738,Z2738⟩,⟨Z3778,(R Z7541 u18 18),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4124 u84 84),Z7722,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R Z5256 u100 100),Z1114,Z1114⟩,⟨(R u71 Z2010 71),(R Z6370 u18 18),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3120 u128 128),(R Z7078 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4391 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,Z5494,Z1341,Z1341⟩,⟨Z2210,(R Z6748 u68 68),Z2210,Z2210⟩,⟨Z3454,Z7267,Z3454,Z3454⟩⟩,⟨⟨Z628,Z4650,Z628,Z628⟩,⟨(R Z1579 u63 63),Z5638,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2512 57),(R (R Z6842 u28 28) u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,(R (R Z7445 u28 28) u80 80),Z3644,Z3644⟩⟩,⟨⟨Z897,Z5045,Z897,Z897⟩,⟨Z1768,(R Z5809 u107 107),Z1768,Z1768⟩,⟨Z2825,(R Z6933 u80 80),Z2825,Z2825⟩,⟨Z3823,Z7581,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4182 u84 84),(R Z7755 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),Z5292,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2064 120),Z6510,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u127 Z3257 127),Z7139,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4456 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1376,(R Z5530 u100 100),Z1376,Z1376⟩,⟨Z2280,(R Z6773 u68 68),Z2280,Z2280⟩,⟨Z3510,(R Z7302 u80 80),Z3510,Z3510⟩⟩,⟨⟨Z684,Z4704,Z684,Z684⟩,⟨Z1606,(R (R Z5675 u100 100) u107 107),Z1606,Z1606⟩,⟨(R u116 Z2598 116),(R Z6863 u68 68),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3689,(R Z7473 u80 80),Z3689,Z3689⟩⟩,⟨⟨Z940,(R Z5100 u84 84),Z940,Z940⟩,⟨(R Z1817 u107 107),Z5855,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6955 u18 18),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z3863,Z7609,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4050 u84 84),Z7663,(R u65 Z21 65)⟩,⟨Z1044,(R Z5150 u84 84),Z1044,Z1044⟩,⟨Z1897,Z6030,Z1897,Z1897⟩,⟨(R u121 Z2957 121),Z7009,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4239 u117 117),Z7802,(R u7 Z302 7)⟩,⟨Z1193,(R Z5444 u100 100),Z1193,Z1193⟩,⟨(R Z2160 u58 58),Z6675,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3357,(R (R Z7188 u18 18) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z491 u90 90),(R Z4560 u109 109),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1470 u30 30),Z5575,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2408,(R (R Z6800 u18 18) u68 68),Z2408,Z2408⟩,⟨Z3564,Z7366,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z723 7),Z4977,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),(R (R Z5757 u107 107) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2649 116),Z6890,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3738,(R Z7516 u18 18),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4091 u109 109),Z7705,(R u1 Z39 1)⟩,⟨(R (R Z1097 u18 18) u30 30),(R Z5214 u109 109),(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,⟨Z1977,(R Z6178 u18 18),Z1977,Z1977⟩,⟨(R u121 Z3048 121),Z7061,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4344,Z7829,(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),(R Z5475 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2188,(R (R Z6733 u68 68) u80 80),Z2188,Z2188⟩,⟨Z3422,Z7222,Z3422,Z3422⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z4607 u107 107) u117 117),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u126 Z1536 126),Z5615,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6823 u68 68),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3610,(R (R Z7413 u28 28) u80 80),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5025 u107 107) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u38 Z1729 38),(R (R Z5789 u107 107) u109 109),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2744,(R Z6918 u18 18),Z2744,Z2744⟩,⟨Z3784,(R Z7548 u18 18),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4142 u84 84) u100 100),(R Z7741 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1121,(R Z5273 u117 117),Z1121,Z1121⟩,⟨(R u71 Z2018 71),(R Z6379 u18 18),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z3181 62),(R Z7097 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4399,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1359,Z5501,Z1359,Z1359⟩,⟨Z2243,(R Z6753 u68 68),Z2243,Z2243⟩,⟨Z3469,Z7274,Z3469,Z3469⟩⟩,⟨⟨(R Z650 u109 109),(R Z4659 u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u127 Z1583 127),Z5645,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u121 Z2541 121),(R (R Z6847 u28 28) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,(R Z7453 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R Z913 u84 84),(R Z5058 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1776,(R Z5821 u109 109),Z1776,Z1776⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6940 u80 80),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,⟨Z3833,(R Z7590 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z247,Z4196,(R Z7763 u28 28),Z247⟩,⟨(R u7 Z1148 7),(R Z5299 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),(R Z6543 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7148,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4482 u100 100) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1386,(R Z5547 u117 117),Z1386,Z1386⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R Z6780 u68 68) u80 80),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3519,(R Z7309 u18 18),Z3519,Z3519⟩⟩,⟨⟨Z696,(R Z4906 u84 84),Z696,Z696⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5681 u100 100) u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z6868 u68 68),Z2613,Z2613⟩,⟨Z3696,(R Z7478 u80 80),Z3696,Z3696⟩⟩,⟨⟨Z958,(R (R Z5107 u84 84) u109 109),Z958,Z958⟩,⟨Z1823,(R Z5958 u68 68),Z1823,Z1823⟩,⟨(R u57 Z2939 57),Z6964,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3873,Z7615,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3878,Z7622,(R u1 Z7 1)⟩,⟨Z969,(R Z5117 u84 84),Z969,Z969⟩,⟨Z1833,(R Z5982 u68 68),Z1833,Z1833⟩,⟨(R u57 Z2944 57),Z6984,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u38 Z266 38),Z4216,Z7772,(R u38 Z266 38)⟩,⟨(R u71 Z1165 71),(R Z5422 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2099 57),Z6602,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3321,Z7155,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z430 65),(R Z4492 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,(R (R Z5555 u107 107) u117 117),Z1392,Z1392⟩,⟨(R Z2319 u46 46),(R (R Z6785 u68 68) u80 80),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3527,Z7326,Z3527,Z3527⟩⟩,⟨⟨Z703,(R Z4915 u84 84),Z703,Z703⟩,⟨(R Z1654 u128 128),(R Z5691 u100 100),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2634 u52 52),(R Z6874 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3713,(R Z7495 u18 18),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4064,Z7673,(R u65 Z27 65)⟩,⟨Z1054,(R (R Z5163 u84 84) u107 107),Z1054,Z1054⟩,⟨(R u38 Z1925 38),Z6070,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7018,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z310 7),Z4319,Z7811,(R u7 Z310 7)⟩,⟨Z1210,(R Z5449 u100 100),Z1210,Z1210⟩,⟨Z2167,(R (R Z6717 u18 18) u68 68),Z2167,Z2167⟩,⟨Z3376,(R Z7195 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z519,Z4570,Z519,Z519⟩,⟨Z1484,(R (R Z5590 u100 100) u109 109),Z1484,Z1484⟩,⟨(R u127 Z2435 127),(R (R Z6808 u28 28) u68 68),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3572,Z7377,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z748 71),Z4985,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),(R Z5766 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6895,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3757,(R (R Z7525 u18 18) u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4107 u117 117),Z7712,(R u65 Z67 65)⟩,⟨Z1103,Z5225,Z1103,Z1103⟩,⟨(R u7 Z1990 7),(R (R Z6294 u18 18) u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7069 u80 80),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4364,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),(R Z5482 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,(R Z6740 u68 68),Z2198,Z2198⟩,⟨Z3430,Z7241,Z3430,Z3430⟩⟩,⟨⟨Z609,(R Z4623 u109 109),Z609,Z609⟩,⟨Z1553,(R Z5626 u109 109),Z1553,Z1553⟩,⟨(R Z2501 u128 128),(R Z6831 u68 68),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3616,(R Z7427 u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5032 u109 109) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5796 u107 107),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u62 Z2781 62),Z6924,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3803,(R Z7556 u18 18),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z164,(R Z4162 u84 84),(R Z7747 u28 28),Z164⟩,⟨Z1127,(R Z5280 u107 107),Z1127,Z1127⟩,⟨Z2024,(R Z6411 u28 28),Z2024,Z2024⟩,⟨(R u126 Z3207 126),Z7120,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4416,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1368,(R Z5522 u100 100),Z1368,Z1368⟩,⟨Z2250,(R Z6759 u68 68),Z2250,Z2250⟩,⟨Z3498,(R (R Z7293 u18 18) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z657,(R Z4679 u117 117),Z657,Z657⟩,⟨Z1591,(R Z5666 u100 100),Z1591,Z1591⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6852 u68 68),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3661,(R Z7464 u80 80),Z3661,Z3661⟩⟩,⟨⟨Z919,(R Z5067 u84 84),Z919,Z919⟩,⟨Z1788,(R Z5830 u109 109),Z1788,Z1788⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z6948 u18 18),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩,⟨Z3841,(R Z7596 u28 28),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3903 u84 84),Z7637,(R u1 Z14 1)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5121 u84 84),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R Z1843 u52 52),(R Z6006 u68 68),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6993 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z287,(R Z4223 u109 109),Z7779,Z287⟩,⟨(R u71 Z1172 71),(R Z5427 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),Z6614,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3333,Z7167,Z3333,Z3333⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4500 u100 100) u117 117),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u76 Z1430 76),(R (R Z5562 u109 109) u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2390 126),(R (R Z6789 u68 68) u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3534,Z7347,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z710 7),(R Z4954 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5698 u100 100) u117 117),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u116 Z2642 116),(R Z6880 u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3719,(R Z7503 u18 18),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4076 u100 100),(R Z7689 u28 28),(R u65 Z31 65)⟩,⟨(R Z1074 u117 117),(R (R Z5170 u84 84) u109 109),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u38 Z1931 38),Z6079,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z3020 57),Z7045,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4332,Z7819,(R u7 Z317 7)⟩,⟨(R u120 Z1223 120),Z5466,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2175,(R Z6723 u68 68),Z2175,Z2175⟩,⟨Z3385,(R Z7203 u18 18),Z3385,Z3385⟩⟩,⟨⟨(R Z545 u107 107),Z4584,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1495 u125 125),(R Z5596 u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2459,(R Z6812 u68 68),Z2459,Z2459⟩,⟨Z3591,Z7384,Z3591,Z3591⟩⟩,⟨⟨Z768,(R Z4996 u100 100),Z768,Z768⟩,⟨Z1706,Z5772,Z1706,Z1706⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6900,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3763,(R Z7532 u18 18),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4116,Z7717,(R u65 Z71 65)⟩,⟨Z1110,(R (R Z5250 u100 100) u109 109),Z1110,Z1110⟩,⟨(R u7 Z1996 7),(R Z6358 u18 18),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z3105 116),(R Z7075 u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z334,Z4383,Z334,Z334⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5489,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2207,(R Z6744 u68 68),Z2207,Z2207⟩,⟨Z3446,(R Z7256 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z621,(R (R Z4636 u109 109) u117 117),Z621,Z621⟩,⟨Z1574,Z5632,Z1574,Z1574⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6835 u68 68),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3620,(R Z7437 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z854 65),Z5040,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,(R (R Z5803 u107 107) u117 117),Z1765,Z1765⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6928,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3809,Z7571,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4170 u84 84),(R Z7751 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5287 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2035,Z6438,Z2035,Z2035⟩,⟨(R u127 Z3254 127),(R Z7131 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4435 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R Z5526 u100 100),Z1373,Z1373⟩,⟨Z2259,(R Z6767 u68 68),Z2259,Z2259⟩,⟨Z3505,(R Z7299 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4695 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 Z1597 127),(R (R (R Z5672 u100 100) u107 107) u109 109),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R (R Z2586 u18 18) u52 52) u58 58),(R Z6859 u68 68),(R (R (R Z2586 u18 18) u52 52) u58 58),(R (R (R Z2586 u18 18) u52 52) u58 58)⟩,⟨Z3672,(R Z7469 u80 80),Z3672,Z3672⟩⟩,⟨⟨Z928,(R Z5095 u84 84),Z928,Z928⟩,⟨(R Z1814 u100 100),Z5841,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6952 u18 18),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3860,Z7606,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3935,Z7660,(R u1 Z18 1)⟩,⟨Z1032,(R (R Z5132 u84 84) u100 100),Z1032,Z1032⟩,⟨(R u38 Z1879 38),(R Z6015 u68 68),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u121 Z2953 121),(R Z6997 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z296 u102 102),Z4228,Z7798,(R Z296 u102 102)⟩,⟨Z1182,(R Z5435 u109 109),Z1182,Z1182⟩,⟨Z2151,Z6654,Z2151,Z2151⟩,⟨Z3352,(R Z7178 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z479 76),(R Z4555 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1461,Z5570,Z1461,Z1461⟩,⟨Z2402,(R (R (R Z6796 u18 18) u28 28) u68 68),Z2402,Z2402⟩,⟨Z3548,(R Z7361 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z719 7),Z4964,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1674 1),(R Z5754 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2646 116),(R Z6887 u18 18),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3733,(R Z7513 u18 18),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z35,(R Z4086 u107 107),(R Z7696 u28 28),Z35⟩,⟨Z1080,(R Z5181 u84 84),Z1080,Z1080⟩,⟨(R (R u38 Z1945 38) u46 46),Z6138,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u57 Z3033 57),(R Z7058 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4340 u109 109),Z7824,(R u71 Z321 71)⟩,⟨Z1235,Z5471,Z1235,Z1235⟩,⟨Z2185,(R Z6727 u68 68),Z2185,Z2185⟩,⟨Z3412,(R Z7217 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z588 76),(R Z4595 u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1499 u125 125),Z5611,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6819 u28 28) u68 68),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3606,(R (R Z7405 u18 18) u80 80),Z3606,Z3606⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5021 u107 107) u109 109),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u38 Z1723 38),(R Z5779 u117 117),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2740,Z6909,Z2740,Z2740⟩,⟨Z3780,(R Z7542 u18 18),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4131 u84 84),Z7723,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1116,(R Z5269 u109 109),Z1116,Z1116⟩,⟨(R u71 Z2012 71),(R Z6371 u18 18),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7088 u18 18),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4392 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1352,(R Z5495 u117 117),Z1352,Z1352⟩,⟨Z2212,(R (R Z6749 u68 68) u80 80),Z2212,Z2212⟩,⟨Z3455,Z7268,Z3455,Z3455⟩⟩,⟨⟨Z646,Z4651,Z646,Z646⟩,⟨Z1580,(R Z5639 u117 117),Z1580,Z1580⟩,⟨(R u57 Z2518 57),(R (R Z6843 u28 28) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,(R (R Z7446 u28 28) u80 80),Z3645,Z3645⟩⟩,⟨⟨Z909,(R Z5047 u117 117),Z909,Z909⟩,⟨Z1770,(R (R Z5812 u107 107) u117 117),Z1770,Z1770⟩,⟨Z2837,(R Z6937 u80 80),Z2837,Z2837⟩,⟨Z3824,Z7582,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4183 u84 84),(R Z7758 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5294 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2076 120),Z6511,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7145,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4474 u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1377,Z5544,Z1377,Z1377⟩,⟨(R u76 Z2281 76),(R Z6774 u68 68),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3512,(R Z7303 u80 80),Z3512,Z3512⟩⟩,⟨⟨Z686,(R Z4713 u117 117),Z686,Z686⟩,⟨Z1614,(R (R (R Z5676 u100 100) u107 107) u117 117),Z1614,Z1614⟩,⟨(R u116 Z2599 116),(R Z6864 u68 68),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3691,(R Z7474 u80 80),Z3691,Z3691⟩⟩,⟨⟨Z942,(R Z5102 u84 84),Z942,Z942⟩,⟨Z1819,(R Z5858 u117 117),Z1819,Z1819⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6958 u18 18),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨Z3864,Z7612,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4052 u84 84),Z7667,(R u65 Z22 65)⟩,⟨Z1046,(R Z5151 u84 84),Z1046,Z1046⟩,⟨(R (R Z1919 u102 102) u109 109),Z6031,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u121 Z2961 121),Z7010,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4240 u117 117),Z7803,(R u7 Z304 7)⟩,⟨Z1194,(R (R Z5445 u100 100) u107 107),Z1194,Z1194⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6713 u68 68),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3359,(R Z7189 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z509,Z4562,Z509,Z509⟩,⟨(R Z1472 u30 30),Z5579,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2412,(R (R Z6801 u18 18) u68 68),Z2412,Z2412⟩,⟨Z3566,Z7370,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z725 7),(R Z4979 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R Z5759 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2651,(R Z6891 u28 28),Z2651,Z2651⟩,⟨Z3739,(R Z7517 u18 18),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4092 u109 109),Z7706,(R u1 Z40 1)⟩,⟨(R (R Z1098 u18 18) u30 30),Z5216,(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨(R u7 Z1981 7),Z6202,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7062,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4350,Z7831,(R u71 Z326 71)⟩,⟨(R u57 Z1250 57),(R Z5476 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2191,(R (R Z6734 u18 18) u68 68),Z2191,Z2191⟩,⟨Z3424,(R Z7228 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R Z4608 u107 107) u117 117),(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R u76 (R Z597 u68 68) 76) u80 80)⟩,⟨(R u126 Z1541 126),(R (R Z5617 u107 107) u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2481,(R Z6824 u68 68),Z2481,Z2481⟩,⟨Z3611,(R Z7415 u80 80),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z830 1),(R Z5027 u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1746,(R (R Z5790 u107 107) u109 109),Z1746,Z1746⟩,⟨Z2745,Z6919,Z2745,Z2745⟩,⟨Z3786,(R Z7549 u18 18),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4150 u84 84),(R Z7742 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1123,Z5275,Z1123,Z1123⟩,⟨(R u71 Z2019 71),(R Z6382 u18 18),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z7099,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4404,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1361,(R Z5504 u117 117),Z1361,Z1361⟩,⟨Z2244,(R (R Z6754 u28 28) u68 68),Z2244,Z2244⟩,⟨Z3470,Z7275,Z3470,Z3470⟩⟩,⟨⟨(R Z651 u109 109),(R Z4660 u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1585,(R Z5648 u117 117),Z1585,Z1585⟩,⟨(R u121 Z2542 121),(R Z6848 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3653,(R Z7454 u80 80),Z3653,Z3653⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5060 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1777,(R Z5823 u109 109),Z1777,Z1777⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6941 u80 80),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,⟨Z3835,(R Z7591 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z261,Z4199,(R Z7767 u28 28),Z261⟩,⟨(R u7 Z1149 7),Z5301,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),(R Z6547 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7149,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4483 u100 100) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,Z5549,Z1388,Z1388⟩,⟨Z2310,(R (R Z6781 u68 68) u80 80),Z2310,Z2310⟩,⟨Z3521,(R (R Z7310 u18 18) u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z699 u80 80),(R Z4908 u84 84),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1633,(R (R (R Z5683 u100 100) u109 109) u117 117),Z1633,Z1633⟩,⟨Z2625,(R Z6869 u68 68),Z2625,Z2625⟩,⟨Z3707,(R Z7479 u80 80),Z3707,Z3707⟩⟩,⟨⟨(R Z964 u84 84),(R Z5108 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1825,(R Z5962 u68 68),Z1825,Z1825⟩,⟨(R u57 Z2940 57),Z6965,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3874,Z7617,Z3874,Z3874⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36728 ok36728)
