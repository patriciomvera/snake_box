import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s36263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 122055723646996) (lf 57349)) (node (lf 6644129827) (lf 105558888153128) (lf 6644129827) (lf 6644129827)) (node (lf 1035941177416278150) (lf 1103458883646619656) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 974931) (lf 138001460822078) (lf 974931) (lf 974931))) (node (node (lf 9740205152083120300038) (lf 12482723851) (lf 909831583300042778) (lf 9740205152083120300038)) (node (lf 26941055131661) (lf 136351656640566) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 134705073717260) (lf 16040714439) (lf 16040714439)) (node (lf 1941725) (lf 765686706262458376) (lf 1941725) (lf 1941725))) (node (node (lf 1812127763) (lf 981890277923356683) (lf 855785095410728998) (lf 1812127763)) (node (lf 101717107957911) (lf 7379562420672666271798) (lf 101717107957911) (lf 101717107957911)) (node (lf 1117015867454554312) (lf 134701583253530) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3227941) (lf 972852293282758664) (lf 3227941) (lf 3227941))) (node (node (lf 85232590831888008332066826) (lf 105563585773596) (lf 107764488405060) (lf 85232590831888008332066826)) (node (lf 175926223028256) (lf 8486484164185122619456) (lf 175926223028256) (lf 175926223028256)) (node (lf 1099008066820014244) (lf 1103512761596231716) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3424599) (lf 792710507210866700) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597573) (lf 85771235803164) (lf 765694407004733462) (lf 1597573)) (node (lf 125905692565637) (lf 1026937269984591912) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745221) (lf 134702523547656) (lf 57730333745221) (lf 57730333745221)) (node (lf 2056371) (lf 138001997692998) (lf 2056371) (lf 2056371))) (node (node (lf 3020136461) (lf 15033491552) (lf 792721500716531744) (lf 3020136461)) (node (lf 103915728511117) (lf 12885770304) (lf 103915728511117) (lf 103915728511117)) (node (lf 981901281160872082) (lf 1130496974890811412) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3318163) (lf 738665111048454152) (lf 3318163) (lf 3318163))) (node (node (lf 14295474325) (lf 116557561380948) (lf 8781559997477323096102) (lf 14295474325)) (node (lf 9076653868811560468630) (lf 1026920777310191670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 16442523674) (lf 14832853149) (lf 14832853149)) (node (lf 3391789) (lf 999880490532110348) (lf 3391789) (lf 3391789))) (node (node (lf 846764701413179532) (lf 837755298369716252) (lf 130856783380590) (lf 846764701413179532)) (node (lf 4765294659) (lf 8412697192288196706376) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846534) (lf 1130534359494672422) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3514795) (lf 122055186579468) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 102263909990440) (lf 82470352060438) (lf 4630585349)) (node (lf 127005875298467) (lf 1035953265466703912) (lf 127005875298467) (lf 127005875298467)) (node (lf 118760746287240) (lf 134699302060040) (lf 118760746287240) (lf 118760746287240)) (node (lf 8121147447) (lf 138004682096720) (lf 8121147447) (lf 8121147447))) (node (node (lf 81605370723245044590002182) (lf 900819990092513334) (lf 972865487422292000) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 136353669906516) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 137998775828502) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211535) (lf 999892584891760648) (lf 3211535) (lf 3211535))) (node (node (lf 10134659209) (lf 9329000534) (lf 891806190077001770) (lf 10134659209)) (node (lf 1126003273486450858) (lf 8486367067296275890234) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 193520556769312) (lf 1130512368859136032) (lf 193520556769312) (lf 193520556769312)) (node (lf 3522875) (lf 891789696731136012) (lf 3522875) (lf 3522875))) (node (node (lf 12819095703) (lf 94563771711528) (lf 107759119499332) (lf 12819095703)) (node (lf 5704851525) (lf 8412724220483030745172) (lf 5704851525) (lf 5704851525)) (node (lf 13282196222757368004680) (lf 1103512761998884906) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3441003) (lf 909808493555564564) (lf 3441003) (lf 3441003)))) (node (node (node (lf 7231862348606289805445) (lf 11543085067) (lf 765703198936973338) (lf 7231862348606289805445)) (node (lf 10920688686960707141640) (lf 136350985551916) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 5033730061) (lf 1130496974353940492) (lf 5033730061) (lf 5033730061)) (node (lf 1693419988130267224) (lf 630578721601978376) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 2214731785) (lf 954865381221548043) (lf 101166076264484) (lf 2214731785)) (node (lf 3691405347) (lf 126459138850916) (lf 3691405347) (lf 3691405347)) (node (lf 66526426882121) (lf 1130512368188047382) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244315) (lf 7305793433487435923464) (lf 3244315) (lf 3244315))) (node (node (lf 14563942537) (lf 1117015862219309152) (lf 96764003221552) (lf 14563942537)) (node (lf 34638576148527) (lf 9150566947541339553850) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789635) (lf 134702523777060) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 720652913172807692) (lf 3342663) (lf 3342663))) (node (node (lf 15100813469) (lf 954863182198259752) (lf 1071967769371410506) (lf 15100813469)) (node (lf 1026937276696404100) (lf 136347495776342) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 61030076833871) (lf 16443179088) (lf 61030076833871) (lf 61030076833871)) (node (lf 3506553) (lf 747678908983590932) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548869) (lf 102263909990407) (lf 82468741005334) (lf 548869)) (node (lf 15235063971) (lf 105560230330408) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 1130485978969063432) (lf 48933166964805) (lf 48933166964805)) (node (lf 13651122103079349665842) (lf 1103492972534120516) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 900799099506311300) (lf 12886040640) (lf 118753162035226) (lf 900799099506311300)) (node (lf 1351106279510458404) (lf 119859250413626) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6510223433) (lf 1130534357749841932) (lf 6510223433) (lf 6510223433)) (node (lf 7986864191) (lf 122054917701640) (lf 7986864191) (lf 7986864191))) (node (node (lf 12013723795) (lf 1116998270033264704) (lf 101166210482214) (lf 12013723795)) (node (lf 135802102669479) (lf 8265006136212335362102) (lf 135802102669479) (lf 135802102669479)) (node (lf 190221619183642) (lf 16845832218) (lf 190221619183642) (lf 190221619183642)) (node (lf 3211559) (lf 5903624713299868942348) (lf 3211559) (lf 3211559))) (node (node (lf 18143888236565) (lf 119857237147676) (lf 108864000032838) (lf 18143888236565)) (node (lf 106115691389105) (lf 8486529200181396406336) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029942616103) (lf 101166210785318) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277145) (lf 101164465651724) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597575) (lf 1035913685531148316) (lf 909828289865531414) (lf 1597575)) (node (lf 125355399856260) (lf 123151745466408) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933703852041) (lf 1103489669972656136) (lf 48933703852041) (lf 48933703852041)) (node (lf 9224480056518695862450) (lf 1103500669518282826) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6346382602072256233604) (lf 15436144742) (lf 101165807829024) (lf 6346382602072256233604)) (node (lf 8707709976289488486564) (lf 119860189937736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12544308436063486623764) (lf 1130507970007253012) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3178761) (lf 7010510420318724866056) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 1026937269984591883) (lf 122056931606566) (lf 1237015)) (node (lf 16711688377) (lf 9150593966940080570422) (lf 16711688377) (lf 16711688377)) (node (lf 1008927827197329564) (lf 1130493677161185312) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3211569) (lf 6272568601973985820684) (lf 3211569) (lf 3211569))) (node (node (lf 990895282651824268) (lf 8412616103305648078876) (lf 999907981678657598) (lf 990895282651824268)) (node (lf 5033746499) (lf 8486511190180933402696) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720617126) (lf 1130507971483648042) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457381) (lf 122055186776076) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630683653) (lf 116557561364520) (lf 738678302235164698) (lf 4630683653)) (node (lf 126456052375686) (lf 1117019159478976552) (lf 126456052375686) (lf 126456052375686)) (node (lf 6107521091) (lf 666609718516678668) (lf 6107521091) (lf 6107521091)) (node (lf 7986798679) (lf 14899126376) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695889) (lf 100064886964278) (lf 828753601907441700) (lf 1695889)) (node (lf 35737416622121) (lf 15435874390) (lf 35737416622121) (lf 35737416622121)) (node (lf 65426780905495) (lf 1130493676490096662) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326223) (lf 891813890416492552) (lf 3326223) (lf 3326223))) (node (node (lf 12416458903) (lf 1008926172627337306) (lf 122057200042026) (lf 12416458903)) (node (lf 12685107357) (lf 8265042167208377647162) (lf 12685107357) (lf 12685107357)) (node (lf 123710025179297) (lf 137999447359520) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375425) (lf 122055186137100) (lf 3375425) (lf 3375425))) (node (node (lf 1318945) (lf 13422362664) (lf 972886377069412422) (lf 1318945)) (node (lf 117111478853827) (lf 9150611997831264501844) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030076801067) (lf 1130514568956166192) (lf 61030076801067) (lf 61030076801067)) (node (lf 3309935) (lf 6051252713483388846100) (lf 3309935) (lf 3309935)))) (node (node (node (lf 319495) (lf 837764092583575563) (lf 101166478606362) (lf 319495)) (node (lf 90067113590792198824411146) (lf 1026915279752052780) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 182524299477004) (lf 1130507969470382092) (lf 182524299477004) (lf 182524299477004)) (node (lf 1121531563521802424) (lf 6493920521460625080328) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5436088337) (lf 981886979388424203) (lf 999906880422182948) (lf 5436088337)) (node (lf 12550824099) (lf 136354877866086) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769417) (lf 1103500666028621846) (lf 66526963769417) (lf 66526963769417)) (node (lf 3391773) (lf 882780300735184904) (lf 3391773) (lf 3391773))) (node (node (lf 972865490509791368) (lf 1117018061242564708) (lf 891817192172601406) (lf 972865490509791368)) (node (lf 106115691405495) (lf 8265042170506912530496) (lf 106115691405495) (lf 106115691405495)) (node (lf 1876069) (lf 1103489671851704356) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 7231862344203410636812) (lf 3178833) (lf 3178833))) (node (node (lf 12953329809) (lf 1035927976698888232) (lf 130856782774352) (lf 12953329809)) (node (lf 47834058006599) (lf 1035947768177016922) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911055) (lf 16846143672) (lf 16040911055) (lf 16040911055)) (node (lf 3375485) (lf 855785094202769428) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 286739) (lf 10469212171) (lf 7305631311597431685142) (lf 286739)) (node (lf 12013887651) (lf 981894675969933352) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874311) (lf 1130491476527284232) (lf 57729796874311) (lf 57729796874311)) (node (lf 2007251) (lf 134703328591940) (lf 2007251) (lf 2007251))) (node (node (lf 352267) (lf 14227767307) (lf 6272631663363885400096) (lf 352267)) (node (lf 103915728511147) (lf 136351925076026) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107603027) (lf 137998641610772) (lf 6107603027) (lf 6107603027)) (node (lf 25636487230) (lf 999887087333539848) (lf 25636487230) (lf 25636487230))) (node (node (lf 46731190509587) (lf 1008916276754251848) (lf 1071957877524906022) (lf 46731190509587)) (node (lf 100617327796375) (lf 9150449851752004452406) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066955) (lf 138001997414426) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326247) (lf 6493920523659648335884) (lf 3326247) (lf 3326247))) (node (node (lf 1279039888305635340) (lf 10469851164) (lf 122059348181066) (lf 1279039888305635340)) (node (lf 106115557105825) (lf 8412670170690432434248) (lf 106115557105825) (lf 106115557105825)) (node (lf 108203214782563297027211302) (lf 1130512369261789222) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473755) (lf 855760900383555596) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335443) (lf 94567328481320) (lf 855766397941694486) (lf 1335443)) (node (lf 30239321546787) (lf 136347495612456) (lf 30239321546787) (lf 30239321546787)) (node (lf 110514274869385) (lf 1103492968507588616) (lf 110514274869385) (lf 110514274869385)) (node (lf 958549) (lf 134703731245130) (lf 958549) (lf 958549))) (node (node (lf 774704907278172292) (lf 868363) (lf 7305793446681575456800) (lf 774704907278172292)) (node (lf 8707709976289488437388) (lf 13422641224) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510330785989) (lf 1103492969312894996) (lf 121510330785989) (lf 121510330785989)) (node (lf 3293449) (lf 999890385868472328) (lf 3293449) (lf 3293449))) (node (node (lf 10256777044239291965446) (lf 1117009265149542484) (lf 855785095679164458) (lf 10256777044239291965446)) (node (lf 1414164371814629418) (lf 1035927976967716918) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1008928926708908190) (lf 1130496975696117792) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326257) (lf 720652908340920332) (lf 3326257) (lf 3326257))) (node (node (lf 2214846487) (lf 1008892084881113116) (lf 104460584615998) (lf 2214846487)) (node (lf 15235326147) (lf 9150611991234194735176) (lf 15235326147) (lf 15235326147)) (node (lf 57731273498665) (lf 1130512369530224682) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408231) (lf 675621314945531924) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11074084997) (lf 123154362794024) (lf 855771894291628058) (lf 11074084997)) (node (lf 57727112241189) (lf 109962706092076) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233317385788735498) (lf 1130485979237498892) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130743) (lf 630578716367486984) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695879) (lf 1035927978913873974) (lf 828755800930730020) (lf 1695879)) (node (lf 11215908654132681342992) (lf 125358956118106) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104419557713690646) (lf 1130496975025029142) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3162391) (lf 101164197412872) (lf 3162391) (lf 3162391))) (node (node (lf 14564139159) (lf 119856096428122) (lf 101166881767472) (lf 14564139159)) (node (lf 864795044787617948) (lf 9150485882748046737466) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123709958095008) (lf 134700912672800) (lf 123709958095008) (lf 123709958095008)) (node (lf 3506497) (lf 6272613637970259607564) (lf 3506497) (lf 3506497))) (node (node (lf 10625756950164884652048) (lf 15033172008) (lf 972886378143219782) (lf 10625756950164884652048)) (node (lf 117111478853765) (lf 1026943867054456918) (lf 117111478853765) (lf 117111478853765)) (node (lf 1630363545429098538) (lf 134702926594110) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3391859) (lf 7010483405318030360596) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1368199) (lf 1026915282369413164) (lf 96762392346650) (lf 1368199)) (node (lf 102815948431523) (lf 109963377180726) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449747535) (lf 1103492968776024076) (lf 7449747535) (lf 7449747535)) (node (lf 2056379) (lf 666607518621007880) (lf 2056379) (lf 2056379))) (node (node (lf 11879456909) (lf 1026922978950807610) (lf 999917875538624548) (lf 11879456909)) (node (lf 34638307680279) (lf 7822257256844736544822) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101272277) (lf 137998776467478) (lf 15101272277) (lf 15101272277)) (node (lf 3522845) (lf 999907978054778888) (lf 3522845) (lf 3522845))) (node (node (lf 972878685320413320) (lf 10469310492) (lf 122058542874686) (lf 972878685320413320)) (node (lf 864796144299327646) (lf 954868679890862144) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 13134604253569890156580) (lf 1130514568150859812) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3342673) (lf 828753600296828940) (lf 3342673) (lf 3342673))) (node (node (lf 8265006124671624773776) (lf 102260353220648) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217821735768226848774) (lf 1026943867457142880) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15973843120) (lf 1130512370872401982) (lf 15973843120) (lf 15973843120)) (node (lf 3473789) (lf 999907978860085268) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1106053) (lf 900805696709787676) (lf 999890386807996438) (lf 1106053)) (node (lf 55528357437477) (lf 109958276907048) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729259986953) (lf 1130494775062216712) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023635) (lf 1103500669249847366) (lf 2023635) (lf 2023635))) (node (node (lf 1663115) (lf 1138774) (lf 7305658338692754096160) (lf 1663115)) (node (lf 130303739125901) (lf 119859653066816) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916739) (lf 1130493676355878932) (lf 14295916739) (lf 14295916739)) (node (lf 3227907) (lf 828752500516749320) (lf 3227907) (lf 3227907))) (node (node (lf 10537312403) (lf 1117002667811340360) (lf 891803991053746214) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 8043735279319965663286) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020867820241098) (lf 134704670638106) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3244331) (lf 7305577262904345001996) (lf 3244331) (lf 3244331))) (node (node (lf 103914654638221) (lf 7379517370382741323804) (lf 12348883024) (lf 103914654638221)) (node (lf 869299194305052832) (lf 1026930672914841672) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 135805726941383) (lf 1130522264866586662) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375457) (lf 909804095912099852) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1089541) (lf 100059182333963) (lf 891795196571336726) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 1026943867054456872) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 972888033719779464) (lf 1103500665089097736) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023543) (lf 16443490384) (lf 2023543) (lf 2023543))) (node (node (lf 647185) (lf 16644137080) (lf 909815092638990368) (lf 647185)) (node (lf 7449485359) (lf 123159530176596) (lf 7449485359) (lf 7449485359)) (node (lf 121510330671253) (lf 138003608666132) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244301) (lf 7010528434717234380808) (lf 3244301) (lf 3244301))) (node (node (lf 12282224791) (lf 125353386082390) (lf 101166479114282) (lf 12282224791)) (node (lf 105015911276715) (lf 864793388808405050) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610177917086) (lf 1103486373048336416) (lf 122610177917086) (lf 122610177917086)) (node (lf 3391803) (lf 792710503452590092) (lf 3391803) (lf 3391803))) (node (node (lf 4228112407) (lf 8486529180390187106332) (lf 891820483728162884) (lf 4228112407)) (node (lf 14161633475) (lf 1008922871206690900) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738633) (lf 1130522265135022122) (lf 66527500738633) (lf 66527500738633)) (node (lf 3228009) (lf 101165002080276) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13221601413) (lf 126452897726504) (lf 87966299193370) (lf 13221601413)) (node (lf 26940786647049) (lf 123156845821996) (lf 26940786647049) (lf 26940786647049)) (node (lf 119860392116362) (lf 1130491476795719692) (lf 119860392116362) (lf 119860392116362)) (node (lf 66528440295513) (lf 6493884492663606050824) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1140957193) (lf 864793387331960843) (lf 7010555471708161441828) (lf 1140957193)) (node (lf 12953460881) (lf 125359358771296) (lf 12953460881) (lf 12953460881)) (node (lf 48934106603593) (lf 1103486372377247766) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293463) (lf 855758701360300040) (lf 3293463) (lf 3293463))) (node (node (lf 12416360585) (lf 123154362876000) (lf 909823887121399856) (lf 12416360585)) (node (lf 4362592315) (lf 1008908577555529786) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 1130494776941264932) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 7305631306099873546252) (lf 3211591) (lf 3211591))) (node (node (lf 12953329823) (lf 16643981352) (lf 111057654382666) (lf 12953329823)) (node (lf 954873085387358340) (lf 1035953265466703958) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1941677) (lf 138001998348358) (lf 1941677) (lf 1941677)) (node (lf 3375481) (lf 720657309608706068) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9740061023700435124228) (lf 12214919222) (lf 12348686362) (lf 9740061023700435124228)) (node (lf 837764100167843978) (lf 123157516910646) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893198023) (lf 137998105182220) (lf 13893198023) (lf 13893198023)) (node (lf 2056381) (lf 675614716265152520) (lf 2056381) (lf 2056381))) (node (node (lf 792721505079361672) (lf 1116994971498381370) (lf 7453250308979743342630) (lf 792721505079361672)) (node (lf 11437512784544503578662) (lf 8412553067204515938358) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930377) (lf 134701180551194) (lf 136904298930377) (lf 136904298930377)) (node (lf 3277089) (lf 972852292208951304) (lf 3277089) (lf 3277089))) (node (node (lf 50029859659795) (lf 1008892084880736284) (lf 909834889216999492) (lf 50029859659795)) (node (lf 105015844192414) (lf 1008911876090413120) (lf 105015844192414) (lf 105015844192414)) (node (lf 1099008066820260036) (lf 134705073913892) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3473749) (lf 7453250294686092181516) (lf 3473749) (lf 3473749))) (node (node (lf 2886000675) (lf 1035930175722176552) (lf 2886000675) (lf 2886000675)) (node (lf 127007486173379) (lf 1117018059967381604) (lf 127007486173379) (lf 127007486173379)) (node (lf 974965) (lf 1103500668712976446) (lf 974965) (lf 974965)) (node (lf 3383707) (lf 972858889278717972) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 90117) (lf 3539327) (lf 720658405899059222) (lf 90117)) (node (lf 11208532131) (lf 1008911876090232872) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 1130480481410842632) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974899) (lf 1130534361105285182) (lf 974899) (lf 974899))) (node (node (lf 9731907717) (lf 12483387450) (lf 104458973855770) (lf 9731907717)) (node (lf 24741897609229) (lf 105565599039546) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 138003608600588) (lf 16040845519) (lf 16040845519)) (node (lf 1941693) (lf 882780298318921736) (lf 1941693) (lf 1941693))) (node (node (lf 10134659219) (lf 1008911876090232843) (lf 882806693175001126) (lf 10134659219)) (node (lf 105015777091751) (lf 7822284278442500816950) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 138000118136858) (lf 1794139) (lf 1794139)) (node (lf 3260709) (lf 122054918340616) (lf 3260709) (lf 3260709))) (node (node (lf 85232590957989897477251082) (lf 109961632350236) (lf 108863999836230) (lf 85232590957989897477251082)) (node (lf 175926222913568) (lf 9150566950839874437184) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 1130534359360454692) (lf 1892455) (lf 1892455)) (node (lf 3490135) (lf 855785093665898508) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1138823) (lf 981870490002604060) (lf 792716003158392854) (lf 1138823)) (node (lf 94569074278532) (lf 1035944469373550632) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166948361) (lf 138001058430984) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859795) (lf 1130534361642156102) (lf 1859795) (lf 1859795))) (node (node (lf 80999653353768227677749252) (lf 15033524320) (lf 792721502327144480) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 136352327729216) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 1130500273425743892) (lf 1744981) (lf 1744981)) (node (lf 3449251) (lf 999889286356828168) (lf 3449251) (lf 3449251))) (node (node (lf 14295408773) (lf 981901273039798283) (lf 91266445082662) (lf 14295408773)) (node (lf 12953526455) (lf 1116992771199778870) (lf 12953526455) (lf 12953526455)) (node (lf 15101305045) (lf 16845176858) (lf 15101305045) (lf 15101305045)) (node (lf 3457325) (lf 666609717644263436) (lf 3457325) (lf 3457325))) (node (node (lf 990879889489035404) (lf 9150422815860589019164) (lf 130854232637544) (lf 990879889489035404)) (node (lf 5033730115) (lf 981894677043822664) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720846502) (lf 1130500274902138922) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375461) (lf 76972793921548) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1409392645) (lf 109960223064104) (lf 999917874599100438) (lf 1409392645)) (node (lf 100066766635142) (lf 125351439925288) (lf 100066766635142) (lf 100066766635142)) (node (lf 1663051) (lf 137997836943368) (lf 1663051) (lf 1663051)) (node (lf 974951) (lf 134705074339928) (lf 974951) (lf 974951))) (node (node (lf 1187979) (lf 954863185621057590) (lf 122056528953376) (lf 1187979)) (node (lf 7449468967) (lf 14630469718) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834291348) (lf 1103469879702585366) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244303) (lf 828759097586614280) (lf 3244303) (lf 3244303))) (node (node (lf 12416376981) (lf 136348502523990) (lf 891806191687614506) (lf 12416376981)) (node (lf 1126004372998078634) (lf 864793390150582330) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 193520556703776) (lf 1103492970118201376) (lf 193520556703776) (lf 193520556703776)) (node (lf 3244351) (lf 909804095509053452) (lf 3244351) (lf 3244351))) (node (node (lf 14966579351) (lf 1026915279751708712) (lf 972885278631592004) (lf 14966579351)) (node (lf 6778593349) (lf 8486511196778003169364) (lf 6778593349) (lf 6778593349)) (node (lf 13282128667113555558440) (lf 1130534359763107882) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3457387) (lf 81369229377556) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1105927) (lf 11543863340) (lf 101166210138138) (lf 1105927)) (node (lf 1400875) (lf 7379517379178834346028) (lf 1400875) (lf 1400875)) (node (lf 5436383245) (lf 1130500272888872972) (lf 5436383245) (lf 5436383245)) (node (lf 136905775325369) (lf 666607513386516488) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288473609) (lf 954865384912748602) (lf 122058140057636) (lf 3288473609)) (node (lf 12550856883) (lf 15301689444) (lf 12550856883) (lf 12550856883)) (node (lf 53332287332425) (lf 1130514567211335702) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277083) (lf 882780299124572168) (lf 3277083) (lf 3277083))) (node (node (lf 14564139169) (lf 1035953267949748324) (lf 1071953475720052784) (lf 14564139169)) (node (lf 34638576148511) (lf 9150593969139103825978) (lf 34638576148511) (lf 34638576148511)) (node (lf 15369789603) (lf 138001058660388) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 6272631652368769122316) (lf 3195211) (lf 3195211))) (node (node (lf 106113677893777) (lf 100061329932328) (lf 122060286918736) (lf 106113677893777)) (node (lf 1630279) (lf 1008926170412744794) (lf 1630279) (lf 1630279)) (node (lf 7449960527) (lf 16845832272) (lf 7449960527) (lf 7449960527)) (node (lf 3539321) (lf 7010528441314304147476) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 155659) (lf 85771235426332) (lf 82470351618070) (lf 155659)) (node (lf 11476983971) (lf 1116998268757737512) (lf 11476983971) (lf 11476983971)) (node (lf 57729259987013) (lf 134699301421064) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023669) (lf 134703328395332) (lf 2023669) (lf 2023669))) (node (node (lf 1138699) (lf 13422878792) (lf 6979977242) (lf 1138699)) (node (lf 1351104630041640972) (lf 123157785346106) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12396644407632502259728) (lf 1103464382010146836) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 25636552814) (lf 6125039683181291503624) (lf 25636552814) (lf 25636552814))) (node (node (lf 14161207443) (lf 954873081225707592) (lf 972878685722574886) (lf 14161207443)) (node (lf 135802102669463) (lf 8412580088802280210486) (lf 135802102669463) (lf 135802102669463)) (node (lf 190221619118106) (lf 134702925594650) (lf 190221619118106) (lf 190221619118106)) (node (lf 3227943) (lf 6051198665889813790732) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236557) (lf 123155772080156) (lf 1071965575314260038) (lf 18143888236557)) (node (lf 106115691389089) (lf 1026926275271098432) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731273252903) (lf 134702523793446) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359067) (lf 972878683977744396) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1204363) (lf 85769020735499) (lf 101165136740374) (lf 1204363)) (node (lf 1026915284114751620) (lf 125351037157416) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 1130511267736879112) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007157) (lf 1130522267282505802) (lf 2007157) (lf 2007157))) (node (node (lf 702640716170477700) (lf 15435874315) (lf 101165808025632) (lf 702640716170477700)) (node (lf 8707655931444491223180) (lf 123158724870216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544308434414017740820) (lf 1103489670777962516) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3211529) (lf 7305658325498614562824) (lf 3211529) (lf 3211529))) (node (node (lf 10256632915856606773254) (lf 1035944471588290644) (lf 1071978768245833766) (lf 10256632915856606773254)) (node (lf 136352328261814) (lf 8486529194683838267446) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025195727) (lf 1103473178908606496) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244337) (lf 828744804203675660) (lf 3244337) (lf 3244337))) (node (node (lf 8117414157133615890572) (lf 8486403079600620503068) (lf 891817186803892286) (lf 8117414157133615890572)) (node (lf 13356277955) (lf 1008916274808094792) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 1103489672254357546) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506533) (lf 675621309711040532) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630814725) (lf 9060401192) (lf 747685501624123418) (lf 4630814725)) (node (lf 1035927981061849222) (lf 136347495776296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7181393995) (lf 1103463281961631756) (lf 7181393995) (lf 7181393995)) (node (lf 7986798647) (lf 16846143592) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302667) (lf 981884783653765174) (lf 747687703466000420) (lf 1302667)) (node (lf 35737416605737) (lf 868438) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104419557713788998) (lf 1103473178237517846) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3195157) (lf 101164197216264) (lf 3195157) (lf 3195157))) (node (node (lf 14563942551) (lf 1026940568519524363) (lf 855785096081817648) (lf 14563942551)) (node (lf 12953559213) (lf 8412616119798322495546) (lf 12953559213) (lf 12953559213)) (node (lf 123709890961569) (lf 1103500666699710496) (lf 123709890961569) (lf 123709890961569)) (node (lf 3408193) (lf 76972793479180) (lf 3408193) (lf 3408193))) (node (node (lf 53330676293663) (lf 14227767336) (lf 122059078893638) (lf 53330676293663)) (node (lf 125907571876035) (lf 1117009263874359380) (lf 125907571876035) (lf 125907571876035)) (node (lf 61030076604459) (lf 138000521101360) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342703) (lf 6125039689778361270292) (lf 3342703) (lf 3342703)))) (node (node (node (lf 581639) (lf 837764098019508268) (lf 855777391849848858) (lf 581639)) (node (lf 90068884478223274941366282) (lf 8486529189186280128556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1103489670241091596) (lf 1695823) (lf 1695823)) (node (lf 1121531563521802424) (lf 7305577260705321746440) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5436219409) (lf 981886982677020730) (lf 882795693897973796) (lf 5436219409)) (node (lf 12550824083) (lf 16643981418) (lf 12550824083) (lf 12550824083)) (node (lf 12691792317210438565960) (lf 134705073799190) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3440925) (lf 7453376393276635529224) (lf 3440925) (lf 3440925))) (node (node (lf 972878685320429716) (lf 126453166194790) (lf 909831590682116158) (lf 972878685320429716)) (node (lf 106115691405471) (lf 8412616123096857378880) (lf 106115691405471) (lf 106115691405471)) (node (lf 57731139018789) (lf 1103490771363348516) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211601) (lf 738667311682322444) (lf 3211601) (lf 3211601))) (node (node (lf 15100813457) (lf 1116992771199516712) (lf 122060287049816) (lf 15100813457)) (node (lf 56630687899719) (lf 9150621008329054142554) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040902862) (lf 16443179112) (lf 16040902862) (lf 16040902862)) (node (lf 3391869) (lf 101165002522644) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548883) (lf 10470121500) (lf 720658409120333846) (lf 548883)) (node (lf 15235113123) (lf 1008916274136809512) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453641) (lf 1103472077786349576) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007219) (lf 1130514570432561222) (lf 2007219) (lf 2007219))) (node (node (lf 614411) (lf 14228217940) (lf 7305649331493499338784) (lf 614411)) (node (lf 97318390292621) (lf 109964048269376) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 1103469879568367636) (lf 6107619411) (lf 6107619411)) (node (lf 3162371) (lf 720650714149552136) (lf 3162371) (lf 3162371))) (node (node (lf 46731190509573) (lf 1008916277022687304) (lf 7969849215037097885734) (lf 46731190509573)) (node (lf 105015642742935) (lf 8265042165009354391606) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675210) (lf 138002265882650) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424553) (lf 828743704692031500) (lf 3424553) (lf 3424553))) (node (node (lf 1279038238836817932) (lf 136349911810076) (lf 111063023288394) (lf 1279038238836817932)) (node (lf 106115288670369) (lf 8486457146985404858440) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526599) (lf 1130514568285077542) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490139) (lf 855760901994168332) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597587) (lf 327691) (lf 999903580947726358) (lf 1597587)) (node (lf 30239724216359) (lf 1008926169741606952) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125705) (lf 1130514566271811592) (lf 119310502125705) (lf 119310502125705)) (node (lf 2040053) (lf 138002266128458) (lf 2040053) (lf 2040053))) (node (node (lf 139271) (lf 1138794) (lf 891800692518862880) (lf 139271)) (node (lf 3288719403) (lf 136352864600136) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 1130514567077117972) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326217) (lf 747672311913824264) (lf 3326217) (lf 3326217))) (node (node (lf 84023517546408279781031942) (lf 119852807929867) (lf 909828291207708714) (lf 84023517546408279781031942)) (node (lf 1414164371814629402) (lf 9150620988537844842550) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123160269373598) (lf 1130500274231050272) (lf 123160269373598) (lf 123160269373598)) (node (lf 3424567) (lf 738667307118837772) (lf 3424567) (lf 3424567))) (node (node (lf 4228128799) (lf 1116978477548617756) (lf 999917877283455038) (lf 4228128799)) (node (lf 13624729795) (lf 9150620998433449492552) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755017) (lf 1130514568553513002) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424615) (lf 738671705165348884) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221568645) (lf 123154631229480) (lf 882793492458504218) (lf 13221568645)) (node (lf 26940786663433) (lf 116559775957036) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410416439491) (lf 134699569856524) (lf 120410416439491) (lf 120410416439491)) (node (lf 16577781943) (lf 5903588682303826657288) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695903) (lf 1035927979182309430) (lf 7010528450110397169700) (lf 1695903)) (node (lf 11215908654132681310224) (lf 126458467762266) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12618104419007622332438) (lf 1130500273559961622) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3211543) (lf 7231979435594699227144) (lf 3211543) (lf 3211543))) (node (node (lf 10805747849) (lf 1117012563684425818) (lf 855780691592855600) (lf 10805747849)) (node (lf 1564735) (lf 954865381355978810) (lf 1564735) (lf 1564735)) (node (lf 123709958062240) (lf 137999447556128) (lf 123709958062240) (lf 123709958062240)) (node (lf 3522881) (lf 828750301761896460) (lf 3522881) (lf 3522881))) (node (node (lf 10625756967207516225552) (lf 15301640232) (lf 122059079090246) (lf 10625756967207516225552)) (node (lf 125907571875973) (lf 1035951066443415638) (lf 125907571875973) (lf 125907571875973)) (node (lf 1630363545428901930) (lf 138001461477438) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3424627) (lf 7231844334202947633172) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1630343) (lf 1035922481624170540) (lf 104465953177626) (lf 1630343)) (node (lf 837764100167843978) (lf 116560447045686) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302214727) (lf 1130514566540247052) (lf 5302214727) (lf 5302214727)) (node (lf 3113076) (lf 6272568599774962565128) (lf 3113076) (lf 3113076))) (node (node (lf 10805715081) (lf 1035930178205564986) (lf 122056797388836) (lf 10805715081)) (node (lf 34638307581975) (lf 837769592020877366) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762026697) (lf 1130534358420930582) (lf 136903762026697) (lf 136903762026697)) (node (lf 3178785) (lf 891787499989942280) (lf 3178785) (lf 3178785))) (node (node (lf 50029859676187) (lf 837755296490520604) (lf 104465953521726) (lf 50029859676187)) (node (lf 105565935583414) (lf 8265096213702441074752) (lf 105565935583414) (lf 105565935583414)) (node (lf 13134604255219358924836) (lf 134701180911652) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3375445) (lf 747674510937079820) (lf 3375445) (lf 3375445))) (node (node (lf 1335331) (lf 981886979388424232) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 9150621011627589025888) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15973843120) (lf 909831586185822270) (lf 15973843120) (lf 15973843120)) (node (lf 3506557) (lf 891794097059708948) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138821) (lf 954848888546885643) (lf 828755799991205910) (lf 1138821)) (node (lf 10773096719422698307588) (lf 1117002666804314152) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 48933703852101) (lf 1103475376321282056) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023603) (lf 134705074192454) (lf 2023603) (lf 2023603))) (node (node (lf 1155085) (lf 14630838362) (lf 747685506053357600) (lf 1155085)) (node (lf 103915728511141) (lf 123158187999296) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295916691) (lf 1103473178103300116) (lf 14295916691) (lf 14295916691)) (node (lf 3252619) (lf 7010501413119470108680) (lf 3252619) (lf 3252619))) (node (node (lf 14295408787) (lf 1117002668079775816) (lf 999907980068044838) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 8265096208204882935862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331868874) (lf 138003205521434) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260715) (lf 7453151215494289850380) (lf 3260715) (lf 3260715))) (node (node (lf 121506840682637) (lf 7822239228152575868956) (lf 122060287705176) (lf 121506840682637)) (node (lf 869299194036617376) (lf 1035937872303800392) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 135805726941351) (lf 134705073930278) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408225) (lf 999910177346502668) (lf 3408225) (lf 3408225)))) (node (node (node (lf 872488965) (lf 100064886702120) (lf 909809593470238742) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 1035951066443415592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 110514207752328) (lf 1130522262853320712) (lf 110514207752328) (lf 110514207752328)) (node (lf 991351) (lf 16846143568) (lf 991351) (lf 991351))) (node (node (lf 385055) (lf 837769590141796363) (lf 972865486348484640) (lf 385055)) (node (lf 3154468903) (lf 125358553464916) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406084) (lf 134700107366420) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260685) (lf 7231889363602151653384) (lf 3260685) (lf 3260685))) (node (node (lf 100615985488019) (lf 125353654517846) (lf 7453340383171314171946) (lf 100615985488019)) (node (lf 9224227824150620029098) (lf 8043645209526441345082) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 1130507970812559392) (lf 1843297) (lf 1843297)) (node (lf 3440955) (lf 101164465209356) (lf 3440955) (lf 3440955))) (node (node (lf 10805829783) (lf 1116978477548781596) (lf 7969885260326791331908) (lf 10805829783)) (node (lf 15235375299) (lf 1026937269984608340) (lf 15235375299) (lf 15235375299)) (node (lf 66527500738601) (lf 138003608846378) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309929) (lf 855765297221812244) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11074183301) (lf 126453166161960) (lf 972865486348091418) (lf 11074183301)) (node (lf 57727649128485) (lf 125355869110316) (lf 57727649128485) (lf 57727649128485)) (node (lf 981897982089117834) (lf 1103472078054785036) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13872496543863466164312) (lf 7010393326728413020168) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214731789) (lf 864793392365174842) (lf 855785095276511268) (lf 2214731789)) (node (lf 105564995944592) (lf 126458870415456) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526426882133) (lf 1130507970141470742) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326231) (lf 999903580008202248) (lf 3326231) (lf 3326231))) (node (node (lf 14563844233) (lf 123152416636939) (lf 909823888732012592) (lf 14563844233)) (node (lf 35738356211759) (lf 1026922976333447226) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181475939) (lf 1103475378200330276) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 7453205258689818394636) (lf 3227975) (lf 3227975))) (node (node (lf 15100813471) (lf 837769590141796392) (lf 999917878088761418) (lf 15100813471)) (node (lf 1026930679425286276) (lf 125351439925334) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676909) (lf 134703731900490) (lf 15906676909) (lf 15906676909)) (node (lf 3408249) (lf 7969714097152671875092) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9740205138888510980100) (lf 12214255627) (lf 118759604551706) (lf 9740205138888510980100)) (node (lf 102266058326154) (lf 125356540198966) (lf 102266058326154) (lf 102266058326154)) (node (lf 14966972619) (lf 1103500665357533196) (lf 14966972619) (lf 14966972619)) (node (lf 2007277) (lf 999881589775319048) (lf 2007277) (lf 2007277))) (node (node (lf 1204243) (lf 900825487919087680) (lf 999892586905026598) (lf 1204243)) (node (lf 11437512784544503480342) (lf 8486340043499488362550) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101272265) (lf 137999715434522) (lf 15101272265) (lf 15101272265)) (node (lf 3326241) (lf 122054918144008) (lf 3326241) (lf 3326241))) (node (node (lf 50031738740763) (lf 1116978477548240924) (lf 107764488208452) (lf 50031738740763)) (node (lf 1581121) (lf 1026926274868330560) (lf 1581121) (lf 1581121)) (node (lf 1099008066820260004) (lf 138003608797220) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490133) (lf 7969759128750899150860) (lf 3490133) (lf 3490133))) (node (node (lf 3422871587) (lf 102261695397928) (lf 3422871587) (lf 3422871587)) (node (lf 927851487757353094) (lf 138002266234954) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 958563) (lf 1130522266477199422) (lf 958563) (lf 958563)) (node (lf 3408255) (lf 81370840432660) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155653) (lf 1105931) (lf 765694402843852822) (lf 155653)) (node (lf 11476967587) (lf 1026926274868150312) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 1103463281693196296) (lf 1646665) (lf 1646665)) (node (lf 811091) (lf 1103490773510832196) (lf 811091) (lf 811091))) (node (node (lf 13490004101) (lf 12886007872) (lf 108857020432410) (lf 13490004101)) (node (lf 26941055082509) (lf 109963645616186) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978770998051014) (lf 134699570495500) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1810621) (lf 891787497707880456) (lf 1810621) (lf 1810621))) (node (node (lf 12013707411) (lf 1026926277485690944) (lf 891813892429758502) (lf 12013707411)) (node (lf 105015777091735) (lf 864791189785149494) (lf 105015777091735) (lf 105015777091735)) (node (lf 50033349713947) (lf 138000520839194) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309861) (lf 5534689831825006821388) (lf 3309861) (lf 3309861))) (node (node (lf 85232590957989897410068490) (lf 116558702215196) (lf 972886383511928902) (lf 85232590957989897410068490)) (node (lf 106115691421873) (lf 8412724209487914467392) (lf 106115691421873) (lf 106115691421873)) (node (lf 57731273482311) (lf 1130496976098770982) (lf 57731273482311) (lf 57731273482311)) (node (lf 3178841) (lf 882806691430170636) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1204359) (lf 1026906483658555403) (lf 792716004769005590) (lf 1204359)) (node (lf 125355869642914) (lf 1117009263874179112) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729259970569) (lf 1103486371437723656) (lf 57729259970569) (lf 57729259970569)) (node (lf 1859763) (lf 134703731048522) (lf 1859763) (lf 1859763))) (node (node (lf 95118293082253) (lf 15301640203) (lf 855785095008075808) (lf 95118293082253)) (node (lf 130303739076749) (lf 116561655005256) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972254741) (lf 134702523645972) (lf 48933972254741) (lf 48933972254741)) (node (lf 3547567) (lf 6272640657369000624136) (lf 3547567) (lf 3547567))) (node (node (lf 117108525670533) (lf 1008922873824018516) (lf 999917875672842278) (lf 117108525670533)) (node (lf 136902151184567) (lf 9150566945342316298294) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101304989) (lf 138004682096666) (lf 15101304989) (lf 15101304989)) (node (lf 3522861) (lf 8781316788803793485836) (lf 3522861) (lf 3522861))) (node (node (lf 990895282853224596) (lf 864776897476165660) (lf 7453367415764194721854) (lf 990895282853224596)) (node (lf 5570601027) (lf 9150566955237920948296) (lf 5570601027) (lf 5570601027)) (node (lf 1071983720075411622) (lf 134702523826218) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3391845) (lf 999917873928011788) (lf 3391845) (lf 3391845)))) (node (node (node (lf 2483134469) (lf 109960491499560) (lf 972859989864153110) (lf 2483134469)) (node (lf 126455045701766) (lf 1117018059967332392) (lf 126455045701766) (lf 126455045701766)) (node (lf 6107553867) (lf 1103512759717183496) (lf 6107553867) (lf 6107553867)) (node (lf 974935) (lf 134704670769240) (lf 974935) (lf 974935))) (node (node (lf 1187975) (lf 954863185889493046) (lf 6272640672762163413028) (lf 1187975)) (node (lf 7449600047) (lf 15033172054) (lf 7449600047) (lf 7449600047)) (node (lf 48934106488855) (lf 1130491477466808342) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260687) (lf 855785093397463048) (lf 3260687) (lf 3260687))) (node (node (lf 14563860629) (lf 136348770959446) (lf 972870983906623530) (lf 14563860629)) (node (lf 12953559227) (lf 9150449853951027707962) (lf 12953559227) (lf 12953559227)) (node (lf 123710025212121) (lf 1130514567882424352) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277119) (lf 76971182866444) (lf 3277119) (lf 3277119))) (node (node (lf 14966841503) (lf 12214255656) (lf 909835983359918150) (lf 14966841503)) (node (lf 55531042054213) (lf 9150593983432754987092) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282196222757367775272) (lf 1130507971886301232) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3506539) (lf 972858889278275604) (lf 3506539) (lf 3506539)))) (node (node (node (lf 73735) (lf 819749699509993516) (lf 122056931065882) (lf 73735)) (node (lf 32438613270563) (lf 8486403088396713525292) (lf 32438613270563) (lf 32438613270563)) (node (lf 182524299526212) (lf 134702523580428) (lf 182524299526212) (lf 182524299526212)) (node (lf 136905708437720) (lf 5903624711100845686792) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5435957257) (lf 102263910219834) (lf 101166076461092) (lf 5435957257)) (node (lf 12282388643) (lf 136354743648356) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 134700241387542) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293467) (lf 7969876220142187741192) (lf 3293467) (lf 3293467))) (node (node (lf 14564139145) (lf 125351439925259) (lf 999917876343930928) (lf 14564139145)) (node (lf 4228341815) (lf 8486529196882861523002) (lf 4228341815) (lf 4228341815)) (node (lf 15504007363) (lf 1103486373316771876) (lf 15504007363) (lf 15504007363)) (node (lf 3457357) (lf 828752500785184780) (lf 3457357) (lf 3457357))) (node (node (lf 123705863938193) (lf 1008906378532012072) (lf 118754235842640) (lf 123705863938193)) (node (lf 47833655337027) (lf 9150593986731289870426) (lf 47833655337027) (lf 47833655337027)) (node (lf 7449927759) (lf 134704671424600) (lf 7449927759) (lf 7449927759)) (node (lf 3187075) (lf 7969759133148945661972) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286731) (lf 774704907143184412) (lf 6125039690877872898070) (lf 286731)) (node (lf 12013854883) (lf 954873077803057192) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 137997836304392) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056437) (lf 1103500669115629636) (lf 2056437) (lf 2056437))) (node (node (lf 106507) (lf 13422362635) (lf 122060286918682) (lf 106507)) (node (lf 1351106279510409228) (lf 125356808634426) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1728595) (lf 1130485979774369812) (lf 1728595) (lf 1728595)) (node (lf 210014640652350) (lf 6272613635771236352008) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 945853788350218387) (lf 109960223178824) (lf 122058140074022) (lf 945853788350218387)) (node (lf 105015642841255) (lf 8486367065097252634678) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558295504352788506) (lf 138001460477978) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260711) (lf 6124985642184786214924) (lf 3260711) (lf 3260711))) (node (node (lf 15944730714125) (lf 125354795368476) (lf 111063023091786) (lf 15944730714125)) (node (lf 106115691323553) (lf 954873077937373256) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808136231) (lf 138001058676774) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391835) (lf 122058139861004) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335435) (lf 85771235967004) (lf 122058139942934) (lf 1335435)) (node (lf 125355869642884) (lf 126450683002920) (lf 125355869642884) (lf 125355869642884)) (node (lf 57730333745161) (lf 1103490769484300296) (lf 57730333745161) (lf 57730333745161)) (node (lf 991349) (lf 122059347632202) (lf 991349) (lf 991349))) (node (node (lf 774698310208405636) (lf 15436177510) (lf 855771895499833376) (lf 774698310208405636)) (node (lf 8707709976289488486540) (lf 125357748158536) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544308436063486509076) (lf 1103490770289606676) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3227913) (lf 7453232278088559411208) (lf 3227913) (lf 3227913))) (node (node (lf 10256777031044682629126) (lf 116557561544788) (lf 828759099868315690) (lf 10256777031044682629126)) (node (lf 1531963) (lf 1026920777712959542) (lf 1531963) (lf 1531963)) (node (lf 123710025195679) (lf 1130494776672829472) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260721) (lf 675616915288408076) (lf 3260721) (lf 3260721))) (node (node (lf 1302559) (lf 9150485866255372320796) (lf 972881979022901310) (lf 1302559)) (node (lf 13624713411) (lf 9150593976835685220424) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755045) (lf 1130511270018580522) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539301) (lf 675621313334919188) (lf 3539301) (lf 3539301)))) (node (node (node (lf 9463472261) (lf 5771689995) (lf 765699900402040858) (lf 9463472261)) (node (lf 26940786663461) (lf 100067101294636) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979639883) (lf 1130484879725854732) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986667575) (lf 138004683014254) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695883) (lf 1008906381149601846) (lf 999890387747520548) (lf 1695883)) (node (lf 91880723694654925561987088) (lf 16643981398) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12618104419557713788950) (lf 1130494776001740822) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3227925) (lf 972878683709308936) (lf 3227925) (lf 3227925))) (node (node (lf 12416376969) (lf 1026940571136852058) (lf 101166881570864) (lf 12416376969)) (node (lf 12953559197) (lf 8486403096093294919738) (lf 12953559197) (lf 12953559197)) (node (lf 123709958095064) (lf 134705073881120) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440961) (lf 6051252709085342334988) (lf 3440961) (lf 3440961))) (node (node (lf 53330676293661) (lf 704552) (lf 108858631127110) (lf 53330676293661)) (node (lf 125908377182403) (lf 1026940568519524438) (lf 125908377182403) (lf 125908377182403)) (node (lf 58830516477995) (lf 138003608895536) (lf 58830516477995) (lf 58830516477995)) (node (lf 3482023) (lf 6272613642368306118676) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122439) (lf 864785690750451723) (lf 909820588183601178) (lf 1122439)) (node (lf 90068884532267570048622602) (lf 102266795671606) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 1103490769752735756) (lf 5436465227) (lf 5436465227)) (node (lf 136905573990584) (lf 666607517010395144) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 9731940489) (lf 1008908580441292858) (lf 999910178957115428) (lf 9731940489)) (node (lf 837769598262853778) (lf 7084387493895012302902) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709622493385) (lf 138003608682518) (lf 123709622493385) (lf 123709622493385)) (node (lf 3473693) (lf 891787498379329544) (lf 3473693) (lf 3473693))) (node (node (lf 972878684649324680) (lf 1117019160754192486) (lf 104465953325118) (lf 972878684649324680)) (node (lf 106115691372703) (lf 8486403099391829803072) (lf 106115691372703) (lf 106115691372703)) (node (lf 13134604255219359170628) (lf 1130512369127571492) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3244369) (lf 6272640659568023879692) (lf 3244369) (lf 3244369))) (node (node (lf 15101075617) (lf 864793387331960872) (lf 130856782774376) (lf 15101075617)) (node (lf 98530627489893313900199942) (lf 1117012562409242714) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040960177) (lf 16845832296) (lf 16040960177) (lf 16040960177)) (node (lf 3416479) (lf 972878684514615316) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548899) (lf 819740903416971292) (lf 6272631657866327261206) (lf 548899)) (node (lf 8338730055520019054755) (lf 1026930672914726952) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333745223) (lf 1130493675550572552) (lf 57730333745223) (lf 57730333745223)) (node (lf 2056439) (lf 134703462613062) (lf 2056439) (lf 2056439))) (node (node (lf 1155211) (lf 1106006) (lf 6494001599448057430048) (lf 1155211)) (node (lf 103915460059301) (lf 116561118134336) (lf 103915460059301) (lf 103915460059301)) (node (lf 5839151123) (lf 1130491477332590612) (lf 5839151123) (lf 5839151123)) (node (lf 3187075) (lf 6125057697579801018376) (lf 3187075) (lf 3187075))) (node (node (lf 1243008891726479364) (lf 1026930675532202056) (lf 999903582021468198) (lf 1243008891726479364)) (node (lf 135802505322647) (lf 8412616117599299239990) (lf 135802505322647) (lf 135802505322647)) (node (lf 1126021967399051474) (lf 16442327066) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3162411) (lf 7010429357724455305228) (lf 3162411) (lf 3162411))) (node (node (lf 1279039888305586188) (lf 6863008536317934354460) (lf 118759604551760) (lf 1279039888305586188)) (node (lf 869299194305118384) (lf 9150539933640156676168) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407143526567) (lf 137999850012710) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539291) (lf 891789697402585100) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597603) (lf 1138728) (lf 891795194960723990) (lf 1597603)) (node (lf 56628540153895) (lf 1035947767908483112) (lf 56628540153895) (lf 56628540153895)) (node (lf 119310502109321) (lf 134699301863432) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007269) (lf 1130534361910591562) (lf 2007269) (lf 2007269))) (node (node (lf 253969) (lf 16644104312) (lf 891800694129475616) (lf 253969)) (node (lf 3288719399) (lf 14227783764) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237829) (lf 134700107169812) (lf 121510599237829) (lf 121510599237829)) (node (lf 3178765) (lf 8781397851398063046664) (lf 3178765) (lf 3178765))) (node (node (lf 10671546515) (lf 123154362794070) (lf 101166478917674) (lf 10671546515)) (node (lf 1414164371814563866) (lf 7379562422871689527354) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1008928926708908190) (lf 134702523744288) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522871) (lf 747674506507796492) (lf 3522871) (lf 3522871))) (node (node (lf 2080595991) (lf 9150566931048665137180) (lf 122058542219326) (lf 2080595991)) (node (lf 14161600707) (lf 1117002666804592712) (lf 14161600707) (lf 14161600707)) (node (lf 66527500754985) (lf 138000118448170) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457383) (lf 747678904554307604) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10000375941) (lf 125353386082344) (lf 891800691847462938) (lf 10000375941)) (node (lf 57727649128487) (lf 11543429164) (lf 57727649128487) (lf 57727649128487)) (node (lf 113263322349706) (lf 137998104739852) (lf 113263322349706) (lf 113263322349706)) (node (lf 136356019617974) (lf 6124949611188743929864) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 927828394321723526) (lf 100064887128118) (lf 765702103586127908) (lf 927828394321723526)) (node (lf 12953460909) (lf 14630600794) (lf 12953460909) (lf 12953460909)) (node (lf 1777753) (lf 134702523662358) (lf 1777753) (lf 1777753)) (node (lf 3227927) (lf 7305766411889671651336) (lf 3227927) (lf 3227927))) (node (node (lf 12416458901) (lf 1026943869403299936) (lf 855780693203468336) (lf 12416458901)) (node (lf 35738356244535) (lf 8265096210403906191418) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709823844512) (lf 1130534359092019232) (lf 123709823844512) (lf 123709823844512)) (node (lf 3547567) (lf 7010483400919983849484) (lf 3547567) (lf 3547567))) (node (node (lf 10805829789) (lf 15435874344) (lf 1071978770393317446) (lf 10805829789)) (node (lf 125908377182341) (lf 123152416637014) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630361895557480490) (lf 134703329247300) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3506547) (lf 7305631310497920057364) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1122313) (lf 94567328989228) (lf 107764488110106) (lf 1122313)) (node (lf 94569476931722) (lf 12214517814) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449731147) (lf 76973666336780) (lf 7449731147) (lf 7449731147)) (node (lf 2056429) (lf 7305586267904576503816) (lf 2056429) (lf 2056429))) (node (node (lf 11879456905) (lf 102261695397895) (lf 828755801064947750) (lf 11879456905)) (node (lf 65425170161687) (lf 8043618185729653817398) (lf 65425170161687) (lf 65425170161687)) (node (lf 14564368585) (lf 134700912082970) (lf 14564368585) (lf 14564368585)) (node (lf 3211553) (lf 8781541966586139164680) (lf 3211553) (lf 3211553))) (node (node (lf 50029725442067) (lf 900805692213231644) (lf 1071961177267748926) (lf 50029725442067)) (node (lf 105565935583390) (lf 9150539929242110165056) (lf 105565935583390) (lf 105565935583390)) (node (lf 125909316706469) (lf 137999715794980) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391829) (lf 828755799320117260) (lf 3391829) (lf 3391829))) (node (node (lf 2617548835) (lf 1008908577555300392) (lf 2617548835) (lf 2617548835)) (node (lf 127007083520195) (lf 1117015860944126048) (lf 127007083520195) (lf 127007083520195)) (node (lf 1949872) (lf 1130514569895690302) (lf 1949872) (lf 1949872)) (node (lf 3539325) (lf 909808493958610964) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204357) (lf 954848892238331932) (lf 7453250300183650320406) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 116554004594728) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 1130496974085505032) (lf 57729796874309) (lf 57729796874309)) (node (lf 2056419) (lf 138003609075782) (lf 2056419) (lf 2056419))) (node (node (lf 24740957921293) (lf 14630469643) (lf 765699902952259616) (lf 24740957921293)) (node (lf 97318390243469) (lf 125357211287616) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 1130494775867523092) (lf 14698569923) (lf 14698569923)) (node (lf 3260675) (lf 7231862342004387381256) (lf 3260675) (lf 3260675))) (node (node (lf 117108525670547) (lf 116557292945492) (lf 891803992664358950) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 8412670160794827784246) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305051) (lf 14899126298) (lf 15101305051) (lf 15101305051)) (node (lf 3309867) (lf 666609716033650700) (lf 3309867) (lf 3309867))) (node (node (lf 103914386137229) (lf 8412535038512355262492) (lf 118759604682840) (lf 103914386137229)) (node (lf 869298094524989600) (lf 109958277021768) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 131407143297191) (lf 138003608813606) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440993) (lf 909804097522712588) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1409359877) (lf 102258474024967) (lf 909809595080851478) (lf 1409359877)) (node (lf 88859811120685952419553286) (lf 123152416636968) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 972888033719779464) (lf 134705073684488) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121147495) (lf 16442523728) (lf 8121147495) (lf 8121147495))) (node (node (lf 647199) (lf 837769595577647158) (lf 87967910199328) (lf 647199)) (node (lf 4228243499) (lf 126458065109076) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406036) (lf 1130534358286712852) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293453) (lf 7305676339897124077576) (lf 3293453) (lf 3293453))) (node (node (lf 819742003734659206) (lf 126452897726550) (lf 999903582289903658) (lf 819742003734659206)) (node (lf 1126004373065261234) (lf 8265006138411358617658) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332287299617) (lf 1103489671583268896) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473723) (lf 855760899175301132) (lf 3473723) (lf 3473723))) (node (node (lf 12819112095) (lf 11543085096) (lf 891820485338775620) (lf 12819112095)) (node (lf 1613893) (lf 1035944469373567060) (lf 1613893) (lf 1613893)) (node (lf 57731139051561) (lf 134701583761450) (lf 57731139051561) (lf 57731139051561)) (node (lf 3359083) (lf 882786895388688404) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221666949) (lf 9329000488) (lf 765702099425329178) (lf 13221666949)) (node (lf 57727112224777) (lf 126455380754476) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436432453) (lf 1103473177566429196) (lf 5436432453) (lf 5436432453)) (node (lf 1693419988264583272) (lf 7305541231908302716936) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3288473613) (lf 900822184887795723) (lf 882806693040783396) (lf 3288473613)) (node (lf 1466419) (lf 15033253984) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 1103489670912180246) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162395) (lf 855758702970912776) (lf 3162395) (lf 3162395))) (node (node (lf 14564139157) (lf 123154631311456) (lf 972874282441506864) (lf 14564139157)) (node (lf 4362592311) (lf 8486484160886587736122) (lf 4362592311) (lf 4362592311)) (node (lf 7181492323) (lf 1130496975964553252) (lf 7181492323) (lf 7181492323)) (node (lf 3260743) (lf 720652911562194956) (lf 3260743) (lf 3260743))) (node (node (lf 10805813393) (lf 864791188308672552) (lf 972888577166475338) (lf 10805813393)) (node (lf 8412670170696942895236) (lf 1117018059967332438) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1957999) (lf 138002266783818) (lf 1957999) (lf 1957999)) (node (lf 3424633) (lf 6494001592850987663380) (lf 3424633) (lf 3424633)))) (node (node (node (lf 79791760605864921497911300) (lf 12214951990) (lf 14899675162) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 126456051843126) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 1130522263121756172) (lf 16040714443) (lf 16040714443)) (node (lf 2007261) (lf 675614717875765256) (lf 2007261) (lf 2007261))) (node (node (lf 1543675923) (lf 954868683447631936) (lf 765703203097755686) (lf 1543675923)) (node (lf 105015777091763) (lf 837769593363054646) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711950553) (lf 134701314785306) (lf 16711950553) (lf 16711950553)) (node (lf 3178789) (lf 74773770665992) (lf 3178789) (lf 3178789))) (node (node (lf 50031738707987) (lf 94568469331996) (lf 972885284000301124) (lf 50031738707987)) (node (lf 35738356162593) (lf 1116998268757917760) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099004218327990436) (lf 134701181108260) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359063) (lf 828759097855049740) (lf 3359063) (lf 3359063))) (node (node (lf 6644097059) (lf 1116994970222805032) (lf 6644097059) (lf 6644097059)) (node (lf 8486430125394151096454) (lf 16846143605) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 958547) (lf 138003609010238) (lf 958547) (lf 958547)) (node (lf 3441023) (lf 999917874464882708) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 286725) (lf 100064886702087) (lf 855766396733440022) (lf 286725)) (node (lf 12013838499) (lf 1035933474257109032) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 1103464381204840456) (lf 44535120453701) (lf 44535120453701)) (node (lf 811059) (lf 1130512371275055172) (lf 811059) (lf 811059))) (node (node (lf 13490069641) (lf 12885426187) (lf 108858631045146) (lf 13490069641)) (node (lf 11068262641749675245580) (lf 12482953274) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465225) (lf 137998105378828) (lf 5436465225) (lf 5436465225)) (node (lf 1126034063100707004) (lf 909801896485797896) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 14161191059) (lf 1035933476740448320) (lf 909828290939273254) (lf 14161191059)) (node (lf 101717107859607) (lf 8043645207327418089526) (lf 101717107859607) (lf 101717107859607)) (node (lf 190221619183690) (lf 16443179034) (lf 190221619183690) (lf 190221619183690)) (node (lf 3162407) (lf 666609712409772044) (lf 3162407) (lf 3162407))) (node (node (lf 1286173) (lf 10469687324) (lf 122059079745606) (lf 1286173)) (node (lf 106115691421857) (lf 9150593972437638709312) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029942616135) (lf 1130500274633703462) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227993) (lf 909828289194442764) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1335431) (lf 1026906486276390940) (lf 855785094336987158) (lf 1335431)) (node (lf 1026915284114751620) (lf 119852807929896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333810761) (lf 1130507969201946632) (lf 57730333810761) (lf 57730333810761)) (node (lf 1728691) (lf 138002265931850) (lf 1728691) (lf 1728691))) (node (node (lf 95118293049477) (lf 15301959780) (lf 891813892027105312) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 13422477384) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544308436063486623812) (lf 1103486372243030036) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3383707) (lf 828753600028393480) (lf 3383707) (lf 3383707))) (node (node (lf 954848892909928580) (lf 1008922874092453972) (lf 972868785957175334) (lf 954848892909928580)) (node (lf 16711622839) (lf 8412724203990356328502) (lf 16711622839) (lf 16711622839)) (node (lf 14832803997) (lf 1103472079396962336) (lf 14832803997) (lf 14832803997)) (node (lf 3178801) (lf 675616911664529420) (lf 3178801) (lf 3178801))) (node (node (lf 990895282853224588) (lf 9150449837458353291292) (lf 891817185193279550) (lf 990895282853224588)) (node (lf 6644342851) (lf 8412724213885960978504) (lf 6644342851) (lf 6644342851)) (node (lf 1108012517094375590) (lf 138001058709546) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424613) (lf 972854492306014220) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483200005) (lf 116557292929064) (lf 122055857864726) (lf 2483200005)) (node (lf 1035927981061849222) (lf 126450951569448) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7181295691) (lf 1130534357481406472) (lf 7181295691) (lf 7181295691)) (node (lf 974903) (lf 138003205652568) (lf 974903) (lf 974903))) (node (node (lf 1302673) (lf 100064618528822) (lf 6494001601647080685604) (lf 1302673)) (node (lf 1450033) (lf 15301640278) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 1103472078725873686) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293455) (lf 882806691161735176) (lf 3293455) (lf 3293455))) (node (node (lf 10805764233) (lf 1008926169741606923) (lf 122057199845418) (lf 10805764233)) (node (lf 12685107373) (lf 900822185827434554) (lf 12685107373) (lf 12685107373)) (node (lf 123710025212065) (lf 134700912476192) (lf 123710025212065) (lf 123710025212065)) (node (lf 3350935) (lf 972854491231764492) (lf 3350935) (lf 3350935))) (node (node (lf 999903581619609750) (lf 12885426216) (lf 8781560015069509140550) (lf 999903581619609750)) (node (lf 6778691653) (lf 8486529211176512684116) (lf 6778691653) (lf 6778691653)) (node (lf 61030076801099) (lf 1130512369932877872) (lf 61030076801099) (lf 61030076801099)) (node (lf 3285391) (lf 81370839990292) (lf 3285391) (lf 3285391)))) (node (node (node (lf 188423) (lf 837764092583575559) (lf 792726996127137818) (lf 188423)) (node (lf 58827831877675) (lf 9150539918246993887276) (lf 58827831877675) (lf 58827831877675)) (node (lf 182523896823820) (lf 138001058463756) (lf 182523896823820) (lf 182523896823820)) (node (lf 136905708437688) (lf 6124985639985762959368) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3288604689) (lf 981886982408585274) (lf 7969876235535350530084) (lf 3288604689)) (node (lf 12282388627) (lf 15435907174) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865737) (lf 137998776270870) (lf 66526426865737) (lf 66526426865737)) (node (lf 3375389) (lf 999906878543134728) (lf 3375389) (lf 3375389))) (node (node (lf 828750302433935496) (lf 125353654567012) (lf 882809992917844030) (lf 828750302433935496)) (node (lf 96111964126363120197550110) (lf 7822320312737077985344) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007331) (lf 1130507971080994852) (lf 15504007331) (lf 15504007331)) (node (lf 3490125) (lf 7010501415318493364236) (lf 3490125) (lf 3490125))) (node (node (lf 123708011454621) (lf 1026920777309929512) (lf 14899019856) (lf 123708011454621)) (node (lf 56629748359235) (lf 9150612001129799385178) (lf 56629748359235) (lf 56629748359235)) (node (lf 13503516619794991923246) (lf 16443490488) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3219847) (lf 792714905257377812) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548875) (lf 10470088732) (lf 7010483406417541988374) (lf 548875)) (node (lf 15235080355) (lf 109956934729768) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852103) (lf 1103469878763061256) (lf 48933703852103) (lf 48933703852103)) (node (lf 2007267) (lf 138003609059396) (lf 2007267) (lf 2007267))) (node (node (lf 221195) (lf 14228185172) (lf 118754235842586) (lf 221195)) (node (lf 97318390292645) (lf 12483117114) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 134700106727444) (lf 5839167571) (lf 5839167571)) (node (lf 25636552766) (lf 6493974564656153624584) (lf 25636552766) (lf 25636552766))) (node (node (lf 1220629) (lf 981894675969933323) (lf 101166210678822) (lf 1220629)) (node (lf 105015642841239) (lf 864791191127326774) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610379350219) (lf 134703328296986) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309863) (lf 6272559594774731063308) (lf 3309863) (lf 3309863))) (node (node (lf 18143888187405) (lf 126454307012636) (lf 972888582535184458) (lf 18143888187405)) (node (lf 106115557171377) (lf 8265096218100487585864) (lf 106115557171377) (lf 106115557171377)) (node (lf 108203214782563847118798886) (lf 1130507971215212582) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440987) (lf 101164465848332) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597579) (lf 1116978478823964700) (lf 101165136936982) (lf 1597579)) (node (lf 1368103) (lf 7114244136) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 1130512367248523272) (lf 119310502125765) (lf 119310502125765)) (node (lf 958565) (lf 138003609108554) (lf 958565) (lf 958565))) (node (node (lf 774704907479523466) (lf 1106026) (lf 999903581618815008) (lf 774704907479523466)) (node (lf 8707709974640019669132) (lf 126457259802696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311307530437) (lf 1130512368053829652) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260681) (lf 747672310303211528) (lf 3260681) (lf 3260681))) (node (node (lf 10256777044238822162438) (lf 1117009264881107028) (lf 7010555475006696325162) (lf 10256777044238822162438)) (node (lf 34638576050203) (lf 9150611981338590085174) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269373646) (lf 1103475377931894816) (lf 123160269373646) (lf 123160269373646)) (node (lf 3309873) (lf 675616916899020812) (lf 3309873) (lf 3309873))) (node (node (lf 2214846491) (lf 9150539909450900865052) (lf 122058542022718) (lf 2214846491)) (node (lf 14161584323) (lf 8486529204579442917448) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498697) (lf 1103490771766001706) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359079) (lf 999881590580625428) (lf 3359079) (lf 3359079)))) (node (node (node (lf 10000343173) (lf 119856096297000) (lf 101165807435802) (lf 10000343173)) (node (lf 22542605918217) (lf 105564659515436) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979607107) (lf 1103464381473275916) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712130791) (lf 5460866824533992112136) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302663) (lf 1008906381418037302) (lf 6494019616045590200356) (lf 1302663)) (node (lf 11215841098488869093392) (lf 123159932829786) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511405016791359471638) (lf 1103475377260806166) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293461) (lf 122058139828232) (lf 3293461) (lf 3293461))) (node (node (lf 14563860617) (lf 119853881704459) (lf 122058140155952) (lf 14563860617)) (node (lf 12684992669) (lf 900822187169611834) (lf 12684992669) (lf 12684992669)) (node (lf 1013431976714764448) (lf 138003608764448) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3473729) (lf 6125039685380314759180) (lf 3473729) (lf 3473729))) (node (node (lf 10625612834976808796176) (lf 14630469672) (lf 999917877820325958) (lf 10625612834976808796176)) (node (lf 125908377215173) (lf 1117012562409111638) (lf 125908377215173) (lf 125908377215173)) (node (lf 1630363545429098570) (lf 1130534360165761072) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359091) (lf 828750302298767380) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1237127) (lf 94563771711499) (lf 93465468026906) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 105565330604086) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 1130512367516958732) (lf 5436465223) (lf 5436465223)) (node (lf 2056411) (lf 999880490263674888) (lf 2056411) (lf 2056411))) (node (node (lf 10805715085) (lf 1026922976333217799) (lf 90166933454884) (lf 10805715085)) (node (lf 1499191) (lf 7379535399074901999670) (lf 1499191) (lf 1499191)) (node (lf 136904298930389) (lf 134700241584150) (lf 136904298930389) (lf 136904298930389)) (node (lf 3490077) (lf 7969885227341442498568) (lf 3490077) (lf 3490077))) (node (node (lf 972878685320429704) (lf 136348770959466) (lf 972881985465417790) (lf 972878685320429704)) (node (lf 105015911309471) (lf 9150485886046581620800) (lf 105015911309471) (lf 105015911309471)) (node (lf 13134604255219359170596) (lf 1103492970386636836) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3293521) (lf 6494001588452941152268) (lf 3293521) (lf 3293521))) (node (node (lf 123708011454609) (lf 900822184887795752) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217785703672605851654) (lf 8486529217773582450784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1949932) (lf 1130511271360757822) (lf 1949932) (lf 1949932)) (node (lf 3441021) (lf 891794095449096212) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 77978150488493595035746308) (lf 837755301926486044) (lf 828753600967917590) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1035937872303685672) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 1103473177297993736) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023651) (lf 138001997496390) (lf 2023651) (lf 2023651))) (node (node (lf 1400971) (lf 704523) (lf 828753601639006240) (lf 1400971)) (node (lf 95119232770189) (lf 12885606464) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698586323) (lf 1103472078591655956) (lf 14698586323) (lf 14698586323)) (node (lf 3195139) (lf 6272631650169745866760) (lf 3195139) (lf 3195139))) (node (node (lf 10182981046450943836164) (lf 1035937874518523976) (lf 7453376409769309945894) (lf 10182981046450943836164)) (node (lf 7010591510958326464662) (lf 9150485880549023481910) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021967399051466) (lf 16844980250) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3195179) (lf 7231790286609372577804) (lf 3195179) (lf 3195179))) (node (node (lf 88521223348365) (lf 7084369465202851627036) (lf 14899675216) (lf 88521223348365)) (node (lf 869299194305118368) (lf 1008916274136924232) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 127008828350631) (lf 1103500667102363686) (lf 127008828350631) (lf 127008828350631)) (node (lf 3318163) (lf 891789699013197836) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 100064618266664) (lf 999907978994302998) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 1117012562409111592) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118760746303684) (lf 137997836746760) (lf 118760746303684) (lf 118760746303684)) (node (lf 2007253) (lf 134704670638160) (lf 2007253) (lf 2007253))) (node (node (lf 385041) (lf 16643981323) (lf 909815091028377632) (lf 385041)) (node (lf 4228259887) (lf 119860995244116) (lf 4228259887) (lf 4228259887)) (node (lf 119311307415701) (lf 1103500665894404116) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195149) (lf 6494019600652427411464) (lf 3195149) (lf 3195149))) (node (node (lf 12282159251) (lf 123154631229526) (lf 122058140106794) (lf 12282159251)) (node (lf 105016045559979) (lf 7822284280641524072506) (lf 105016045559979) (lf 105016045559979)) (node (lf 123160269275294) (lf 138001058627616) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359035) (lf 765688905285713932) (lf 3359035) (lf 3359035))) (node (node (lf 4228112411) (lf 8412724189696705167388) (lf 7453376426261984362564) (lf 4228112411)) (node (lf 15235342531) (lf 981901273039814740) (lf 15235342531) (lf 15235342531)) (node (lf 57731273269289) (lf 1103500667370799146) (lf 57731273269289) (lf 57731273269289)) (node (lf 3178857) (lf 765693303332225044) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11074117765) (lf 125353654517800) (lf 909815090625380378) (lf 11074117765)) (node (lf 57727112241161) (lf 119858310889516) (lf 57727112241161) (lf 57727112241161)) (node (lf 119860593516682) (lf 1103469879031496716) (lf 119860593516682) (lf 119860593516682)) (node (lf 2039929) (lf 6272523563778688778248) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 1116992772475125814) (lf 828759099465662500) (lf 1187857)) (node (lf 11879686289) (lf 136354072559706) (lf 11879686289) (lf 11879686289)) (node (lf 53332287348821) (lf 138001058545686) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277079) (lf 7453340364479616499720) (lf 3277079) (lf 3277079))) (node (node (lf 14563942549) (lf 1035951068658057312) (lf 891809488611885104) (lf 14563942549)) (node (lf 35738356244527) (lf 9150539925943575281722) (lf 35738356244527) (lf 35738356244527)) (node (lf 1859683) (lf 1103473179177041956) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 7231844329804901122060) (lf 3162439) (lf 3162439))) (node (node (lf 123705863954589) (lf 868392) (lf 122059347329098) (lf 123705863954589)) (node (lf 1026937276696404162) (lf 1117015860944044118) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1941733) (lf 134703463465030) (lf 1941733) (lf 1941733)) (node (lf 3252619) (lf 7453205263087864905748) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40134926016521) (lf 1116987274916986924) (lf 111063023042586) (lf 40134926016521)) (node (lf 102266125508746) (lf 119858981978166) (lf 102266125508746) (lf 102266125508746)) (node (lf 7449731143) (lf 134699570298892) (lf 7449731143) (lf 7449731143)) (node (lf 2056413) (lf 7453160220494521352200) (lf 2056413) (lf 2056413))) (node (node (lf 11879587985) (lf 102263910383674) (lf 7010528451209908797478) (lf 11879587985)) (node (lf 11437260579116744491030) (lf 8264979114614571089974) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16711885013) (lf 137999446966298) (lf 16711885013) (lf 16711885013)) (node (lf 3244321) (lf 999910177078067208) (lf 3244321) (lf 3244321))) (node (node (lf 50031738724379) (lf 85767678656540) (lf 891820490707484740) (lf 50031738724379)) (node (lf 105565935550622) (lf 981890277923536960) (lf 105565935550622) (lf 105565935550622)) (node (lf 130307497435301) (lf 1103500666968145956) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424597) (lf 7010528436916257636364) (lf 3424597) (lf 3424597))) (node (node (lf 2885984291) (lf 1026922976333217832) (lf 2885984291) (lf 2885984291)) (node (lf 127007486189767) (lf 9150621013826612281444) (lf 127007486189767) (lf 127007486189767)) (node (lf 1933488) (lf 138001460625470) (lf 1933488) (lf 1933488)) (node (lf 3359103) (lf 909808495569223700) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335429) (lf 85767678558219) (lf 765694405394120726) (lf 1335429)) (node (lf 125905692565667) (lf 1008922871206674472) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120437257) (lf 1130500272620437512) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056403) (lf 134703462809670) (lf 2056403) (lf 2056403))) (node (node (lf 1946263557) (lf 14630871130) (lf 7305703374689027883040) (lf 1946263557)) (node (lf 130304007577765) (lf 126456722931776) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 1103475377126588436) (lf 14698569875) (lf 14698569875)) (node (lf 3285391) (lf 7305649318299359805448) (lf 3285391) (lf 3285391))) (node (node (lf 10537312389) (lf 116554004594699) (lf 909818391173873702) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 9150539923744552026166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853205) (lf 16846143514) (lf 14832853205) (lf 14832853205)) (node (lf 3326251) (lf 7969660049559096819724) (lf 3326251) (lf 3326251))) (node (node (lf 121506572181645) (lf 7822257242551085383708) (lf 14899675240) (lf 121506572181645)) (node (lf 1597507) (lf 1117002666804428872) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 137999850209318) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490145) (lf 972854491232206860) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483101701) (lf 102258474024971) (lf 972859988790345750) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 1117015860944044072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118760746303624) (lf 138003608567816) (lf 118760746303624) (lf 118760746303624)) (node (lf 8121147479) (lf 16845176912) (lf 8121147479) (lf 8121147479))) (node (node (lf 647215) (lf 864791188308672523) (lf 999917875270189088) (lf 647215)) (node (lf 7449468971) (lf 14227947604) (lf 7449468971) (lf 7449468971)) (node (lf 9002984002601856041108) (lf 134700240945174) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162383) (lf 7453250292487068925960) (lf 3162383) (lf 3162383))) (node (node (lf 10805764245) (lf 7114244107) (lf 8781505956480817807402) (lf 10805764245)) (node (lf 1126004373065261226) (lf 8412580091001303466042) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 193520556769360) (lf 1103490771094913056) (lf 193520556769360) (lf 193520556769360)) (node (lf 3506491) (lf 882782497342177292) (lf 3506491) (lf 3506491))) (node (node (lf 14966595743) (lf 864785690750451752) (lf 972885277557784644) (lf 14966595743)) (node (lf 4899512387) (lf 1117009263874195540) (lf 4899512387) (lf 4899512387)) (node (lf 66527500509225) (lf 138000118644778) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391851) (lf 891794094777647124) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221798021) (lf 136348770959400) (lf 792723697592205338) (lf 13221798021)) (node (lf 57727649128457) (lf 11543593004) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436432397) (lf 1130494775330652172) (lf 5436432397) (lf 5436432397)) (node (lf 1693419988264583256) (lf 999876092217098248) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5435957261) (lf 900822189384204346) (lf 891813892295540772) (lf 5435957261)) (node (lf 3959873587) (lf 136354475212896) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 1103490770423824406) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195163) (lf 8781505937789120135176) (lf 3195163) (lf 3195163))) (node (node (lf 12416458889) (lf 1117015861950873696) (lf 122057602498608) (lf 12416458889)) (node (lf 4362592287) (lf 981886980462428218) (lf 4362592287) (lf 4362592287)) (node (lf 15504023779) (lf 1130500274499485732) (lf 15504023779) (lf 15504023779)) (node (lf 3293511) (lf 7969714092754625363980) (lf 3293511) (lf 3293511))) (node (node (lf 12953329821) (lf 900819985864507432) (lf 122059347525706) (lf 12953329821)) (node (lf 1026937276495052932) (lf 1117019159478976598) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449960551) (lf 12348989520) (lf 7449960551) (lf 7449960551)) (node (lf 3449251) (lf 828753600833699860) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205152082650513412) (lf 12483354682) (lf 12348882970) (lf 9740205152082650513412)) (node (lf 26941055131685) (lf 12214681654) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 122055186882572) (lf 14966972615) (lf 14966972615)) (node (lf 2007229) (lf 720650709317664776) (lf 2007229) (lf 2007229))) (node (node (lf 1812111379) (lf 105558888153099) (lf 828759099599880230) (lf 1812111379)) (node (lf 101717107957927) (lf 9150422830154240180278) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885001) (lf 137999849668634) (lf 16711885001) (lf 16711885001)) (node (lf 3195173) (lf 999917873659576328) (lf 3195173) (lf 3195173))) (node (node (lf 85231410240267290920763402) (lf 100066027552796) (lf 122058945527876) (lf 85231410240267290920763402)) (node (lf 175926223028272) (lf 8412697187890150195264) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074083391570215076) (lf 137999715991588) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408215) (lf 7010555458514021908492) (lf 3408215) (lf 3408215))) (node (node (lf 3422904355) (lf 900825483422728232) (lf 3422904355) (lf 3422904355)) (node (lf 1035937878814244998) (lf 138004682154094) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 974947) (lf 134702925938750) (lf 974947) (lf 974947)) (node (lf 3473791) (lf 972858890352525332) (lf 3473791) (lf 3473791)))))))
set_option maxRecDepth 524288 in
private def p36263 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26ec64a931d81e20a7498e474d8fba1d329baccff04a634129b9c53b0a5d4dc614e80aca6df19749b5c6730fb61fb43f5536594fe4dac1b29364a49b49342a0536d83c215529b5c671151d4d963389365151d4da6338838906e51fde3fb87d8a6cb4d9453f53678c7619723c6c7ed0f194d9693587fb0fda1ce49ac47dd8fbe1f723bac7ed0ee94d8613d8da8961f0dec3388b0f26c14d8e3388b0f168549b667f8d0d0c4218543388cc106420bcc57e8b0f86ca0d64587473786fe49b439b536186ba2bf29afc6450d1d4d766fa84751c054d6e9a28cc0a6b30b7c1b283328fef1fe43fb927a8d971b2c3f386aaa6af340c2e58d12a6ab19d42fb535385660ad46c253518752005a9a7c67103820c141bc534d81da4c429a5c25f1a454a7e06380cb253d325664a934b189a062462a534b831e062c6484c95992a33dc0c68c58a69319c4194832706e54d1e9938cc1035e33129a2c12b020203f464845e580d21b1438680c10bca08fa9a1c0c125921c5a9a0c7e50e294cfe3378db3247e36c296cc0970ce209dc13d827d03e64b6299ec0c125f24aa299dc7d70e154ce637b93378fae1ab299ac66f186648fc617532580d2094c99253338cde11d423b8d93247e3642998c06701824bec099532f8ff21cda996c66f2657026422b5329812a02b2993c1b1036a33da394c7170e520b3a992c03d00f14c8e33886210c2a06f495e831d06f11ade3f386b6a54b4a94167520d8c1219cc90687cea6431a9c347531f8c5a1a9c93d531d80ae02a298dc09100d207e4982826b0e131c2498cc7e70e2d4be697c870aa62f01a4982531588fe3722989c05901594c4604a804d01514bd60a081a48d4311d423b8e128d2b1c1c38786950d421aa43af92f4a61f1b0c060469b81821afc36186950d361aa43ad92f5a5ea01f2986c0c107de1b0c985c7d70eb54c26034806b1b214c1e0f9827aa60b07e411c4dc98cde14e26e3c66f08ea11dc6e4923f1b8d4c0e91f8e1ca603040434f52ff80f2001409547298fce1ca234fc69f01814bf63eb86d4a5f71b5497cc7d70d851a7e34f86c48e5f1a8439752f7836a33b297ac00907dd4bce2e58ce2a5e3023c0488d02a5df015c11152ed8bbe2972975c7e50da14ba6033803f01c24b9e03c92a381824a8c35452e580e20c0c12152e38f8e1b8a970c6750be54b7e338820b04f54b76338838906060dca96dc70d0d3f1a7c36b812aa5b30ad4034867101824a9c361837b0d360dcc38582ef046d4b5e04a80aaa56b4ad438352d5836a04aa969c7e50e0d4b463f386dea59f025c102827aa59b1f943ab52cb8dbe4b263f386c0a58f06f433892c5871a0dd2961c6f303a14b0633c86770ce202540d3882d04ce205a950c67106ea03541bd846b039e030495186f299134a840c5809519114a6e310861500de01c418e929aa57f031c16d52bd8ce206f41c58374a5771b5c3e3870ca57304ac03c92b78da24ad63f286a8a5671f9c36552b18ce24abe04b8276a55b1a8438752ab8ff61efe3f687be845b1c3c06086a10d8d0896112801f04594aa60fc8236a54f0b34952c0c10e4e4a8e3f286bea543061c0c4818b197a322494fc05501514a76711923f1c694a6e33880cf06f14a663389297818e0de294ac0712527080c1215291a3f6196a947c6750bdd4a3603983ab07fd4a2e0109289806a088a943c643250b1a34353c7f70d4e1fa63f48672a50711fc29c47358ce217ac06983748d4b1a9439a5281841a083c314527f8c660ca4333527d89ee18cc19486688ccb18cc27986648d471f74351879d24b949ee31d868ea4f3194493bc633064e199a324c64907d6132a93ac65124e718cc1938668a4e307141ba52638ce6150c93187eaa4df082401b526d8d4e1d22935c6470d1d49a627f9256a4cf1a042f752658a7e1dd4931c7ed0f35497e0ee925ea4c315040e4925f8242069232fc62d0cbd4976244853e8fa71f4c30446eb8dd61dde3ef8776a4b71e4c3d0873e8f171fe43c5525981ee0b6a92bc6330cc9495626587730efb1fe43be52538ce20cf419f82e904e9494616c80d4a49f14fc926c7dd0fbe1e72925c6350af21a0425d52498c8e0d7417c52478c62136424784a6a48b007401983d8a487081c1029236a48348dc14ac097040a09d2139c205052a09ca91fc09908f20ecc22d523da47a3be42088eeea47b48cc77e84151dd948ee16792398e0e1f9439343418ce20d1c1a052378ce20d0291ac47f038614c2919c427081e3bca918c07307f500060048005000211bc20784c507da04b4917c75d245b1f1c36b522b819a034401b52298c5e15cc913c6730f4e1f7c3f74209840e0824314522580e611e41fd52238bde488624180d4a43f041c2504faf9ffa3ebc2628ff08cd7193c335521d8066049a90dc0c5019e07c2336c4f90cd94866319866ca42f01b407a80888a6719dc2aa452f8a66034c29752158ce60dfc3f587ed0e95484e22592118a0e483e339878b241b1fe43f4520b841609ca904c44b0ba5481e316865d0ade48163ed87a58fda1e92901c289240319cc39187cd0fe147fe225850c8497167412551fd8d1a47ee3ec91f98ff21fda8fbc6190c220c9c27e8668a3eb188c30c82430b4d47ce31686410cbd126e24c849b006d47c616f83550661092e105824aa3df124c2834a0389be280a32dc62d0cb5) (ReplayFast.packedGroup 6 0x40404781c90252071c07080d3019e032c03286770cde01ec35487e50d26005c1cf845b0a5e37d42aa83a3075237bc6f8842f07f50d5e9a981c90252071c33793330a5e14ec1ab5333818e032c01c803b015631a21abcd0d01c206b4032807b0d5a1f5c37b835703a132a6065867103e607e49b04357818e032c0c4818b19520d5c63452cf8ce20bbc1b982f301c206b40c3933303a21bdc3eb86ad259e4d4e6fb840501a6033c209841f1be24dfc6f75333839219c417783730252071c3379372a59f19e433b81c9034e061c33882ef06e60bcc686812901c2019403d8081007e094c96793a4a5ff19bc36f87e70dea373e9b981d09b3f0dec33882c905de0dcc1ae8d8e86af015405542c986f6038409481ad00ca0d5c6318cff011e4e4436886d70fca1f1c35a86a90d8a35fc06082c91ab200fc03c825d1b3d0b2607080c7019601941648079007200ec62f931d0152361c14b9352859333fc047837b01c2031c1648d87263a0b6c62f827d1b0700ec6e74d7f81a619bc310861d0c2a4ccc6d08d9d0bd607141908d8f27622c3c2268d93247e169a631c0e1035a371c6318d051afe33ec9cb8d0305764ae412b8d229aff03840d680d300ca093c0fa92b925fe0b0c3cb8d250e1e4eb2631c1ad1b8e35fc0708065011e4e4436886d70fca1f1c35486c50e1a360c6318d5f0076093c03c4dc781c2094c15a92b89b0701940d693910dae1f1c38686d10fca1aa407080d31b8e4dd495c80790586001c01f8d83275b08ec9cdc5830bd54dd612782572759373e0c580a29b07370c9cb8d829b8f01940d693910dae1f1c38d870d0d8a023c07080d3018e07e415d80c1047e160c16d85eb04fa09ac13493a30bc20cbc0e28e029aff03840d6806526ea023c9c886d10dae1f943e386a90d8a1c349e48253049e095c6af93271afd357e0d680d31abe07e415d80c1047e371c2c185eb1b9d0d5e1bd81c90cf219dc0d3835726ea023c33c86770392069c03281ad26ea4e4436887e50d521b5c3e3870d2792093c12986d50fae1b84080818702fe4b3c6af8dcd04c607149cd52cfa73e4c9c6bd8d5d038a4b3c6b353c981c206b40698065257201e415a82bb0586001c01f8d5f04764e7c2c185eb1b854dd607081ad26ea4ae415a82bb1a0a4e7c681537584a6093c9ba8d0486af061c0708129035a034c06580650cde33fc047810127221b5c36a87c70fae1b14370817f03020d5c22b8d9286af023c0d686210c2a36740e283211b1e2c3c1ab844d01814f1e069847308ea387472693c58b3a17aa9e1c5cb1c5d4f061628dc2a77f0df416953bd9aba4ba412e8dbea77716746b6825d1c414ee620683eea60f032c33892a9046e4c1c66853b784a637329dac0cb0ce24aa411b93071a614ae603292ff0f2e1c3c11b8011000e4ae29d9d3071b754bfe03286b10db24bfa97cd2f904794ec6337867106b22bd29d7cd45247e35029d6cd7f272e36fa9d5cd31272e34a29d4c0e11aa54e9e06086bf0fca1c9c16953a59b8a0bcc66953a3857607e404886c50e1a030411f85830bc217ac72652cf820206d4048832f05e605fc9c892c9a5fa1b825a1cb0f1685368e00b80c125921a5a38ec7970e39357e3388d5f259e368a9d0c30526d14e5e10293968ec31d1c3b0539f812a19c41498276a73b081411152cb8d820302365c32f01824b2c0bf4115807a0194070818900f61b2c08a539b9b460cbc6e25399812e4b7a3a6c74d07054e5e3388097051e09e29cac20325c94e4e197817e9947019406c9392993300ec01e8c99189a4c746515393814601ec99b86b8a7230404095538f865e09a29c6c4930a114e2e0488268a6cf18b49b353898bd24a3a9c3c2cb07054e161ac837ea707180c347534b8ff61ce63f68738a4db019407081b1039e04ac97e86f699231f1c38d4715a4da324438a938318191c564eb87152696341238ad26d19221c549c1c15b02a6347c33b866f2703155429747158e2a30329bcc75b07dd1c5638a926d1922057468447159a364de438a537f87560fea38ac7151a454df638e937b8f2e1af29baccfb264f03c414e82da8e2b01949368c9126ca0bbc4eb825d04ae342467d8cff00b6080c183830304463304686815504fa0a74147932719ee315468192f101c200ec15e807b0d521f94368871502560044135526da6ca0bbc4eb810f1a120c8c936814902be058c6608c0d1a36019c01e93751a1a06e49a286d10fca1aa49a58d0501ee0b6c9bc807b01b2315414e8cfb04ba348a9bcc42d1a454dd618192c726e949b6684936519ee49b40d99347060a3432936d3791a0a19e433b810f034a34249b283231322325498e8cfb01e20254177937d1a1a49b41838cc125be0b6c03393451a064bc413e86d7057a07dc3e3937aa4db4d94684832313ae33fc936824f029a30329bed3791a0a19e433b810f034a34249b283231322325498e8cfb01e20bbc181830519fe330416d806903ea4d1413e82930dae340c97887c705764dee38d826aa6f319e433b810f034a264467b86790cee043c0d293651a120c8c64a809526f22a841be8d0d060a05a402680ed01554de60878c9519ee039c9b28d0905de275c0a8816519824d1c6068067268a096412986d119f633fc3f280570606080c3938d0d04460adc1be827d05a14c7604a931ca6ef19e433b81a512de)) (q (ReplayFast.packedGroup 6 0x187430a85a71c7648fc2368e2e93b711346e24743835a030436187d70e16032c338822d260a4eca383c2c90382113438382c11bf91c1e2268d9c8bc30b240e085e10bcb179416182c51b1d17966d082c11c0517862268e4d0bc20b240e0844d0cde36746fe8d1f0bca36ec197870708ea11dc387d3031c5d1c1e2f28dbb03f2347c04781ad01a6032c032866f01821b0436187e70fae1c5c3ad826f0b9638bc91f845b1c3a0e7c1d6858d0d8f4ee470745e59a3e023c0d680d3019e032c032866f0ce209ec01a81f3040a116c6bd8e2f049e00fc23a822d0182160c2c686bf1c3a1f94354937a8bc30b240dd844d01c2353a164c44d059233b2116c22d0471113616481c3199a113412b8cf0889b0b240e18ccd038a336c0df8cc50c42185419085e1161e0d5c3838cc1011e0b0407081ad01a601942f2870f0f2e1b1c060844d265a338a2f2c2c106ba08da2f0c2c9038633343838cc1011e071466d82c1037e331407086210c2a0c840d680d300ca19bc2f282390b0617842f58cd319e61634670923f19c611d406086bf0d821f943f386b50e2e1d0c668832f0b9609ba2f0c7071982023c66280e119b606b40328679058e0e649b1937f19e617849d34707819619c40f981f904f633422f2c0650592070c0e28cdb198233340df8cc501c2179416087070fca1c9c4ed82d32749276e0e182c9037e33140708cc1011e33340e28cdb058206b4032870f0f2e1b1c060870b0fae1c6435e80d30cde187430a874319a207e4197826f0bc633cc2f585a719ce48fc2368ce28e87070c660808f037e331407080cb0ce209dc9cf827d1b0631422f2c08f058206b406980cb0cde19c4983870f0e161e5c3eb86c70e8603041b3832f19a209ec01a845b19c611b467342c9835a0194310861502520b24579937526460d4c16082f30642179458389db26e2036457681bf1b3e4ed462c870b273e1f5c69887431ab12bb6179812915d94dc60d682f30582179495c4d338cde11d423b93ae95db0d4c33881c71bd237341c982cd26e22bb24edc2c915e64dd499182f30252188430a83530642179458382c100ca0b1c0718d331b3e276c7264d9f960e0d4c33c81bf0732367a4edc08f058219c49cd8dbb065e276a9cdc1ad01a6032c337867104f609dc01a827d08b64a9c23a8e2e9a67034c2f58583247208f22f2c2571a46095c127825305e60b040d680d300ca023c9d88d3327524eac0fc832f06ce1d0c3a287d70f8e1c2c2f2823f273635529d8c1bf1b894e9e161806501c64e9a9bfc2b501a617ac2c18239247348e4169532382520b249d69322a5630b54958537585924dd49bf93ad837e071469d537f82520b249ba9322a6f70ff4202807c8fa31fb43e88608a64737f49918d4ea6eb0dec57982c90252188430a835305e60c845838d9f1b8a4d829b8c08f0582032c0328671065e05dc6dd827b04ee4e7c0f9827d190608dc06c803b01464dec38753618ce24b3e1ac89da9b8b095c7254d9f811e0bcc16081ad018e01940df93910dae1f1c386871b276a094c1278d3327560b6c6c3c1f9065e359e13e82689ac7030435f8d5f8fca14bc3b48c638a76122a59dc7d70daa4e42583cd1f037e33da579c2c91a5a06fc6ce472d86ba2bca1abc35d27610b363378671160e0d9459d42c986ae07141648d9d038a318c16686f90f8e1cb49db8dcd01c20ad416942cd835a03840e78187059a071406380cb1a3e062c6418d7b00ae02aa166c67118c603840d680cb049e357435687d70dee1cac0e78d5f1a0a0ad4166827d04fe09dc6814d5f830e07140c4818b1b9a320c65c82b5059a09f494f4c6398c60bbc633c1c526d237a2631c1ad1b8e319c6828d090712318a633c1ad1b8e0384032808f02024e4493686d10dae061c0c587e50f8e318c35486c50e1a35746af838918cd3576032824f007e01e2633cc67263a358a1abc2c901c206b403283571b0e371c6ae8d0d1b8a04049c8926d0da2061c0c587e526a631a4354807b263a00fc6b34d5d835a0d5c6c382c901c2072406580650cf219c416092b9049e095c6cf82771a4604049c8926d0daa061c0c587d718c61d0c1cc8367065e318498e8d5c9b3f361c1ab81c90cf2318c6ccc2d50731361e1ab81c90252071c16480e1035a019467f8d8f02024e446cf926d0daa317c0c381890fae32743a1929f1b0e361415e8d59865e0d9a1abc1c90252071c16480e1035a01941ab8cff1b1e023c0808d8d1b3e317c96781870312327494f827d1b0e361415e832f26c24c746ac815d007e07dc6cc82690e321c5c3eb87e70d5a1b5437a807b025a13740e9536199fe363c6c2832f0cf219c41cc8a829b0f09f4032939f052e361c6ac82b704b200fc1668079266e1caa967cd9f18be33fc16480e1035a032c33881cf19521be41b0832f0f8e3614396827b04ee4e7c102827d1b0e356412c82cc9b3f33fc04782c901c206b406586710316073c65486f9065e1f1c6c286bb04ee09f401d80a29953040404792ff02fd0d5e0e480e1035a034c06780650cf219dc1798d0d1952023c0808357030e06940d392cf039e01541cc86f70df24e7c3eb87c71b521a6435686d50d8a0aec09680c11b3e01ec00b840507d20e7c1fd8df09b3f031c065803f26e2359a1abc2f306ad0b26338837b05920bbc1b98d9f05e64b3c1ab53339a1a) (q (ReplayFast.packedGroup 6 0x1b7c38b8763088a4f143378445247e36ec17a8bfb02020614223c32f1bf90bd667982f51c0511166708db11be20bd6080832f0309060e0ba820105924e6497881ad01a6019433786710d1207140e187430b9a111417a923f088e060c36f87e70d8203045ff935d065e2d7c65485e31aa9060e0c0818302020cbc66d444781a60b2410081c50e864e6497881ad00ca2c3c34c80c0888b173434481c502ea0804069866f0ce2061c35684450d4248fc9ae832f16be178c223929c8d434cb43504445830e1ab42e680d30592080434481c50e86070c0ba935527324bc40d680c700ca19bc06086bf0d821f943f386a90dbe1c5c3b184450d9248fc5fd8101030a0cbc6fa935308a22ff6004807a97f7336c671844f08a11b266f8832f195d1ab62e680d30592080434481c50e86070c9cc8b0f1a65173606982c904021a240e2874327324f146d882f51be20cbc2e64689a60e4a3a222cd551c063224197827d030a004413441ff8d9203020bac20105924e6497881ad01a601943378175037a06fc6fe87431b761c1c06086c10fce1c5c2228e1d247e3934717832f0b9614141378bfd0d1207fa222c2c901a608040ba81bf260505d610082c9035a034c3378cb9038a070c0ba87430d5a2fec17a923f278a4d741978bff195211125ffccf308ea338a17ac1c3038a0804164939925e206b46a092ff05e92fee9cc8db1278a2c3a3a1c743057a0afc6f893c51c051d0e9cc8da91b624f1457946ad82ea32e40e181c504020b249cc92f1035a034c032866f01821b043f386df0e2e0bd491f93c50d321ab40bf8011020209bc9798cf28d5b32e40ba86990d7e1f9437981c5035a19bc1978dcf1a751a6636187d70daa1afc3f286f3038a0b249cc8da919a634c217acce11b6237c4080939282eb05dc17a80bf0b9a05d4222c7431aa905d6164939904022c3c05f817502ee061c9aa92f101a6033c03281890316111423a932d196631cc709931d253e35c413e803f03ee09a438c87d70d321ab400b807b073e10141fd4445888a4a72587d33f08ea370a2e6c18704024d54164939925e2034c03285eb278a38846a08db11c2e10ac0c58caf18de1c6498e87d727764c8a17accb90386071416493991bb20bd42e4caf31c690bd665c81c5038637640bb818704024d54164939925e206b406380cb00ca19bc06086bf0d821b0c3f287e70fae1aa437987170daa34cc657923f05ea35546a285cb04da028413e80af18b10bd60ba8177030e070c0e2820126aa0b249cc92f1035a01943378189031632346d0939109260bbc297853b03a6173458785c90b9637d45fd82f4961f0b249cc92f100ca09bc587800726a601ea2e6c2ef17fe380c94e8b0f0b9a0bd2646cc8d18a24c746644caf830e35040c4818b195e31bc98e929f1ace35b2699c2c927324bc40d6806501821b0c3eb86d50d7e1f9437993551b5234c46688d33263a4ef26ecc18704024d54164939925e206b406985eb278a35046708db11be2062c15e8c6f263a4eec9748d6c997332e494793550592071c96e820101a64f146ec53238d5a020265cc2c904021c1c9cc8dbb25e206b4032866f038237f419782bd018232e436087e70dbe1c5c983817f002209bc70e8e4d247e4f0a383c66f1c3a4f1c3834cb9830e0b249cc82011b7607046fe82bd065e4bc40d680650cde030436087e70e2e4c1c70e8e4d1a9e48fc0c4818b1c5e32e464185cb253e09f4136529d8cde4a72983c2010592034c981d3c51c390806100928e9c6b36a415f8e029c474bc47118185020233b2711c32f1b7532866988189194133266688c5119924a7c6b3c1f71acd3686032812c86cf092416d82ef06f60d9a6cfc2c92732360e38a93571a4911462e584509abf031c06580aa99a70b249cc8d03035a01946694d3385924e646988d03035a0194630818b1b76334e0e18cd1272232a4662c355039d2bce15e93c08d8f0bbc121420181a6032c337820108e611bc22b8e268403034c2f5858305924e6497881ad0196019433782010d8e36fc71f82bd0826030436187d70eb6115c1f783a91c651b1e03280cb01a606b4164939925e217ac2c1820108322bcc66281bf1b761b1c71d4cc5998a019406580d3035a0b249cc92f10bd6160c100841915e634c46a486c7857a122c060853b0d921d843634cc580ca032c06981ad05924e6497885eb0b06080420c8af30cde3314245853b0d8e1d6c3eb86c301820af42978dba8d8f019433783ef075214bc3634cc5883208049aa80d30bd6160c164939925e206b471d8db51a2e070c19782bd19ce1a6c12e8ca91aea061c0c5931d18f12bce337876d0ee21f5c3a3875b0d920fbc060839f07520af422d8db28403080470081c51c95080610093ad1bfa06f46a742018832034c2f5858300ca19bc10081c50bc237dc57983ef1abe1d5a583d37309152bce0048015266508069aa82c91bfa4b746f441ff840207fc906444f857a0cbc0098015030a113c13749dba65a384a34dc0650d351d0e23a87428d8f034c06580650cde38bc91f845b1c3a0e7c1d686c68e8719bc3a142f585ea0bc490647439a6611dc0df870e8e0f48fc71746a18d42388c2398e348bc337f40e18cda889b1afc06042c9889a367438380d30bc217ac2c182c9037611340328d1f1a9e023c07089db0e862bb606985eb0cde) (ReplayFast.packedGroup 6 0x32246fe81730cde19c46dd86a1065e38bc47584568bc7178c9474451875211422f1c5e302fa4b743a145e38bc64a3a583d3991b761afc3f28769160d178e24184811702178c70e4b81836e37f22f1c5e30e87120c6f445e388fa120c0be9399011e01942f180c11bfa179615e8dba8bc705f403880650d861f5c36a85e30b06092417783070e85178e36187d70eb61b043f386df02f625cc6e18df482fb17940be81751b92178a5aec1750ce20dd41c492c71a6d17962f2928e8e1f4be40604707835e353a2f2c4830bc605f2222c2bb255105f60be8df702fa05d4337844508d614e471d4445888a05f464481730cde187430a8671019a11fc241847b191a32e46ca8e270b5616345f48b5d0b960d646398b8105aa09da2e6c32f27862d7a222ce3b02fb05f40ba866f199214e21fdc09701a905f622283fb02fa37f21fdc66f08da1c3a0bec5cd088a321c2f28e1d0cde48fc04781b700ca030436087e70ec605cc0be83fb0e0e361c72643fb880a01cc1cf83fa82fb1b043f386df0d7e1f9435481b702e6023c0328cbd065e05f40c24d8788a238ba65ec66f247e1c1a643c1750cde1a242f58073247e160c64e8d9d036e05cc04781750cde19c41608cbd085638cc6df845f065e321c47580f101a932f66e28ca180ca030435f87e50d5201f4003822c993b19c404b827719330b5c06a45cd8b9a37f2634c45f18d11c1e71787071b7517362228065251e06dc235808f08fa12047098d910582030436087e70e2e0b0406480cd011e117422f8e0718de4e7c02c8db11b0e02b2222cdfd07c6111434485e508de023c03281b701820f8c34486c30fae1d6c35f87e50d523934209846f17fa25cc2c68d9c888b37f4209846f058e023c03281b70b9a179406086bf0d821b0c3f287e70fae1aa436f875b088a326409f807b001200f44b98cbd0b1a327264cc0d102e605d403286790cee188430a8ca1027a0c640a1807b034a00fc64c4445811e06dc03280c10d821f9c36f80cd02e6111471145cd88fa06dc237808f00ca373406082bd058217346c2939f18bf117c62f4dcd88fa11bc36086c30fce1f5c36f875b1b8625cc725858b1b3932860db80cd011e19c401880fb020609ec0c28181065e32826e1c1b702e6023c00983a9030a0cbc2e64cd381824bec096417382e619bc0ba8cd30a71367e1cf83a919b6389a6b3c671035e4d1c69d8d5586260de2699c0f1196533ce9638df699b719bc22dc09908b5334e0b98cc989064a3a65cc47f1c2d32ce03880d4995f31e49cf8db48d13187430a86889953020499c81d297fb01945fe4c8d89063902583d3990cde2c1a644c1751b912c1e6da8413160d31ce162808f036e019406086c30fae1d6c0ba866f1b66361463992831b6131ce2c6817b1b692ffe17992b8961f2c3c7098bfb88da385a587c47308de389a164c4830a7105e6164808f036e0cbc337923f161e393470e8477057e019406086bf0fca1aa436187d70eb62fec03886c10fce1c5c71d817912e6160c12281f30bbe09ba0bcc0990cde05e25fdce4d1c3a11dc0328d9d0b1a2ff41f74b0f8cde48fc70e84131c7505ce0b9928e8bc705d43388c8906e9171e2e3920c82f30e7c22c41738cde178c7178e3b08da03940ba80650ce205e40b98dbb161e02ec0db92f7035e37f46a7837906ea4b1c177831306f637346ce825319192c3e2f585831c5e11b4072808f02ea019433886a11bfa0de4639817b1c3a4f146ce8e4b057607e412b822c82f711b403283a902f51a862f5858308da03940478065057a030436086c30fce1f5c36f87170eb61c2c22789731c3a4f146ce86a11c9525ce032817b88260fba0b9ce3b01ca05ec047817500ca19e433a8671012e4b7c13b827b1b3a09f4013820501aa35ec16b824f1b9a0ac415a92a5014a05cc4b941799c5e38ec06680c9090238741d4841317fe37f40bc8dbb17f62c3c97b4c8da4724aa25fdc67102ea0dd471780e502f6023c0328bfb05663734644c3891bd12fee2368bfa98e70bbc717846d01ca023c032875b0eba1f5c3e386c30dae030415d8d9d06261d0e9c88cec82f305d4338837905de38ec072808f00ca4b7c13d8d9d03e608146bd824f007e01f435487e50d26005c0bc874297ff120470e84130192033423680e502f6023c03281b7088a36ec15e8bfb81821b043f387170896117422f826d1c1e320c13e9312888b019433892df04f6367410282c1088a35ea17ac2f501811a8612b930482fb001403d417b82f605dc0be8bfb19da05d433886a11bfa0de41ba82ef06f649b46a792bd1bd12fee0be817b0d4237f4587d34f1bd11d0e71d808f08da1d0c6dd82bb26791d0e71d846d011e4b646e68707a73e1ab622f8c828d43023c338832f1b76025c96f869904f6367471781f3040a0b046bd824f007e38ec03280e508da08b406085830d8217ac3f384810d2e4d4470e46998ce2025c13d80350cde11f422d45cd80ca19c46d98e27012e4b7c07285cc8d13169c2f545e3813211f422b45cd84f6104c6c98205058235c4222c0c1049e00fc17ac6c3266e01f2100d3c51c2d05d61008175037e0b260728e3a840305d407080e51a91060e101829d25dd05d616480d30cde08040ba8d11247e4f146cf417584020b249cc92f1035a034c0328175030606ec0de81bf0e861c1c06086c10fce)))) (q (q (ReplayFast.packedGroup 6 0x23ae9cc8af317024bc43388e4d1b76172c19788f5268609b22f2cb8127324bc433c83970d5a38ec6a780e908da2bcc3388d7b1c9a36ec19785cb03ee23d49a1826e86cf05d49cc92f1160e239c4ed836701ea0b6c13e93990bca23ac5c0899701821b043f386df0e2e2e049cc8dbb065e2bb69c7826d0022112c0c24367a73217944ed88e711d6265c1b349db88d611cc98149979c7603a46a748eb80d63872473c48127890d9e07a8b8127324bc416a8e3b01821b143e387450d861f5c3ad86c10fce1c5c36f939900e236ec725832f089e0d9c2c1859d1c3a10441f746ad80e20c8c94946a19a1205cc0af8c0c8bc705cc0af8c268bc32d74988450580da0144044417d8ce20cbc0be42778a0a48320bac17526a909a636280c082eb09a40ba8d0d1a2609dc6c1939f059b265c62a427799fe0b040348d13012606b406980cb0ce217ac6918d170b0611b41669397273e09ec67d8c5503e6094413b42cd9a26345c23680d30bd6160c0498cff02e630340d682cd01be03a462a85e119ed0b3668181f9058201a40b98c0d01821b0c68487d70e16053411f82f3198109de06f822c82eb05d41348173184e19dc3378277037e317c6e9427782ea09dc13482cd038d17860ea8447809a357a166c173184e057c6e9427782ea1784134417d8b962d0a0bad28f04d206b406980cb0c4218542f5858302fa364c719806905822bf41908ce302020bcc0ba81f925b608fa0bac6711b6605d413b825105aa4d844ee417d84d2032c0b986790cee19bc31086150ce2178c190817d272e4e7c13b82d5088e06fc0d382cd11d6306462f8d8c859b0b3457a81770d59111e06985eb0b06023c0d68d7b0d42320c4738aed1b3a38ec725825100ce0b0406f870e82fb188430a85e3064209a404781ad018e032c0b9844717d206fc4ed8c11065e30246668c191b2a34b40338101009a11b407480c10d821f9c36f817d02fd30260df81730cee19bc57a82f31812335c62fc165270130460df80c7019e05cc33b866f183a01342978089180713ec2aa49db96be0cbc57a86a105e6276a5f4c6210c2a178c1908dbb065e239c57ac66f0ce22bd25afcdb508be31825aec1590349178609485e095fb070c71745e384d2070c2f14af595fa112c57a49db98be36524cbc45f1a2d09a6134928e932b124c90948eb85e61a82356c671132a0d644cb426984d223ac24086ac91d719c404b827b004e3272356c2690e8638bc3a1939f0d5a38ea350cce708be3142344c173186e117c601426984d24a3c35086891a3d1a865c08689a62a1d0a134d28f02e609a46068d1700da03d434484810d411a263a18d1e84d309a434489db00e6120498a86210c2a0c8458380f501aa02544758df518d237da475c66f0ce20cbc45e88eb11ee33b422582f31b25276e310861506421d0c6fe8743065e276c717867119da3674179844b15f9276e337867115ea239e6ce82f319d91a263108615064205cc3378c1d1b5236cc6c28cd100da03d417986890902035446a844b11951a263a18dba84d34a3c13489db0d124c544734b0782e630fa4edc48304d2239e0b98147187d1a8635080d484d309a434493150bc705cc61f814d1bd109a6223848304d2353c07485e28ec7389c0748d448e2b37dc0748d3a8b9b05cc60880e9186d115e97a80aa888f111c15e82bb1b1d111e2e68da884d3120c9788dbb0ec6115c17782690e2a3434689844b059909a623584812612030436087e70e2e120c06482db04fa111c134445788d6120498480c10d861f5c38588e719fe34440fc8457047d239e23584812612030436187d70e161b043f3871709024c2424180c905b609f4134832f1b1e37c470081f90b1608fa134c26903f236723b1c4830cf20e5c0b9814d187d1d0e241868886af01941ab80c08d8f11ac23993c51be10d5e03286c30fae1b541ab445184fa0b3a0b9d28f02e61142350c0950132315422f8d128b9b0b046c2417382e617262418d1e88af162c691445182e6322468f43578d8e04aa0bcd2cd0d5105d66d993971ae105ce0bc80e301ca372c0b9817901c22d720b9c17302f2038c06c80e502ea19bc3388dcb1bee3904657832f16be38ec2e58e2708f6115a0bac17901ca036407180d702e605d433786711b9637dc63c8caf065e025447385e301a90b361ab82cc82fb061c0554179a6aa05f40bc846b08a21734228846b08e6115e9968e2688a311ac237847108da4a749e289da82f305f40ba845702f206dc6798d6682f3115c0be939902ea19c40bc845106f20bbc18985c90b9b080494745c9811e01946da85c9057e030436187d70daa01949c88ce688a305e422b817d273205cc22882010e8637da228ccb908a217346fb45c99c8211462408e1682f3115c0be817925ba378a0bcc45702fa4e64047806502f211442e480c10d4237da228c0650bd636d42c18df71b3e38fc15e8419261905e622b817d2732023c03285e30b9203046fb86c10fce1d8c22b85e302fa4e640b9808f160e05e423d8c8d08a2389a2f1c4831c75115e0be81750cde178c22b81b71ace4b1c29c8b8088af115c0be85e325ba32246f44743a73205cc0ba866f0a72173633786711c3a36ec726923f0b99115e2f18457251d1a8636087e70ec605f49cc81750cde14e40bcc173011e39346dd817908a238ba22bc17d2732) (ReplayFast.packedGroup 6 0x130e31b84c2897f18dc25f44bb8c6e12ea260c6370981022603680888ccf18cc33346698c6619a21a1c67106850cfe338833e867719c419d451b8cde146a1ffc07307fd100603984008183110c06045c9812e1722391c17326691c5e32792568e2b0ecc912470b80a2485a383c17318751b8e0b98c368dbf05cc61946dd82e630ba36bc17318551b560b98c1e8da305cc60e46c982e63062363c173184d1b160b98c428d8709f411146c1811e03fc0c4817e8d7f14f42148ca88d5b1f3439141a381c64c920d0c1a30d0a0682350c6a10316062478d46a19eb606347eb461f849a0b3a2f2c1b700d20bcc9c840ab812a03bc05540ad812a09f4056440380e6100a2f1c1bf0a71115e2a48447837e14da1f9cc910dc50b3688382f32051030606080b30ce2319c1bc40c18166188430a867101820c740e083752562111c06082cd0c2a188418e80b301ea025402692c70cf219dc22b42cd8166185431080c1063a070416693150e864a3a166c2cd01664b1c33886150c42030418e81c106ea178c6a786790cee069c6dd83f31905178e05992c70bca02cc22386150c42030418e81c1253603d49638707012636746dd8c8300d20aec0c580db2541111e060844e87e7062c16a92c11019030617780b3258e0d4c33c86770ce20e241ba81c501820fcc9cf81a7160e4d240ac8c95263e26ea1f9c2ef018219c4059838906ea031c06592c70cf219dc1f98447009a05640d280aa888f19c4059838906ea031c16d92c7058e0d4c33c86770cea069c157934902b24ddc64a862d242a26921f9c0b30ce20e241ba81c5160d03062f180b30ce20e241ba81c5258e4e849a383f301824e7c5838159268a325436a87d70dc20b340498101089606020bac7e50db90306059867107120dd40e280cb258e4e849a381750182111c15d8d9c888f111c5af40c18ce202cc1c48375258e4e849a380cb02ea178c0e280931b76111c06085e59a92117c62c44478ce202cc1c48375258e19e433b8b5d088d0306069934707e61b240ac9345192a1b4436b87e50f8e1bcc36293a3039e35fc060417582e6306460e82bb0b9605d462345e3816619c41c48375038a4e8467645e181fa04aa2e6c03307bd1726338827a889f05cc61143f380ce01a46664175812601a40b98671186e173423680c10d861f5c3858175047e07cc0fc827b183905d60b985830bd61204621858b185d02ce0ba93990166344c6c188e71a2211cc1d4844f0d424e649788d0d19ee06cc4738d1100d6340c15e8d0501ce030436187d70daa1d6c35f87e50de60df433c839902e6303403886210c2a178410185c90486091418d858303a6053c1f783f309ba346a2f0cd052732340c33c867519f60aa413f89bf04b6348a2e4c8e71a2201ac0b98c0d00e2080c1218159029a0bbc9ad444f8166344c0ba93991b06239c68883a908e6343468182bd02e630349788d171a46104422785e519ed113e03581b301d2030436187d70eb60fbc2c185c90bd502ce2278dd3089e178c059444fa6aa4a3c059817502e6113c2f28c32889f05d4059844f0bc217960af80f700e2188430a85e5003e006c121824506364e24306c1bb01a9179630e860d0cea17942bd88e701ee01c433b86210c2a187c0a38089063605840a98243097a10dc344c03507bd179603886210c2a4a4c0a3831a8bc3239c2f28173185e1a241d488e702e630bc61b8c43082201ac15e80f727324bc42f082db264e09f460a81f7271e1c643eb875b07de160c2f58483187d17860b983931845113e0ba80b302e64e6460e815f1b4d0d9e101822884db04dc08642018406089a0bec0c7019214e2059d355251e02cc0ba807102e6120c47385eb0b0605f46138df51a761b1c6fb87151be2380407a806b075210441f787570fca1da4245853d08ba37ec1b38dee82fb05d405988e727324bc433781b702fa36cc71387631c2638cc15e806b08de10446b1417d836e05d405984830bd6160c473939925e205f407a85e504da0b6c13e844f057a0cbc2f086c1040235246a08d5301be0ea42088c5907de4c9c3ac8d290fce07dc38b938e84030af413e88e70bca03d42f5858300e203a406d86c904021ab402683a903ee02249c784050e3e1d841f746c1865e0af413e85e5036e030436087e70dbe1c5c57646ad9aea0a7463c45e191ce120c338806700d6202467081c31965113e2f2939900e234c46da8dbf1b6203a4208806b07520fbc3ab87e50ed2122c29e845d1b7236b41b3c053086a0222136c17511ce17949cc92f10166120c2f58583036e05f433c860d0c3a19d41bd839705aa1ab42bd826d065e113c1b385e10d92352406f8c588d9303a406d8c788bc303d433c86770bc117962398bfa86cf0af40db80c106ce1b0c6a48d411aa61f5c1d4841126f1113e338806b107a23bc43382191ad90d9e15e80f5036e01c406086bf0d821b0c36287e50fce1f5c3e386f30dbe1c5c3ad8745089e35641778243003e00b40448cb3080a073c1f786c884db239c9cc8d311b6a2c3c6df8db101d2104403583a907de1d5c3f28769091614f40b28db882fb05cc60e85cd186e30bc62182bd08da01ac1d48411261902ce6fe8e2f170205d49cc92f106ce2bcc58380f50bca0b6c13e88f51bd223ac0598e4d1b76172c197817d04da0bbc1838719167633b247ac4751c99)) (q (ReplayFast.packedGroup 6 0xda726c1f705064e2a725c5651c83194c3144e3b88ee161c1f74e358192091400f80889c670d4c131833a8bff17fc3454e2f854603c49944e2786d20b8c19d4e2386ca47cc8fd868e9c3b47e43454e1789fa4862707c1ed0a461552703c48f09ae12a23d7c7af0f45380e24784d726be12a43bb87fc9c0316ec32d4dfd8a461a1a6fdc523097537de32886669beb125c25d4df18de2064a6f7c6311bd336fc2544dd98f4e1f026e7cdbf095937362eb85f69b97175c3434dc98c660f861a785d90d0d0f5e1eb802107c1371e02f83e09b8b0eb41ec4dc3a4ae185c2bd4dbf8ef61fba6ddc51f092e12f26dcc3590669174e3f487bd0ba536d631d8d849b6703dc2a681bf244536c62f785dd0d1536b63bb84a69b531f543e185d49b4f188c2bd857900be0ebc1ec4da18a4214526cfc3cf249536763bd8d958fc2197a6c9c63b0cbd36462b18561006d363e24b851283cb0d1c34341d783ca075c06a4d8789e215326c2c4d50cbd360e26a8d7f824212f26bdc7c30fa935d60ae81a49ae31d943c84d6d85aa17ca6b3c0930122353a6b1d36b0cbd357e047808d039a06426acc78f1aa71f7432f4d4f8ab617526a0c4910a1934ee034875f26164ab469bd30f001a08e2698c09308ea1132696c09501de0352694c01d0445348e1d5842f2461309e0e78c270145347e02c92d69a37097c68bc3a9083205e61f7817900f93436021806701b634242f092eb0d6934260c780a29a0b18d41144cfb8082038c12f842500f933de020840d07de33ce0bc807a99db161c2f34ce189f6154a66bc0a3184e0742668c6a900f9333602c93288bdb17b43434cc98066041408384031983164c2cc8628997b1a0c2f74cb9849e1112657c2a10d0d32a6293868699470edc1da86288d97024415e86ca993b4ad411c45e585e6179495d8236859b0b348b54c9587620f621c8c3910d0d32463dc878f0a0d32362488506991307d46ae92b5046d321e1c78686990710a403d86b318f31dc42454c7380aa4ca2634c1c107120c141b84c3f86ea0ddc1a48c3e8c1b01bc3064c67857e4c3a630c5030309317e00c92d698ab015496b4c3781e2015c61b4c47865e06dc0bf4c4386ee30fe171923698770dac06a4c37853a4ca2619c1c5244130be081813c9857017c1ec4c278d6e1bd218ac239002a0fba187c315061e18a2611c47f0805307e23f8400983b4acc08b4c19a672074260ac3ab182311fc9184c0d8faa1d942334c098a7a07425fdd2bb047d2fa60968b81a45a005a5afc3ab24612d761d583d8968718cc3434b3b8d0617da587d23b04712bf622692c295eb490c1114af38756100a576c0270445276e02b92d6937f12041d583fc934b0e841f74997832e4b5a4b9c04d25ad0aae24080d4854f0aac34182a691eb489c2b848ef81de4ca2475c4cb0f061822433c0a30d724cdc03c483d87560f72406c055016120263398753070106660cc819b0d0d0ec61d883af0c511fe603c87f5a56e1d8a152c057054a4ca2394c2b304fe07dc394826a8e03086c38087188fe71a9c34547f18fde1c363cf853e815701540cb80aa863f1114386922d0ec50c5e18b861b063d0d5e03883568d7f019435f422d80d208b2387c0690e1d1fb602e921c8d2b01ac34a47eb83624ba23f3c091271d1f9615b93be822b03fc08a47df811a328a2f0c1b10bc11f5e0d88da08fa706c46e347cd88de25ca3e5c2bb26351f2602d82228f8f10a4919466d8c6619b203ec06500f901e6032807880ff019403f407b80ca01ea040c065010115c6317857082ff023c0bf423780d208da135c09104d506060478180830b023c0c243ef80d60fba051c08d01450fb603583ec87e301ac1f8423b80d208ea11fc069047d08e60348238847b01a411e413380ce04ca096c067025904be033812e8263019c098412b80ce04aa256c631095912ae31884aa895318c4254426f812209ba32ec62d0cb919863168660894f18c425345738c5e15ca2b6c62f0ad915be317856e8f731f7c3e947b38fbe1eca3c0c7df0f011cce3ef87328e271f7c38947a78fbe1e9a3d0c7ed0fd51c863f687208dd31fb437447878fae1ee23aac7d70f0d1c063eb87008d9b1f5c366444d8fca1132349c7e50d251d4e3aa87528e831d543a047258eaa1c92378c7550de11e7e3d0879e8f271e843c947838f421e0a3bdc7a10ef51d9e3d087668ddf1e8437747c38f9a1f0a3dac7cd0f691d963e687648f531f343d4469d8ff21a723dec7f90f791ebe3fc87ae8e8f1d1c3e547718e8e1dc23cbc7970f911eee3cb87ba8e0b1e5c38247898f8e1e2237cc7c70df11a5e3f386968dff1f9c37f46738fea19ca3f7c7f30ce51fae3f586728fab1fc433947cf8fde19ca304c7d50c111a763e78608802f1a7400b46978d2e005a349c693002d111603484448ec704043adc06725a91d5e293925e8d8306bc36047458c9e1992335c6330cd509ce04b827281630254058457b8c6a15ea125c0710495090e038824288ab026422a445981321162123c071048d09160388244849301c4124427b812e09ea13ac09704e91d0e04b920a84f3025c13c433d8ce20cf225ec6370979145633785148a2f19bc28b45198cde1462289c66f0a250ff603983fc827b01bc09e40a9812a02a2057c095015d15e631a85788b0318d42c0457d8c6a15f22bfc6350afd) (q (ReplayFast.packedGroup 6 0x1e843c191f90fb6132c345865b07c6161c2ee85a111a5044646288070c5a0254045809702ee19cc3f486f10f16350405084491e6e3c9c0c9819104ca044c0888b810bc137a689d88cb02ee257604a80a11e752506431862d12ba0b7c4a0495da5924c7a4a0c3652579208642788211281182630489498ef6129a410c84f0132025c89d894912ba150e133844b2265027604a809d0a862084411c34d06c5208604e85432276208c31687e90f1620b4410881d889647ba2a1c53b1282150c320862d12ce20724a0c095069a077c0d381a10a42043c6f445438a7618b404a8815069a150c96d88c50fde1dec0ef81a70342148408793028a870d3404a83638a4e4bfa04ec62d1d02027446287e922761e2c4658177271a232204ed2fb071e218c320862d0132025404580970fde1e843cf87db0cbe137c4a082df04ce4af4834901b1eea44cc1b18361013a062c950846d0a853a0631684e5244a3a02746c5dd0d193a06272862d0f421f6c32f863f119139ce31687ee9be33f3c7dc818b1e25259e2728d62871f0e3c4768862925b3d447aa832f125923b61a58095012e0b5497a438f871e220a43ec0950a4e214e09081a8909f0d3404a92d8909323b49b591f309be2392413cfc903163c2a1c7c32911724bec04a809721a60e3c413887d101621247a892ef2276213c0bb80a11e6d2126405802d04860e4c1c5815f1d0205dc427851f0a3a4bbc424885302c63ce42728f7a90fb00b413e801b044621f4016824304fa025c8628967219e095486a4967812e4174016824307124aa47b1487d805a090c13e809710fa259c6f88ea504ba43f26f8c095012e093c75b8e731cae0e249548eb91d1a0bcc0c5881492cf057c0ac8f51102521f604b906104a241ba413c38f25f60ca445c90d3005a090c13e8267104e0e24954887c92c7258c42b85ad10b5258e2da85bb12c521f631688d5105a21f4496810f014237c4339492d812a3eac7aa4827871e1a14065882706f20e6243ec62d11aa3f94320851f0a3a24b46b1482784fa025400d802d071621f41978f290446209a43ec27d003600b44b3438fa5f60ca445c887d071d3a060168243012e4014830906720d63a041798f6690fb434c43e4eb7849e093475b4f6784a620ea79cc095012e3f8c89790f71eee3ae40c6825310153ca6141827f1efd21f61c5802d0486204c43e8f39012a025c0508f6d1e520bcc7bb4f63a02a3d8c40a4f3984ce22ca4b3c9670446417a4b3c095050609fc79c48279ece0a0486c438f865222e48698813104e0e3c19488b921a6259c7db92ef1d2f44ec44f496784fa006c01682231d2d253641a8219114d209e97d83291172434c4a68967104e3edc97488149f6f3d4413380cb06f24b247aa4f51812e3edc7a8818b031a3f327a8cfb7012a025c78781891ea13d8e04a80971ec6062c848496781321a1c30892df0a32204c44f809502ee314c647818f19e92536065809906f202ca413d2ef22760564016827d0f92090c04a8827102a20ec465817701424c147994827a5de44ec0ac802d04fa1f24413894d12cd3a5e04a809702ee028482f8f3904fe3cda4b3c099012e3a5c405884f10ba05dc97c494d904e00b413e87c925de44ec1c48099012e2534133901d202a0864427494d812a20b442e8fe5014208647994827805a09f43e4815925de44ec0878099012e209c1c485d7129a40744b3482787320d4c04a882704ce20b442e8fe50142417c982cf35049e3942413c2df06621cfc37785d7104e253404b817703264c1482f4e97812e086482f8fe504ce433c74b825321893f967f2882ca5b314940f381a6a1a70d3404a81df25b206840d3810f024214846f4c62d1146224c6f4889ea02b434c80a82f321894c0e2548491119544ee04c90f98a3e4c0a80ec267089644ec80e82f321f14c1e22585d4a60b0a14833505f812a025c799905d0502417a981c4970a314bfe0ef81a6a5f3099c225906c9f574be41798fab2006063c79352fb819600ac09e52f9812a412c7da818f1e694bde68282aea5eb1764156504d8faa1ea42b64fb7812a025c79b904d031e3eda979c7c30ba14b261b288d4a0f70d944654d1788e6345a839c2af003600b41144d7b9af617427f2c17712a13f4683d90729eab025479ecf551e793dee04a8097065e3dec0c68fe49eab4b247e8818d1ea93cf679e9050a5e302548278f3b031e3ee2977c02b0036049a974c365263d4b7e015801b0c6e049a496c92d09ca257296ec1df072d4b6e46284e5119d4b6604a852525ab07840d34f45831e06247a24fbb8f721ff26f4c4e5092237a26dfcdbf094d3cf67dd818f1e794b260c4818b1e293d7e0c68f5e9fd341cc7c1818d1fd141ee7c1818b21493fb67f6907b031a3e2a961c20b04894b0651083c314194a1e2ef9286a57b099c3f4932f06614aee10882130c514ade1018244a56301a40fa8692a55303dc1c982daa5430404669529f81e20a4c994529d8c861a3294dc0f7252706f406a526d81ee497e0df80d4a49712042005243851e081413c523b8ab615c291cc45f08ba3c5a919c62d244b4dac8f94cf399e60fb217dc0ef1e390bde17b860305f51ca62e58728a43b0a04051937d2715485e0da810102fd48363cf87eea41703f40808f06a0531a5c3554cd380ce334a7ebc1b502fe4b240964f5b80be) (ReplayFast.packedGroup 6 0x63473f5019831e0624728500d922e3b22759c07300da3b242088ed09cfb01cc0368e71082239aa0bcc015000e05e267bc07300de01b473e84111ce9210e16d85f68f331e6442188c79142231a421d061108524f62eb85789257123c32449178826107c8bb48d18d524b341f648cd8ca20c9433348c780e601b446091d308563bc2460c41308223c0a454c5db0d0d210e45088429097123c253484390961e64039807100da3bfc89291cf08262334039806d1085212e039806d1152214442584dd108710fc42148a9a4ea01cc036843f11521e64039806d0052006446088d1081e10a420d83db1dc12306039806d0f8e230411a89170c9e2152454c8c700e601b421f88a892170e8467b48c780e601b421f8799118e0344067807300e22444485853d127a441488d892b213124f606880cf00e201bc48684c5202e4064806892b8a6205546dd48c780e601c4036840f08523aaa454c8a91222136449a48a989ae138c486479991421e6241bc35306411e6645483290f32231c038912500de410c44a88c31152033c19388cd106e0bcc1bb91b2919b095c8f548c78f32225446388cc91a3230438b8eb2919b01bc039903700e2406446190470b16095c38b8858918f22a4194807100e62254262911b0f32230c45480cf064e231c41b82f306ee46a2463c07100e6446c12b91d2918701cc037806d1dfe39ec2628ef091531e64450806f00e601c48cd9187205a443426292570c9e194449e88c7046a212a450c0d1019e14da423c8472252446c2c3912a908f211c8e9858923a9211e2c5858d23d91e6626a807300e213fc27b905d0cc60c9c42388c30f3222a42d488a10bba24d432388cc9143193403980710b52177445088cd8e1a1a2a3ccc07300e2233446388d10c8a16a429f85dd1c3a1e62461c583125608d4461505d819e034429b905d09aa199c31c864f20be41841f588a8a0c313fc445505f819e034429b8071126a24f429f879923f21a2c2c68587225141760399186a03b1a3c386c70d1001406e1ae926b202b0dfc802c75310053f9e343852707b13a3e03980710832095c88c4e8b9d1609547474fe584ae097c84a4eaf851e0b6a734cfe71cd2095c7ee4ea180e201b47f28eaf2196095c7504eaf80e201b4128825d1d5d3f96038806d1dfa448c12790ee9f9b094c12790d69d6708d448b492b80e201b47e6891712ae24ac49e88d1091e193429f879b0f3a1dd43c084a70996102c2068eb29f9b22547f2891112163f3429f4fe580e601c42db83eb22393f36247879d0f02192444548c3918223344638fcd1185215603980711fc5211e039807110a2212c4218847091e14fc3cd879d0eea1e049238649078a216442a8fe38abe169a7e6c48f0c9214fc3be87989f7319fc97b4bfd8d5e1d742098bfd07d93ede15a822c8d2b1a5411c4fab84f609d47bfc2e31ef70d1c19e4f7783ea3dd616182389edb0084014802f006a126c25f4f6789020ff27b1d0a304a6426a7aac0c90bd53ce61d6845a8e3b4a0412146e5865e0a04372817f000a004479c46e58dca4b8c38e86bb0fce001c0514f398566487279bc2bb047d3cae02e83db07be12dc21f474785261c7e10582748bcf03b4044426b84d61c7c3a385e69e5311f41dd84549d6f1f543e185ce9d031f0c3c84e27868a389a739c1ed02d11bae05086ea9bd319c41a286869b8b156c2b64d1d8a4a154264ec3c30b7215b2639c5cf25561a2a5c0c6830d02069c4aecc73034925462af8578928316bc2ac856d08ca1d9c3d548778af615e402f8dc490eb02843ea876508d121ae1e583d3006d1bae0ca86eb0955173600e85cc90930864165828c905b0d741c0481789e236ea403c05901610276476809c8a8713dc3344193993a01f204ec09d032623e431688bd1092027445e802d04860e3c43592fb01960254427881701423cac7b882f306f23e0a1b1d10904cb11748814193813a0e3c0c98667019a193c224852f11e623dc2f585df2341089e3be84cc832713f41c79218813b0e3c1b18227013a064c27e866910ea0334065864f10e617ac1bc85df06ca45d20c9c38f109e032c04b8193105a099c1bc83652261064e1c780cd0196064c28181770a7241f20c9c38f0326150c133809904ca25420c9d07b0a3a02640c945438196025c1bc9130813b089c427809d071e21dc41780a10a86099c4b74543812a025c7ba4227813a0e3c04c8097100e21dc113913b12a6150c4b748cf850a3dd2113c38f013a201c43b8931012e205442f82270bae25bc2fb8267058e233c89c828904a243d2467c6312401089e42f893110ee00bc00d802d12d20f7c11383c704324372465c2190ae5232604c88c58a42145a410c64f0ccd201e1b1838f019a032c403853106f20d948b84815805a090a403c38f0cce112606680cb0132186429b851a86c70e3c22488cf06c6232c89d88c5119218c43f7877b012a135c2478865039212a408781a1102a06249784363812a201c40a834d06c62082432d20d0a81208646284910c62484c46a480782ee140c06680cb0a6223249c687931a3a1fba224c09d11ae0e3c224884f102a05dc4ae886488930e3c04c88cb04cb14740c9c5190c32044627e8668813b0e3c97d80990c5a218c04e8821128220544678de9118a0444465851d0a32232424686190c4618fc26d8e730fd2))))) (q (q (q (ReplayFast.packedGroup 6 0x5ce06d8c26818b0efc20c84130b52250c382816300e239f47778f470462448c06284190826103401e80fd080a470475086cf21dd031603181a3080a10342098eb3083205cc06282a522c20a7488d41a38362038407e81a304a60ad4354933725d64b4c3eb83eb07d234da118c41308320f9c7d18419082601c4891818f011a038401e840500c600640138f5900f208c436986b70d86028a118c1b101c200f407e85e10fae08cc11883e507d2368a1f3c0e10832104c01e80fd00e2018c7d0912307ce43ba7d0c41301a2033c29b8fa09eb3063c80c43e7811a0f9a7a3c413083242f21f3c1f507ce35741f290288d9f07d436743e783ea093c04680d91aba1aa497592d3256204b41f380bb04713bbe4a1840520f60efc206841308324702759d0611c1539f62788419082610342028e7d23813a3e25086289287250c1df4d3f831e06247a34caf8fba4d9a62fc61924ad3076383868695db113c3434705983a01b47598eca8d9f0314014801907b64ca4576856904fa1b3c382821c983b0efc20c841323311b368d091910b9644da1dfceef00e60efc8c4842b23050efe1df86cd1ddd2bb6062802900324b5c1ec818718391b360398e6a850b0a1405143bf82c60efa228c451083e10948e64451a37210ac8de43bf9dde16a403980710d9a429c84c8451213e0efc57682a3053a424c12780c500324b5c0398d3f00da1b74657852510a212248594aed818a006499443bf80e601bc80880fd00e2426401e840500c600a400c8f59011a03647478c5f0d72028c13e8aed212635740fa86ab0d2e4acc1df81172162128c1ec4c5f80e63d6406c8071213200f462f4e8f80e63d0262fd33700f2095c85a44518b5201cc3668eef18be3d042d48eef0d9a01cc62f818700e242640d186b10e5e0ad412980e3018a006422880a898bf01cc037901101fa01c484c81a30d564acc01e8405022e128c73e83c12161307625181168d9b30742448eef0856107c62f85a901c200f420280730052006474780fd0362074437b86cd022e128c1ec91bc9d1f01cc0379038983b317c77785a900de01cc81a80fd01c200f42028029003247342128e8f237201e41ec86ab0946307280cc1b101fa038401e86ab0d5e4acc37c811703a2128c29d901898bf16a40398189210a16a40c38eef0856063c0398c5f1f2d365626587831b2944be35b80a295db0064576511b818a321c16d4eef80da01cc776911b0f8e3bba88dd11b09e21014014801907b2434a895c6190979446e039806d01a2033c88cc5371de143f63cc895ea1a701cc03690d31dc23bb420e8ef2a1a7432c77484071df9432e20890ca8fa70bcc3e94c19983201e284dc5d712a132be0628c87195e0b6a83dc029003212d41ec50558c7e197a7f8c0e304a60ad42268cd30d52001403c494380e601b486c923d1286103c77e494380e601b491e8f008b5310144a18ff120f6434c209840d082e16a482a91be8b5341ec86984170826250c2d48ff12136465287bc1f90459437615d8e4ca1b3105c20c841323c9434e4a185a91fe241ec202807321b2108c21491b921a6460a86cc073080a46148e4841f21a646ea86ac2bb262d32261278c88a0f73fc42d48943080a01cc036907b21aa3bbc776841b21a63b8286ad07b00da101486a8ef9080e434c77250d5a0f601b4202840f08123b8c869d055213705542aa507b80e601b47648ecd081e3b2a837c3711da93ede1268fb6a0c300a400c86370c6a0f7282ac029003212e41ec4ff1928616a47f8905520c20574278840700da3b1c2028e7c8dbf030436f506192863fc4036909aa0ab3fc486989429fe3250c7f8841f077a01cc0ae90609fe316a44a1840500e60574278906f1cfb00a400c83d88b53250c73e85a91fe21e64036905502ba3b442058ec6a0ab101482a4ff18f321014039815d20aa41ea450c24f21c116a673e85a9083222822d4c5a901a2033c49a8537118539f686a89431fe239f4039815d20f543564a18ff121a701cc036815d1d913fc6039806d21a63fc477750d39cfa01cc7f891bb083e472273ec5a90f32257c73e89429fe316a43cc8ff112bd39f673e8ff189c224d273ec405005200641ec84b700e601b47778e6b9cd610a421591d09cd7472421691cc928701cc03689431cd63fbc2158ff2895b1f6c3ba84ac9287250c2098ff09cdb00a400c81fd89e20f620fdc1fd03f61a724a1c06d1cfa39b22d4c06d0a7612242d489431cd9433e3ae930b245a4c3c005812c928714ec4a150cb88163b8a862c55f0af5250e2d484890f3201b486289431df1431603684892137057476550958ab215b2833c2c117fd228620b88a123d516a62d49067091201cc84a909b085a05748e4509b8f32250c039815d23a1425620b84190b52419c244815d23c916a624485a91fe310647fd45a981a2033c03985371fe116962d486170b4942460d88f04a0cf12247f5906702ae12248ca87991285419e037806d02de10143cc8501096e419a83dd06f084a10348c4506fa2ee10648c0506780e61224830d18320bf10348bd5055896e140262fc0c518bd3d067a09055031a3d627a0c18f03123d0282ed2eb0255372e31a8dcaa06f18ec345494389d213744a150198f32140273fc35924f53996068802908a9398e0da92a09ca7394c7328e4f0316398a729d0191ca6) (ReplayFast.packedGroup 6 0x4d8a380c5d326c20cb4221909f0d0a0cfc91b83530c361894380809f8c62027c8d147018c6218ec3d092870ff62b8434685dd0b41027e1e3855b0c621fbc3e78eb70ece1e9c15f84671dde15b4050809f03ee39342dd8700a13f14541dc937488a70b1c2f94211a6fa446c899871f0132448c1a481a701a6114c91585150352494c1088619027e05540ef831d06ed174e22183e704c64df4964920d07ce4df4964871f04c64d84221909f0ba64e2c9bf8990a71714846f486110a29174e1f3937d25921c7c13193610886174a9c0c34505c60da419e45d3981a18c42e991a30bba169484c537f8c62174c6d491a30bba155c4c690990a4216ac30c8514a13f0f9c853909f25e30b6c9784c0d8c6230329bec03104e9303652f8ae3078e028460652c9a2364b2401a823187760eb411852c988aa4c5c91543e7868e4b241f3833f246e189417482e326fa4c441bb537d818e034c22a8021075a4b5c157857904514dee0e68808a6f3136c56253778bbe2a7a9b8c5dd0bdd0f9e9b883e6a6eb11549b9c47d0bdd4dc62fb828f0af63ca42f749678c76259a9b3c55f0af615e4110935d875a48ac22a4941891225021f3c3e726230b542fb509995c6426457043e784c64b241a38671088648341f38b430a3a4c429adc3c710954c46318931115ba26445508acb039a135c43253118c62468c54e8ad9158e135c9b843e78886098c906936126b60f9c28e81e50c16183c318935d15c62b2c988848f078e36fa9aec6312346174c2ee85df0b422b826d6c67105c6392a1f3c44304c64b24906935d153a2a5c55083c71a9e123c1f38daca6bb4d6c9b393730c624d749b8537395c616ec4eb5371a346263456c936b839a21929b3d35b0c624d748bb5363877211529b0c3b308f211529aec4e509b62f548d18bd0a6b72b948f68aeaa6af10dc029843ea593148496453538c6a07929a8c55b0adf489c2b74eb78ab63ada9a7d1ed11494d262df85b314814d1e0e690be83cb19c40f253458c8a4c829a1c0d306ed4cf61d6933c9aa718ec6a9533f8f821e9c6e2533d89ee12ea99ac62d0c5e2b9248cc0c512313f5e31f8fd69777137c5dd53338c8e0d74346532d83aa0352992d25b1a81434e3bd87aa8bfb434c2fd85fd0baa1436740850ca1a71fa46d4878b21a54c8e22d931b87760eb42bc5317842608142bd4d598c7613946ac8c8c995f32bc3fe531586ba29fa989c3530d194c4626d8acaa60b4c145f6530d8c0a36a2984c55f26054c169078c8ca607193c2d052ff95260d7453852f989fe10da5c6c4df09d22e32735c4a70996101c29f47c79cd61f1a97bc02104514bd63058686a5e311f42f946958d2a05ba3fbc7f70cbd4bbe3c084caa5bf0f1492352db89f21532964c5150c2219bc0f252a1844215fa948c62d0c622b0293ac7a10fb64d9a91ec58b118d222e062888aa4771dd43df84a70c0a175290ec16b086a059a906cabb157e47b631791a2a3ab082c13d4dad9b5a1f026a6ce430a7a35328d1c55b1b51461631d8d62a2ef4dac33051618c7e358a865c4e509ae2b32849c32b1bc93f9627184e515653f5e26f8d629833038460c46e5856e1b92711c6471c45346e2398d1a99af036c66b46cb836e1b2a35fc0e50d7d33de0728cf6850b039c1424fb98cf63ee25fec0e517f93d8e7f28f6292830f0c4a042d381d60b4a7bac0e103a133b623b8cec8bcb0b042f24cc9890233226aac0f71ee934de04a8d369a4b10648654d1382023f5a684c0431a111f9e15e87e68fcb039c3f247df80761f7a613c51f184d34460e08d549a070d749354cff838a0dda2f0c0670bc11a66047866f0126344c91f8d110122340c9cc8cff0d32349430e86152125179e02685e6a267429c88d9328a2474cac22a83b90a29446e00f8274a1df15742ea50d98b1a072a869c6050a1942f63418681216314543139236a0c31a0483050a78192427e13a803508a942662ae8da8a12716342d588aaa0f711fc691494f812624fc8f7894ea0c313b42a6505b83ce347280cc2e306314046322868a9f6f35648f748b18126175c45888a51ace1f143c98fb7113a47bc44b4fb78d0222c42eb88a51ace1f143b38093011a119c1e1888d078e22441de87c10fba125c25d84d509e622dc82a88969f4300c400e82289eeb0e4c0f8417982f208ea7afc6250b4d1a566178170839705e434a40ad8eda0ae4987848b039602b416845358906071429a4f3783f23cda7acc05b024d3d1e8c991a30b9644e2777c3c7247534fe69f8f5f20b53ace29184bc9d4303dc2a94e7d8826114273cc6530abe1682735ce6b247939b691b828f24811f1e7358efd0f8e3c02735d0d91cd51b3e01d86ce9a6f01b4076922099ef10a429e848a92e703b44b94c27892e14524a1c629076224762b38036918f18ec948868a90cf0de41bb8705868a48da367c0d910cd16a64b8897d043226321f4c5d905b50f8629283e087cf0f9c5b984db170d0f9e26b84df16e90f961df892509be24721dfc4e509b624d219bc58d1ee90316037806d018a0efc19b8e79018a33da19bc06f082610648204285831e0a12139c491094d07f634591fb0cbd068e0fa8fb6818b250c0d18405005200640fe8943018a068c73288c7080a01b477d8e6d20f6034406785310f321404257851884670cdc1394231844615fa0d1c0c521a5)) (q (ReplayFast.packedGroup 6 0x1e043c740a980aa02a256ad205265611f43e89099240a1164118844315c618bc56a87e90f1647bc56553ab8242130a9d4c4f7274f0ca490c53738bb2079299ec4df09d22e7284cd3a7265642643409372a1334e9c04f909908b20ee499e53a7813e125c28f909926c24cf422a847d1d6e4e9c27b92aaa74f13cc6dd921902b210fa9d2c32720314e6e1ae935ea133481422c83ad2132110c56b894915d2426c99a9371932a2b329b3cb2506ba2e0a978c6530ace18a284cd20521324cac23e8e8d068a02648999252a133481497890990ab60d1c99580d30c5a110c9b85099a40a4cac978834701a61d942ec8459075a0eec0198035265611f4221909926ce4e6a84cc2630c5a110c84c85d90afe0a3c2f952f1a40a116401a932b04ea034c06492f0a7471c7c19d45ab8c4618642d553a1a73e186c858539f84ea48da9cdc62d0fd21e2c56891ef158d358e3168d62a72f16e44ff45ab848216aa9b8c76504c636a299fc353067d4bc63b2868325e146e62138421082a46e2982d24d0cbd4816613809e8cb7481432d52ab8a3e125c25d8dbb075a01741ed529d8e2a16928bbc4e117a142f610c89d09f6f18b426a91848e031c041c147a38ca6250a118c5d70461027e3d1809f157d35b61ae921495530b2c90a409f95521e8c04f923f08864cac22c847d07760eb49818eb725f235b2726c5df1c9a4aac94e4d6d95762af46b685af15493ade2eb85ee9c0318cc33882e30ca218a26b6cabb157a2a9472683c3267d2aa604f8e011552175c995845908fa35b41184c9d86464062554ce010f46027c91f8443265611f47468ab715822aec31d8c9d130a416c55c8aa915693a362ec8d6c9c03027c99580c908fa35662f78d4f87d217d2330d24f0cc12aa626f8fb692cf124c5df49499c9a4aac9c849419b8a25243d547d18bb217ba3dfd2271b891e8e04f8e010d0617649958459006a09d434087a30aa2034c0f687648f47380404f932b08b2175c1d683bb08fa48fc221896726061e8c97c8eb68f47027c700845907764cac23e923f12ce4c0c2ec803504ea175c1d6868308864be43e887a312821efc9b88aae92832b3c569894115512fc60ef81aa92cf027c7008459075a175c91f84431a9e259c2488d5917ea2fc41e391771b7e3a345d54d4f8886027c70086830bb2175c6a750b1848616aa6a7d0b11a9e468c5304d4fa346353c52b50b1a17a2b9275bcae315ba2b9c4a08ab092cf18c45f6896717c535663188d5926091f061e38dbe8f7f1244318855d0bbe190c72687bf0f821fec3dc90b10d19310e3fd93908f471f4462187a3078e3712621c78b0f7a310a3e8cad9155a2b8424485df23d11efe2ae84910c621efc3e88eb721dd4e462ef86430d154bb62488dbe9a9f12442ad863b0c6232343c787910f261ee43e1880105ba353c719927aa40f086490350bd95a2356456c50b186a60b7419d4eb784c63ada700c09f1c013ade16e92369c034dcc9954c439c9a3234569476598860cfa1f3c5dd0be9027e1f385d9217a027c9b085d70886294c55f89851576028464e8ac10bae2aec3178abf08861f5475b87650bbe119c55e83c30e2e13fc5524c9d8ab618bc52980a10c761e843e787d50fb61e9c3b28c9d08ce2a941de843709aa38044e54c0d84c6353a04fc3e70bb2110c85e809f1322175c2ec8c0c949f13fc90c498d8f761d7a192c2e31c4e0da432883250e3e0c6204fc3e70bb242f49b085d70d061a04221809f149e4bb48d1898c9b0b007c121498d931a02848588d8512fa2b926c2c6470c621f543e787650fba119c1de83c1155a361421b50b18c622a743f491f9266617742d2871f21614bb68d186310bae4b245704a4f813e0f9c2eb8443149e4bb48d18a7aa5db0f9c9c082e31cca17643418681272e42c419e847d214e0dbc1fd4a4fa736027e1f385d9217a110c9c8864725da4e7c527809f14c225f6327927e813f0f9c2ec8443065a175c4be809f14b54e7e323863106ba4c82976c5d90bae296c2ad92ed18e542f6340821121794e6e1f385d708864e6c22183e7273e15742e787c30c621f529cfc5d7273d4b6e34092daa73f177c9cdd1a315c14e462eb85d90cf619c42218a5b149a0f1c17193910ca64e6c23e8f2908aa0ee4314539ba6c217642d293970e3e389a9cbc65326c217642d083bb08aa03249c9c2db0be94e462ec85d714b6156c9768a5d0b9e1f043d3856d0b6226f29c7c21913ad2f065dd8bc09cd71e7c3c1877b0c8a123c73552418c4a49029c5c65306394dfe3a99386972f136c2738b969b7f18c46df537d8e3e40628bbc63109ce16e48bb53718b7a275284fc4f924ad174e4258aca87cf174c1f38abe9d1b135421b43e787ce3a342e98443157618bc84f53638bba1c0616385f48ba7174c9b183e70e0218c49b0844312fa26449b8823108aa11f490692c9131d4dc64c88443131a468e1e386310fde1f3c8d187670f4e119c1418eeea6c714841a490b08e030f9c38084431d1a3032964c7d50f863932906d0c50b4a39e494a513386a64c7a88dc4db09ca2f42380c3e70e023a369ba8231806a00841184e4d8aba177c2e747018ba64d8422187011c9a1a1419f923706a618941718631213e2b9453d92870c8e1e8457087fb1d1a4c0a726c7010ce2110c7268631213f4dc475b4e4d95ca2d0c65e851508fa) (q (ReplayFast.packedGroup 6 0x84c8fb8e00965f13ec2204b19a00a1a324b3c64f213d232e1e185bd11951f063e08bca8f4f2efc5e745c78922259a13bc5c724822b6492085c704ee2b8a3bbc7a1188509de3d3877704ee18b42e39241069219049e58bcc8f4f09dc2e392412816446c5dd46418c5a3f5a2e8c4df158d09de92085c704ee2b922e3c7a715ba2cbc31385c70a4e360c58c8bdc8b8f171c3d38b2f05c6296453c86410ba12c663d38b2f05c62c623d3cb2f0c4e2f9c2938d830f4e18bc13b918515d52dfe928839c8f4f2f9c5ee8b2f05c60d243d38a5509be354a3d3cbe717162f7459782e304ee2dfc3d38c9c97cf2f74317827717ce46125c5cb8b165d35c62e78e810a152f76597862704ee2f74a0e8ad6923b159448e45d193a2156c2e847cf8eea36c23d3c55b0c5e4f641de87ef0f9e1d9c3c987a7261a15c23fbc63b0fed354e2938a4d23e61f843cf9260993b18bc64e899514e93276317922497f318bc8c24bf7a6be354c3fe4be789be432c55a4227844e1f62597cb2f069244cc19e4b7fa7b62dfa597cb2f17bb09dc317937115d52cbe2e382770c5e0d2419e877706a64d145e74777892e50722e8c5bb240d171e13b924106921ddc5e48bf90c622f7431382dd0c4a0ba41718b2f0c8e1e843fd8bf717ce12449db85c70ba12fde597864717f20d24290851927221a2c5fb85dd26c24e825eec77704ee49045e486310f421fec1a4833d06a64d7c5ee4bc58e3e32723bbc27715d609dc3bb83490c5e4f2c56b47778eee2e2e313941c8eef0d249cf801f067a0d4c3178b8b0f9e1ddc29088ef021e0f1c990860109551c86390874a971709dc5604b7f8c5e4f92598c5bb13c12cb62d685bb14752c66317922514f12b3e5308ad723462baa232d0d31ddd0c966b8846484ef0c9413b924115b10c9613b832515b9155e17193a320310c961928277159e2b14317899486d70d249fa432586d62f1213bc349248209dc192855728460ca40ef8b19072e2aec1a9863126412c662938b1886d718cc1a4941d0c32189c19e923706d6199a2abc62f04ee0c941a4942126420d4c2ab4b19a4fa1864a0f45ff89ae4d6a2abc32925b909de5e2924104ee0d24297855715a217fc571844b213238b22ffc3490f424f2c3fd8bdb1a062cb49af455797162dfc22593cb1c5a2524995923f08b211f41dd9303171109de2ff862f06924ecc9e587a10ff6340c565862f0fd21e2c3d087fb069219149af933f23de1a2c1a9871f04ee17749d285570ab20cf4598861b0b4509de3f4878b0f421fec322935f271a2c6413b53b98c9e49da9d9c62f06924f2c5504b1986a60b7419e45ffa4822f1454c862f0f421fec681862f0f421fec58c85ff176f149c9d993c1283d2c6656184d7282d17fe5db85ff1631468e22591a2a67f4cfc9af45ffa7724d7a2e8c6310f4217443fd85fe8ba31e843f487fb0f7a1a449da85d0965b0d4c9d28b2ca84b19143f954238c8a191c59054218c8a191c53a541f824213dc25e4bc58a420d24a0e86190c4e4e7c91b801f0e3e23bc1088bc50a6e4fcc064832726520c7409f81a6842314841088516a83b14841a48da10a322f1497752f38faa156c979458f846a163aa0dc14302920692a0cce810b9d0aae03982aa981b12243f8427388960f1c13987790f86303491b541795a22b0c5dfc3c7177d50563be87e8a827328c20153518c5e4d42a08c631244e3bbaa07c3c7128147f62bc90a780be088a1c5d1fd0cbd0dae290836b071637a45c080c9214e14dc462540d89fe2ac2a05c62d230950263d08db18ff636c29bfd37f0ce5501e23d932aa80b138ca02524186924902a02d265248d49fe30d927ea7c70f0424484e327c5500e06d86b71a1136c63228db0a80313fc9d353ff80b206a29fec3c11b7d4fee4358578a7f315ec2bc928980be4a241ec53f7a5de14629fad3f3018e06f45c053f386ee0cf29ddc031006a12826bac1631ae949069dd85d7248215ec02f8af4a7e3177475b53ef819214da9f6c37724a54fae23d8454a7d30f0492353e78bae43129f2d22514ed4f8e9328272a7c3175c2c0530d8896119c141930d0a0d4f7e1de909aa49f493c32f4c8d88963232477c1a511de06a29eec01f006a0f62720c6350abe39025c9c4910a11288e51185b30b6a2832511cb930b7e288a9ddc6250ac64e7a5b3cb6716e53f96165837e96cf13a45b34bc581964eea5dfc48f1b7d2e3e01193d4971b2e3c7f28b8d177d2e5e9e8833a971f2e3c5cb93dc971f2ee45e284e1171d4f765d684d917ad2efe5df84dd17291d5e29381210eae33340d453db95ae137c56153d98a4e13549d552ef88f614da3ced2ef0f394f5e1a4939f034a06a400f81e326514f5619e833f012e4f429e9c097067d46be1be915ea15f46bc29e90aea7a30ba41758036a79f0b0464451ff8fd21e2c8ff53cd875a11529e5c44b276d4ece29393b2a603019c98053c98912475a9e3c527024213d426153c5889625229e1c5d716854f0630c84af24ad405680a868c993b0da464e52418af249042c053bf8b4e168c9dec48124614eee0e29252a7730d4c9d253b78fd21e2c3ea87c30a0e181430085d526424ed6131933ea74b1944171834927494ece27b93aaa7631e843a58382a75f157c2be53a586761c7c9d249438ce200dc1748942a6fb389c1b4937ca75b0eb422c52058996) (ReplayFast.packedGroup 6 0x148433b85d7077a027c31a857b0c4a185c2b08c9500a614045c683ff17d71f1c9d04bb38d1e190c5f58bb327c62fca5fcc6350a022e3460e409f8bf20d3c4f6809f25aa2fe2740d32b01652fe64f685f9069e027c5fc8b6d043e175c31a8501171a3a04156870b18393a06921938897f3027c2fc874d8bae4d4a04fc5f9069e09f44f685d7030e14943a6809f0a022e347c58b6d043e4e243858ecd1d021f7c2df919c96db175c15792870af51b3e3679172895b158c868409f8e9a149429089ed095a027c2808b8d1f16463c230917c96cf4f44736409fa80e027a367cf8322023b1412b86ce8e9b175c2568b6d0bf227b41a784ad16ce4a2410f82211046149429085d717f214045c69389058e1c2c3a6924124564eae2f585eea71309ec15652898bae0abc2bf92878ac609ea5b6c5610af12d9e2fc8823065612b41a785d70b0217dc1718e6c909f046413644ad909e0ef4292852113da175c31d85f7058e14042978b8d0e9a068408784ad23d5213e41185250a422fe240bc27b055d17e62fc909b16ce0f342eb90c500be157c40b94230446080c26a884f277d2d9ea1685f88eaf16d45b645f98bf22ddc40b45f984ee208c40b84d528461d5c9d585f88eaf1d5c2eb882328751d5e13b8823102e1d5c2fccb67285217e240bc5d7250e431484d93db2512205c41192872136175c862805f044618d4013802d13da508c9ed9389197a17a4a1b538997964e240eb81a6a87732f49fa85f6a50f208c9ed92870c6a175ca1c940b102e2a8c548835915ae2ba4575844b1c994a1e9ed88230bae18d4a1c940b25222a8c548835915d24a1c57554398ce20d245e548178242205aa1bc5d70bee4afc0eb85390aa14f6e13b882328162a8c2fcca9106b24f6c3a587490f4247e42fc868ea7b70d649ed52758c5a49d2a1ac097246d44b61ac8fe4a1a3175c2bd48cfa25a233c86854178132505aa19c1c5067906a633c81a90e0d50c61ac8332a85f030c16d474d83921d346c9423184621152a16c5d7285950a6316942924e950b684d92892189508ea118dcca857017c2bc5429944613942738ba90b6a284aa11c8230a4e175ca1185ef27ea4a2484d5427a67e0b6aa11c5d7218a208ca10ceb727eb3d5416d52d981920b6a411c9ed069a4b644f6882327e950761a681a6a3fb189410391fca7eb077c9fa89ed283a50841a685d705aa0ab410f827aa8434fd42eb9421023e088c01a856307b215e2a10c9ed034134a60188d28a83b09dc2eb931097c32f3c2258be0a82f0eb401b53f583be27b42eb857b0b0215841ec805d03414fb607e812ca7b34c4411153d799b602ca58fcb8306ba2c7a920c119248127b69eb805727b227b484d85d726524c36078930ca7cb0d641c053db94c23f944ec53d993da175c9d98580a7af27b49f053cb8a42127c6d093b7a7d614627f3c48f1589215630d885527a127b62eb8fe713d94ece14e85f6a74b2e340fe53a1972a4bb45d2538d8ca64b3e9128628a3ef2d848fb4fcd86b22bba4f6cccd01e217da4eec9ed259e2772732ce651d323f348645377863a4dc60858628a67f031c1ba532da44a0c62986cf550be54c0e548826715d549f68e988c123cd3b26208842b1d9149862788554a44b0b949125249838605ba920c32b203304dc0b44e65a0323992912c2e7006d3f9e7f3829d1b9927b61ae836513d91cd639a80b2871718ec1c541fd8c7607f27f8c0691fe1481e31887e8a3ef2d141b28b10a30b45b429e90a4a2a30f642b0857a866b0d64347934b06693f9e02c8fe6a2474ddc550501984b209347534fe7869e175c31a857b0c3a15847f34fd79da24544129910e970f04640ea81a08427084c2554b8397062e1a777c5b3139112b632f84ad14453b0e0ea81c69d033b343678f8a96eb189c18c472d86b21cb25b4c4e515e12d9e5b38b6f16ea138c5c34b6796ce139c2728b689ccb43fc7e68ec296c7136c4e64b37966e0d945814b6186ba0d6457f4b2996ae2d845b193e316a12c7e5928b1f162e4f8c5944e01820a041c31441dd83ba4cb26c1c1bd06e92f9e5f390ff04ae3b0a0d4c1a702ae06a26baca1b144a13645184d53a3263e3c22f9198995f3c043ef8fa6993b21442da8956988708d49244b8397062dd49f18b6e97f32a6c5498a9927c62a525f3c25504be3a9a5eec52d19c12a0e537836515052f2e2928686977732bc81b4b7789aa14949b64439803200a4036807307be10e2567c47f087d23162708aca842309dc10881e104ee14942aa484f8c3235fa108c27709e208423e0c55b0b9d1e9e2478a2684232fe410845c786ba0dfa109c491091e2dda108c2770422189c16e82e30f4e171c56082130c5e2bac5408ad7078e156c24886470c11084e29285191cca213c0f3852506923684296852b04262dfa2e3c5c7159e2b023d3c27709fa186c92b45c785c6189c13b85250692368428c852d01324fb2139c4fd0e2d084e6ba8554842309dc109821103ce14941a4939f246e4f5c0d3801f253e0e740ae855484230d2456082110f4e171c13987c084230d2446293f3069209dc292939f003e23bc91b871f006a08440f0852b0aaa11540a2815d0a32186418e48c584ee1494069852d22462312109c2770426079c29284fd0aa92e2e27c855486d7194484f421384ee0d24292867116860cf49cf923706d6)))) (q (q (ReplayFast.packedGroup 6 0x6642ed8ccca54f0f7c27683daa50f06d4823526180ca019c0358e74a4b71a0434181a6a4ab00d40168027003e0d245cb521b8c6e19bc28f8686970701345c151f1a7ae0eb4059512180ba12ea827c84b091e4952198c36505be0cc27a9d121209e3d4a8f0c5270981471e33f867d034944860c78f529e6b063c0c48f34847b0b0411e4b758c322dd25a0c58b111d2c365a083651619447e10183130485436623b90d8a22f13146795053836603a40ff4737a3e20d5439b4fdb878615b2416d00510593f5627792569fa73f2c88f91c50b1a47827e5cfcb222e161c8904fcb8b1616248e34f579eae33d40c78c529eaf06340c48c569e7f3cfc0c681891ead3cfe79f818f20a53efe7df8f189f6b3ed47864fc59e3e3f140c58fda9f7b3ef40c58fd29f7f3f540c58fbe9f6b3ed40c58fca9ea73d4c0c48f3aa09f063482751cf84322b928b2ca7b0432293240ac81501a93dce1298f729b3300fc6cc50bf84be0202821c03f00f540a6124824506124a02803c10102593eee08081809f5f4aec13c4e0788f63ce24aac1b112a9380e0d990069b33096403c4d3ba5561462604c4c509d52fee1d4847307dd2fde01d807a93db148c930433385be0cca4abc5dd197924d604882b304fe4a9a497c0510452088c48cc5db0af124360748c08918742bc8d948b58416090a44dc4790766100a447cd3b07de003c00a822c910b1ffc28c85150afa21fe1d693ea90a31f6482a480f8482088a402c4df17ed1ffe31185150a320eec9f547b59f761a3a068c66f01a11e663da87fe8cbb0d2c6cc450980be505a265d25b0a11125631792f287cb136c9a940178746012c00b43bf837a4b1217ac06505e90e1e01e80ff031203840c089ed00f5089e23983a907d907ee1c3868681a314845a140cf81c601f2062c24f0cb9018e1df80d1019e14dc06281fb112a135482a87d923f24d7c0fe82c5111620143f0879f0efa1f6c3ba863f00e201b403184f5111e123c703884b10a214fc26684cb092a06c4074846f261e1a7c99b8227126907ee3cc88b4818b0f9406880cf0a6e01cc038806f101e18b431d887f1b261f648fc80c526be473c89290431f5e40a416084c712ae03f40dc812b03f62fea062c80f10fe0f9406880cf0a6e0314039807100de473c89290431ffa07f43fb895708ee0fc407e81b90eba48b4096487f901e0efc062807300da137c21f890c901f1e6443c89188fa7189c19e43e5821e03440678537077e01c403780250032009c4078127030e2254461879907ca4494821919b02aa031485f80e110fe40a416087d319124594878822304fa0a743ef8fa490ff1fdc701892e901f203c062890d10f301cc036843e901f486c06880cf0a6e19143cc83bf00e222d444d84df09264494113887910fe0484407487f91360efc0c3908d02ee21fc9c08884a43703440678537184d221690d9347110948f680293e4a1fb5054265449581fa12542664d7f8a4e35fa814c07100de4494179904299a30d4c3fb4c9d891e132a4acc5dd03f9255e2c6923c844f1fdc179822720a9255607081cf267201ea49acbfd1d61249620691c092230f3c49e485189ca4c1232ec03f2562334231ed02900f90efe42890fd077e32744ab863d0cba1f648fc939112b10efe06292c7122216ec9438955124a157c49e83bf126a0ef49a9cd930fb64b3e3ba884aa58f01cc03885a50bba2eea944c6530e9a189419052878b762554920c5d712bf0f3c4a843e587ca24bc26b895ea4571674122428580860a12169c2b905a5463e2908518a2fb149ca0f4d37838a34da684c0db1a111b3e2ed86ce9beb147c6fa41118ca20c9c08840ad8e5602b234fc0670d3d433e03390ce99e706c49f64bfd883e010403d47d797fa104c91687d7002600146794e63811e398a8a8c05124dd3e2e31787a09d9b1dd49f44b7fa4a22dfc34185f29d6701741ec4c1d89e23aca2a0c1cd0a812fe604c851897e747ac8e784191dfd2fae30c8bb38c3604325c7c349012e032c61f8b8e970703b49944b6d8ac20f342bc4b67a82e1462372c0dd0dc92ca68a88580963f4b1c0594aed8c4a185c18d49eda5a21aaa429c59b0c51208e1ac92148e9b194c2d345f98ca6126c967409f813e149c2fc834f13da214a3a4c45901651b3e2b1821f0af506a698b827a813f027c2af85d7213617e4862822107b20eac014802f1b4e491410f834f104627b431a86cf0e9a4b5413d82ad0e162bb458f8b8d03511b3e04f855f0bae426c2fc90c504420f641d58029005e369c922821f069e09f441189ed030e18d433b85210a4a1d249c4870b163e1b3c94a87a31cf20c442f481dd0a0205ba367c5a70b4a194c2ee93a50d9d2c7e19586530f460bfc2d347499b5a17dc1a792950b4e186c73641e58b16285a04fc5d70bee17e41a789ed163e027c0f292d50e1617e41a785d717f107962eb863503ca4a2204fc2c7013e208c290852517062d9c594835906fe1d248fc8bb315812d9e2eb85f916da088458f809f12320d3c2bc86250ac250d45b34b6da7c22c7e04f89190bf20d3c2eb8635248a2c7c110821f0e164adca0b86df0d0e027c2fc834f0bae18d458f92b70e16246410f92450442505c36f8bcb07b20eac1de85210a022e345f546cf86560dcc3674b1f8bf20d3c4f685d70c6a2fcc0f28b6c8d9f2c7c3674bf38a4a) (q (ReplayFast.packedGroup 6 0x25bc22589450a6247bc716920e8a0f112ca0c8506917b00bc01584a08047216c011882f126222f42478944917b258449883e30c62251426b864521f9216e01180cd005e216c2014867857a1a7a42fc25704be3f7242dc0cd005e008c91888578c9e49a2420c0950056006c0938155034d20be01180cd005e22e49188967080520a61ac934489a71e04269482786b24a1240ac267108111a630d86250b41114605084688457106422840238456008c45c4449904e3eca04ecf4d209206347e44023a4f220d401180cb019a030c40a809d003600b41bb844910760b6c111882888930274065825f0046033404c802d105e2114224885723ea1c5c28c85450a6d215e469901b120d11262c185b10b6e211422480cd019614dc2f5909f1d6e2452417c09d0046032c06680c3102a095c0658377012e43ec88a88bd20c90276466809d0196233404b885724fe219a414c25704be0974863480b85c650d2384c0cd0bd617c2115c22b24f222e22b8c09705c60d02166c18d1e9d08ae11582cd019a032c01180c3102a3f8c32788b8859b08ac384880b019a22e416688d50bd615c498442cd812a495c333926902ba058c0d08e530599202e40585db019a4eaa405c0c30036022440582da90333d047df480ba80222e2384cdcd045515c606685eb005a091c77a858b11b50b3640588290b6e2062115c22b10b61c244b4945312da235c06680cb0046030c04c8095012e205442f85a50bba25bc2ad88f910ce39741a1890925f620bc5b0933302b21fec16691011f061e9412884610ae123e630d8f5e905f235c32380cb012a0de497d88f91cba242458c81c9034224b441747098186006c04484ff28025124384494d9e1615ac78b4449813218644788448920b14dc478c51d0a31216e11588b90ca2030c00d808909fe49ca420c5df227d1c260618d58871f0fa42f7422b92d61c24065822b071e25b447988cd06ea241c1ac801b005a091442d82291d52094474d438f845625ac384838f0b1623c42d8885f019600b44668375048a210473a8ea891e3032c016896911e223341ba890506b20914754422b92d61c241c7801b012e00b41718341045622b42c58e5110e225341228e949ca316c441a496b8e120e3c46d858b1159246e1b2932091ef03342f548db819a17ac47b48bd865e236c1ae88bc91ef00b412380991d5a025c72d8eb50b0e25aa46ac61b005a091c065809710ce0d0c48d88d512d623dc2c583651d51246e97d802d048e033404b85eb1236394472d858b11a60d944794e5b9d4a172c75a4e519d72172c76f491b805a091c04c8ed71cee3ab47e582f311a51c2606580971ca21c2430d865310cd1c2648d88451ca2032c04b87090c4a219c93b809912a625bc2258ef68e13394401685a7258e169c728870912362114767491b9ca2026448d851b0c32188c31385a70e12199c45c491b9ca23a1404c851d0a32186431186270b4e1c24953866712d2217c2de891a9caf062c0e84e51871e22e49dc92fb1ca23a4473d4e519cb60334065884522763a7c7288537012e026475f80951cae00bc00d896707ba118475d4e51908a44ec04c8095005e006c1978e511d0e3a144b383dd08c23a0a74fc845019a032c29b913b013200bc00d809712ce14741ee85190c4e34941a188de9d23208472d81b90b0601ac04c80950116025c77b8e5f1d123b04239832f057a3a7c3ac930b25a24c3c90b80db031a3a440aa8e6e9d3f026477b83a908e600bc00d83ef080a102c1ed8ee69cb73b6c04c8ed7012a396c327802f00363a144b38fd507ba11847694e85819a032c29b4e7586b2222272ec09d10af025c382483b812e0d1c19f4705868a0cfa1c7c83b071e1c144b74845819a032c29c47098196025c18188668e0b0264775896922324a9ca28891b07863b821c7c64f0cce0c9c3278583012e00b412185a70c4a1c24382838e8e1300b41218eab00363a7c04b8ebd04a2211438490d4908b025c75e81f91d0a025472e80cb050643743f3832d20dd20eea269455289e215c2d885af019600ac0168245108a3aac193813d107639d41798ed528020dda42bc01b005a512c42b545592d2514e2d8885ea8a300bc00d83df089644ec4a952a7805e006c21f92a70875446606680cb2231513e33380cd005a19442f582471deb3bd42c48eaaa89b216c00d802d2897091475582511d3f08a474f5449819a1c5c2f55309812e3af404c8eeb1dea172c4b7930912d5511e2ec8b42a88b0d1c9ea52a18bb60f549505443855e510607892d696330d6458c93e4a87f499c2a6543d878e2b02a1dc4131ad5225644a94238c6618dca118ab4a86f03f4097423b83ea093c11d5429865637aa44ac4d5112a22645e85423a1962b12a0fc9d115b2086452c54158cfa15529f4c6371571353626a8d4d1a8e14f471c53db83724fb29d2c55920992ff60728bfca74318cc559483d8c6a18dc41e535383ba471a904c5dd206d2f4633e867b1b6524ee95585ee9273135433e86350cf613942dd8bd1127624e46d9c5f71b66155270dc1eb0aa92fe633e8611019a2fe42984d71898a386a302c653064114366b8844b241218142864d71889635c22c7c64b0b1d4d1e98d8454a67318dc1a78ca8a60b0ee4288845aa5e7380401b52c7861a090a962c5db0af54aae241926c8f4748943d141998c6a) (ReplayFast.packedGroup 6 0x34822f2cd0f0ff233721eec0c5120e007416b83dd01c2036469a899718c90f760628103120e0b5416b86351f42358401f85e5004a00ac64c8be708d601d4019801d0c6618dc0b78de116c20f746ea8af7083e2dda5f3c46b0232055c0f88de517bf14ec4b18de08bcb03140818d070c6a3e846b08907006217940e28de68bcb33543058613063637441218d8b049e07d42f240c58c26184447e80c4977303845ccd22d0d5e25b600b807a91cb48ac2f740c58c6a3e84012802b193200cc00e8637018a35cc6bc847b07be35bc22e8d68818b241c0628025005632644b6846b0c6618dc01f88e516c2005c03d8b778d661dc4631850096c3241c03a8033003a18d431b85d916c20f7c21d48e585ae17644728e3896c312042f74af7802e410a4b6c0e501c2351c0b18de0818b031448380750c6a3e8407d82d51aee00fc4b582ef026e05b467480b5025648b4357801700fe097472240b585de02ec05a81b9191237e41818d9692d718cc84940c5920e135431a8fa1004a00ac33e89270a7615542a6926d08fe11ec23580c5029225a464b8cb5007e258a4b4c03d112a258c70a84c519c9258e0728c82818b135403a86351f4203ec018816d026e090c6838de11ac2375c6ed8d8b011e039421483a90189249ea1188fb8c6618dc47d84d709be2b0247dc63311f64fa2483c2d7003a241c04482d50c6a3e84012802b0c1e182c31986370bb217bc49385e901aa04d44b4896b0b4e258c2188433065635846ea8de51b1615ac1288a21148a136c515496b803a02242f7813512d2009401580310c16184c2ce824312d62f444b6831b02b2057c47289531c8624e66a68939098a33aa4b6c031048600940158c330606379a49cc6330c6e2ee4514893917ad25ae09a86130c22056c0864969835a160c20280fb1c7a23cc67782ef02561b6c3b089630b3a387c23783f107de13141d08e45086a38424b1c60b0c26184418e81590219254e66f8e191ae2225249bc6330656375c2c58d8a924f17642f78033124e24b62408402924f0b5c48385d9124e05940ad88e51bcd249e16b801d120e022431a86370b9a10da490cbdf0b7628b2483c9071869242626d8b98920f0b5c4848906922b18cc1958c2092130464019801d0c6a18dc1ef92d71852118c60049078c6a0b5c00e8033004a00ac31b8c3d07be30a422e84631862300423d935325ad23f609a810c91f7136c56f48e5804a00ac30986112446070c08648e388be063c6a148dfa5864adc1574017802e237c20286350c6e0f5c705401785aa09f4471807500ca108c20684251c8a387c47982ef11f605440ae816311ca32ec6a880fd0bc234349168c8505260a746de8d7d26c202440fb80171c6123ee47184251bd5238e46f88e3186923ce319942891db00d40108fb891cb301c2128cee91c7237c20282d70112014c70588df1c7a108471b81651bc1237e46f841d0836107c7228c4102ca37aa41ec0591079237e20286350c6e0f5c708842b084e30a470681651ba9235e31a863707ad23566358e0526c2117c70448d399a6433c00983ec915b22b4872910f049e3b42456c8ad04ae094474c48ada192097475348a783b6154a44fc89f114e396412a8e54914f095c12f8f6e913f3e047b98e6091332f9c7eb48939ec63a2c7494889a3fa0892441c35906ba2bda42fce6910be39c41298fe090bf217c12a8e6690bb0d747e6483b864e0c5a35cc8310bed05fe08086b90d6a1aec97e81750df21d8c662817e906b104c2038ee8906303d4416c05301111c2620e91c88a1f143c70346a1803e00d41ee45cf9df610648e540238186234c2eb885d004609f416d87090046234c13e801b005a20b2011c8350046234c2e7885d0d4216fc44988311076237c479909b077a0f3c44188889077032c2b88377107520c600d802d044620c2449c8b30d42008c2df862d0fd21e2c42e85cf11a6323431687a10ff639fc48388fb248223f242ec8ed11a6173c00d802d04464f9c45645cf804616d442e86a1089615740168583048a18b40668099005e1fa43de85cf0bba100c7e94889a5da224a417c52503c2300a409c62d24291a8635088131d2e20bc44f488391c6136c472482f803600ac093852111920334065802f105e48c46018536905f006c01581270a42026404a925b0a32188c0118883111220bc30c85a10bba07f4011488980462ddc4314883803600ac0938521021e0ef444184d50aaa218a441c62d1b9e224a417c579105d1a863508813913e008c0e4913b1106218c40988a29107008c0f681e10a3a026428c848d2276220c44988a711320f1c26d8dbe90b718b43d0885b0ff60b1c90485f49107026428c86230c2219bc2eb857b1b9a1a1c14d835122662352431c86309b6139449b48639242137c49348138c5a2192350c89f012a0684011881311663d4435085cb0c5a18ec46b888911da218c13387a111061fec98988d491af18b435388d691b714742aa48d78c761a341a9835911aa220a469c02311a6229a254c48f09b612a246ac099012e0cfc1a186850c4e1462469c5bb106921c669f8fc48d43026404a86a110e2415c0c78f4290e713b42aa4871813202543508fc09063008c41885bb0b6a21c49f3887290b718b49d8482f92c6008a416c22327cd14c64168d02804720bc42d80cd01960264011913b12a6))) (q (ReplayFast.packedGroup 6 0x18cc16a8197016a00a4149832b03aa050c177803f0bca336468587f904ba37fa2f2c02903ee18cc16a819706560bbc13e85e519d2346410dc21b0ec5179601481f7007e09f42f28cbf0fce1c6499b896c8bcb06cc00c80750c660b540cb80b502d218dc06288d7030e0cac1778029007e17947ba8c190dee097497e89968bcb06cc01482d50c66065c19582ef007e14ec47d8b990261050e1778143060e324c64f8ca71936038415e8c8883ab02d416a8633032e0cac1778019052600a403a867d021e05a418381d507e7155449341d59a9636dc6cb80e10576322205ac2d50c66065c19582ef00320a4c04a80290cfa182c30982d704fa05540b1814903aa14ec0ed83f306820efc1908cb308d6153423f896919d202d46fc8e3701fa03946db84398122219a1f9cc9f19160e8e64781f705de1d8c36986d926324ab43f383f283ab065c31982d50292058c0aa832b05de0064149802904fa075465b8c9f191623ec0fb83a3030e323c3b18d130db20cbc95683f3994e0c0c65c8c9a874735540d681bd191e04c4653821b8da64c643f341d5832e18cc16a814902c60cac1778019052600a401f806504fa249c6db8ce9012207dc07e80b502561b4c98c869703aa35540de8d190fce37e20eac39f0c6a18dc05383df1c1a0e841d18e1926c238a20cbc637018a006410d8197052600a416a827d1b4a07dc6528439030e075468380ff187e37443f383f3188d10e610d8019012a00a401f82d705aa10e40a5860d037637942358bdf03e110e631b80c50032086c0cb82d705aa10e229ac01f25ad10e603a816d087207c40df8de6887315246f34197832e235a10dc029043609746f5421b9a6a03840148019052636940fb803f04fa01e435586ff04350f7600b807e870f34046678d2f01c21fe200cc029007e0b5400b801901ca01ec35492eb070e3194319832b07ba0bbc625843902c6054462b85e1189d10e633e8c7b112a23ec2aa863306560bbc0a48c4f0ec6314a1eec63306560bbc33e815d0286055463d8c4f0aaa14d462b43878032118c22f83dd05aa005c13e87df030e00640728029007e01ec23186a925d6176433f8217055e031433e86330c6e0cac1778439070e049c0ae814302aa01742aa8d3d1c1a337429ac8fb036204c21c3c01908be118c33e861119560e1c65844398cfa18440c7818d0872238c1c38d3c8873025c31a863702c6343c68c83d7112a23ec21c8bd087bb19f43088dd51bb60e1e1d683dc8033005c2ec867f0052085c15780c50c6e0b5c16a827d070e00642f281270042017429a8c768bcb19f433f81a68033055c0aa813f0fea00640c387df18ed006631b8127003201742f247f58c16184c18d88b519aa31946e88d8b01b20bcc9e745e58cfa06f41fd81f118ee153423d8a44870f32d400b827d18ee1f7c0c68d1480532bdc0148387051e23b43fa86350c6e17944838c6a8feb2bdc0148387051e23b433e86110fea117c23183dd1c112bde0148387051e23b431a86370bca00a463b8029070e0a3c47685358a6a291671284611c1514d633e861107bb4fac28a8458870f35cc0148c5b002e09f43ef86350c6e117c2318d6f1ad20eb41ef805d192e063467c402980520a741c385d900e6025429a85ee80530f7414e838700ea35ac20987d11afa00a421d88d491af015409348d58c6a4e8441ecaad0b762722014c29d012a18d431b805907be00a429ad2ab1af10f7614e8d72870f0b541c380e101b2349c9938c56870f0e1c1ee84050a6a0a746b48d73107a50ea29ac40511ae382c20988d487bb0e1c31a863705aa0f746b98e0b264e0a3c02f88ed07bd0f761c380c50c6e09f41ee8535148a34f463587df030e063c7ac8caa948b0a3c47687f58c6a18dc2f2c05f07bd14d631b8d271ad2316c3ef8187031e325c206c05d024d0f761c386350c6e0a746b4805907ba0eb41ef43dd870e0a746b480590526356c0488d2700ca031433e86350c6e18446b7846d081a01ec002803d192e049c0c38cf90a321b2c1eb83dd07be06bc6b28c03075617940ff82bf1b0214d46bc45e59ad61d840bd85831af2091429a85e4881b11b435486b3259a1dc467b8d791aee41ec1ee8d6b02f635f42c1858b048a355a1c3c2d500821fd4206829d1ae6107c1c3845d1add0e1e14e8d73018a35e423d932b0a0633e40d7863700f60e1c35486af192e05d437c8055024e061c48681811aee04040a28cc6881b0b543fa840d18ee316c14788ed120f32049f5845d18e11036062827d120e107c2068e1526c211847124907920e118c6b949078c6e1f7c0c3818f1eb2118c65a47f59a4e351c993846318ad1a266458d09189d17966be8d811ad6355c161825721b10f7631a8637003e1a22097c2c304ae3282081c6350cfe0b5c2ec8c9907f6025483940c58c6a18cc16b82d5003a3e8448380c502060f74195815502320bbc0978cc719f2349c3b180e1245a1abc00b8bf725ae316a097c6350c6e1734483803f05aa18cc1ee832b05de031408c81550206007416b87f5025e179412e8e108feb038406c92d718ad04be16a863307ba0cac17780c502ba0554081890701f619f431a86370fea108c82186a925d6155447d812f19de09742b58a21148a139451c47f585aa18cc1ee832b05de03140ae8103120e346400b8ce90fea410a4cbccef0ec6) (q (ReplayFast.packedGroup 6 0x393c20b8f1e8a0f11dc7948f24888b05241f9cf0907bb06bc78343a3829a3c4a1c3cf531be1085685e8a3883ab065c5858365167d065e1ae835915f1040e586835d06b22bea062c0c506b2220c1ae8b68818b2cdc2728b0906ca2cf205ac4930a0d01fe7a98fce809b011c7fa84611e39011e231801988ba3c6a00bc019002e0134607807f02c6052461c8c07112a13146168c3d00e6011a03fc0191842013600b863305aa01341958d3500fe05844b5407f85aa18cc026832b002e34d40a38cd500da22542628dd71bce011e0df8046809b005c026815f02ca07546a5404d802e34d402681611bc9013600b8d3500da22540a380171a6a182c3098cd5063613140de8dd71bce011e23f8102802f006406286330c6e0b5c16a801705de0cac48a8047009e0504044812702b63354202818712d606c46f080e90a7a243437d87710436122c6eb846d26c2376a023c2d50c66005c177832b194a09f40238c65003224540e4867d1bc2013466a814f07e625aa026cd090d761be40c780430c660cac31b81b119ae243429d896b0a0210d403f404785aa18cc00b82ef0656329400c891500da072433e82d70bb20a4c14e85e7009a36946b08c03012207dc493804712d6053c219843519aa0e8c6f08dd71baa019c0d880fd1ba203a423783a1057a368a00bc1c900320b5413e8017032e085448a8c07016a059c60283031a1a17846128c010da60a4c14e93191836304c0fb87e7181502d616a8019042a065c6038c35122a02d400b80710c16184c33f82d70bb2057418d83dd088a237c1228387006a11ac2014445848223921eec60b0c26065c16a8019042a245405a815d0636301c61a801700e219fc16b85d9185a11bc1c388df04820f7402d8d0487bb005c16a8019042a24542ec867f11be090403883dc870f06c407480950526306c605809102021a7c15f83871889085605a815b002e085405a8165032e19fc2ec8445116a090c66a8d61194a0abc6d281f300ce03f42f080470bce02443698433086a1a5c6eb83a11ba9111600b8215016a05940cb80710c16184c33f82d70bb20c6c1d1801f009a09141eec2af0bde17a413d836f02050e8e0b281c90cfa022460185ef1bce30cc0e28bf8842b01440a14197816a00640a783dc816b072433e8555016a072400c867d032e0fcc61c419782b2065c10a8cb6832f056431982d5002e0cac1818307039209f40ea8ce9032e37e42f08293053a1b4c6db8d77263207dc3f38d18828718d41b340178032182c309863305aa176413e8017182e362c1958159029a0c8464d8ccb1a1a31746cd8d370bdd005e00c801702860e8c1eec15118410e8e00c81c903aa30e20a1c1c9002e053ca0a814d016b249c6f2401784fa005c1d180b50286059466a8d0d02b60594652414382ca319205ac3a3016a005c06282d504fa0f7422281430d1231b466f8d0d19591a26074821b0eda1dac97e86b70d1217960d884c50261111631b8159009e049c0c38c6519aa375c6f081b10a7a000466b43dd8c16184c4b5819702b20c721d1c0b5002e0064305861305aa09f448a8c07185a300418e81b101b63434602815d1872131409886db0ee230d410dc46f0a7a103c24540b5802e006433e860b0c2619fc319863705ae0b542ec827d00e602d419583210436301c6008d0d180a21042f78387986630f210dc017016a05640b2821a863f00841fe421b84fa065c10ac1c903ab19f41f9419798f633a46868cb6828731dc65a8d0d19c902d600c860b0c260b5c16a827d063a24546328cd51a1a329402780890862378403fc4631ba9005e0e480190cfa182c30982d5053a005c03f831d122a23cc6b085e7086609446018de513ca14f46f0407f8c26182c31982d506560c842ec82d700320a7403f8293016a301c60d8c411816094418f40b582b2471c4b9407f80e602542f78c331af1005e00b86130c1e0a74149821503920064062867d0c1618cc16a827d0b4e1f4403f832b064202d40a18251182635ac2f381651a6e300c49c8d76828707240a18c07183630d461681b1057603a42378b408287025433e861100da01342f381651a6e00dc601843712a60eb4493858b1c52144c6db87cb089628d205acc411b7a33bc71e8e1f02b2024415d81b101d211bc0148cba80ff182c30785a70c260c7447989371ac209444f4402981fa1a7a00cc0b501c2065c16a8633065601fc182830305de00641498029007e09f400b90430d521aac97592d30dfe050c644823b0586093c2c181f5088a08746de858b0ad637046d78dab09022bca0a1cccb0ec633f205ac19705aa18cc195807f060602d41778019052600a401f8d2f1a56093c22292d30d520f7203fc0b505aa18cc0cb832b05de00a401f814302a205740ea8d391926330c0dc80fd025648b435780171aa2097403f41d583aa065c0a1815104363364070802903ee09f400b90430d524d043f38cbe843700a40ea82d50c66065c195814302ba09f41d180e100520b54319819706560bbc01f8b990bc1075616a8633032e0cac0a1815102ba02d41778019052600a401f8ccf193e34bc5dc85e0828702d416a8633032e0cac1778019052600a401f81d50286086c1c3825d1b79086e00c863305aa065c05a802905260cac0ea814305de09f40fb821b01c2179210dcd391986086c67a45e58032) (ReplayFast.packedGroup 6 0x2de72780b7057e0b1415c8f0f1e2a3c4410581c11e0a3c1c5fc8f0b007e09743fc82ef04852fe694a836f248500b69b08f1a804f00b4013895301aa2d8623f8f2085eb039417a4953838a3c8222bc20b1e1e080c785802d004e115c0e9895288af082c78782031e1600d40168027125a3c642628f211e3e120c6198b6108ae03e25f3c20b1e1e080c785802d004e0afc792839f12a51a262ce892c873f0afc79282b31e22074c5b041e5838204f20bcc2ef00ea01ac23780e50d121aa499b92cd25a60e7c0f28f0502f23c3418192c31e2a2f9c78741798832095c2c5817883cb01d434486a9259a0e7c20c83e3060e0544786843f04ae0792344c41301ca42fc04090431e22095c7858f0d04064a541838bf91e090e7e72785830f9a05ec1cf8688980322d47874bff88f63c825fcc0e50822008c038846f05de0c0c18482ff048a3c542c181b912163c5c5fc8f0b20861aa496692eb0f9a004c0954bf98372313462586fd00be088c07d828f08723c3a5f3c1b913192396782888301ea0bbc12285831696022420288e502d648742198f171e3a3c641d0846f07de1d7491688d691cb03d4177832302ca0fa478f88831e123c745ef88e51e312f7e07485e504361dc436d4b4b91063c2407a8f23004601c40288053129a4ebc78b8f1306060bfc78a8f1d083a0c8c0b2808505b60fa478f8b6b0a7a2e9c1ac85531696488c1a394328c1b03dc3064b9980e20c4431483b10216126c250473187520fba1fec405084a0ff41d58f168afb06c40d98f0506263c520e9c0910b3a3c640358f2301ae032406380c303a6393c0798afb1e3a3c24788846f056609fc12d92a5059e1cc43b8857c83a7167478c8f2301ae00fc20c825d00fa1aa435881d30e5e3c445bbc2b304fe0b3a0e9cf1d03a611bc2388f190b3a3c920e9c0f71e123c7406b80c9018e4bac966803f0b0602446268c4b16ee3c6420987cd1272004c35786f9173202ec15e82bf1e2a3c942ca859b17723c140958f2105de33fc29b837b0a76074a5dcc313027a04249b84b9980ca0f742264b7781ee3c2478e80c9007e3c8c21589390b06085c35886b30f761dc4791825d0856170c67b894d1a463c7a5b4d2b500f92d8678e8b6901ae03d472780f71e122d847868b991e322ddc1224b9981ea393c78e80d70192031c20990431e421acc3b88c630a6d2dde01a80c908052da6236846f1e36226c78c4b6183620aec1278c8920ce0bbc7898f1516833c8459fc38919fd2cf616381c9010e03e2586d0bf1e452c2e2388f1c920b241429c4b099e264e547854afb80da03d406a4af983660adc226498d81220af4987423d931a291411e8af782923c4a522c1511e25263678e814d00de11bc23684711e323c6c79280990766226c38a898d0ca61674042932c847b393c0b883071e1a08f44f4c2571e45265e17d86fb88de3c6437d8f20847b393c17780b908d63c7c6268c4b02e20c2c18083051e2a3c7423784291e320204a0986a90b064b4c11e498d88d6026423784711e323c8479283b32462021c61947039e260c1c78646fd87623d6a2bec1b11e0a086c10ec14f1e3d08562c58f22841f11c479241978416080c15380f507d2239c65e82ae809700b41018f0b12da082c00f80891e46083c218857d129a32cc78b804b006a25ac78781f3042a09f410e86fd0e064d0437c8197037a3c543f38f06832f06b478e8f1f041a082c01a8f0901d214f451c81d30aa6071420183411e2a09040cb42158406082c00f8f0b12da0224791820f086215f44a6898d1e3a00d44b58f1f05b6270c47381d91e1217bc29e86810aaa08524c6cf0f1e163c44153827f131925b6107820b1e1e085c06480f51e220a9c13f896d08623c8c2be894d131b096c4e1496d806a48c24b5c43312d348c4064808892a730cc790493981ca01f247dc8fb07dd24de075848a924f104c2078e4f02c23c7a48ac27f0c3d241e1838f1291f726342e148f39b0a0222135c2bf04d523b623d930491c70c0c78948d78ec63c1a19cc431105908ce19c82331cd9225604890f69107057c78947f584aa3c8a35dc58d08ee03ac3fa8e4f1e2605940af8f1f1e12086c207876d26161aec1f748679e3e21060b28f128feb03ac1618253082643623e5cf090f7b06fc790479780463c8a3afc58904aa068e0d18719811e3c1a0d1c2b500d208b40d192a503e607e4785827d1e1e08cc13c8339273d04be2c48193025d1bfe78480f9036630cc78a4193800600340c946fb837e11fc0398f23004603540df847f03d614da1afc0811c9d0b4e5ff8f0485a34b0c787401588221bec37f801505a6096c785825f1c9e3c4c0af8f0904aa3c349ca8f15036603ac15c82d104fa11bc035930b261e024438c4015802a097c12a825b1c9e3c4c7868f0b02be4e54784820186fa3c5200ac58708220ae4075846f00d6312400a83ef0ebe4c2c3dd87970b8617146768f8b0fd21fec3de8d67261e0d7c93d4015857203ac2c3841108de01ac007801507e21d7c98587bb261e17141af931e802b003c15c80eb08de01ac6248015261e19141af9320802b0e8478b801500120ae407586ff059e09f42c38411266e4cec3c3807d0472170c7278f0d0ad2014c1008f0b04fe1c6638f8f0e8dff1044395930b0df738ec35dc39f07521a2678d93eb1e41182e789814d02a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c3408480c90e3611140fc87f51e223c4c634838906820b6a0fcc1f9066f2d8478c41f99e3a1e1c786871b088a3c3c37f81f9066e163438887610f9a11d679083a908f63c6a222c475088a3c4a23ac47508f600c456a827a8f9b11ac1f787cd081e087472744759e0e023c025846b0f0e3c3403486bf1e4a4c3c9858f1b1e4211fc78c858d0752182c1f7426f84de1afc3f392e304de1c6c78383530f0e3c340858109005600c46268c4b129a160c6608f191e462cf423a81b7009603ec019832f112a0614239850308b63c6a59ec01104aa095c7888afb1c9d25362f5826e8fcf09bc38d8f07036e1e1c7868069011e042c084804b189a312c1348f1d08de11b478c8f1b1982226a137c26f0e3704c478e447591ca3c3a137cf250f0e3c3413785891e4509be78381b706a61e1c78680690212012c01888e51e1e07e419784750fce09bc789827d0b96053478d8e4f0e3622541278d291e151c6e019846b08a911d6047804b01f61c6c98c92e32596061423b84750a063c6491f8f1a91cb09ec7bd82748f0f241c0e9459f8b2e167c314468980661a220e9c0310485012e3c3803104861e1c0e98f25058a012a099c8e50265074e35f81d291cb48bc11341d38f0e0094015803100220354472827b1e1e0af478a824503a62c22472c02b004a1e1c019801d0062313462593d111ca0914429c59510a52396008849f0a723c823e5cf7b0e3e0d0a3c3c025005600c40088f0d056a0aec7888f0f0f0e326413a47879e1a0b0c37fcf250d7f120c79045ab8ca609042d1459985ca16ac978400b83724cdc0338131131a3c3c35492cd0252002c009844d05820adc7868f110b32393c96185830b3a1f3478c45998416239445a42d18372019c09880090d7e1aa499b92cd25d604ac00580130b323c944738f1908de1f344c6858305a11afe09885c380f610ac79140098372019c09880030012001401f812b1e161b6c97e92b70ec2160c3e68f190b3a3c942ccc471058a4c3a067c253019d0806098820104363c62100cf210766101429e84d5189a312c220893708e23c94794923f04021444785892d0b3208244974201839201cc1638f230046170c37f82008b873c8c12d8023042e101403984311e2e25342e18f15167a30ca2e1c7e50e561e1c2e18583180908060e482c71c9e03e412c8c3304021afa3dec4810f2f00443cb8afa88af038403d4415a19e0fb211fcc1107660eac0268f16805b0d5c2aa402780220ae457d8f1080233c7400887bd1e3211b4016401188ae3c7409884150f96009c78680691e3a04c438c81ad05824c3c99d82f3047e004434f413181ca03a409844158b061ef478c84151c9e2fe42188f170f7a3c64602c89b00992fe63de8f1901a610024a9d2391e35105620a8f228f7b1f2c78e846f004e3c340d687bd1e1203a479081c51e2a3c1c90582c105e63012420c76d09151f2e79081c31e09115e4a98f14882b009c7868257082904be12b82c3025d105679080271e1a06b40e181c51e0a419c78a43a384f6116c1968c6086af1a042fb419781ce038c098cf091106393a05bc0e31b31009e05b80268097238c78a4027804e210402540278f963c14727802701c2065c792813104063c2c01f80790d524bac1ab81ad08ae10520cbce4f01c2009c0d68b0b1816065c0018005007e1a7c78582b9057e0d5c7888bf91e1d065e01380e11816301a025c3a3004e034c0cb804b026223942fa4197910605ac78f8f051e3213141d182ff0606009c0cb820b1f55065e7838f15032e3c3a1d1c02701a6090c45a820d00963c3c78c80b71e0a3c4c0b28f1f098a3c840e28f151e0e065e1a1832f13e102de0e18f20804f009c78283a3016d009e0138197016d25ae36d876107e1009e45a8f0f0122090c01a801f0492019c06380b7110602247848405182616744b580271e4a3c7c78e8f15057e11c4074853d18f2414a609c243003e031c05b8089080a09242c181ad1e323c4c0b28f1f098a3c7423783f10eba48b420ad20b0259065e0cb80c704820bbc09488831e123c8c4728f1104b63c4c78580510a0a08a40b2855f1e3e24bc2188414832f220c78480c7256e09141248f0b05de3c8c12d8f131e22059419182db1e3e065c20acf1917be3c7205bcf23016e3c82098c415026102de0e181c5037e3c1405b8f08882b3c8c12181391e0a3c840e281bf1e12210405b4131848a3c8c9158f1904860bbc2c181ad1e3e105409c8f05098a04c436d876107e2303e2378f1c9817254c17788b51e1e0afc0488243003e06b406980c71e260d5c044804b02ca101478c8f1f08ee131446980e91e393016047869e86af3c8c05bce4f01c202dc7928c0504ba3c2c94a92b706ae0bbc2c18f1908323c1c3b186db245a1d84357807b00121f3478e4c05816e3c9472780e101a631346258c0505de4a54785803f0492090c2c1859b0b3a4a0478c8d171e364c147904c059c9e03846028f0b007e301e3fc8f06980b02dc7928e4f01c20d5c78c84190102235e35492eb11ad02de72780e1016e3c1a3f5c7eb0d3722d40488f0e86af167495b40b7816e06b4727808f180a3c642c3847708321a6c1ab825d04063c2a602c1c90252071c04780b701a6393c6268c4b180a00d41018f0b080609742cf87eb250211d49828f1a980b02dc7278b0b06af040404781ad06ad) (ReplayFast.packedGroup 6 0x166c2ca8f2301ea3c4478e80471e32104423788831e1200446268c4b001e3c1410e89370ede1cbc3f28bb91e29003e1688f0d1e4603d47888f1d008e3c64208846f01ae07fc2c1806b11063c24036802503620c7c49b876d0ede1da4985872f07de07e43f2800f07523c5c78a844d1e36014c5f39416863f032400882fb8a7614dc79042d1808e3c647918f1d082211bc07a8f1101ae03240ff85830046220c7848b3d056a0bec16841ff808e3c64791802311063c240ff8f0d0b160b4c06480d701ea2cf47888f1d05a20ad4237841105f70874848888e85a73c8c00c8f25004601b4107c0110d7e03520ffcf230046220c784806d0022092496192b70afa3c3c78581ff01aa006437f41ff8122011c78c806b1e46035c07a8f111e3a0acc13f825b08de4a920c2c0512739011e10780191e4a1204791802300da004406a40199e46008c0368025003216242c38f0d1e323c740238f0b00a2080c0c28036808f3c8c00c85871e3216247868583008e25b412240479e4600642c185871e323c742c48f0d004600440ff84311e2e011c23c8cb283ff022471a831e8033006478e402785724c3a00cc867003222ac1698f191e461044098847700d6008c4418f0904361db43b8930b07de0ea478d8f2107e611ec01381fe80330b4c78c8f23002a3c4407a8411026211dc2ee802311063c2400885a519660bec00c8f17086a3c7c10d876d261611d41f7431597fe3c6a00cc2d31e3217742d28f230046004400a8f1101ea32cc790847b00310bee79180151e2203d40448b4b11e50b4e5b08f23004601b401282d30f2e3c4412a825b1e1a3c2c0288203006e0eac1db892e85a73c8c011801105a63c349b18f1101ea32ca169c8831e120f747918023004e220c78487971e22065c16987e51e2a2c2c3af42d380d23c8c011806d004a1cac393933b1a6208e47bb8f1b03e63c2c1d98051006d0b4615a846f0822162c49b876d26164cec18a420188de06c420784c50402003c4694201881e0802119c47d15f508764418f090a7a0872100c1b1098a10520fcc46f080e26920e9cf11032e120423c8f251e360914101820b1e163c3c12d8728834711fc201818587560ecc4a940cf84923c7403ecf1300cf0bbc18383031e0a0b4478a404b9e0a06e416940259e0e3c8410080cf03f22fac03e8f19004a11cc78d85070b4d00960d18f15005608cc78880250022065c0e980d503f23c140da808f00ce012c07d92cb25a20bec1778379065a0614281817c85f7023c0678f0d03f23c140da82331e22065c100858300fa3c6402580fb26623c4c38784c504a63c7c0b28e4e834708cc78880cf1e1a07e478282f3034508ce0678f0d03f23c140da808f00fa3c6402580fb0e363c742378f130d3e3c8417782f3167e3c520e9c1d30dfd08060e98f250d7e00440e98f25005600947aa80d48347065c0d1807d181e3c620e9c71b00fa3c640678f0d03a60bec78841d383f23c140678f0d03a63c4c1798f1504022d020e9c07d03a63c62100c07d1e3211dc0fc8f05036a023c02580fb05de1c6c34f40cf8062033c12241d388ee068e0fc8f05011e06d407d804b0d3d033e0fc807d019e1654019801d004a00ac0188011189a312c79084830a72127c9c68242819f2fac23485a10c46043203ec1f91e0a16340e98f0d0866393c4f481f91e0a01f41798f150096033c2c1820105de004478981a31e220e241b88f1d026222547878f07011e08b40fa82331e15068e0cb8201019e160c2198e4f04a607e4782807d05e6068c78a41d380fa0bbc0e944338866033c012802b00220fdc04380d4886700cc00e896884d30324918423f84863c32100c2011c9e11ac012802b00220354107c087047e3c82100c20100fa0bbc018824313d23c32100c201017211ac0198268840301d4235807d05de07e478286a925a63c7437d8f21041e3c3479182f304ae080478a8f13167e03e2100c0cf0b06009400890d507f63c3a067c03316c2100a03ecb61006648c420286bb245a1abc1008e4f00fa3c340678f11032e2c32107c4710d123c92067c031088a170a03ec2011c9e1aec91686af0db24ab4202804b019e01f478880b90b85080635d86db0ee2220c21884331e123c7478b8f1f008e080478885c30f7a083a03ec405009627a43f3807c819f094c06787e7800e08da35dc6bb03f23c1407d812a8f0f16742fa419384ae064c38745c383f23c1402580fb004a00ac00880d515f6035c07b8f1d1c9e3c240d8812b0d3e48b400186af0b851aee0fc860d9e0a16360da8f06888b2c2c9158f2487473c8c59e92b885f71aec78e42698102101491841f9805607e42228f2504d23c2430693631e2109a62228f2516163c1c0d782fb120a3c6c3f3802b004a00440fc80d501ae1e1c7868069011e012c07d8033006209a4971889507463c3a17dc2fb1e32241478d858311350bee2228f250fce00ac012801103f2035406b87871e1a3c1c025858d08ee0bec78481af0fe90bee06b888305f6249c86c8e4e920b110c00881f902162414790444583f2042c0848033189a312c2f5858319823c6422287e70056009400881f901aa035c3c38f0d1e0e012c23987f5035e3c2444182fb124e072c72747f58c16223a3f3c02b03f21e1c3e6cf0d0e232cf4791444588aa3c6a137c3051e2507e61378f150f0e)) (q (ReplayFast.packedGroup 6 0x9ac1e08a1484d70f1c960425d81de02ba129c5d7262d092e19192dc830b0a3c0c24047808e11bc468423f99460ffa11ec72d160908ee23e8f38803300642dc865a847317645c042378776116210ac215046e433412b8ea2846f09741288eb0842b43cc781824f2251083e27f820b8ca219a20ffc5d9262107e61e3856c83a70d3c0d241cb83d633820d1c5d90bed065e04c847b24bd064e1a2839682f71864313831a82f3112c192881c826301c40bd40bd8576225205dc3cf097e188c49e407d8b4a4a741fa83f708a9009e1a4802680f3099c19840678b7628a201cc35d1fc9009e6d0918f004b50cc97740198b7215ca00ac1c50a6d00461a486710c6e32a2007c6250c2e0c62006c0e7004d002e1a683988013080c95b8225214e426a003c00905de004478680191e0a001c00a92951e160e7c600400980323c140078e4f002a035c0048f11001a3c64791841911ae42fa004c0111e1a001c00c8f05002a002478a800b1e1e0e7c584400b80223c3401280191e0a003c727801501ae082c78387f9007200fc785828f0445002600a8f1d00223c3401280191e0a003c7278007017e02ec06b82c500123c9403c86a900164172008c00f1c9e005406b80671e1635743598771000e3c7405f80c900223c8c21582fb0915019e00382b51e220aec787828f0529009600a80c901861f340078e4f1e3a01f40bc400d800e0adc78a82b31e1e0ae479282b51e1a238c1254007802a001c4cb800f001a03e400a400d804a001c05e80191e0a005406b80c90186003c7278f1d001a3c847868f13167e3c543889066804b001c05e80191e0a005406b80c90186003c72782ef004a0e8c78640259e3a00366078f1908e23c84792859d0345001e00680071e1a00944718178804b009400c860c804b001c786871900323c1400a80d7001e393c03292e7000a00fc34f8f0b05de4a52003c0191e0a1c642c680251e2204c400c8f05002a035c064800f1c9e0194226930f25ce3fc4354933b000e020411c840507d6160c2008f18804b04c438c80191e0a005407b8f0903623c7406b80c9001e393c032844d25ce1aa40208081004a019c78b4131802a0324061871080cf104c78f8d231e31003600c8f05002a035c0078e4f1e2a06e400680671e19003600c8f05001e393c00a800d1e2203dc7848131252a3c2c3f58179801e393c94a8f0b04ba3c8a006c131001e393c006825904a6065c78582031e19003600a80d7001e393c00c8f051e2a06e400690671e190036098800f1c9e003401f92951e15003600c8f051e2a06e40078e4f00ca005406b92e702623c5400c8f050122000c0068f0f02f23c2c102819703261aa496981cb252a3c320e5c2f3046d065e0078e4f04a608fa0c9c01501ae003c03c8e4e82f304c400c8f051e2a003c727825902f23c34179883882f31a6c098c1311e1a05e478e417b84061bf20bcc00f00fa393a098c0191e0a3c540dc801501ae003c727806793d2419a012c429010100660128011027a1c0c00c8f19042a019c78882b5001e393c12980191e320094008813d047a005406b860b0395019e0128011027a019c1378f1480cf006478c8025002204f411e82ef00ce3c3410a801501ae003c72782c101ee3c240d98f1d082604c2033c0250022241c09e4019948a3c7478f8025002204f411e82ef002a035c064800f1c9e3134625842900323c4407b8f0902e2019c182830b06023c3478a9413058206cc2c1813183263c8a067c4df09ca2dc200cc00f002a0b1c57b80f8802b033c78c8b61019e3c640078e4f003200547868253002201cc1fd8f0f056a065c09886a90d624b4c39790d5059e24542c1827d1e164a2c20141319e3a033c78c800f1c9e006400a8f0d04a6065c09880811e2e10145af41318082107c49c40cf9e3a006400a8f0d056a003c7278253032e104c23782150395005678e807100320b1c0088f230046035406781d31e32005437f40cf9e46006416380cf0f0e3c62067c583001e393c2158019032e0054792847d1e3605ec3b086b3217d006678880191e4501be2e5826a809722d494a82ae808f104c49c4019801e393c00c8583019e006401180110b12162c79282ab1e3100660078e4f003201c4786825710b200640258046809b08ec01f8b688097194c039807111f201bc18e8f19001e393c0bc8f1c808f3c4c00c8b41001e393c0388f0d04ae01bc38d8f150582012a00cc023001e393c0128011189a312c00c825704ba3c347858f1319664a54101830908d60bfc38d86fd1e2e011c4858f18808f3c5c23c804c80330064792800f1c9e004402381311e1a16940ff83fb1e1e1c6c86a92d30d5202040078e4f084a10b478b8f1f20f63c82098c0470032008c0088cb316c23c642348f1d001e393c20c8023004a31346258131041e3c2c94a82030ca61bf478b81f900821d843598938808f003c7278047019f033c786421da5020912107c00f1c9e00fc68b8314808f0064792800f1c9e004416181ff07f63c3c38d90d525a61aa41078f1908ee011a107c00f1c9e0ff4007835e83ff0b0c0078e4f08d61c6c19b80478832072a00cc023041d003e16981ff00323c94791802300da00946268c4b01ea3c4478e82d11e1a166c007825b1e163c4c028929504060bfc01b88530dfa0ee44a9400f83fe006479282d11e1a) (q (ReplayFast.packedGroup 6 0x24ee02b8228927324e40da81b10372414249cc939035e06dc80749399c06400a038c071006e0914121849f1c81214e23e82451e72127c4294927893e043248ac0972441242e8f991fb2665241e56a872a920b01b402792f291e7473c4fe48e38232068246bc05307bd17ce24185f29073176c41c86cf10d5234e30d86250b45234634193e711970a6c2fb48c78d0a1a0c27d8db2918b0d3c4c947bf8c5e1efa459c3ab097522be0798504912b225455785bf13a922a6195816a912b16d477747f58f2a1e4c3a088010fe9223e0c580069107219c0b44839907215e2433c0330042049a42cc8590b7616fc5b54859a72e281241ccd9104421602265c6cf27f50cce0bb849109960cca41ad24508191fe61ae835914d91fd69c194308fd707349f247e78c4a0b9c9fd47d7839a2c623e6c2c1057a43d23cec3590fed1d1e30d86210c4e4aec13d46a3a3b6478c22f8fa480e7189430d84f507fe01cc10693be8cc30d9493540738d4613c427a84f70e2a48c423f872b09aa0f8c3eb874700e61f9c22591d709122a9a039c3ff2462032406693bd07c601cc3f38b9d091219842dc87cd17b51d1e3f584930e8e2ed492e86450f391fae5f093c9173d1f5e26a83e30fae2fd45eb87478c8a1d1a3ebc4d507c61f5c5ea87e78c76124c6ca47d7958a18fc26a83e30e8f124c902881c82f312240bc46a380e613d491880cd0e2a11fc39580c907fe4ef427b84d50d461f345d08ba3174a28442dd87468f9b189430d909b27ce027c2eb83d525ae168c65e922500960022351c4f524621c5423f872b07fe4ef427b84f109aa1a8c5f2872b17c61f343a3c8c70c4a186c2d18cbd0bea477c2e5914904f609d43a382e30bb2012a3e6c5bf14651a8e27a8715246211fc26a84f7277a1f3426a86a31b251f363958bed179e19143e68489203a475c2e5914704f609d41718e8d26cd1f3624491e88f7b046c09180368f4704dc3d1460d835e18323cbc4d91cd508060748200843703a410d4787882220d23bfc0e3217d1b960db86e48ef313d4305423f8c1e08fa107c327041d1dce07a88f284670264119476f812a34ca3afc0d917ed006e017801a8e57147c6c740ad81ce02b2394c06d22a1182631886088e4f0b9c9bb471b8bb2205a38cc4f11c1d1c460718d1a8037006c5c7470f85ca4bc2381c5d724191bfe2dc93488dfb0eac1da84c08df70d149ea465b81de347a324c05b24dd183606d8e568b8706d48034385870a1a1a2c6c5d70bd20fdc906457da01a460a11fc6170c4a187411f4479a1a6212a00cc47915d6006456e857d159611e43068aea88f3006456e847909122ac427f8649157e18c492b86390b8511e62c6865b00322b7423c8aa124ae18e4328931520391636a06865b0c922afc1e0858d1b7d19265db89910c921b6627b92568d7f176499c45c388f22a8432885c28d371ccc17c464988f22a8400c8add0ca2192232dcacb09aa006456e84d7157e137455884791542199493c861914fe35fc298899088f32b2c34d8ab10d7e2bac36c8a7f0c8e11e42ee801915ba196c34588011cd64ea455f469b8d7e1a6a36cc8cd15d61afe31d862d08f217743f946bb848a4adc2b1857a88f311e475b8ae28d375004575450785b2373223cc47915d62b2c7c5850688f325f4573940108f22ac2344d24d20a903e63278fe3252a4312052c087014a03e2334c44115e610fa283c7db0a0e36c232dc01915ba137c26e8aeb28022ac2125c34d049519262988a7e8c1b18b48b04531839a14c2305c12307a212fa2e9c64506b24e14802868e8b874c5499045af879212ea1d1c5590b1d03de31a88a88033006457580f715622314a05401980322afc27e871715ce044453f80f715622b2c4eb84d9046a16dc12491268033006427e85230a9e0e8c7ea8155225516362478aca88f318bc2d78559244e3f6a07bc47901ee2baa23cc01925b6163207bc01901ee1a042eb90610a0e15345718abf0fb613541e387750ba503de27d858d003215342918abf0aa617dc2f780f715d622bc45988a701aa120421b83bd08f1163600c909f09f219b42fb86510aa60b1c53f839320362a82283c50715ba364c2bec4df1595141e34080191b6a1532276c6371bf911e61f28aca803300642f7847915d6177428384ed0adb13540fe45078bba11e45758523157e2b2c26d81fd15d513b645988af00320f742aa447980322b2c23c84ef09f22afc55884ed0bde1774283877325be491c9ef8ae28a0f191470e44ed959611e42778abf091e13e455884d515ce1924766877e88f31c5c00c843288eb16dc11a911c886717bc24193aa80331a042eb85d915c6297c2198acb00322bac5c58ab10aaa13bc55f92df0ef21ea446589d680332b2c2ec8a5f0bae2b8c2228019156213b455f83c707c9006626a8acb0c8a0f0c9c78018888b1a042aa44339596175c571862f0bb21a0c45981ed15424d141a9835924a62a3a20ac62705ca2d9a1fec0a124020a321fdc34901a10fce08482ec87bb24ec2fb43b9a30a45ba1dbcd291eb10e8e2779218873f15640fc435f8c5a4dba19bc7b30b1d0c9600785a2863f137c82a4315838614da185c35926bd002e928800a85f710d41eb42f388de1f5a0e8c1b103a10b4e31282e705ca21ac49e409b81360a0446742d1994648c2155caad04df0f1c552426ba582) (ReplayFast.packedGroup 6 0x4ce14d8b3a817f136c2728a288117028c0458fac8173080c73c8228814701c4011820300a201b41218229026e21aa045c0a3017202fc0289009204640c449c9013011603fc0c4837d01ce2e0c14b81cf203e1bd49688c46817f051c0af902a8173447c14040a380e2008c21884050406014403692b7252a0614004829f0306160c1148e7904fa1f9c1e5886b08b60d0407d81372076402481a901f1e5a11cc0c687310eb24b4435b8c471a1240c41df9012808702fc0368051040610c40388023086a101407e8043252a002414f82ef045239e43f383cb08b60c6c0af8939217642cc4c890b68087160c21a8431080a0144036813302be3e241019195008613148c140438146010c0c690788147170c9ed90828087010c36986db0d6e1d84111827d014602e406e83f122ad04ce82c8d49217642cc8568f5d2142063426280dd056e1b94731909d08e622d418490b6817f01b402884310b0610d420281c9127205fc1aa81a11e8a10e40b984770266073c15980bf19e625dc7c891530da60b2ca01447781fa1014101929500120a7c177822904fa0f2c73c8d0d08b63e544c88f9888733d140e4843508620144036808b2012339c81a8f2d20624a540c280ff00d6036c184901f0d9611cc81d4355810e0a940c185f682e7072449c86f708724bf40b993ec826702e40739157098a25ac88b40bf81fa10d40bf81c91272160c218840506fa0acc8389157017e344c3b583550266456221cc0fd0dee1bd497e92d10bc2445c1779085116a311c8a0417f839224e48d6903f211203f40c4817f1f3e060c8ae837d01ce073c37b86f525fa4b442f08c4705de22d48a2417f8312036c021817f014609f400442b382e613141be91568117080c80490231e5a404c0d7808b06fa40c4140d395205505ce81884c5234d02fe811915d22ae458c88b84c508ed01c621c8071208205348cc408b8312010c361817280e30144101822911da4a5410182450b2a166c2f28853087201440a1806d079615dc045809727321f9c0388b99207a117c79782971705022e10182450b0617944298405086202fc21c850908de25b404a808b1f6240f4812902120163cbc39880eb00860a040c6912f0eb1022e10182450b06051c88f814d22720acc851915b22aa03a415e808a856703ac159919301170254045846f00d61cc4985930f08be3e4c0db8f4a92db15dc1e588ed252a080c12285950bca214c21884390a1201440a1806d0fce21ac4b6911f021602cc9c6496d879609142c1846f00d61014678903d204a408403880930e6203ac159900b26164c3c0d682c9250d23b62f285f490a7080c3b58243040625b4122476b875a01440368203282e02640a1929526aa489442945e58406014403692b7252a0024114896d053e0f2c2f2845b934a116a2f2c4390bca002414e876b028e3cbc22f903c8ed73d8422f90b88bcb4a5405f8051040608a41e5800904fa4adc4b68583053a101421884350872142423780e90bd211542f2821b091641148f5853b027214da2f2c4050eda1dac98586b70e623fdc6848f9c8a1340e40a691888873080c21c824288ef11dc4b54439817e10d4218840500a2050c101806d05de10e47fd91e5239a38fc262943704521b6c2bb8761044e476404c94170fce214c73c82448873080c1228509086a10140368583087211bc2f286db0ec2265c1f884c5218247ac07981968bcb0bbc05f84350ec63f1ca1b84c5211d10e64b6858305de142405f843508621014028820300da388485a8ff301e6057c11483cb0aee1794843845b036a1d8c36d87610871116e04c847d08b61f9c038443981fa01b48e291d3090623b40df8d2d0872037c7cb48ed9a6e117c7cb45e58ca604a404b87e7063630cc8e94509817e10d4218840500a2050c03681b10a124a5417789d727324b0c2c1896d0b2a17942f086db25fa1d8437b88ed23a224340c3818f1f2e0a5c9a648ed8b06025c237899707e20eb4262938d11da47aa2f2cfff1fe611bc2f289e9898a25aa4ebc405086210d4284929505de072409480bf0406014495b858312da08a40b583cb272a17a422a89d71ffe2f7c7f949d781d206c407e85e1245e10e24d2c47d19b510e64cb9143235647142368438932f11bc522496d8ca602fc21a843100a239e44b685a10d02188c2b284bd07bd14261018243080a10c48e6843523ca131405f8ffb222e1b6c3b0822723b238fc0e4812900a201b4184c203282e0b9c0a1822902d615d41848629093e4eb205fc0bf02b2466205fc0bf01f626944eb81b1252a0bbc21a8431080a04ac97e86f70a124744843853d121a18340c38f9701da3152284c0fb03620bbc09586db0ec20b9c028820308de09142c183f1098a391c08340bf80da080c28489d7252a0bbc4d28435086210140288997256e160c05f91cd23b211cc52f40bf817e022c0ac89d7252a0bbc4d28435086203a44f49188817f4adc2c1809513ae4a5417789a5086a10c420280bf14be28cc8e64a5f948a1d7491685e50ec6423a522c3f10e6213148ee4a339f2e117c8e249e9836211bc100869f0202423a083c1071c8208a24ebc14102b240ba4d2c15302b242aa4cbc86b045125b64b6836693231314099436780a20d9a4b6ce79086225424a9c555037e15324a6c4b3243d15fe7ac840d0afd150e19386510a85)))) (q (q (ReplayFast.packedGroup 6 0x23540fe460f855224ec156429f91aa334446a87f70c1e265c1da829f1b5a2682307c8d50fee194c4c885a108d2183c4d09267197a4dcc9d148d5925e26942dd88d4934b283c26d8a0c934321641ac8926932f25b491849918b4a234c2d1861d0c1e0b444b6c0c91ab125ae2dc89f692d3448425e402d87020dfc0e482c70059250e750835786ae1532497c5bf0b72139c51046498c921302493ca850b722a32492c5e907ee1692268cd930fb21df48fc863b100a40441a985dd11a616941f186050252134248ec4e90b7245da48ac1c501a90da609081a083270da40c944cf8ca6123431186270e9a0c841f18129099d2426120874c920b4dec5b548fb89be07f22cdc59b169123b653892e91509238e24b8d3a8a9f13c4291854e91ab24245c8485d90ba2c0442e83651669231e17181c30f960c8244fc62f2099223e35f827691172aac3208aa690f316d45d748739f1e466423191808fbf06343ef44c3898621ae435845f08ba3e12435d17908c63e1a261cf89231a11848bd440b8a4e12f4261849908160f6a31fcba909be2e6a1afc63f06bd098607880ae80c7018c130485380c62452045c063011501d603180748147018c051464980c619223dec0630f7920e603188388df7018c37d47e780c6231a3d1c0630f45132e03184ca8fa7018c3f3441580c610521eec06307b90b4e03182d2832f018c0cb47c180c62472005c06300151e1e03192928ee7018ca22476b80c64e323b0c0631b211d660318b968e63018c5e8471f80c62dfa389c0632555077603181dc8e13018c61d46e580c6489236dc06327a11b4e03193d48d97018c4a146c380c621aa35bc06325351a460318c988d17018c69641d780c6075a344c063186519fe03192508cfb018c91140d580c6035201bc063006d126e031849a8c230f8410845f99b7e18046b145e589fa4db22f0c5bb0b5a285a04ec44b013916a6058880700aa13022cfc3490fa6463a1cccb95078e2ec20fcc1f921a64d6a0f4c1e90731166e26f8b468a13123c6f7449f83da0e5a24ed0f11dfe093c892447787c24ca20c7c893031e227a0b9c1732065116e26f868880c7018c44584fb10f2222a224c5230a9910e62918872881701749ff439d83d20e721bec37d1dfa24948e643bf8c4a186c31086270e3a169a1bece7d0f0e3bca16fc2df14f103ce0798161105a130a1aac6170c3213cc6cf42b389ea02ea155c563040615ea04ecdc51bb21f02036c04f0111005e2ce923108fe005c2f7943f0d0205842a84017a46203242ce85f50112013c2f38cbd0556005c91880c908fe16742fa8089009e1dcc9dc85ef0d021764036407f813a1122036c06d0bce010c9d782b306fa01fc2d48f6506aa43821bec5e702c2130c5c68fed06cf16a4878435588c643a2184c309031a062c7ec4309800e06247ae407f9ea6223c03f42b39e7641d42319078855717bc3408bf107d10a7e33d85ee85030aac1e08aba813b02740c781891e65050e28e85230941037633e854c8107020c7c480eb1ef9020e06e80df2299005e4b4801f0486005c3138969003e4b9404185e70b3a010c1918143197a0cec38d93928287005c2ce9267028509a682390c31f5234348004165a18614f48f34143a3aa18449b9871e802f1c5400b8969003e4b94059859f05fe090a00bc5e702ca057c0ac804300da4ebc33d867f0cfa06ac1348017055e48fc0a18f570b5235a46be8d770842235200bc5e70e3e19fc33d8043002e0ac2134c67d0e2a14620a1ccb1000e1184655407184fe3d92036c053086202241d5843104d1010e02882030086022406492b700da2d7c03840c388161c2205cd1c323a2101c8f2406d80da014410181430086090c04480c3256e02e42ca870b26aa08a4038829f0ca615dc11185e7192a0b8c140429f879a17e2140c8d127110986188808b173102e602892b7040602e412141cf811e4c02056c4710159060e1a3833a8087080c021824482ff024404680931ef105ce8d484c52365028e3de84be811719bc3148075893e127401b40438086080c038c0510452157c497404384060914101805106ce15dc11193b3040601b4038802306ce21ac07d8051252a10c405c85770796116c32982ef0b06028c21a840500ea05cc0af8159272a022c49c804302fe3fe20b9c1cf00ea05cc101806d00e2008c1b38051252a10c405c83cb244a165432980a3010e10d40a1831b1866378c482816b0306457a0e7c07502e60144101806d00e2008c0439295086202e41b383cb244a088c2bb82c7055a008c10188e5272a30cc8cb417f9fde3fd4239817e80eb4a541b3806d00e2008c04380a30ca601441e5922500ea057c18d858d2525060e73683be80eb01b40288203252a10c4038802301720d9c2bb83cb08b6489443582ef014610d403a816b020e060c22f8d4519c638ac5ef8e128307314462c8c7d17be31ba03ac20300da01c4011836710d6238c0b99295041e0f3c0518051086202e41e59225044615dc2b485dd0b060ef42028217045e01d40ac93950646249c7bd827b055a0b1c0c181cf133e26841f289a2839f073c348868b206e0d643228b7c839f200c3a993851301060e40c8f3d08de060c1ac8aa3206e1ff43898261138d060e54890370ff61ff43c6871304c223ec4f989f1075247ba0bfc9e9025505ce10180510446) (ReplayFast.packedGroup 6 0x208c5b2443d93ee28145208a4313860d6440a43f98c5a16b42dd89f91046281a1cec39d064a092c18f87e30ea60fe42da8b8913721fac5b243f993ee174c502439d8b5a16ec59689f9140e0d644028342872f2e242da8a0483b34e040ec41cf83da0e3c0e78ce10906499a0ecc39703b2005c0bd836d064607b40e78ce109060e721cbc1d9002e05ec011832303da1f9c1cb439d802e07640bd83958bde1a041c7c1ed18050dfe1b3824b0c820c921b3cb2d0c820d0a192c3251471076614f81d885b3034c2f5424b945616d45ec41d9a2660762102cc2708f643e20ecc24b002e17bc2fa82d91d1a02bc9578681197a0c8c1cb81d9039e019c1b3852f044a18ec6b1820509be3e3489b90e306860a0c5344367892e146423d8c268687195c2d68920864b16d45f74205965a2b620bdc6ff0bc21bfc43c8a1480e725ac4f74017802e0c8c039836d064901ce00b832300e607b41a140738ca6005c19181ff00e60d142ab407380e6019e033940a80e7005c1918073018e034c1b681d902720e5c102831702f62bb433c86850b3a0d9c091837f01123edc0b7437f89ea25b21b3c16702d6130427a882c80e7005c1918073064b073c2f485f5071a0d0a0e7c0230cfe035459d839c80e7005c191865300460dfc33f85e9197a0c941cb824100e604fc3de831b07f211a2039c6530046005c191837f0cfe17a42f78681071e0b640ff824b197a02bc1cb92af00e6073c2d0871506ce36ec941436786ce2474366933d17550d9e11283671f4a3ff40c6908c80e7194c0a5831b08d21bf4039438f804613d41fb81cf0b410dfe59d839486d32574a0e4351804603521a1c62d0f424c7c3fd8353206e255c1cb4205804632f438f836d072d07be011851d0a9a254c2aa852b03de0352094c0c727dd01862708a2a802f005c011812900c2071449781c50409018600b86a7025201842ee863b06850c160b4830502e10d0e1a9862d250901864b484f5251e194c01183750bea0d0c030843f15f6241c4714343804613d42fa928f0c6e194c49285a30d6e2bec31185670aca11043bc87a30f7a05a2094c0170d4e13d40118129068617a449d81c3037e165c21c9289087a14bc1208595093619bc4b643438bea0e3c102c023118d04a600b86a709ea008c24285e9025204e42cb9357086e4a241e491f1048216543e54129802e1a9c24285e90396177427a863700460354043843f08820f8c1fa88e70b26165c1e891f108aa04a43d187cb0dca1cac2468b75096212cc0a4820506860dfc2f6869106a10d0e0a48369283603c459d420589ea008c06a8087088218b41a188b30ede0814138845b11f608543ff9213145d116ea0f807f12f216ec4db437f8c76134c1bf84d10b310dfe22d84df0a7a42bc8d7837e89a7224c81b84d30ff9224e31687ff13622d645ea817723fd116e449845b1632280c1bf445b93e2116c4fa476f868622cc1388806887b13d404283d10879165e1fa88e70c0a189c3bc86e4890b005c353896911a64a3c27a8653004617d403085a1087e073c57d851f046e1212030c24107ea0fdc2cb87bd0d221dbc57d87cb044a0f4403048d38ca6008c2d188d30c460c843bc81370f8126460118691034525b631b8023086e4d5c1e4876a8f9718dc24d876a864b194c19246a78f96005c01186a7038a25b4497c5e91275231e2fa893b01920fa2353c92f04821f2c00b8653004625b42ee85e911ce24ec46386a7018e008c3f384fb105e254c21b843f0d02347c02185f70e364afa4b6c7cb004625b406480d30bea0fa61f4867c92db005c3e58023127625a62fa838f818e0e3a497c7cb125e071400b8925004624ea497c017124a1f2c011892f0bba24ec0e181bf0c0a0b9c47c83f50dca021435384fb105e2cbc2068168927714dc29c80d509f607ac46d492f924a194c2d188d3001e166c190814924ce300a493d2cf0ff5238e2f483f7090a08dc2d047cb802e18ec3e58d628fff1ffc5e648b3814a09da242c5e907ee1212052c1dd01aa1a44052479d89f61e723ffc5bb144d1f2e26a80670f3b072c2f4943e8d4f07f4033c0670bc616ec5e045e3943a137c50f4067a236136c27280668397008c27d81cb114e03522cdc653062a0c822ccc37f07160d645ad85bb13e1102e33b83f51982042c0a143db91ce18121bfca010b762dea189c9c70b762a7200bc017053f177431686a7206d073e2b38312802f0f6c14f863710b2005c31382e311a611a418682ff0e2a1d1c0e7852f24ce14620e7d1710d9a0d645a785bf13f5005e1ed829f002e25b4329863724ce073c2d087ff0a5d073e38a82d10ce249c4059401790b2005c26a81cf0f3a249a00bc1cf0ca60a7c4c883db04820dfc069837510b2005c183919b22e224741ac859a802f034c0648023002e168431185651afe028c3de81f1105a05a200bc0d30192008c1fc80170f7a32f40b4840b03e10dfe011926706261684918849911650c4e31185650bc5073e329859910b2264423582ef0f960d4c181831324f6468481688030ea60dfc1c080e7057206c40e7907c8bc71ef425e45998ce218ec14f86370ca6008c16885a10b32188c2b287bd24ce12f426a8d6287b70a7c278829f07b624bc2f484490a46238c2f18554925f194c2d0899709320eac6fd43db8a46188c2b2896907b637ea14fc29f0bba)) (q (ReplayFast.packedGroup 6 0x157c1ea87ca801304ec00b8063001e008c00488390bae17bc019892d05a613ec09b843f04da120c670815302be2fac1fc413b802e175c031800f0012008c41c85ef05a6254432993e70b1a097c4c8813b0f3a13ec0e280f587b610fa004c0170bae018c00785ef0bee008c169800905b6496496c80f51eaa175c4a8865327ce0f4c1e58d29044608c4155831d1fc6390421781430aa9002600b8063001e002413680d30646073a004c5070bae17bc2fb802305a618d44a8865327ce16341a883cb06da4f5c0048fe30c0a0c642058c86801f018c00b85d70046003c2918b6d0272081436784c1893612be3de8c1c8643148c2418d86840b018c00b85d70bde17742fb800f0a461c6492c856d0aa9071e1c88550827300741ea84d116da18d401185790c46187430b8648801f195c00b809f00c6175c26086cf038e288c31d81ff0bee17bc0078221053608141de924526ba1cd407b851d0271081626080170bae018c00782210bde177432b809f038e1b3c12280230af2189430b8761095e0e2c09b8836801f018c00b85d70bde17742608657013e071c36782450af6189430b93ab090612bc1c58353001e0c840a481510aa504e62578138838f005c2eb8da72136157c41a820510ee373400b909b075639e42f493e70ca63f8c021863500460b5c14d8691038e0c3435b86891c9619dc2a841c78ca63f8c0598e4101ee0bfc188816d0a8a152c0e344c1802e50b4a0584af895e26942da8aae895f16fc2d984e11459129e96c93aa870304748f0410780461b0c3b0857880c7018c00b85d7020e028e1e784f50145041e083940b061f129c18784df0701129e27284db17a616d451444a18cbe1f8c3a987db0eea212c5628987152e1fac543438382b211021c0cbc30b6a287a187cbbd0b6a2872136c5d72755060e0608ddc827304e4248848f158504e66ce84a6820f018c00b92410abe175c4a8865327ce097c1e5858d00460b4c1368139020e077408c86c309960aac22a8277061e033c18e8e41094214840c1859b09620e041ac88c315710e065a984df16a90c7636f8dcc861f005c03185d712a2194c9f3825f00460b4c383830f1c81046608c9018861f018c00b85d712a20f2c1e9858d0abe4f9c92082231a520aac2d584a10bba148422a8277030618ec6c9838b0fb21df42678a9706b22a1a0c1c0150a2d041e00b8063027209b492085d712a2194c9f3825f07a6157c01182d30c6a0c3ca0584cb0d9e022c18e852f020e12c40c185e284bf10c40218fe28307005c92080cf0abe008c2eb84cb12a240640e4865b0cb2005c01182d30d9e490425785dd163240dc401875307020e0c1a9825f11ca060c72f8e6f1d1206344cf44b189ca4de2257c62d0bea0b1c9d840cf819e2de426d8b72820f041c0ac8b06863b04dc329831d008605b42278106890b38040b6430f802e018c9f385d712a20f4c2af82230b561774a0586590c5a1fca09cc5d712a20f4c2c693e700460b4c28381ff06a2088c1b6813905561812136c063002e175c4a884d5085e256473c42058bae24f4615857a82f312bc314406380c6195c00b809f02f209b431d865f040a1f84187879f090a16d45d48541135512164ba8541142509b613684850b6a18fa242ca0f09be284a136c4e904d9081631d826d040a493a1cdd3eb15a90e164ed82ac861f1d5c4ff4205891209b20bcc0630cae005c04f85d7064615941c28137090a134405183bd096208146dd846902f1081632b8017013e018c2b283850bae04dc24284d10646028c2588575077a04e431a84b3028204fc102844f061d0816011839b0cfe08140bcc52f0c5a05e4269910d04ae3b3a051cb6d004615e431185630145121609b85d71b4e07fc260928b076e47f42428c2b1279121619185d70c6a008c30e86170ac61ca424244c18646175c2c0857b165212b441a86250c2e014c242c4c102e20e342fb4385864607fc2eb86350b26121449e857b08b647f425884b907f20c5c30a8384890b189424245938bae0c8c0ff85930b022ca441a805302d9164e1db845a8acb005c26a85578bae25642f744d3942e286403a8a1082f316fc2d9826d148e28b40bc8a3489a3008c2c0857b07aa1d821c2c3851b99130612283188963175c35d44858c2e0fe2234c70b1b99116e0b688af02d50fe635d831c86cf158c3de426d8b7e16cc51d40638cae005c04f85d721364f9c02f855f0ca6008c0318b6d277e1b94120803709361ef4136406380be157c329863500464f741ec8da70a022e341d58fe300861c1c72087ed00c60bfc0b643258192034c0f841d98ce218420bdc8071706110203ac44b259100b603a851a802f005c0ec802d072e0c941b3817b0c5a008c27d873107f2072422d85b528162f6426d8bc70a464dcc9bf8a6a88b7005c016862d14821ddc52143f980461f9c1718c0319c2499ca19848312750cf628e8686805b07642d680170b76281c0bd832506ce0b8c316802309f61f9c3d0874b005a0d4c19e4367864a005c0bd84fb07f217740ec863b06ce11a42da8b8908b62d92234c017064a05ec27d81d907f217741b3863b13ee281422dc3590d1a10f6401875300590d9e31d862d0b5a16ec4fc8827140d0c9600b8367064a005c320824a86cf005c1b343f9802e07642f785f50bb24abc163862d284e0fe421e85b51712) (q (ReplayFast.packedGroup 6 0x44042b585cb04a2290a101c255161d07f615a8b0e839713d425e84f50b5e1ef2033c31d00cd06ae22f8f82826b04d476141a180b606820b6c8b50486080c154406f8016160c0ff827d001222d4121820d006a07cc1a0845506260dcc8b6916b22ea44c4238806e824f14bc8cd40c584f6183a033c00b00ce031c064899080cf002403380d30016176403081ff06ee195c011804b065619f409380c522e1049e0308067001607fc004804b004605b441c8127061e034c3f3801d00660ddc36941278012002c03080670306008c0b68839003a4b5c02581ab001607fc1a3812683570024005806103fe008c41c8033003a034c1bb81ab051e1d6409341ab804620e4019801d0d9e1b4c38d41838346002a0b6c009001617640308067009607fc1bc816d09aa068c2f782c7090210dc1de81ab07ca0e14120416d801601840338009009607fc1bc800b0bb217bc2ee890b0621012e2ec85e9124a32f412185350095019e033800b0bb24eaa093c63b0cbe1f648fc868f018b002408185b513b9019e030800b00ce049c011883900661b3c31a80090bb2195c84d93e7065611541de80c5034617bc3f381cb058e1a44121828f0bba06fc0e18cff0a5a060c90e833f021e332481b81fd0ff6200c3ba875302da44048139131214a45b48b482bb040105b60b6872d06ba4e1426d8af082db084c59b40c580ce4f9c84d80610016008c41c8033003a4b5c32b8009024e0cac31d80c510aa033c2fa80d50bba04d47bd83530f0e4874087838b0d1a12c43fd87fd0eea1f740b6831f1569033e1a38e6c818b426c1de80cf058e0312067c5d90352234415640c58c5a092c06780c52429092e31d8d9309421f843f1879f0ea60db42e38a94824f008c41c8033003a1b3c2ec834b05aa4b5c156827b0e121bea033c00b0bb2018400486570046092c1958067034617bc27d873103961a440df81c30a6622a40b78867010a235c0938cc9086d0b363e8800a849707fc00541ef8c260efa0d5c3430495065640c858b01773ed479a82cd2095002e0d581950016175c0f780ba8273175c011852712220f3c09c862307021d820f7c5ef0bee4eac241905b27e9002e0ca8061105e06540d5800b04ee0e3c98f400b80c207bc0058194871f00240ea85ad020507be0ca8061105e019a0cac061035602ec0ca8dcd0bae17bc9fa838f03da1a042198ce0817707bc0d580612816135405d837e86f30e5c2d685bb140d02ee48883cf0176158c3e493e083df502c18781ab80c207bc417806106f207bc92081ab04ee0c4c98f41ab80c20de40f7800b84ee0024011800b069a149c9e3812103be33340d543cd87ea10da1bcc1ef063b01844178067053f175c14f85ee83c74a542d2400b818e03240f1837900150c6e316863b250a0c4e00489dd0b7607520f7c061032a490484d93e7077a085c0f78a5307ca29520f7c5d703de261c1f2898483df18b42fb82c707f906560ca81ef0b76296a0f7c9bd032b195c00481ef0656018418d84d502f60c740ca831305960e161ae8812832b274c00481ef0cae0cac030831b09aa05ec112862d003225c43f780a10dde1d9c7b2856b08ce112c4e78b631396147c6dd8385032a300a18ec225001227142dd9165133a02847b241ef80c20c6c0f785bb079a0c742e88ad8879b2aec26d8ac683df01840f7831d070b274426f89cc863b07b421c41ef8032272c4e984e509aa27448d181ef139d0c6e9198311801227142dd8a7a848300245988b1c80c3018444a40798d5a0a2a039c38505510186030831b00f2149c039863726e50186030800911d901e603980790abe0c6c36780232542126c2ed8b6d095e0c4207bc0ef055901e6004831b00c201cc03c85d911da0d1c33884ed01ee07fc03940798bb223b41a3867109da18b44cc8b130fd247e403c8b01039a216a03cd2091d1901ce03080730bae01e412085ef0bba18b43f491f926662a4a120c00914e101e6039806106364f9c10b85d70c6e002431683110a4637a412087e9265e006452880791509090632b809f0c5a0902188c06111150906531899907fa0b1c6e641958392043c0ca423184821fa207bc62d10b20d7407b85bb14264dec4ba40f7935224145d34073907a018618d8023079a176407b852300c21b3c5b681390981018618d83cd01ee16e431b852326e616fc118807300c2388a07bc3cd0bb20c6c01183110abe1b3c5b692a107b603dc42a8009068e008c01b849b0f7a23f49f940f7879a0c441ed86cf0636157c95080230bb22db401b849b27ce426c3e885e900120dcc8f885dd0cae0cac2ec8b6d0d9e16fc01187bd063a03dc25a845b026a264218ec685097a135418e440b853a17d2188c3db062108ae1158d251dc2107477643f99d923b2c20c9182862316e42df823110b228e4274831087b707fc1e6c3cd21360ef432b809f0b7e18b42ab84e1084e270443a897687ab0aac11143cd8b7216fc4e9431b8636272c2df8aa486370c6c27384db154d0c6e18d909b077a17e21b6cb03163615044cd431d93ba0e2a18dc8d528150c466c987d9048347e468142318012279c2df8b14840b157c0118b6d0af24efc120800e82f318d42ba8178839f0d3c07b416d958a12a455c413b82160c6a09bc55f1fc60eac9df400f879a003a05fc5db0995018e05f85e2802f0bfc188816c801f) (ReplayFast.packedGroup 6 0x45ca2a0c5d70bde3ca423e93cd12790fce4d189b30ba6269a103c20707e514d607080808a67282c1ac89fc8a5b01ac0498473261d145e02f8059102d12c625889c88a1b3d9c2f7425d868e2bfc1a5832b118a0d3c342850d0e2a1004946825d07fe0324592802102ee4b5c43590788a1b2c8c5998b1707d627ac2db834b06564622104d3bb04110a26165828889d310ac2088ed489cf445476d82572369139672980f708262062271ce6d06e90b3629082cc812f025c7a3896e816b2924525855d016913866ba8a1b144a28c424793fc876b0b2c1fe4309a43a15e208cc5db0ca62544862855f04be046405f411d879e04742bc40f7861241641848f451f8501ce1a5838d01ee01ca09dc13b0c510d9e95f92d90a7102d65188a37016a292a17ccad713262984548801926060be212ecc1f11360ffc1da851282e34d3412e81708567175c48882b316da0d9a26fc65321364f9c09b805f101d136e26e8c0c8187030c93e44d3847e4a342bc44d18f2e2002267c6311575132e2258f9a82e320340b844c1889643b2219c359086605dc3fa44b184322942255c9cf0432295a232c3c5095510a62328428895f249c80844ab89c6190c1f5904e89531224a0244a195be432c560449b84e2495222dd3510031038e07580e31d95115630a92f4887300d497b443382ee2e4a216c23515c110a61e384aa884b028442443a38b620e8a092c51f02490d561aa8664840b257c10244238c8a246a016c0cb005903ce0a980f285cb0b943e941938646064a210d4330a6d10765e28e26882b002493a4409906a05a208ec623023a47821b4c1e70a4a0d341b443f99c0215fa1f2c5f30a6d0f6e0f68ce087a3054c21f43cd84ba15521dfc15f0aa90a2614487211fc90be60bb850c849b093417c43b184320c3a1cec4910f4d0e6624784d7281d018e0318a3f1462135c5124397959e19a21c7c6450c862f6218ec31d07310e2e31788f4870b3cfc7de800687030ec4747437f8c5e4e921bec5dd18e50de692585ee86db13ec3428e1a8687492434a433d8c8e1a3434d87fc847b08f41b2872d1671030e2e7842b11823bc205cc0b923720cf48e0840f237902e605c80c3237e10448dd433d883610248e643219dba46c420991aa863f510c154431d87860f045e4431b966e0d641ae8af08627145428d868126e90c46337833c861f18bc2b742f390c624c44b084d712890b369fb8514858726fc3e342bb8cde3a02127c24f1ca50abe3e38b5d04b70abc12d842d0842109c771418f831e217a157c25b055e108c20d8efc855f3ba421491c084b7096c157841d083e3c02157cef9084a4792127c07f049e02ea148c2911d4d0ab615685890b16462a156d1050b0e4442148d1050826442212dd1c3237e10ac772424b8e2a1b7a01dc03d0076001a115c22b06f9090637186d7080e1b72116c3f90459084e2be821320be3b2a116ced12332104c8c44213922e101c7634125892e04941d68518841b392c3e0876a8407002c93a41fd812e025415741f58aba177c2c741e39072027a0d6c0e500f506ae2588ab509be2ae20ccc347286a1ef41748271246d049624b93b7184d0476092811d0ec1060e338888e82db184c3a3413981c20bca097c5670b55039e29285e4818b0ebc4a640bd80664f2a04dc0650c7901f61738414808f104c023406f858e026a033c0e715f10136127804c80c303bc0cc404ba7a61d62008c5d909d9002e0308067009604e400886370016002432b81ff065601bc1b983131ba60f841bf406f827218dc2ec943906fd012e00580670bb20184051800b03fe004403385d9009601bc163839d0bde0c849d5406f83fe17d42ee831a8097004400580670bb219c41a384ed06fd004600581ff00ce1764030895f0b0618dc00486570656012c1a78527059a004418983731ba601ba008c06700161764008804a80df17b405e404b801607fc32b80090656019c2ec806112be160c0c1831306e645b4025806f0bd202f414d932724363e0c995807c817b45b42ec827d1676452c0b680c501d644040f982b5040501be8b681ff080a008c2fa81e322ea0b5c993929507ee11c406a8f83220206b406f812f1d8a118c22f843126c24692025c009001607fc0c1837300ce1764030895f0626195c19590db00de2cec1508f8322da037c1489131009617a44c881ad0b0606ac8808251017a117c237916b26c245a20d5c009001607fc0c1837300ce1764030895f0626195c195806f16760a847c1916d009617a4121803508aa01f622f916a80df012c2f48009001607fc0c1837300ce1764030895f0626195c19590db22da160c03782d724364cac8b5821325ae06aa037c27d229605b406280eb04b644040f981fc8097002400581ff03060dcc03385d900c2257c18986570656436c03e8009001607fc0c183730cae0cac03385d900c2257c189916d22ea11c42fa82d70b06008c025806f25ae1a448808f83035a0b0c12881f5011a037c116407da2ea436c2ec895f003e0834121807d22d5060e033800b0bb201844af81830482033c174821304510906005818305ae0d1c33880670c6e17640308023059a17a42f6869104824b5c1578271004613d412584b9079a1ef2125c4f5093612fc1e486db11fa00da120c06100ce084e1e884f5010a1102106c01f07a209ec12191672262))))) (q (q (q (ReplayFast.packedGroup 6 0x4860ad83e3087601b2078c00301e102063af80811ee2226408dcc37115901b6036811b02ae425a08dc1210006046c62a910305124422090c1210236440c88482890392000c6c6819d033e08e45a1412180da01f4280406d8236440c001910d221201b408ec45d220e11ec22392490a6d046e886811d00fa442c5c6811b220a44242078aa7099e131480b813f04160d0a08ec07d0a020f5c88685d71d6e120c41093aa823701f402e8b5c81bf0eac08d407d80fa441408e83ab01be046e608910c80fb07ec8859109081e037c6c58d8d154e131488690170246046c09f81c3185e425c29e89130a5e37d428f849700fa08345d48537090644442ef8baa81df1d7c35786f901de131480b813f212e14f415740ef8ebe1abc3c486a925d613ac29e9097027e03bc80b40df824210140fd910b2212128c00181cb220a10dc21f846f1a3e054c0a08f71212e405c06f853d18121d5442041cb824207ec0e584411bea25cc91f84c28397048488781fb2212000c25984b91a3e10c47b881cb11360aaa0e5c0230396362c6c683f70e1e4434223834283f712dc08ed1032212000c09080f198aa0a22077c5c320c503b60a9909681af0dec75380e5011e362c6c680d703f60e4488090ff056e226417a40d780b2000c15290c9199a38bc14c90ff1cca24d487a404788e24444389910c802b117c1d6910680074424023910508de06347b880d7221603b475380ef212e03c487f910d041203241c9845700060474880817d11b6005208ec06500ce04721c9d109008e4414237818d1ee2035c88580ed1d4e03bc84b86b30ee233da023c047220603b4753818d1ee203c487f910d04120eac6118583221e22643bf86b10f76107a023c0d701da06347b89109077a011c22e910708821c520c6c393221903b688480ed1ee2063422444cf898a119e0a090168893118c88140d7a21a035c7b88393a212117c883846310fe440a157c60d20c5035e10480ed01e23a9c87f82af221244341c9910501da03bc84b80f121fe11bc10480d701921ac4359872f0ee2122c29d88990fca0054880404781da3a9c0209105074203c48848d891132011c2fa85dd28490e4e8868209221241ec881910f07263dc407680f11d4e226487f8cfb0d6211743dd91071136160c20fc00b0b890e4e886907b22060d5e2319108865f117c7b842c3827e405a157c77f221d0aae22f91068413442406484050412442c20d840f22062d7c8824209841203241558d2322050aae884841f1d4e03b4144c4631ee1094622e9106841344241489105080e440c0c6c0ed1ee24424064845f279a441a0b9c2ab048504763b48cf681bb1364495409d823a027a015c3590511001e10180070aa600ac04e88af02e61534340855301ba17dc1c9921882e71c5c0a4c2c304b5037638b854d0d0a1a042a989430bee495c90c81490c3619441bc8aa71d5e229c91b837701b9027604e802b042e153428e844915ae2b040b984910852006204ec02b000e153428e85250892154c0e48ae513262b5c5608ab309220f040b986eb013a29820b9c4491582001c55983c10a9a147456b84910a4a264c9488019089647fc3f7818d0ece119a04ec221115e0aba015c02b02e62b94224854d000e00ac0b98ab3063a14742ee89d915ae16f404e801882e7001c22483d70a9a1a042a987170bee495c90c8651072605240af837904b62a9c453837725fe05ca06ec85d02e500ae2a686811b86001c2a6868127ce17dc9f08831137e1f1c55940078a9a1a042fb85530a9a1494015865b03d6229c0f680070406147434286810bba0b6c0fe80dd0d220f8c2f4843f11be057c70b80b5233e443412890e281bb154c2a685250056196c45380070406147434286810bba07f41588691090217a421f88df02be385c05a9189220a094486f402b8aa6229c2a680070d0a1a0421b81eb090200ac0fe80d4805707ac0f68842800f153428e84cf0476229c26783571d421534292931d0892154c29d802b0cda057c9548007087d00ae453855303da133c1ab8ea10a9a149428e86850cee112406e853b263a49647578007087e010c0af8153028e354c00589910bd200ac18b876506e900ae02f83770caa082411483cb009647dc7f48992800f09f42028481086203544c8802b1eb215fc0038f9d1f463e9c730846d065d15fe2bf8ffb21161f7c77e457f88be477a267c3570a9a149498e8553086e1104240815f03da229c92c899110e50cbe01e896285ab1c34808410d8c46189408642bb8c5e133a125c09118cd090637a92d102020604117c5030a5d030622f8f8e806727648e78a60805f0084017803505760304121803301661b7c94c824b25c100ce3378021006600d491f935d0481030601082bb089e161c01082bb0ce200d412186c9018227bc117857e8183008415d80350b0e090c364866f0c3a1854338858926d2172436f80c10d8e1b4491f872310ba0cbc2d3858b05aa4d941338a648b13161c01082bb0cea00bc2f886d504aa277c1b286c72532092e3448b06845f187430a822f04aa169c12586d48b0f008415d86c48aff2bbc4f7823516990aee338808901924a5c15d4493892632422bed28b0adf157c3279295277d15b691e830a801f194c31a8671001e0b8c64a456b89ee1c5a2b2c2210ee5087e110821f006d155e762910104ae) (ReplayFast.packedGroup 6 0x44340df868b0906444415c82bf21fe0a4c87a4065836a00147ef8047220e4414239806b001a425c04993ed098a443488581bf02c23a9c148803d00f6035c05686a8802b011c128400d808e441c006846d22110036006910d00ce02a48888081220206cc006910b221a011c8838093000a3f7c001806d1d4e00f4070845700ca1abc3e686f910a6005429e910880db02a488880812202003488681c9000a000c04d806d01b61f3442981c302d501b68868047220e01ac882910900da099206dc0812202003488580051fbe036c0c4906281b706cc023910701261134379890d221102a606d80a880cb019407740db801a443406d806780ce442206dc08122020b140d98047220e024c0028fdf01b63a9c032803d01c203be951845681b7004c881808122020b14006910b221a01b4882806b221206cc02391070126000c074853d15fa061c68f409b81d24422040c00d22164424001910d031a3dc404a86892222019c0409105008e441c1d4910f1c764c2c3b6821a8103000c04a809a80cf442c202841b081e440c60a9104801b443406d8067001a063414885e71ee100360028fdf221a0204753803d01c201ec354817525d64cdc0768047220e036c882847300d6024c0c68f7100b203bc80b80fd036204ac226800d038a418c88083610d8103be88680ed031a3dc402c80db220a00147ef80811d4e00f4070807b0d524cdc0e1800d035e418a006c095008e441c239806b0126000c226800d01aa43fc241911104964a7c87a408181da019c001882c80cf03b42028047220e036c88283a908e601ac04980051fbe000c21a91091d4e443c074803d00f6008c04086a90dc24b3497583ef055a1a2488081b300ce263487a88530386418c80b80ff03121b044aa8737025503b68818013808e004a06dc047220e41ec1b140d98a3214ba023c047015306347b84047808e11ec8864047808e3a9c5c18973015200140e985212655011e88480470152425c0028fdf022a418a023c047220610142038715220902a60018197221901f6001833880ab017c21f83d8808f0eb49f5910c8083373438590d0802b00147ef81c3037e405c84b906303120742009c251221100160238005220603c48844005a212010488280152216011c001846f081e00143b68769266e31547b8875f1d4e05040a99017212e13140d88012800b01040028055002a01f421f8eb280fb010488280152216054c10d909680ab011c00183ad220e347c1974005894644140028ea7002a442c207805501de3dc2002c4a3220a0054885840f08de001429d84cf154e13ac3c28755221e4b343b68937044e0fc487f9107055a08cc11d815317b9010688480551ee2117c02040558006011c62a401580fa442402a9103096e015488180470006347c75980151ee101f627d800480ab03c4023cd8d1b1600140238f710006015423b4047800a14ec1ab9103008e3a9c03e9097015214942aa8d1d20f60a4203ec04706ae440c0c3800520c60b0c753853b221201f488740ad836a4bac0ba844d0ec6485c1b082ef065a0dc4880407d836a0364215875f08be1aa4359910702ea1dc47dd85031e7211ac245404781da442400283572206011c0ad910b030e14ec0e4855300da4414207846f08ce06c40e884c500261bca036c4311829011e06d81e1212d01069b09106807f06ac2504005807e442c020806d2212001429e83d1212d01068848005007e442c29e9097015a4432002c041220600fc884806d000a04fc80b807d08de11b48829107086202648878047113248640058a3e80fb4434002803f221601f42629105015b11fc223407d800a02b4882807d036a418a056d10d037e000c23f8351221d01f601f910b221201b4202800100261aa403e81ad1d4d01f60a980058082440c01f910b221201b42029097000a10c40a09105202e131423781b100261da410d4013a59a4bac1f680130259001684b806d080a3a9c002807d01523dc2002d097007e00140b740a98ebe1abc37c82ae800b061c753910d007e442c884806d080a418c0d7890d0dee1bd499b92d108ae00140c08503246a10fa020d10d0082425c0a9803f023a4422020c3bd007e01b4020901702821102020d109008203c203ec00318a901060d89109007e442c0c3890d0482418a01fd10900da101400184d502ae056c0a290971d4e405c032803f220a10bc881910f17fa008c35893370e5e4434831808f008243fc44c84630fca3dc48808055015a1a24888404197fa1aac35492eb0046010488281b100ca03a40018d8b1b12363404781010b861d8c326807d089a4434238846d2222441c3448cc90766440417880a90d2e07cc01b811f01e102a61d283a711d501f65fe86a925d61d8c020800300fa4404886809b88fe245203ec00306b61f344aa818703163dc414980a8807f055c84b8145202e06c40ad8ea700ca4424074806d080a36242378139098e4434887802320c6023c04086e1261e003487f803f1ee2062c7dd845f24210036001800d056e44443449100807f056c7538157212e051480b910901d201b409c910d0242418c04784050202443c1de84c709920f8c27f84d500fa362408d85350d524b349758763186e432401f809b220e0eb42878e070a222214795409b87522fec04d858505c2182434e88511449020675393370101)) (q (ReplayFast.packedGroup 6 0x27602c8018808f080c56f80b315b602ec04e862f008e2b6205dc20327722b7a04ec0b315b6080c56f8717013a13dc55c409d813a2a2c16f8a79003202cc56d8a5904ce080c56f8ac5091e19340238ad90ab61ee439d8330813b02cc56d809d15b2426c1de820315be175c2af80e911464f9c338871709aa193c3198d2911124a2c3658179091a36fc55c409d84ee02cc56d8a59131602842b4820315be193c4e890bd044a02741e185bd1ed6201c87540b38b06006452c89d101762aac2db80db0bae02cc545826701c22db42868ac507d6450c129827881c300642ae8ab90c62177c6bd40b38bae274455585b704ee02ca06dc9d101762aac2db801915b2507c9a840bb93a2006405d8ad9283e16c49a840bb84062b7c00c8355157218c43bb40b3955629644c580a10b062b1426983eb1f2e4d34403822a813b49a455540818bae027203ec6510cc901ee124847480eb1c5c033c5d7213603e421783ab0ade431202dc55b0715002e1d187af21290006000800b0a3a300c00585d700be23c42eb931b00b5017e24b8da680b7002c28e800127d6154202cc5df03ea1e64999400b80f63edc00586150bae185c03d84f1010215e49ee80e900b6016427e832b0c36369c720929100ea2ba202dc00b0c2e016a02bc5d700ab185c9fc400b8102175c03d84f100ae15e407493dd00b201ec04085d700ae017c00584f11b4e13f40708055160e18d431482fd0655002e03d84f10102175c02b857900be03a41ec857b27ba21dc059805509fa027c6d386350c520eac070815102ba0004111832b04fa0bbc17185f7058e5104033800b04d1019e55984e507e5017e02b805b80f613f4040809f0bae15e427880e907b20eac43b80e10bee08b4a208d5300162aca02cc4f10bae4f64594405780f6187431a862509e2020402b8c950abe08fc11b820300f613f45748081156601ec27884fd00322b5c5608acd08960f041f591b680af019c00080e100f613f42b180590bae1604110805b0abe091402b805f046e09d40bf8081047e01f406d8685093e08ac9d5815108d6498449c80bb040626b205dc38501ee394c05d8f3d17fa039416092a281b70154000855080fb175c11b85f70712130a033c0590bae1604110855f094e17da02fc081013d016603d84fd0102027c03d84fd0abe017c1018ae900b2158404084f11d6608fc11b856301c2000412280db12f626ec4da89ad00fa16dc03340e9a85615ea03dc05500f5038604080550002175c31a80e10af64f8430e86250c2e014c2a78c9481c311a4040c0550002338202ac8450bae03840408055108a501c00085d70c6a031c06981c50386197405983e11b9a0b1c2f793ab27ce426c4688c37051e0cfc075868709da194c2a280e904be0b9407a40eb84060cac8fb8fd107e503a628284088103015442294070bae038406981c50166020416c8eb68103175c31a93e721361c5c327896710420204110813709de0bfc64a405580aa0d9c6e640559d6e05f414f884527e20b2434482d906d24f9c14a870500aa14144b382f880ab0b2416c9407108a05f434480b306d203a42eb85f727ce426c0e1863501d615144448d292516050c660805481d74f9c00085d70c6a321c1db816681d300044f640e182fa19f206fc5df003100ae133802a800300042eb863501be152c2fb80e924b20a6c9b986871b060382074c5d701be17dc2a585490c6a0e340e380e18a8202ca06fc0010bae18d403d854707ba17dc2f78099163e0e442f6829b285d01ee2eb80070bdd00062eb800109fa370a000c5d70bde03840f681db03d6072406f800709f605840b1814b09e24f9c92585dd0c6a080c2568ae90c8603a49b9824506ea01ec2278001062e372c11a825c81d30b6c256820327ce091473284e081c34f9c2eb8eb711ee0f7203ac07515ad036e12780db1031037e2a58547000d036e5748a3107d6286a01ec03d141500ee01d87108053191424784d70c62219428487f10fde1fcc99081b301d21e0c23882c50052133206bc0d30192033433e40ad81a6032406683e881530c8427491a708323b6204dc4d1273501d603a80188103157c2bc8d2301f101f64d983eb135901ee5058b1913f901b64a890c501f2017c5ae406788964712023c64f27ce011c2be406580160d7a030c6911b99011e92b85d727ce426c2af83d3085e0f542d3403d947e09dc9bd897a802b06dc4c640138ed61c72006c16523d50016065810d006d000e00690970026440c00180652212011c883845f1ee2196c6c683ab00b200547538405000a3f7c01e80e500f61aac959818720c603fc08b84a300c101968848047220e099406f8002802b000c03e80ec8007000c884800d212e011c883845d2206117c32d8f708007003484b80010296000c0c68f712212016400a9102800744340018ea7001a425c0f091052216105c0069097000206ec0328001021600147ef803d008e441c88283a900d6024c0c68f71012a418c88480ff01ca005403d91030d520ebc34981f3006d0196166852e80c301841ef4003801a425c0a38001a02e44240028fdf01fa011c8839105075201ac00690970126000c22f845d1ee2440c32d8ccd030e066c83181b500ca03940758ea721fe0584149829d221643d486484c5000207dc5f44065836a44140069097008e441c03292fd0a5a) (q (ReplayFast.packedGroup 6 0x1ce02a89cc80d7000455c80551439018e38588310b01013631a83f8807349149ee82ec805300e4014403d80721a7a01dc0392561005601c86928027157c49e801507a603e49f382230ca6004c9f3825f089e008c00a8e790abe0f2c1e986e50aee03e4083863502763804045823b0b0600f41a3836f068239b41648297229e3b3c8c3803b232100f61e5801300460f4c37286530c6a157c00a80f927ce097c2278e410aee041c085813b1c0206a490e8d8303be01ca00ac3f70026008c32986350abe0024217866b27ce097c22783cb07a61b94720806b02620c649c581c101aa0d4c00183cf2522087c10b84050ad2160c17780010a0e170499f87b7007a4b4c530825501d9004e2af90d10abe01343a68043231203e40098015087501362af804d085e24f2026c01326c2464c8cc8ded0ca6157c31a859d0e4e013406080be809b426c2c184311da21014009859d00060bbc8cc80e5009a43941e7919d0cd600040318295113244e461b8f371f1e4b4c354875e8027080c3298e79025e46641fa9361012e10bc2188012812f464c22e91808027157c2d18ded0c6a19ac22083d3012e004c361806b8216121200ac0431da215dc8cc8015232611f49a3401581ca11bc03584050b062fec3ae930b245a03ec171816d061a44e48b9801520fd03ee6f68e4101f61b0c060c095018103ee17780fb021640bc3ad907e827f076413b41018906111a073c40124960de40648d4e81bb0f0c13740938bae06a2037c8cf00de0a0c86b409193260284530408f908e2ba2046c0010a5100e61018101012621844198141011e023401c81910dde1d449c340398282073402380390432000445240398596023404882870d5a1d3c09f803910f5024e073804701ba023c0498091028a1f143c9894f000217f406e8093012247b44a54145916e03740a2894f0002023c04980911ace43bc4a588ab1a82193c7ea8928828b22dc04980910f2600040a290ef04e622aa0a2c14512c9039e073881101ba023c04981011abe1b9c3c5850b113904fe93c88b6822b18bc33940dd8032045406e813f011e02444408db9110d04fe39e873f0f861bbc6b380e701ba221c09f88a502870004023414181ce204208ac101068e22dc0738699022a20aca2385d90a3a256c6af86e9028504561a38115116e1a64a23851d008d04560738347116e1a640498091022a207ca2385d91292051c45584d71b621dd491d85ff077a426c4124115812602446af86ed0de21f0c0a8410181ba221a073c0e7116d02f605e81e281cf0374073811504ee05040808327011e024c83b41418202023c04983730282052c45d835d2101052e080814106e6024c1ac8df3011e02446dc87410ce50506047814a8203023c0a081010297236445f935926961982080c141011e0244440810110f5050608a888702ae04540a0874302961a6423d815d0e961fec0a9912d061621320a9c83f02a63f920aec6510c66023c04980910e721e346dc850b11d214447d7415386a60c5441d4141910e052c047809102a605041b988bb06ba41aa0a0c08f012205020a9c08f01220d64938906a829702440a5815311b205741b988bb06ba44f20aec327226d054e048808f02a6191419a888682a723fc048808f02a636e20abc08f012221b443483350c8a21ba0a9c73d0f861d0449f8093012205462ea85fb0ce5052e08a92ae82830c9c834411582820454047808d1e9105060a0852e828b18bc3f74115828a176404780930122045483682930bed05161a785d901a21a6435f814b028a0544903892282a3221c04780930a161e4c40087950e8202446dc8d0311c222ec9f1865124d223720a5c08f01260244481894715162ae49928db8828b023c048932f028a24046dc88e8828b1e2c04780930a1502ae05585548203191c19a40dd81ba22dc075c4fd274d03760758047116e03749d384f7124613fc4878101126503769d384f709fe0ca40a2878f0f02225c446889101ba20844554145811e024c6a091ef123d03ae45b8047028a03aa0a3c5210a3e206a0a2c3451162486c9d3889109fe225c080888c81d72204075809301224d3c00c40eb919a024c00c887b06ca500472680eb1155050e6d8893e828314843378dc8827f357c408413986ba230a096ca0b12f6073451f412b893609da091c5590b620ec2090c3ff251a3db208fc7c7251a096a08ec34b288d046e7c5874b0e01045e4508eca822b19c46e48ad50a42501a02ad27900aa27144e384f71396026c27f89c880ab13fc2eb832909ee199c0ff805482030f0425440ff85ce213a003c007287d03e62b3890881eb194c102402f86e619bc017874881d7175c07540f1975a2d444d68b6f039a15b2077c5df284903b679b920281d7426c9f380f9075615ba070c92d1d6d036e14785f68177176c2fb404780f607fc02340b3896a0f5a03dc0b300f62b6c38b84d501762aac06d8ab91fce4ff206dc07b0ad62b6a05dc07b15b6215c059407b80f602ec0048adf13a216dc1078aaa817701ec05d8adf153629e41ae864b1a061fec3fe87750e661ecc4e885b70b6208d46218aab15b20bdc303835524d22b1455c8617127a0ef44258019098a177c2c840bb8b6a274203dc07b0167080c56f407ba4f202cc5558ac507d629e402385d90b060de403d89d081672a6c10789d114f2) (ReplayFast.packedGroup 6 0x176c6e68063002e1b3c2af824524ae0854039401b8026185c93440178026157c2b08575002e038497c40178026005c6e6857501263adc2af81ff05b20dd493c80be802f004c30e8617002e373414d8dcb24ae000427b8528802f004c2ed8623000a006a009c5db0af6232c93c802d0002005c009800f03fe176c48c83bd02861b3c017926907960dcc32782451d6e1774496800527560c94020843500790106934843f0cc601cc0018ecf04ae467a017c05f10ee01b46e6806b0a3500b600b8013000214a42ed81ff002649e4016800f005e2d0a016d2690182115200bc5db002e115436c401792320d5402085db2436003c36781ff000212d425c871724ae0484122852f0ca20dcc3e389c910ba139a009c00f0002246400992790bb603440ff83bd028614bc1b9802d0e2e486400b83cb1d6e1774496843f02be00f6461823d063600e626b84ae802f1c5c00b402da4f213fc0338017808207fc1b985db012617dc02a81030151004e9e0917c8013003c0ff80010012039c5744009805a001400786cf0bb618d42af909b082a194c07480130e9a168c09b8431085e17a44af93470072002400b86270a3500e62ed895f080a000413e81870072025401182f3195d00e60ee8118802707fc2ed86cf001e001401680130ca6157c84d863505fe0c0c01c858d12be4d1c01e8043119202f2021d1f10c520e0445e8135014900f6007802d082a000400293e72136176c2af80e90ca61b3c31a8017001239e42058d23007e1a8a01cc013060e0c0c17f93e70086157c13d909b01d2194c20a82ef000218d404f8017156600e458380f50a022e34026816917e60c9416840398c6a1b1431480c5236a45248238f03200214cc15e81b901fa01dc01e846b16be4c8c8e9847323bd005e45c808a8027157c074865327ce426c0008013026e027c021919f089e004c329855f0c6a008c07a8501171a013400b808b024d00b60ff800f0656080c002837323ee45c200dc3132636146a002c00f0d9e00e406980cb005a006c00085db0a5e19bc02593c3000a08849d586350abe193c045404b840600042978039019602f40ff800f0d9e07140df80c70036176c31a804b0abe426c9f380e90116194c8fb832b0486429409685570a0a10d41dc8046809700e42ed80d3275500e600085db01ae14da002c1c3018e1b3c2ed92c50b02205c2b085171a3e067c002402d83fe00042ed802d27ce4eac06980ad07c900b62ed88ca8037006c2ed8625026615ea00dc0011d0a012c000852f0252176c312857b1232186c310800f03fe006c016882d0072081c60a8df7017a08b40324039800205bc0b384b7009a0344280402d8c4a176c41c810502120c2200dc61b03fe006c93482d30655006e31289190c36003c416801b064e495c27b80388037176c31280e903fe000405e832b06021b945b680e4801f000400d8e85005a018431282eb1072003a030c3470d9e0004210847f09061c0c122404b8002040475b402d80020d1c00d802d00c2176c9d580cd0095018647c85a509061082025c01b000204a42ed93ab01a619f2016c3470002176c23f85370842032c30d862505d620e448c813709a5006e0ff85db011e15ec48c801b001e00b409b861b0c9e194c19580030406033c8cf89d904aa453a016c08f0bb615ec1a3802d01b60cfa016c1ff005a4d0c136402d811e0b8c1a085db01b615ea007c6cf048a1b3c12185db01d224643678571001d006e04789190796176c074857b15aa0d1c36781ff0096163400d8565005a018440583768037006c04780011222026a00dc08f0096176c2bd834712320f2c07481ff00361b6c41c9237052e2e1c2c680a48097023c48c83cb0bb603a42bd834703fe012c00d86db01b648da025c08f12320f2c48885db01d22b5436781ff009602ec9a1840306ee00b404680f08177023c025836f05c6176c2bd834703fe138c05d404b92320f2c2ed80e90af60d1c025828f0175023e312808f1ef5030600083550a51023e0ff80ed2686188c56a92790182146c04740c1868e1894a1a8623013e03fc41c408f8c6a4dcc1a38625286a000404782b30a51023e30b86710c6a157c31180ed043a07fc9a1927926e603241a985610002176c28680f909aa140425a93e101821fdc04740f981a607fc064800103e218d49b993430ac218942ed80f90be2018c18281990a5103e630b86710c6a157c311821d01a607fc064800103e24d0c93c85610c4a0d1c2ed85f700c60c140a48199246e27245c680db093903c62f5836f0406091c04740ed8abe176c9d54073800201cc02340e78c86011c4c98aa31522037c3eb40e58a02220a032caa700ca03c2061d30d1a3d03062ed80c10a0a00042978b6d277a10540618ab281830acc4af88f6813718d429493728013177404d80091775026e0ff8ac115222b5c4c984331545025e1018ae880d702b41364055817e0ef42eb80630152000404b89c913ba060c1a483fb246e0b7430d925709aa01ac02a839d0c9618242ae8a09145e026c51e40978bae018c05492ff0bae018c2db86c5012e175c03180e70002148429780c2817f175c03180a901ce15e430e8625012e1a1419d822b10b902a607380bf0152272205fc249000202fc290852f09cd02fe36380978bae073c253408d868e19c4046944680ab00044f1805513c9)))) (q (q (ReplayFast.packedGroup 6 0x1047a080f702ee3c9c798833306c20802094c043011a07fc27d80bd02260464087808d03da053419180db01c20d9479e83891a22063a08cc1ed024e043c0b883868227049c021808d017d01b60398dbe802b005435a40438e32049c07580bd0a7600040ff80ff00660304112810702520f5c02190e70ae61eac3d687670e4a02fc06b8091022611441468f69051604644b185e704c601b2094c4d5000203ac0ff8719006603fc021857301ae11e40744127869a043c0f385250349023e02b808e81f703fc2ad933507164af407d4125801200ca090c0f905a9047604d8057097904460889198822b002408e80c1017e000407f81150e4a047e21280bc823b0024008c0c1017e011c0e687a10e96004200dc41100350466243801a8223104c00d410d8832006a085c427003504262db801a820f16f400d40f989ba006a068c5030a7102e628184588057145401540b58a3200aa053c52b00550206290802a80af147c01540418a3a00aa016c6450925003e00280808013002407081ff001e4cd40728359268a03a2007c009001e4a440ff810501c9003e00081ff008e038407880e5010202fc0e6800e80234e1c05e400f8ada03a2004c019001e03fc99a855b0faa1f0c008826300124c1c015400983fe002400780ff0032004413184950bba02fc07285d9068e010402381cd023500460ff93350f421fec0728011068e0cec1718d0301b500260088347067e0044053859f005607fc07283470ce2176402b800901ae04ac00c800f01fe156c05a80db0c8e0d7401682dd11c902d60088f7e814f00441a386710bb2015c0958019001e03fc2ad844307360eec1d989491ef63dfc04b861b01b642c4323837c80f718c45958a6b17120d74554406b81fe1564019830e80bf10dc05c801a804f047c00d400b8b62002a008c02700220d4c0ff800f01fe18bc004934500d5009e0ff83470bb2009c02f82a9058e02d202fc1ff06a6004410b8019001e01ec013805f0682034405381a080f703fc948941100f5034600782e9045102d694880b480f701ec55c402783fe003c99a8027058e02d61a9921501c901ee54a937b015100460d185d9068e19c400880610002017c0ff807b06de07040e2832b0aa602d48bf85cd081a0bec0b340b599c2010a03dc2d703fe0ddc2b880d50bb20d1c020800101fe19c400880190ab601ec07c889e80f7000407f85ef0bba17a404b85b10169017e02f81ff03920d4c00793351012039202fc1bd03fe0dd2013c2630032003c07f855b266a0f9c6bd400986f601ec0049335003203fc013837b0faa1ea42ad80d10036136c02f40d18032002499a80ff004e1f543e1855b09ea03440928df480bf01ac07680bb00be3f6a068c0190fde1e4c1a3802b01a2041c03580bb260e4ed49bd41078056039e4ca801881a32074076402783fe002499a80270306041406880e708462a5a082c10101d1009e004933503fe03a401380e5020320a4070402780124cd400c80e905c6009c4ca802a812b1e443c9864508961f0c400868f1c661752004c009069e025207fc20315c903ee10188f28013080c00440918406024205ac203016903e6101943c81eb080c98140f1840622e2076c20317ad03a61018acc81cf080c5a240e584062a8a070c2031521036e1018a8081af080c56040d184062c42067c20314cd03361018b568197080c4d140c5840628c2060c20314c102fe1018992817b080c4ec40bb840626ca056c203144902a610189ae814b080c00083c715c9026e24b802a812b21f4040409384b6006a047c513005501c6038857a811b13e49d3408b89b2006a03bc4db003501d6244801a80e70f0400d4071821a1d82037c3c3003501b674e827f1d7501ae1018b7c808301041884067808240a2030c0412871015e0208bca80ab0104343402b80560152026c213003500ae015804d00ad00ae033805714ee04444e78061003201ac52b84ab04ee00ac544406b80d62a247c587fb06162b0a035c5d9008e01840c18ab715861f3c2ff4067939e019c02c801880cf2b4c02b82730032015c38b864f06f601ec93484f700362b0c55b85bd073101662d8805880c301840008ad100c20154101862f15ae04441188a7680cb0f1400d406380824dca030c06114ee015402385311311018602b800515a2011c3288543277249a455b8ad31586119400d405580aa2a6202fc1cd26d6109c931405580aa015e1018ad680ab4e9c27e940100364ea4194804715862adc002882115a21194569404d800a2b42025c62f022a485444f92290d4a181c1264033840600ca021c203063901061018633159a18ac33d9408805f08641da4027892e009a016c631005d006e00d8005155a18bc0169409154d00f63178aa8805f12443da402d803600140168aaf0bb229445568123139100b600d87170c66001455685d9005e135409f802d152629444c1811501421c9442489c8805f1a0c00d86750d02511c0168a9314a200644e4802f155a08640158a84805f1a04341801b0cea4f0a016c02f139200f455786830d0219d400d85b1005900f64be801a805f006c0028aad0d0219d408e84b1044a0ca4872402da7862ab200dc2031565005e2d881f88027233c03780711ef9001600993a9000a500419480570ccd004e93c80051b9a01d4a104005801e004c30b801b000a) (q (ReplayFast.packedGroup 6 0xe840a7815b0bce0584028902b1fd63e24854822901fa012468481f300290086000801f10424ada00fc001000a0004870802309fa007ca0f802309aa377c3f8401fa1c2008c13e801f229a00847c48083054e0094765814f02b605848158feb2152343414282ef0d7a22d43978003056a187a012c2590059008613e85e700023b2c05b86b10e5e0964071882116ee0b3c89a82b52586000a00fc0010046378c00f8f890bce0a8c150802d022e000c02a8821048a02cc01a8024803f000413e90e10046011441082d7009e053c0ad8161106202248158feb215245ec00f802101fa342412283ff0d6a000c8c183a10075013e000802309ee00b408b8003048a00d43508024805b000401184f70059010e27b8000804f13f4000400b8002002c01b8027000a010c4e68ac9158e16c403540438002001402380f9003201d4090853f0bbe1e6c7c58ae0804f000401b800b0a4613bc2aa80f3004d00fe62f8000806f15ac000400b800201f4000802b09e60034332861909760ef401b871706aa2a744e3802b153e29bc891800a806f00dc000835514ea29ec317803f008e0734a1285dd023500fe000835514f618bc3d087fb12ce29f49c88018806f00042798531008e00ce1ae843d1a0500c61398000805f49e4000402d87ae09ac8bd402b800250040008005000200b401583d701d6011c194807522f500b601580dd050100ae9d48000804b0ffc026400f89ae2b22006c00100ae148c11792570ca2193c30d86192432149c3428681274e0014017802502be17dc0078185246e0dcc023800d118600ac0814025805a000492b864f0d020092017c00124ae193c340802f004b0de40128010805f00049d3802f005b000492b864f0d0200b2017c681010e210a016c5ef087e1204334402b83aa16c44ee40258d021ae402f401d8e2e0002007c0010e2e1a0400e80c30d0a1a04158801d001e20c4008400f80021a143408543001e007438b831f258607f402b8523045e12e49d383c9004a4d0c2f7892d005600dc1388047001a230c0408195020500ae000843f029a2ecc92b402580021c5c34093aa80474864000401d800212fc90c92570c9e0e0c009c159004d003e3058013097e013c007401380a6004600092570c9e009a007c05d0125002600280018012004c07280250002008c007801d0022015c04d85a901d2011c048807518ea01da00ec011004a24442b0801c801f008c0088057013601c4007802480470094008802b0046003c016802f005a039a017c02300220094007800101da02ec0e6936b24c60acc085402d804a00041178091005a31fc403909a805b025c9e280188057004407880250002003c1178e4902290096074802f005a0094015402f8012030407f862f008600ae00980e4804b03fc31781008027004438c801103fe00ac01f8033044a004c018834500320094017822f00ae026c06c402f898200ba012d361213207bc0124031802600fc99a805a802700fc0ff8033006200ac03f865300260b1c20e8019266a0ff490182670195004e015803f002207fc112803100c601fc32984f5064605ec009937d255d016e07480e10846036a018c1ff007e00cc07f80190ab600c499a807f01ea36a43ea805b08c201e2031c03f01fe02f4083806f010900fe01585d7002207fc92084df013e426c4038173026e17bc30c85e9279a018c1178091007d01fe0ff80c080d701bc1bf406380ae02d201fc4cb003100ae015803f0022175c5b68001003a006405c822f0896477a01fc0970022175c0518109017900be04d808e8057025c07f9335003200ac0ff806a8057025c2d880ef0189007602b809b0055004600892910fde1e8406b877b0ff603a402385ff20224fc407f40118032035c000812500220074074848f085203fa008c0e5002200bc0239291017e073401f401181ca0044948806301c20d64004800100fd018e00480c1000203fc0168043817e1f54356811e80230394008802f808600bc9488104805f0d240314011a522002400880a500124a4406780a9011a2ae4056800101fe4a44017408d8f421d2c0e69387015900be0678a95005e02a2031c6711b9600b200dc063021a006c765406382223b42015c0b527d600aa020c04100c5016e02d8018810b03fc3df80188103011c4c0813912fd01fe06093210c0603ec00c40438102149c94887e90f16010c64680188087149c9488681008602040668a9506b24c843009213003100fe023803f10c900b6016803080e3026405a402d8a4a03fc00483490422135401680710c4e00ac05a93eb004223bc05592d480e314941a49435273e007c47780ab034e075c053854c805b03a400c844b01fe156c3178349005a47bc16e809480c350cc068404380c200c60048276803b1c64021808d01ae049c021808d017e010c04680f107b600740e18031015e021c06a401d808607fc046801d01e207b4050834509f6043c7398085088a2bd4038803300fd02be24183948063010c04681ff003a02840f68193017a043c0e1813d006234a4121824e814307b427d8127015e0f3467080c701920344020401d824e010c27d81ff021e044c08c832301424d340578261016239cc1b681e9003a0792050c04303fe0234060811309f607b408c832301b60384050810f025239cc27d810f10e212941c283bf0862) (ReplayFast.packedGroup 5 0xef43c08021193a0f8c02f400180061354002801500b6002402b8abb158e29ec00084d706ba4ccc21e804680174ccc19e87fd0c0e0cda002c02f000615a40008015000a041c00e800b06ba4ccc32387fd0f660e8c55e80650095002e0358a7c800b00742b4800b005e000400a800f00220012007c0150246295452680132735002e00a85d9001e01dc2fb805d00e217bc16380070c3618e42ee84830082002c80a400f80de18e40178047003215a4000801d0c5e00542ad800f002e0d7494240178006007453e8a73002e29d2007c003002a003c02c801b14e5003e001800f1579007602a806f0006041c00c80dd0f7d0056004803b003e01240018055003a01bc26a8014803f000c01d804500a2037c2d8802f006a0e8c3d887a5073d004e3cc83a2802329f41ae8048801b123c045806c800700dc0098003008601fc03e40038006010c00840038026000c029800d00b612ec02b861b079219a421f80d3125a32f403440138c32010c02d4003805e004c01180030052014c29d822f023a007c03d807f087d00a60018023009e002c02988c28007010c006805b0c32015400184bc8047008c009c0430025008e4f68046800300a40008055003a01bc26a80430576008c1188015802a0144032848f00320114083894080470004018801d00860aec02a806f005208c4026801500a201d403980228003037c57085dd01be00a4000862f0bba00ac2298d6c8057037c0244005807a2972000c5d900022754570810708b6086452e40018bb200fc564800105762754002802b178d00163f7877b157a17fc023400180020012014c0df00c22cac0188b27003a010c59080291639018606f8a7d00aa0074018806f0086011c03089e10052278a030c107003229d41cc8a72807f008400385ef088a01e41cb401380c2003401f84bc8007004c001406780ce000a03fc159000501e60af800280c30554001402389ae49944254003804601e4010804700ea000a020c34700c2010203ec00d097901ee23f800d08062bcc24c84ba805700ac03d4001976e000203cce17000101de1b5800080e3427c000406fa4d20002034c02b27e5018e0158cfe80bb13e4000405ba4ae000202bc65100010156327800080a713cc000405180562a52027c02b06e501360158b84809300ac54f40458056271a01dc02b153900d60158a6e805b215c0004025885a29ea010c4ff0001007e3a280008037135c53a401580562a5a005c02b0ff22a0a002c00b131d000e0008a4f000600148c1847f232d001600f80030192141400d4003800200140008021000601a400f802309ee371c21c822522f648c413e9183009a))) (q (ReplayFast.packedGroup 2 0xc00280091576003456340018016011c013800b008e160c0008005002a0044004807700e229ec01286190c2a001c1ae806700c6444a008c109000a0054004809d005e29ea005c0090022042400a8583000a037c0178a7b004a0d7400540118006160c000800500122aec563838f01be003e80880390ffa) (q (ReplayFast.packedGroup 1 0x274c4e6808b177d00160008015005a275406f800500ba01dc01989c4800b000c00089cd0c8a272c02384d7001d00060028001000e00240168ae0800f) (ReplayFast.packedGroup 0 0x6002400280011396)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36263 : (runProg 6 (evenMask 217) (s36263,get4 s36263 0) p36263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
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
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h46 h47 h54 h63 h64 h76 h77 h84 h87 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,(R (R Z7170 u47 47) u116 116),(R u1 Z3 1)⟩,⟨(R u1 Z830 1),(R (R Z5118 u84 84) u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1816 u107 107),Z5954,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2940 57),(R Z6596 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z166 u12 12),(R (R Z4259 u26 26) u90 90),(R Z7364 u77 77),(R Z166 u12 12)⟩,⟨Z1079,(R (R Z5325 u26 26) u90 90),Z1079,Z1079⟩,⟨(R u71 Z2022 71),(R Z6090 u47 47),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3207 126),(R Z6767 u77 77),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4439,(R Z7588 u28 28),(R u1 Z398 1)⟩,⟨Z1370,Z5431,Z1370,Z1370⟩,⟨(R Z2289 u107 107),(R Z6246 u77 77),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3491,(R Z6879 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z621,(R (R Z4939 u26 26) u90 90),(R (R Z7746 u28 28) u116 116),Z621⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5627,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2612 u116 116),Z6398,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3719,(R Z6990 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4088 u107 107),(R Z7236 u116 116),(R u65 Z23 65)⟩,⟨Z909,(R Z5151 u84 84),Z909,Z909⟩,⟨Z1832,(R Z5990 u28 28),Z1832,Z1832⟩,⟨(R u121 Z2960 121),(R Z6648 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4286 u26 26) u90 90),(R Z7439 u104 104),(R u38 Z267 38)⟩,⟨Z1116,(R (R (R Z5348 u26 26) u90 90) u117 117),Z1116,Z1116⟩,⟨(R Z2131 u107 107),Z6124,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3326,(R Z6801 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z479 76),(R Z4556 u107 107),Z7622,(R u76 Z479 76)⟩,⟨Z1393,(R Z5475 u107 107),Z1393,Z1393⟩,⟨(R u126 Z2384 126),(R (R Z6286 u77 77) u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3528,(R Z6898 u47 47),Z3528,Z3528⟩⟩,⟨⟨(R Z699 u77 77),(R Z4970 u107 107),(R (R Z7767 u28 28) u47 47),(R Z699 u77 77)⟩,⟨(R u1 Z1663 1),Z5681,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2660 u116 116),Z6448,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3763,(R (R Z7028 u47 47) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4136 u84 84),(R (R Z7285 u104 104) u116 116),(R u1 Z39 1)⟩,⟨Z958,(R Z5178 u84 84),Z958,Z958⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6022 u116 116),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z3022 57),(R Z6688 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4322,(R Z7484 u116 116),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R (R Z5380 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,(R Z6172 u77 77),Z2187,Z2187⟩,⟨Z3384,(R Z6826 u47 47),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4608 u107 107) u117 117),(R Z7668 u104 104),(R u76 Z574 76)⟩,⟨(R Z1498 u77 77),Z5516,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6324,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3596,(R Z6925 u77 77),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5064 u84 84) u107 107),(R (R Z7810 u104 104) u116 116),(R u71 Z748 71)⟩,⟨(R u38 Z1723 38),Z5768,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2687 u56 56),Z6490,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3805,(R Z7062 u77 77),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4191 u26 26) u90 90),(R Z7320 u77 77),Z87⟩,⟨(R Z991 u28 28),(R (R Z5206 u26 26) u90 90),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u38 Z1931 38),Z6056,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6729 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4383,(R (R Z7526 u28 28) u104 104),(R u7 Z339 7)⟩,⟨(R u57 Z1250 57),(R (R Z5403 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2250,Z6208,Z2250,Z2250⟩,⟨Z3445,Z6856,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z590 76),Z4668,(R (R Z7725 u104 104) u116 116),(R u76 Z590 76)⟩,⟨Z1564,Z5564,Z1564,Z1564⟩,⟨(R u121 Z2541 121),(R Z6362 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,(R Z6944 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u76 Z797 76),(R Z5092 u84 84),(R Z7842 u116 116),(R u76 Z797 76)⟩,⟨(R Z1764 u102 102),(R (R Z5812 u107 107) u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2837,(R (R Z6550 u28 28) u104 104),Z2837,Z2837⟩,⟨Z3863,(R Z7105 u116 116),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3918,(R (R Z7183 u77 77) u104 104),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R (R Z5123 u84 84) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,Z5964,Z1820,Z1820⟩,⟨(R (R u57 Z2948 57) u61 61),Z6606,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4264 u26 26) u90 90),(R (R Z7388 u77 77) u104 104),(R Z190 u84 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5332 u26 26) u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u38 Z2041 38),Z6100,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u63 Z3229 63),(R (R Z6776 u47 47) u77 77),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u65 Z427 65),Z4464,(R (R Z7592 u28 28) u104 104),(R u65 Z427 65)⟩,⟨Z1376,Z5436,Z1376,Z1376⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R Z6256 u28 28) u77 77),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3500,Z6886,Z3500,Z3500⟩⟩,⟨⟨Z653,(R (R Z4944 u26 26) u90 90),(R (R Z7752 u28 28) u116 116),Z653⟩,⟨Z1637,Z5638,Z1637,Z1637⟩,⟨Z2620,(R Z6409 u28 28),Z2620,Z2620⟩,⟨Z3729,(R (R Z6996 u28 28) u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4104,(R Z7251 u28 28),(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5158 u84 84) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1836,Z5998,Z1836,Z1836⟩,⟨(R u121 Z2964 121),Z6658,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z294,(R (R Z4294 u26 26) u90 90),(R (R Z7448 u28 28) u104 104),Z294⟩,⟨Z1124,(R (R Z5355 u26 26) u90 90),Z1124,Z1124⟩,⟨(R Z2159 u46 46),Z6136,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3351,Z6809,Z3351,Z3351⟩⟩,⟨⟨Z493,Z4567,(R (R Z7630 u47 47) u116 116),Z493⟩,⟨(R u76 Z1439 76),Z5492,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2396 u102 102),Z6296,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3546,Z6905,Z3546,Z3546⟩⟩,⟨⟨(R Z703 u77 77),Z4996,(R Z7779 u47 47),(R Z703 u77 77)⟩,⟨(R u1 Z1672 1),Z5688,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2664 u116 116),Z6460,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3780,(R (R Z7034 u47 47) u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4152 u84 84),(R Z7293 u77 77),(R u1 Z44 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5185 u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u38 Z1876 38),Z6029,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u57 Z3032 57),(R (R Z6701 u47 47) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4336 u107 107),(R Z7491 u28 28),(R u71 Z322 71)⟩,⟨Z1187,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1187,Z1187⟩,⟨Z2209,Z6180,Z2209,Z2209⟩,⟨Z3390,(R Z6841 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z578 76),Z4624,(R (R Z7685 u47 47) u116 116),(R u76 Z578 76)⟩,⟨(R u126 Z1536 126),Z5525,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2487,(R Z6332 u104 104),Z2487,Z2487⟩,⟨Z3614,(R (R Z6929 u47 47) u77 77),Z3614,Z3614⟩⟩,⟨⟨Z758,(R (R (R Z5076 u26 26) u84 84) u90 90),(R Z7823 u104 104),Z758⟩,⟨Z1740,Z5777,Z1740,Z1740⟩,⟨Z2732,Z6512,Z2732,Z2732⟩,⟨Z3824,Z7068,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4199,(R (R Z7333 u28 28) u77 77),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R Z5279 u107 107),Z1044,Z1044⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),Z6068,(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,⟨(R Z3120 u128 128),Z6737,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4391,(R Z7543 u47 47),(R u7 Z343 7)⟩,⟨(R u121 Z1279 121),(R (R Z5410 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2259,Z6218,Z2259,Z2259⟩,⟨Z3452,(R Z6861 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u76 Z594 76),Z4688,(R Z7734 u28 28),(R u76 Z594 76)⟩,⟨Z1580,Z5591,Z1580,Z1580⟩,⟨Z2560,Z6370,Z2560,Z2560⟩,⟨Z3689,Z6951,Z3689,Z3689⟩⟩,⟨⟨(R u76 Z801 76),(R Z5097 u84 84),(R (R Z7847 u47 47) u104 104),(R u76 Z801 76)⟩,⟨Z1770,(R Z5828 u117 117),Z1770,Z1770⟩,⟨(R u120 Z2857 120),(R (R Z6560 u28 28) u47 47),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3873,(R Z7128 u28 28),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4059 u26 26) u90 90),Z7195,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R Z5130 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1824,Z5972,Z1824,Z1824⟩,⟨(R u121 Z2952 121),(R Z6622 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4275 u26 26) u90 90),Z7399,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1104,(R (R Z5338 u26 26) u90 90),Z1104,Z1104⟩,⟨(R u57 Z2089 57),(R Z6108 u77 77),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z6790 u47 47),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z447,Z4486,(R Z7596 u28 28),Z447⟩,⟨Z1381,Z5441,Z1381,Z1381⟩,⟨Z2332,(R Z6268 u77 77),Z2332,Z2332⟩,⟨Z3506,Z6890,Z3506,Z3506⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4948 u26 26) u90 90) u117 117),(R (R Z7756 u28 28) u47 47),(R (R Z676 u30 30) u46 46)⟩,⟨Z1646,Z5666,Z1646,Z1646⟩,⟨Z2639,Z6424,Z2639,Z2639⟩,⟨Z3738,(R Z7004 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4124 u84 84),(R Z7260 u104 104),(R u65 Z31 65)⟩,⟨Z919,(R (R Z5163 u84 84) u107 107),Z919,Z919⟩,⟨Z1848,Z6006,Z1848,Z1848⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6666 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4299 u26 26) u90 90) u117 117),Z7461,(R Z298 u102 102)⟩,⟨Z1128,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1128,Z1128⟩,⟨Z2167,Z6146,Z2167,Z2167⟩,⟨Z3357,(R Z6815 u47 47),Z3357,Z3357⟩⟩,⟨⟨(R Z518 u12 12),Z4584,(R Z7643 u28 28),(R Z518 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5499 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2449 u107 107),Z6304,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3551,(R Z6917 u77 77),Z3551,Z3551⟩⟩,⟨⟨(R u7 Z710 7),(R Z5022 u107 107),(R (R Z7789 u104 104) u116 116),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),Z5696,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2670,Z6468,Z2670,Z2670⟩,⟨Z3786,(R Z7051 u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4162 u84 84),(R Z7298 u77 77),(R u65 Z64 65)⟩,⟨Z974,(R (R Z5196 u26 26) u90 90),Z974,Z974⟩,⟨Z1897,Z6036,Z1897,Z1897⟩,⟨(R u121 Z3048 121),(R Z6715 u77 77),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4350,(R Z7502 u28 28),(R u71 Z329 71)⟩,⟨(R Z1206 u56 56),(R (R Z5391 u26 26) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2214 u47 47),Z6188,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3422,(R (R Z6846 u28 28) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z582 76),(R Z4636 u117 117),(R (R Z7695 u28 28) u116 116),(R u76 Z582 76)⟩,⟨(R Z1547 u90 90),Z5530,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6342 u116 116),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3618,Z6934,Z3618,Z3618⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z7828 u116 116),(R Z780 u12 12)⟩,⟨Z1753,(R Z5796 u107 107),Z1753,Z1753⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6534 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3835,Z7073,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4232,(R (R Z7348 u77 77) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,(R (R Z5315 u26 26) u90 90),Z1054,Z1054⟩,⟨(R u7 Z1987 7),Z6078,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6746 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4400,(R Z7561 u47 47),(R u71 Z363 71)⟩,⟨Z1353,Z5421,Z1353,Z1353⟩,⟨(R u76 Z2281 76),(R Z6228 u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3458,(R Z6866 u47 47),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z598 76),(R (R (R Z4905 u26 26) u84 84) u90 90),(R (R Z7738 u28 28) u47 47),(R u76 Z598 76)⟩,⟨(R Z1600 u87 87),(R Z5608 u107 107),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R Z2585 u54 54),Z6380,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3696,(R Z6961 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z808,(R (R Z5106 u84 84) u107 107),Z808,Z808⟩,⟨Z1790,(R Z5839 u117 117),Z1790,Z1790⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6576,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨Z3877,(R Z7155 u47 47),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4076,(R Z7224 u47 47),(R u65 Z19 65)⟩,⟨Z877,(R (R Z5134 u84 84) u117 117),Z877,Z877⟩,⟨Z1828,Z5980,Z1828,Z1828⟩,⟨(R u121 Z2956 121),Z6638,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4280 u26 26) u90 90) u107 107),Z7416,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1112,(R (R Z5344 u26 26) u90 90),Z1112,Z1112⟩,⟨(R u121 Z2117 121),Z6116,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3321,(R Z6796 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z467 76),Z4506,(R Z7613 u104 104),(R u76 Z467 76)⟩,⟨Z1389,Z5465,Z1389,Z1389⟩,⟨(R Z2346 u77 77),(R Z6278 u77 77),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3521,Z6894,Z3521,Z3521⟩⟩,⟨⟨Z692,Z4954,(R (R (R Z7761 u28 28) u104 104) u116 116),Z692⟩,⟨(R Z1656 u128 128),(R Z5674 u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2656,Z6436,Z2656,Z2656⟩,⟨Z3758,(R Z7022 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z35,(R Z4131 u84 84),(R Z7276 u116 116),Z35⟩,⟨Z940,(R Z5172 u84 84),Z940,Z940⟩,⟨(R Z1866 u104 104),Z6014,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z3018,(R (R Z6678 u47 47) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4308 u26 26) u90 90),(R Z7477 u116 116),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),(R (R Z5375 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2180,(R Z6160 u47 47),Z2180,Z2180⟩,⟨Z3375,Z6820,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z525 76),(R Z4598 u107 107),(R (R Z7650 u28 28) u116 116),(R u76 Z525 76)⟩,⟨Z1484,(R Z5512 u107 107),Z1484,Z1484⟩,⟨(R (R Z2453 u107 107) u127 127),Z6314,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3591,(R Z6921 u77 77),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z722 7),Z5042,(R Z7798 u104 104),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z5754 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2680,Z6480,Z2680,Z2680⟩,⟨Z3795,(R (R Z7058 u28 28) u77 77),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4170 u84 84),(R (R Z7302 u77 77) u104 104),(R u65 Z68 65)⟩,⟨Z982,(R (R Z5201 u26 26) u90 90),Z982,Z982⟩,⟨(R (R Z1922 u102 102) u117 117),Z6044,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z3079,Z6720,Z3079,Z3079⟩⟩,⟨⟨(R u7 Z335 7),Z4371,Z7513,(R u7 Z335 7)⟩,⟨(R u120 Z1228 120),(R (R Z5397 u26 26) u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2244,Z6198,Z2244,Z2244⟩,⟨Z3428,(R Z6851 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z586 76),(R Z4658 u117 117),(R Z7718 u104 104),(R u76 Z586 76)⟩,⟨(R u63 Z1557 63),(R Z5552 u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u57 Z2509 57),Z6352,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,Z6939,Z3644,Z3644⟩⟩,⟨⟨(R u76 Z790 76),(R (R (R Z5086 u26 26) u84 84) u90 90),(R (R Z7835 u104 104) u116 116),(R u76 Z790 76)⟩,⟨(R Z1760 u102 102),(R Z5802 u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6544 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3858,(R Z7077 u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4254 u26 26) u90 90),(R (R (R Z7357 u28 28) u77 77) u104 104),(R Z162 u12 12)⟩,⟨(R Z1074 u117 117),(R (R Z5320 u26 26) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2016 71),(R Z6084 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3199 126),(R Z6759 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z386 u104 104),Z4416,Z7572,(R Z386 u104 104)⟩,⟨(R Z1363 u28 28),Z5425,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2285,(R Z6238 u77 77),Z2285,Z2285⟩,⟨Z3472,(R Z6874 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z612,(R Z4914 u84 84),(R Z7742 u28 28),Z612⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5618 u107 107),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R Z2607 u116 116),(R Z6390 u47 47),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3712,Z6976,Z3712,Z3712⟩⟩,⟨⟨(R u1 Z823 1),(R Z5110 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1803,(R Z5858 u117 117),Z1803,Z1803⟩,⟨(R u57 Z2933 57),Z6586,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3881,(R Z7163 u104 104),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R Z7173 u77 77),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R Z5120 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1817 u107 107),Z5956,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2941 57),Z6600,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z4260 u26 26) u90 90),(R (R Z7365 u77 77) u104 104),(R u76 Z178 76)⟩,⟨Z1082,(R (R Z5327 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u71 Z2023 71),(R Z6092 u47 47),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3208 126),(R Z6771 u77 77),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4443,(R Z7589 u28 28),(R u65 Z415 65)⟩,⟨Z1372,Z5433,Z1372,Z1372⟩,⟨Z2295,(R Z6248 u77 77),Z2295,Z2295⟩,⟨Z3493,(R (R Z6881 u47 47) u116 116),Z3493,Z3493⟩⟩,⟨⟨Z623,(R (R Z4940 u26 26) u90 90),(R (R Z7749 u28 28) u104 104),Z623⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5630,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z6400,Z2613,Z2613⟩,⟨Z3722,(R Z6992 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4092,(R Z7243 u104 104),(R u65 Z24 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5152 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1833,(R Z5992 u28 28),Z1833,Z1833⟩,⟨(R u121 Z2961 121),Z6652,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z268,(R (R Z4288 u26 26) u90 90),(R Z7442 u116 116),Z268⟩,⟨Z1118,(R (R Z5350 u26 26) u90 90),Z1118,Z1118⟩,⟨Z2136,Z6128,Z2136,Z2136⟩,⟨Z3333,(R Z6803 u47 47),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z481 76),Z4559,(R (R Z7625 u104 104) u116 116),(R u76 Z481 76)⟩,⟨(R u76 Z1426 76),(R Z5479 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2386 126),(R (R Z6288 u77 77) u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3531,(R Z6899 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R Z700 u77 77),Z4977,(R (R Z7768 u28 28) u116 116),(R Z700 u77 77)⟩,⟨(R u1 Z1666 1),(R Z5683 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2661 u116 116),Z6452,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3775,(R (R Z7029 u104 104) u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4142 u84 84),(R Z7287 u47 47),(R u1 Z40 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5179 u84 84) u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1871,(R Z6024 u116 116),Z1871,Z1871⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6690 u47 47),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4330,(R (R Z7486 u47 47) u116 116),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2188,Z6174,Z2188,Z2188⟩,⟨Z3385,(R Z6829 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z575 76),(R Z4614 u107 107),(R Z7671 u116 116),(R u76 Z575 76)⟩,⟨(R Z1499 u77 77),(R Z5517 u117 117),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6326,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3609,(R Z6926 u77 77),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z749 71),(R Z5067 u84 84),(R Z7813 u116 116),(R u71 Z749 71)⟩,⟨(R u38 Z1724 38),Z5769,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2689 u56 56),Z6492,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3806,(R (R Z7063 u77 77) u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4192 u26 26) u90 90),(R (R Z7322 u28 28) u77 77),Z88⟩,⟨Z1023,Z5210,Z1023,Z1023⟩,⟨(R u38 Z1937 38),Z6060,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z3107,(R Z6732 u77 77),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z340 7),Z4384,(R (R Z7528 u28 28) u47 47),(R u7 Z340 7)⟩,⟨(R u121 Z1274 121),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2253,Z6212,Z2253,Z2253⟩,⟨Z3446,(R Z6858 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u76 Z591 76),Z4676,(R Z7726 u104 104),(R u76 Z591 76)⟩,⟨Z1565,Z5570,Z1565,Z1565⟩,⟨(R u121 Z2542 121),(R Z6364 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,Z6947,Z3663,Z3663⟩⟩,⟨⟨Z798,(R (R Z5093 u84 84) u107 107),(R (R Z7843 u47 47) u104 104),Z798⟩,⟨Z1765,(R Z5819 u117 117),Z1765,Z1765⟩,⟨(R u63 Z2839 63),(R (R Z6552 u28 28) u104 104),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3864,Z7109,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4052 u84 84),(R (R Z7186 u77 77) u116 116),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z5125 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1821,(R Z5966 u77 77),Z1821,Z1821⟩,⟨(R u121 Z2949 121),(R Z6610 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z194,(R (R Z4266 u26 26) u90 90),(R (R (R Z7390 u77 77) u104 104) u116 116),Z194⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5333 u26 26) u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2055 u56 56),Z6102,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z6780,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4474,(R Z7593 u28 28),(R u65 Z428 65)⟩,⟨Z1377,Z5437,Z1377,Z1377⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z6258 u77 77),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3501,Z6887,Z3501,Z3501⟩⟩,⟨⟨Z654,(R (R Z4945 u26 26) u90 90),(R Z7753 u28 28),Z654⟩,⟨Z1638,(R Z5639 u117 117),Z1638,Z1638⟩,⟨Z2623,(R Z6410 u28 28),Z2623,Z2623⟩,⟨Z3733,(R Z6997 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4107 u117 117),(R (R Z7252 u28 28) u104 104),(R u65 Z28 65)⟩,⟨(R Z915 u90 90),(R (R Z5159 u84 84) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1837,Z6000,Z1837,Z1837⟩,⟨Z2965,Z6660,Z2965,Z2965⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4295 u26 26) u90 90),(R (R Z7451 u28 28) u116 116),(R Z295 u102 102)⟩,⟨Z1125,(R (R Z5356 u26 26) u90 90),Z1125,Z1125⟩,⟨(R Z2161 u46 46),Z6138,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3352,Z6811,Z3352,Z3352⟩⟩,⟨⟨(R Z514 u12 12),Z4570,(R Z7631 u47 47),(R Z514 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5494,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2429,Z6298,Z2429,Z2429⟩,⟨Z3547,(R Z6907 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z704,Z4997,(R Z7780 u116 116),Z704⟩,⟨(R u65 Z1689 65),(R Z5689 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,Z6462,Z2665,Z2665⟩,⟨Z3782,(R Z7037 u77 77),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4154 u84 84) u107 107),(R Z7294 u77 77),(R u1 Z45 1)⟩,⟨(R Z969 u87 87),(R (R Z5188 u84 84) u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u38 Z1879 38),Z6030,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u57 Z3033 57),(R (R Z6704 u47 47) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4340,(R Z7496 u104 104),(R u71 Z324 71)⟩,⟨Z1193,(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),Z1193,Z1193⟩,⟨(R Z2210 u47 47),Z6182,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3413,(R (R Z6843 u28 28) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z579 76),Z4627,(R Z7688 u28 28),(R u76 Z579 76)⟩,⟨(R u126 Z1541 126),Z5526,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2493,Z6334,Z2493,Z2493⟩,⟨Z3615,(R (R Z6930 u77 77) u116 116),Z3615,Z3615⟩⟩,⟨⟨Z768,(R (R (R Z5078 u26 26) u84 84) u90 90),(R (R Z7824 u47 47) u104 104),Z768⟩,⟨Z1741,(R Z5784 u117 117),Z1741,Z1741⟩,⟨Z2735,(R Z6516 u104 104),Z2735,Z2735⟩,⟨Z3825,Z7069,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4200,(R Z7334 u77 77),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,Z5298,Z1046,Z1046⟩,⟨Z1977,Z6070,Z1977,Z1977⟩,⟨(R Z3121 u116 116),Z6741,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4392,(R Z7544 u116 116),(R u7 Z344 7)⟩,⟨(R u121 Z1280 121),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2264 u12 12),(R Z6222 u47 47),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3454,Z6863,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z595 76),(R Z4696 u117 117),(R Z7735 u28 28),(R u76 Z595 76)⟩,⟨Z1582,Z5592,Z1582,Z1582⟩,⟨Z2576,Z6374,Z2576,Z2576⟩,⟨Z3690,(R Z6957 u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u76 Z802 76),(R Z5100 u84 84),(R (R Z7849 u47 47) u116 116),(R u76 Z802 76)⟩,⟨Z1773,Z5830,Z1773,Z1773⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z6562 u28 28) u116 116),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z3874,(R (R Z7132 u28 28) u104 104),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4060 u26 26) u90 90),(R Z7197 u104 104),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z5131 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1825,Z5974,Z1825,Z1825⟩,⟨(R u121 Z2953 121),Z6632,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4276 u26 26) u90 90),Z7404,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R (R Z5340 u26 26) u90 90),Z1105,Z1105⟩,⟨(R u57 Z2095 57),Z6110,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3317,(R Z6791 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z458,Z4488,Z7601,Z458⟩,⟨Z1384,Z5447,Z1384,Z1384⟩,⟨Z2342,(R Z6272 u77 77),Z2342,Z2342⟩,⟨Z3510,(R Z6891 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4950 u26 26) u90 90),(R (R Z7757 u28 28) u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨Z1649,Z5667,Z1649,Z1649⟩,⟨Z2651,Z6428,Z2651,Z2651⟩,⟨Z3739,(R Z7007 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4127 u26 26) u84 84) u90 90),(R Z7262 u47 47),(R u65 Z32 65)⟩,⟨Z922,(R Z5165 u84 84),Z922,Z922⟩,⟨Z1853,Z6008,Z1853,Z1853⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6668 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z303 7),(R (R (R Z4300 u26 26) u90 90) u117 117),(R Z7469 u104 104),(R u7 Z303 7)⟩,⟨(R u7 Z1132 7),(R (R Z5361 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,Z6148,Z2171,Z2171⟩,⟨Z3359,(R Z6816 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z519,(R Z4591 u107 107),(R Z7646 u28 28),Z519⟩,⟨(R (R Z1470 u30 30) u61 61),Z5501,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6308,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3575,(R Z6918 u77 77),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z713 7),(R Z5027 u107 107),(R Z7791 u47 47),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),Z5700,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2674,Z6472,Z2674,Z2674⟩,⟨Z3787,(R Z7054 u77 77),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4164 u84 84),(R Z7299 u77 77),(R u65 Z65 65)⟩,⟨Z976,(R (R Z5198 u26 26) u90 90),Z976,Z976⟩,⟨Z1908,(R Z6038 u77 77),Z1908,Z1908⟩,⟨(R u121 Z3059 121),Z6716,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4352,Z7503,(R u71 Z331 71)⟩,⟨(R Z1207 u56 56),(R (R Z5392 u26 26) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2215 u47 47),Z6192,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3424,Z6848,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z583 76),Z4644,(R Z7700 u104 104),(R u76 Z583 76)⟩,⟨Z1553,(R Z5542 u107 107),Z1553,Z1553⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6344 u116 116),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3619,(R Z6936 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5082 u26 26) u84 84) u90 90),(R (R Z7830 u47 47) u116 116),(R Z783 u12 12)⟩,⟨Z1754,(R Z5797 u107 107),Z1754,Z1754⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6536 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3837,Z7074,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4236,(R (R Z7353 u28 28) u77 77),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1070 u87 87),(R (R Z5317 u26 26) u90 90),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u7 Z1990 7),Z6080,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6752,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4404,(R (R Z7564 u47 47) u116 116),(R u71 Z365 71)⟩,⟨Z1358,(R Z5422 u107 107),Z1358,Z1358⟩,⟨Z2282,Z6232,Z2282,Z2282⟩,⟨Z3469,(R Z6867 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z603,(R Z4907 u84 84),(R (R Z7739 u28 28) u116 116),Z603⟩,⟨(R (R Z1601 u87 87) u127 127),Z5610,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R Z2586 u54 54),(R Z6382 u104 104),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3707,(R Z6969 u116 116),Z3707,Z3707⟩⟩,⟨⟨Z811,(R Z5107 u84 84),Z811,Z811⟩,⟨Z1791,Z5845,Z1791,Z1791⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z6577,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,⟨Z3878,(R Z7156 u116 116),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4083,(R Z7228 u28 28),(R u65 Z20 65)⟩,⟨(R Z885 u26 26),(R Z5136 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1829,Z5982,Z1829,Z1829⟩,⟨(R u121 Z2957 121),(R Z6642 u47 47),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z247,(R (R Z4282 u26 26) u90 90),(R Z7421 u116 116),Z247⟩,⟨Z1113,(R (R Z5345 u26 26) u90 90),Z1113,Z1113⟩,⟨(R u121 Z2119 121),Z6118,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3322,Z6797,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z470 76),Z4508,(R Z7615 u47 47),(R u76 Z470 76)⟩,⟨Z1390,Z5466,Z1390,Z1390⟩,⟨(R Z2347 u77 77),(R Z6280 u77 77),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3522,Z6895,Z3522,Z3522⟩⟩,⟨⟨Z693,Z4956,(R (R Z7763 u28 28) u47 47),Z693⟩,⟨(R Z1657 u128 128),(R Z5675 u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2657,(R Z6438 u47 47),Z2657,Z2657⟩,⟨Z3759,(R Z7024 u47 47),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4132 u84 84),(R Z7278 u104 104),(R u1 Z36 1)⟩,⟨Z941,(R Z5173 u84 84),Z941,Z941⟩,⟨(R (R Z1867 u104 104) u116 116),Z6016,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6680 u47 47) u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z314 7),Z4315,(R Z7479 u104 104),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),(R (R Z5376 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2183,(R Z6162 u116 116),Z2183,Z2183⟩,⟨Z3376,Z6821,Z3376,Z3376⟩⟩,⟨⟨Z531,(R Z4600 u107 107),Z7654,Z531⟩,⟨Z1495,Z5513,Z1495,Z1495⟩,⟨Z2454,Z6316,Z2454,Z2454⟩,⟨Z3593,(R (R Z6922 u28 28) u77 77),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z736 71),(R Z5052 u117 117),Z7799,(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),(R Z5755 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2681,(R Z6484 u47 47),Z2681,Z2681⟩,⟨Z3799,(R Z7059 u77 77),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4172 u84 84),(R Z7303 u77 77),(R u65 Z69 65)⟩,⟨Z983,(R (R Z5202 u26 26) u90 90),Z983,Z983⟩,⟨(R Z1923 u117 117),Z6046,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z3092 u64 64),Z6722,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4372,(R Z7522 u28 28),(R u7 Z336 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5398 u26 26) u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2245,Z6200,Z2245,Z2245⟩,⟨Z3430,(R Z6853 u47 47),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z587 76),(R Z4659 u117 117),(R Z7721 u116 116),(R u76 Z587 76)⟩,⟨Z1558,(R Z5553 u107 107),Z1558,Z1558⟩,⟨(R u57 Z2512 57),Z6354,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,Z6940,Z3645,Z3645⟩⟩,⟨⟨(R u76 Z791 76),(R Z5088 u84 84),(R Z7837 u47 47),(R u76 Z791 76)⟩,⟨(R Z1761 u102 102),(R (R Z5803 u107 107) u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u126 Z2816 126),(R Z6546 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3859,Z7078,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4255 u26 26) u90 90),(R (R Z7358 u28 28) u77 77),(R Z163 u12 12)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R Z5321 u26 26) u90 90),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u71 Z2018 71),Z6086,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3204 126),(R Z6761 u47 47),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z387,Z4424,(R Z7575 u47 47),Z387⟩,⟨(R Z1366 u28 28),Z5426,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u76 Z2286 76),(R Z6240 u77 77),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3475,(R (R Z6875 u47 47) u104 104),Z3475,Z3475⟩⟩,⟨⟨Z615,(R Z4919 u84 84),(R (R Z7743 u28 28) u104 104),Z615⟩,⟨Z1606,(R Z5619 u107 107),Z1606,Z1606⟩,⟨(R Z2608 u116 116),(R Z6392 u47 47),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3713,Z6978,Z3713,Z3713⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5111 u84 84) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1813 u107 107),Z5930,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2935 57),Z6588,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3882,(R (R Z7165 u104 104) u116 116),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3911 u26 26) u90 90),(R Z7176 u77 77),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R Z5121 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z5958,Z1818,Z1818⟩,⟨(R u57 Z2945 57),Z6602,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4262 u26 26) u90 90),(R (R Z7378 u77 77) u104 104),(R u76 Z182 76)⟩,⟨Z1088,(R (R Z5328 u26 26) u90 90),Z1088,Z1088⟩,⟨(R Z2024 u104 104),(R Z6094 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3209 126),(R Z6772 u77 77),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4448,(R Z7590 u28 28),(R u65 Z421 65)⟩,⟨Z1373,(R Z5434 u107 107),Z1373,Z1373⟩,⟨Z2313,(R Z6252 u77 77),Z2313,Z2313⟩,⟨Z3495,Z6884,Z3495,Z3495⟩⟩,⟨⟨Z625,(R (R Z4942 u26 26) u90 90),(R Z7750 u28 28),Z625⟩,⟨Z1634,Z5632,Z1634,Z1634⟩,⟨Z2616,Z6404,Z2616,Z2616⟩,⟨Z3725,(R Z6993 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4099,(R Z7246 u116 116),(R u65 Z25 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5155 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1834,Z5994,Z1834,Z1834⟩,⟨(R u121 Z2962 121),(R Z6654 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z287,(R (R Z4291 u26 26) u90 90),(R Z7444 u28 28),Z287⟩,⟨Z1121,(R (R Z5353 u26 26) u90 90),Z1121,Z1121⟩,⟨Z2151,(R Z6130 u28 28),Z2151,Z2151⟩,⟨Z3339,Z6806,Z3339,Z3339⟩⟩,⟨⟨Z484,Z4562,(R Z7627 u47 47),Z484⟩,⟨Z1427,Z5486,Z1427,Z1427⟩,⟨(R u126 Z2390 126),(R Z6292 u77 77),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3534,Z6900,Z3534,Z3534⟩⟩,⟨⟨(R Z701 u77 77),(R Z4987 u117 117),Z7770,(R Z701 u77 77)⟩,⟨(R u1 Z1668 1),Z5685,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2662 u116 116),(R Z6454 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3776,(R Z7031 u47 47),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4144 u84 84),(R Z7288 u116 116),(R u1 Z41 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5181 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u38 Z1873 38),Z6026,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6694 u116 116),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z319 71),Z4332,Z7489,(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2198,Z6176,Z2198,Z2198⟩,⟨Z3386,(R Z6839 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z576 76),(R Z4616 u107 107),(R Z7678 u104 104),(R u76 Z576 76)⟩,⟨(R u126 Z1530 126),Z5519,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2481,Z6328,Z2481,Z2481⟩,⟨Z3610,(R (R Z6927 u77 77) u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z7821 u116 116),(R u71 Z751 71)⟩,⟨Z1726,Z5772,Z1726,Z1726⟩,⟨(R Z2691 u56 56),Z6500,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3808,(R Z7064 u77 77),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4196,(R (R Z7329 u47 47) u77 77),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1028,Z5253,Z1028,Z1028⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),(R Z6062 u28 28),(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6733,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4388 u107 107),(R (R Z7529 u28 28) u116 116),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),(R (R Z5406 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,(R Z6214 u104 104),Z2254,Z2254⟩,⟨Z3447,Z6859,Z3447,Z3447⟩⟩,⟨⟨(R u76 Z592 76),(R Z4679 u117 117),(R Z7727 u47 47),(R u76 Z592 76)⟩,⟨(R u63 Z1566 63),Z5572,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2547 121),Z6366,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3675,(R Z6949 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z799,(R Z5095 u84 84),(R (R Z7844 u104 104) u116 116),Z799⟩,⟨Z1767,Z5821,Z1767,Z1767⟩,⟨(R u63 Z2842 63),(R Z6554 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3866,Z7114,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4056,Z7189,(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R Z5128 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,(R Z5968 u77 77),Z1822,Z1822⟩,⟨(R u121 Z2950 121),Z6614,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4267 u26 26) u90 90),(R (R Z7392 u47 47) u77 77),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5334 u26 26) u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2083,Z6104,Z2083,Z2083⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6781,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z436 u77 77),(R Z4478 u107 107),(R (R Z7594 u28 28) u47 47),(R Z436 u77 77)⟩,⟨Z1378,Z5438,Z1378,Z1378⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6260 u77 77),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3503,Z6888,Z3503,Z3503⟩⟩,⟨⟨Z657,(R (R Z4946 u26 26) u90 90),(R (R Z7754 u28 28) u104 104),Z657⟩,⟨Z1640,(R Z5663 u107 107),Z1640,Z1640⟩,⟨Z2632,(R Z6412 u28 28),Z2632,Z2632⟩,⟨Z3735,(R (R Z6998 u28 28) u47 47),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4108 u117 117),(R (R Z7254 u28 28) u47 47),(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5160 u84 84) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1838,Z6002,Z1838,Z1838⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6661 u47 47),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4296 u26 26) u90 90),(R Z7456 u104 104),(R Z296 u102 102)⟩,⟨Z1126,(R (R Z5357 u26 26) u90 90),Z1126,Z1126⟩,⟨(R Z2162 u46 46),Z6142,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3353,Z6812,Z3353,Z3353⟩⟩,⟨⟨(R Z515 u12 12),(R Z4576 u117 117),(R Z7633 u28 28),(R Z515 u12 12)⟩,⟨Z1447,(R Z5495 u117 117),Z1447,Z1447⟩,⟨Z2431,Z6300,Z2431,Z2431⟩,⟨Z3548,(R Z6912 u104 104),Z3548,Z3548⟩⟩,⟨⟨Z705,Z5000,(R Z7787 u104 104),Z705⟩,⟨(R u65 Z1692 65),Z5691,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2668,Z6464,Z2668,Z2668⟩,⟨Z3783,(R Z7048 u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4155 u84 84) u107 107),(R Z7295 u77 77),(R u65 Z62 65)⟩,⟨Z971,(R (R Z5193 u26 26) u90 90),Z971,Z971⟩,⟨Z1885,Z6032,Z1885,Z1885⟩,⟨(R u57 Z3034 57),(R Z6708 u47 47),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4342,(R Z7498 u47 47),(R u71 Z326 71)⟩,⟨Z1203,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1203,Z1203⟩,⟨(R Z2212 u47 47),Z6184,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3415,(R Z6844 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z580 76),Z4628,(R (R Z7692 u28 28) u104 104),(R u76 Z580 76)⟩,⟨(R u126 Z1542 126),Z5527,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6338 u47 47),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3616,Z6932,Z3616,Z3616⟩⟩,⟨⟨Z774,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R (R Z7825 u104 104) u116 116),Z774⟩,⟨Z1746,(R Z5790 u107 107),Z1746,Z1746⟩,⟨Z2738,(R Z6524 u47 47),Z2738,Z2738⟩,⟨Z3830,Z7070,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4203,(R Z7337 u77 77),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1047,(R (R Z5313 u26 26) u90 90),Z1047,Z1047⟩,⟨(R u7 Z1981 7),Z6074,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6743 u104 104),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4396,(R Z7554 u47 47),(R u71 Z361 71)⟩,⟨(R Z1282 u90 90),Z5418,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2279,(R Z6224 u47 47),Z2279,Z2279⟩,⟨Z3455,(R Z6864 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u76 Z596 76),Z4704,(R (R Z7736 u28 28) u104 104),(R u76 Z596 76)⟩,⟨Z1585,Z5593,Z1585,Z1585⟩,⟨(R Z2581 u54 54),Z6376,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3691,Z6959,Z3691,Z3691⟩⟩,⟨⟨(R u76 Z803 76),(R Z5102 u84 84),(R (R Z7852 u47 47) u116 116),(R u76 Z803 76)⟩,⟨Z1787,(R Z5833 u117 117),Z1787,Z1787⟩,⟨(R u120 Z2908 120),(R (R Z6564 u28 28) u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3875,(R Z7133 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4064,Z7203,(R u1 Z17 1)⟩,⟨Z859,(R Z5132 u84 84),Z859,Z859⟩,⟨Z1826,Z5976,Z1826,Z1826⟩,⟨(R u121 Z2954 121),(R Z6634 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4278 u26 26) u90 90) u107 107),Z7412,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1107,(R (R Z5342 u26 26) u90 90),Z1107,Z1107⟩,⟨(R u57 Z2099 57),Z6112,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3318,Z6793,Z3318,Z3318⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4492,(R Z7602 u47 47),(R (R Z461 u12 12) u26 26)⟩,⟨Z1386,Z5448,Z1386,Z1386⟩,⟨(R Z2344 u77 77),(R (R Z6274 u77 77) u104 104),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3517,Z6892,Z3517,Z3517⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4952,(R (R Z7759 u28 28) u104 104),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1654 u128 128),Z5670,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2652,(R Z6432 u104 104),Z2652,Z2652⟩,⟨Z3741,(R Z7017 u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4128 u26 26) u84 84) u90 90),(R Z7273 u104 104),(R u65 Z33 65)⟩,⟨Z926,(R Z5167 u84 84),Z926,Z926⟩,⟨Z1859,(R Z6010 u104 104),Z1859,Z1859⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6672,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4306 u26 26) u90 90),(R Z7472 u116 116),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2173,(R Z6150 u104 104),Z2173,Z2173⟩,⟨Z3372,Z6817,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z520 76),(R Z4594 u107 107),(R (R Z7647 u28 28) u104 104),(R u76 Z520 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5509,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2451 u127 127),(R Z6310 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3579,(R Z6919 u77 77),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z716 7),Z5034,(R (R Z7794 u47 47) u116 116),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R Z5703 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2675,(R Z6476 u104 104),Z2675,Z2675⟩,⟨Z3789,(R Z7055 u77 77),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4166 u84 84),(R Z7300 u77 77),(R u65 Z66 65)⟩,⟨Z977,(R (R (R Z5199 u26 26) u90 90) u107 107),Z977,Z977⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z6040 u77 77),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6718,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4356 u117 117),(R Z7510 u116 116),(R (R u71 Z333 71) u87 87)⟩,⟨(R u120 Z1223 120),(R (R (R Z5393 u26 26) u90 90) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2242,(R Z6194 u28 28),Z2242,Z2242⟩,⟨Z3425,Z6849,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z584 76),Z4650,(R Z7703 u116 116),(R u76 Z584 76)⟩,⟨Z1554,Z5544,Z1554,Z1554⟩,⟨(R (R Z2506 u104 104) u128 128),Z6348,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3620,Z6937,Z3620,Z3620⟩⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5083 u26 26) u84 84) u90 90),(R Z7831 u47 47),(R u76 Z785 76)⟩,⟨Z1758,(R (R Z5798 u107 107) u117 117),Z1758,Z1758⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6538 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3840,Z7075,Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z141,(R Z4240 u117 117),(R (R Z7354 u28 28) u77 77),Z141⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R (R Z5318 u26 26) u90 90) u107 107),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u7 Z1993 7),(R Z6081 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3197 126),Z6757,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4405 u117 117),(R Z7568 u28 28),(R u71 Z366 71)⟩,⟨Z1360,Z5423,Z1360,Z1360⟩,⟨(R u76 Z2283 76),(R Z6234 u77 77),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3470,Z6868,Z3470,Z3470⟩⟩,⟨⟨Z606,(R Z4909 u84 84),(R Z7740 u28 28),Z606⟩,⟨(R (R Z1603 u87 87) u127 127),Z5615,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2596,(R Z6384 u104 104),Z2596,Z2596⟩,⟨Z3708,(R Z6972 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z814 1),(R Z5108 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1794,(R Z5848 u117 117),Z1794,Z1794⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z6580,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,⟨Z3879,(R Z7158 u104 104),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4084,Z7232,(R u65 Z21 65)⟩,⟨Z887,(R (R Z5148 u84 84) u107 107),Z887,Z887⟩,⟨Z1830,Z5984,Z1830,Z1830⟩,⟨(R u121 Z2958 121),(R Z6644 u47 47),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z261,(R (R Z4283 u26 26) u90 90),(R Z7429 u104 104),Z261⟩,⟨Z1114,(R (R Z5346 u26 26) u90 90),Z1114,Z1114⟩,⟨(R u121 Z2126 121),Z6120,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3323,Z6798,Z3323,Z3323⟩⟩,⟨⟨Z473,(R Z4554 u107 107),(R Z7616 u116 116),Z473⟩,⟨Z1391,Z5467,Z1391,Z1391⟩,⟨(R u126 Z2377 126),(R (R Z6281 u47 47) u77 77),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3524,(R Z6896 u104 104),Z3524,Z3524⟩⟩,⟨⟨Z695,Z4960,(R (R Z7764 u28 28) u116 116),Z695⟩,⟨(R Z1658 u128 128),(R (R Z5676 u107 107) u117 117),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2658,(R Z6440 u47 47),Z2658,Z2658⟩,⟨Z3760,(R Z7025 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4133 u84 84),(R Z7281 u116 116),(R u1 Z37 1)⟩,⟨Z942,(R (R Z5174 u84 84) u117 117),Z942,Z942⟩,⟨(R Z1868 u116 116),(R Z6018 u47 47),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z3020 57),(R (R Z6682 u104 104) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4316,(R (R Z7481 u104 104) u116 116),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R (R Z5377 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2185,Z6168,Z2185,Z2185⟩,⟨Z3378,Z6822,Z3378,Z3378⟩⟩,⟨⟨(R Z545 u107 107),(R Z4602 u107 107),(R Z7657 u47 47),(R Z545 u107 107)⟩,⟨(R Z1496 u77 77),Z5514,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2472,Z6318,Z2472,Z2472⟩,⟨Z3594,(R Z6923 u77 77),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5057 u26 26) u84 84) u90 90),(R Z7801 u116 116),(R u71 Z739 71)⟩,⟨Z1712,(R Z5756 u107 107),Z1712,Z1712⟩,⟨Z2682,(R Z6486 u116 116),Z2682,Z2682⟩,⟨Z3801,(R Z7060 u77 77),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4176 u84 84) u117 117),(R Z7308 u77 77),(R u65 Z70 65)⟩,⟨Z986,(R (R Z5203 u26 26) u90 90),Z986,Z986⟩,⟨(R u38 Z1925 38),Z6050,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6724,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4375,(R Z7523 u28 28),(R u7 Z337 7)⟩,⟨Z1235,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1235,Z1235⟩,⟨Z2247,Z6202,Z2247,Z2247⟩,⟨Z3441,(R Z6854 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z588 76),(R Z4660 u117 117),(R Z7723 u104 104),(R u76 Z588 76)⟩,⟨(R u63 Z1560 63),Z5561,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2518 57),Z6356,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3647,(R Z6941 u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u76 Z795 76),(R Z5089 u84 84),(R Z7838 u116 116),(R u76 Z795 76)⟩,⟨Z1762,(R Z5805 u107 107),Z1762,Z1762⟩,⟨Z2825,(R Z6548 u28 28),Z2825,Z2825⟩,⟨Z3860,Z7096,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4256 u26 26) u90 90),(R (R (R Z7359 u28 28) u47 47) u77 77),Z164⟩,⟨Z1076,(R (R Z5322 u26 26) u90 90),Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z6088,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3205 126),(R Z6762 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4432,(R Z7576 u116 116),(R u1 Z389 1)⟩,⟨Z1368,(R Z5427 u117 117),Z1368,Z1368⟩,⟨(R u76 Z2287 76),(R Z6242 u77 77),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3488,(R (R Z6876 u104 104) u116 116),Z3488,Z3488⟩⟩,⟨⟨Z618,(R (R Z4921 u26 26) u90 90),(R Z7744 u28 28),Z618⟩,⟨Z1614,(R Z5623 u107 107),Z1614,Z1614⟩,⟨(R Z2610 u116 116),(R Z6394 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3716,(R Z6982 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u1 Z827 1),(R Z5113 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1814,(R Z5942 u47 47),Z1814,Z1814⟩,⟨(R u57 Z2936 57),(R Z6592 u47 47),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3883,(R Z7167 u47 47),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3914,(R Z7179 u77 77),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R Z5122 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,Z5962,Z1819,Z1819⟩,⟨(R u57 Z2946 57),Z6604,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4263 u26 26) u90 90),(R (R Z7381 u77 77) u116 116),(R u76 Z185 76)⟩,⟨(R Z1097 u30 30),(R (R (R Z5331 u26 26) u90 90) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u38 Z2031 38),(R Z6096 u116 116),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6773 u77 77),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4452,(R Z7591 u28 28),(R u65 Z422 65)⟩,⟨Z1375,Z5435,Z1375,Z1375⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R Z6254 u28 28) u77 77),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3498,(R Z6885 u77 77),Z3498,Z3498⟩⟩,⟨⟨Z652,(R (R (R Z4943 u26 26) u90 90) u107 107),(R (R Z7751 u28 28) u47 47),Z652⟩,⟨Z1635,Z5636,Z1635,Z1635⟩,⟨Z2619,Z6408,Z2619,Z2619⟩,⟨Z3727,(R Z6995 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4100,(R Z7248 u28 28),(R u65 Z26 65)⟩,⟨(R Z913 u84 84),(R (R Z5157 u84 84) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1835,Z5996,Z1835,Z1835⟩,⟨(R u121 Z2963 121),(R Z6656 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z290,(R (R Z4292 u26 26) u90 90),(R Z7446 u28 28),Z290⟩,⟨Z1123,(R (R (R Z5354 u26 26) u90 90) u107 107),Z1123,Z1123⟩,⟨(R Z2157 u46 46),Z6134,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3341,(R Z6808 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z491 u90 90),Z4564,(R Z7628 u116 116),(R Z491 u90 90)⟩,⟨(R u76 Z1430 76),Z5488,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2393 126),Z6294,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3545,(R Z6901 u77 77),Z3545,Z3545⟩⟩,⟨⟨(R Z702 u77 77),Z4989,(R Z7777 u104 104),(R Z702 u77 77)⟩,⟨(R u1 Z1669 1),Z5687,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2663 u116 116),(R Z6456 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3778,(R Z7032 u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4150 u84 84),(R (R Z7290 u47 47) u116 116),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),(R (R Z5183 u84 84) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1874 38),Z6028,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6696 u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4334 u107 107),Z7490,(R u71 Z320 71)⟩,⟨Z1182,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1182,Z1182⟩,⟨Z2204,Z6178,Z2204,Z2204⟩,⟨Z3388,(R Z6840 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z577 76),Z4623,(R (R Z7679 u47 47) u104 104),(R u76 Z577 76)⟩,⟨(R u126 Z1535 126),(R Z5523 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2484,(R Z6330 u104 104),Z2484,Z2484⟩,⟨Z3613,(R Z6928 u77 77),Z3613,Z3613⟩⟩,⟨⟨(R Z754 u77 77),(R (R (R Z5075 u26 26) u84 84) u90 90),Z7822,(R Z754 u77 77)⟩,⟨(R u38 Z1729 38),Z5774,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2731,Z6508,Z2731,Z2731⟩,⟨Z3823,(R (R Z7066 u77 77) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4197,(R Z7332 u77 77),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,Z5275,Z1032,Z1032⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),(R Z6064 u28 28),(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6735,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4390,Z7542,(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2256,(R Z6216 u104 104),Z2256,Z2256⟩,⟨Z3451,(R Z6860 u47 47),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z593 76),(R Z4680 u117 117),(R Z7733 u28 28),(R u76 Z593 76)⟩,⟨Z1574,Z5588,Z1574,Z1574⟩,⟨(R u121 Z2548 121),Z6368,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3677,Z6950,Z3677,Z3677⟩⟩,⟨⟨Z800,(R Z5096 u84 84),(R (R (R Z7846 u47 47) u104 104) u116 116),Z800⟩,⟨Z1768,Z5826,Z1768,Z1768⟩,⟨(R Z2848 u56 56),(R (R Z6558 u28 28) u47 47),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3868,(R Z7126 u116 116),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4058 u26 26) u90 90),Z7193,(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R (R Z5129 u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1823,Z5970,Z1823,Z1823⟩,⟨(R u121 Z2951 121),(R Z6620 u47 47),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4274 u26 26) u90 90),(R (R Z7393 u77 77) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R (R (R Z5336 u26 26) u90 90) u117 117),Z1103,Z1103⟩,⟨(R u57 Z2086 57),(R Z6106 u77 77),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z6782,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z440,Z4483,(R (R Z7595 u28 28) u116 116),Z440⟩,⟨Z1379,(R Z5439 u117 117),Z1379,Z1379⟩,⟨Z2323,(R Z6262 u77 77),Z2323,Z2323⟩,⟨Z3505,Z6889,Z3505,Z3505⟩⟩,⟨⟨Z663,(R (R Z4947 u26 26) u90 90),(R Z7755 u28 28),Z663⟩,⟨Z1643,Z5665,Z1643,Z1643⟩,⟨Z2635,Z6416,Z2635,Z2635⟩,⟨Z3737,(R (R Z6999 u28 28) u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4116,(R (R Z7255 u28 28) u116 116),(R u65 Z30 65)⟩,⟨Z917,(R (R (R Z5161 u84 84) u107 107) u117 117),Z917,Z917⟩,⟨Z1846,Z6004,Z1846,Z1846⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6664 u47 47),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z297 u102 102),(R (R (R Z4298 u26 26) u90 90) u117 117),(R Z7458 u47 47),(R Z297 u102 102)⟩,⟨Z1127,(R (R Z5358 u26 26) u90 90),Z1127,Z1127⟩,⟨Z2164,Z6144,Z2164,Z2164⟩,⟨Z3355,(R Z6813 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R Z517 u12 12),Z4582,Z7634,(R Z517 u12 12)⟩,⟨Z1461,Z5497,Z1461,Z1461⟩,⟨(R (R Z2448 u107 107) u127 127),Z6302,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3550,(R Z6915 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z707 7),Z5019,(R (R Z7788 u47 47) u104 104),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z5693,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2669,Z6466,Z2669,Z2669⟩,⟨Z3784,(R Z7050 u47 47),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4160 u84 84),(R (R Z7297 u28 28) u77 77),(R u65 Z63 65)⟩,⟨Z973,(R (R Z5195 u26 26) u90 90),Z973,Z973⟩,⟨Z1888,Z6034,Z1888,Z1888⟩,⟨(R u121 Z3046 121),Z6713,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4344,Z7501,(R u71 Z327 71)⟩,⟨(R Z1205 u56 56),(R (R Z5390 u26 26) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2213,Z6186,Z2213,Z2213⟩,⟨Z3418,(R (R Z6845 u28 28) u47 47),Z3418,Z3418⟩⟩,⟨⟨(R u76 Z581 76),(R Z4635 u117 117),(R (R Z7694 u28 28) u47 47),(R u76 Z581 76)⟩,⟨(R u126 Z1546 126),(R Z5528 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2503 u128 128),(R Z6340 u47 47),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3617,Z6933,Z3617,Z3617⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5080 u26 26) u84 84) u90 90),(R Z7827 u47 47),(R Z779 u12 12)⟩,⟨Z1752,(R Z5794 u107 107),Z1752,Z1752⟩,⟨(R (R Z2740 u54 54) u61 61),Z6532,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3833,(R Z7072 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4219 u107 107),(R (R Z7341 u77 77) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,(R (R Z5314 u26 26) u90 90),Z1049,Z1049⟩,⟨(R u7 Z1984 7),Z6076,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6745 u47 47),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4397,(R (R Z7559 u104 104) u116 116),(R u71 Z362 71)⟩,⟨Z1341,Z5419,Z1341,Z1341⟩,⟨Z2280,(R Z6226 u116 116),Z2280,Z2280⟩,⟨Z3456,Z6865,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z597 76),(R Z4716 u117 117),(R Z7737 u28 28),(R u76 Z597 76)⟩,⟨Z1591,Z5596,Z1591,Z1591⟩,⟨(R Z2582 u54 54),Z6378,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3694,Z6960,Z3694,Z3694⟩⟩,⟨⟨Z804,(R Z5103 u84 84),Z804,Z804⟩,⟨Z1788,Z5838,Z1788,Z1788⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z6572,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,⟨Z3876,(R Z7153 u104 104),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4068,(R Z7217 u28 28),(R u1 Z18 1)⟩,⟨Z864,(R Z5133 u84 84),Z864,Z864⟩,⟨Z1827,Z5978,Z1827,Z1827⟩,⟨(R u121 Z2955 121),(R Z6636 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4279 u26 26) u90 90) u107 107),(R Z7413 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R (R (R Z5343 u26 26) u90 90) u107 107),Z1108,Z1108⟩,⟨(R u121 Z2115 121),Z6114,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3319,Z6794,Z3319,Z3319⟩⟩,⟨⟨(R Z462 u12 12),Z4494,Z7612,(R Z462 u12 12)⟩,⟨Z1388,Z5452,Z1388,Z1388⟩,⟨(R Z2345 u77 77),(R (R Z6276 u77 77) u104 104),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3519,Z6893,Z3519,Z3519⟩⟩,⟨⟨Z689,Z4953,(R (R (R Z7760 u28 28) u47 47) u104 104),Z689⟩,⟨(R Z1655 u128 128),(R Z5673 u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2655,Z6434,Z2655,Z2655⟩,⟨Z3756,(R Z7020 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4130 u84 84),(R Z7275 u47 47),(R u65 Z34 65)⟩,⟨Z938,(R Z5170 u84 84),Z938,Z938⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6012 u104 104),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6674 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4307 u26 26) u90 90),(R Z7474 u104 104),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),(R (R Z5374 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2177,Z6154,Z2177,Z2177⟩,⟨Z3373,Z6818,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z522 76),(R Z4596 u107 107),(R (R Z7649 u28 28) u47 47),(R u76 Z522 76)⟩,⟨Z1475,Z5511,Z1475,Z1475⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6312 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3589,(R Z6920 u77 77),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z719 7),Z5036,Z7797,(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R Z5753 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2676,Z6478,Z2676,Z2676⟩,⟨Z3793,(R Z7056 u77 77),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4168 u84 84),(R Z7301 u77 77),(R u65 Z67 65)⟩,⟨Z980,(R (R Z5200 u26 26) u90 90),Z980,Z980⟩,⟨(R (R Z1921 u102 102) u117 117),Z6042,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z3071,Z6719,Z3071,Z3071⟩⟩,⟨⟨Z334,Z4364,(R Z7512 u28 28),Z334⟩,⟨(R u120 Z1224 120),(R (R Z5395 u26 26) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2243,(R Z6196 u28 28),Z2243,Z2243⟩,⟨Z3427,Z6850,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z585 76),Z4654,(R Z7713 u104 104),(R u76 Z585 76)⟩,⟨Z1555,Z5549,Z1555,Z1555⟩,⟨Z2507,Z6350,Z2507,Z2507⟩,⟨Z3642,Z6938,Z3642,Z3642⟩⟩,⟨⟨Z788,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R (R Z7834 u47 47) u104 104),Z788⟩,⟨(R Z1759 u102 102),(R Z5800 u107 107),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6542 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3854,Z7076,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z160,Z4248,(R (R Z7356 u28 28) u77 77),Z160⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R Z5319 u26 26) u90 90),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u7 Z1996 7),(R Z6082 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3198 126),Z6758,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4408 u117 117),Z7569,(R u71 Z368 71)⟩,⟨(R Z1362 u28 28),Z5424,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u76 Z2284 76),(R Z6236 u77 77),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3471,(R Z6871 u47 47),Z3471,Z3471⟩⟩,⟨⟨Z609,(R (R Z4912 u84 84) u107 107),(R Z7741 u28 28),Z609⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5617 u107 107),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2605,Z6386,Z2605,Z2605⟩,⟨Z3710,Z6973,Z3710,Z3710⟩⟩,⟨⟨(R u1 Z817 1),(R Z5109 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1797,Z5855,Z1797,Z1797⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z6584 u104 104),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,⟨Z3880,(R Z7161 u116 116),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4087 u107 107),(R Z7233 u104 104),(R u65 Z22 65)⟩,⟨Z897,(R Z5150 u84 84),Z897,Z897⟩,⟨Z1831,Z5988,Z1831,Z1831⟩,⟨(R u121 Z2959 121),(R Z6646 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u38 Z265 38),(R (R Z4284 u26 26) u90 90),Z7437,(R u38 Z265 38)⟩,⟨Z1115,(R (R Z5347 u26 26) u90 90),Z1115,Z1115⟩,⟨(R u121 Z2128 121),Z6122,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3324,Z6799,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z477 76),(R Z4555 u107 107),(R Z7621 u116 116),(R u76 Z477 76)⟩,⟨Z1392,Z5471,Z1392,Z1392⟩,⟨(R u126 Z2380 126),(R (R Z6284 u47 47) u77 77),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3525,Z6897,Z3525,Z3525⟩⟩,⟨⟨Z696,Z4969,(R (R (R Z7766 u28 28) u47 47) u116 116),Z696⟩,⟨Z1659,(R Z5678 u107 107),Z1659,Z1659⟩,⟨Z2659,(R Z6444 u116 116),Z2659,Z2659⟩,⟨Z3762,(R Z7027 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4135 u84 84),(R Z7283 u104 104),(R u1 Z38 1)⟩,⟨Z943,(R Z5176 u84 84),Z943,Z943⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6020 u47 47),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u57 Z3021 57),(R (R Z6684 u104 104) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4319,(R Z7483 u47 47),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2186,(R Z6170 u77 77),Z2186,Z2186⟩,⟨Z3382,Z6823,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4607 u107 107) u117 117),Z7659,(R u76 Z573 76)⟩,⟨(R Z1497 u77 77),Z5515,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6322,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3595,(R Z6924 u77 77),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z740 71),(R Z5060 u84 84),(R Z7808 u104 104),(R u71 Z740 71)⟩,⟨(R u38 Z1713 38),(R Z5759 u107 107),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2686,(R Z6488 u116 116),Z2686,Z2686⟩,⟨Z3803,(R Z7061 u77 77),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4184 u84 84),(R Z7309 u77 77),(R u65 Z71 65)⟩,⟨Z989,(R (R (R Z5204 u26 26) u90 90) u117 117),Z989,Z989⟩,⟨(R u38 Z1928 38),Z6052,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6728 u47 47),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4376,(R Z7524 u28 28),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),(R (R Z5401 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,Z6206,Z2248,Z2248⟩,⟨Z3443,Z6855,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z589 76),Z4666,(R (R Z7724 u47 47) u104 104),(R u76 Z589 76)⟩,⟨(R u63 Z1563 63),(R Z5562 u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 Z2535 121),Z6360,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3649,Z6942,Z3649,Z3649⟩⟩,⟨⟨(R u76 Z796 76),(R Z5090 u84 84),(R (R Z7840 u47 47) u116 116),(R u76 Z796 76)⟩,⟨(R Z1763 u102 102),(R Z5809 u107 107),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u63 Z2836 63),(R (R Z6549 u28 28) u104 104),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3861,(R Z7097 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4258 u26 26) u90 90),(R (R (R Z7360 u28 28) u77 77) u116 116),(R Z165 u12 12)⟩,⟨Z1077,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1077,Z1077⟩,⟨(R u71 Z2021 71),(R Z6089 u47 47),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3206 126),(R Z6764 u77 77),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4435 u107 107),(R Z7578 u28 28),(R u1 Z392 1)⟩,⟨Z1369,Z5429,Z1369,Z1369⟩,⟨(R u76 Z2288 76),(R Z6244 u77 77),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3489,(R Z6878 u47 47),Z3489,Z3489⟩⟩,⟨⟨Z620,(R (R Z4937 u26 26) u90 90),(R (R Z7745 u28 28) u47 47),Z620⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5626,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2611,(R Z6396 u116 116),Z2611,Z2611⟩,⟨Z3718,Z6983,Z3718,Z3718⟩⟩,⟨⟨(R u1 Z828 1),(R Z5115 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1815 u107 107),Z5950,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2939 57),(R Z6594 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3884,(R Z7168 u116 116),Z3884,Z3884⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36263 ok36263)
