import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s29223 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105563585773596) (lf 90117) (lf 90117)) (node (lf 94569476931722) (lf 1035922479141011500) (lf 94569476931722) (lf 94569476931722)) (node (lf 121510330785941) (lf 134702523695130) (lf 121510330785941) (lf 121510330785941)) (node (lf 3318163) (lf 7453250302382673575962) (lf 3318163) (lf 3318163))) (node (node (lf 24740957921293) (lf 139651399532616) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686289) (lf 105560230510656) (lf 11879686289) (lf 11879686289)) (node (lf 69825498701903) (lf 1103492971191943216) (lf 69825498701903) (lf 69825498701903)) (node (lf 3391797) (lf 7453277330577507614758) (lf 3391797) (lf 3391797))) (node (node (lf 116558702747794) (lf 864776896402423836) (lf 116558702747794) (lf 116558702747794)) (node (lf 140200551833775) (lf 1117015860944044118) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892519) (lf 7969741112153366380552) (lf 1892519) (lf 1892519)) (node (lf 3309935) (lf 972881979022901310) (lf 3309935) (lf 3309935))) (node (node (lf 53330676293661) (lf 1008916274136809512) (lf 53330676293661) (lf 53330676293661)) (node (lf 1646729) (lf 1103492968507588616) (lf 1646729) (lf 1646729)) (node (lf 9224480056518695862450) (lf 909804095912099852) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1008892084880637963))) (node (node (node (lf 1335443) (lf 704552) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 9371972904725949218860) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426882133) (lf 138002265882656) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162383) (lf 999889283538255904) (lf 3162383) (lf 3162383))) (node (node (lf 81605370723245044590002182) (lf 15033172058) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107957927) (lf 9372062987713613070400) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843297) (lf 138004682702958) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 7969903258232626429990) (lf 3350935) (lf 3350935))) (node (node (lf 50029725442067) (lf 1008892084881113116) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115624304824) (lf 125351439925338) (lf 106115624304824) (lf 106115624304824)) (node (lf 58830516477995) (lf 8191264170624869285896) (lf 58830516477995) (lf 58830516477995)) (lf 3219847)) (node (node (lf 15235080355) (lf 136347495612456) (lf 15235080355) (lf 15235080355)) (node (lf 6241787979) (lf 1130500272888872972) (lf 6241787979) (lf 6241787979)) (node (lf 16712130791) (lf 7231862348601457147924) (lf 16712130791) (lf 16712130791)) (lf 954857684640038923))) (node (node (node (lf 11074084997) (lf 11543593004) (lf 11074084997) (lf 11074084997)) (node (lf 3288719403) (lf 9150485880549023481910) (lf 3288719403) (lf 3288719403)) (node (lf 136354476007624) (lf 1130507971080994852) (lf 136354476007624) (lf 136354476007624)) (node (lf 3244315) (lf 999910174259494944) (lf 3244315) (lf 3244315))) (node (node (lf 5435957261) (lf 136354877866086) (lf 5435957261) (lf 5435957261)) (node (lf 136902151184567) (lf 9371954905720602493000) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101313240) (lf 138004682096720) (lf 15101313240) (lf 15101313240)) (node (lf 3391829) (lf 8781623050071129653290) (lf 3391829) (lf 3391829))) (node (node (lf 51129505521677) (lf 9371972895929856196636) (lf 51129505521677) (lf 51129505521677)) (node (lf 46734143692867) (lf 1117015860944126048) (lf 46734143692867) (lf 46734143692867)) (node (lf 69826438324327) (lf 6493947545257412608012) (lf 69826438324327) (lf 69826438324327)) (lf 327691)) (node (node (lf 125355399856260) (lf 1144040757645852712) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449862223) (lf 1130496974890811412) (lf 7449862223) (lf 7449862223)) (node (lf 2056429) (lf 882786896194338836) (lf 2056429) (lf 2056429)) (lf 105558888153099))) (node (node (node (lf 9740205152083120300038) (lf 12885606464) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16040452267) (lf 9371954895824997842998) (lf 16040452267) (lf 16040452267)) (node (lf 6241869853) (lf 1130514568285077542) (lf 6241869853) (lf 6241869853)) (node (lf 3408169) (lf 1071957877390688292) (lf 3408169) (lf 3408169))) (node (node (lf 10134659219) (lf 7379472334386467536924) (lf 10134659219) (lf 10134659219)) (node (lf 4362592311) (lf 8486511196778003169364) (lf 4362592311) (lf 4362592311)) (node (lf 15369789637) (lf 5682272789415183171592) (lf 15369789637) (lf 15369789637)) (node (lf 3490145) (lf 909834889216999492) (lf 3490145) (lf 3490145))) (node (node (lf 2214846487) (lf 900819985864507432) (lf 2214846487) (lf 2214846487)) (node (lf 13826064578) (lf 134699301470216) (lf 13826064578) (lf 13826064578)) (node (lf 203417570787410) (lf 7453232280287582666764) (lf 203417570787410) (lf 203417570787410)) (lf 15436177510)) (node (node (lf 26940786663461) (lf 7822320301741961707564) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107619411) (lf 1130496975025029142) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563509310) (lf 7453340372176197894166) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 125351037190155)))) (node (node (node (node (lf 286727) (lf 10469720092) (lf 286727) (lf 286727)) (node (lf 26941055131661) (lf 1026915279752085548) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330671253) (lf 137999044706330) (lf 121510330671253) (lf 121510330671253)) (node (lf 3383707) (lf 972878684917268506) (lf 3383707) (lf 3383707))) (node (node (lf 95118293049477) (lf 125358553464916) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388627) (lf 1026926274868363328) (lf 12282388627) (lf 12282388627)) (node (lf 69825364418639) (lf 1130525564072607792) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522869) (lf 909828290939273254) (lf 3522869) (lf 3522869))) (node (node (lf 1237015) (lf 900805693153017884) (lf 1237015) (lf 1237015)) (node (lf 1144019871287656606) (lf 1117018059967332438) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15504023753) (lf 7453277314084833198088) (lf 15504023753) (lf 15504023753)) (lf 3424627)) (node (node (lf 10625756967207516225552) (lf 116554004594728) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14564270217) (lf 1103500665089097736) (lf 14564270217) (lf 14564270217)) (node (lf 2023543) (lf 6051225691885624573972) (lf 2023543) (lf 2023543)) (lf 1144000076588236828))) (node (node (node (lf 1089541) (lf 15435874344) (lf 1089541) (lf 1089541)) (node (lf 103915728511141) (lf 1116987273641803820) (lf 103915728511141) (lf 103915728511141)) (node (lf 53332287332425) (lf 138003205521440) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293455) (lf 91264834125856) (lf 3293455) (lf 3293455))) (node (node (lf 1695889) (lf 16643981402) (lf 1695889) (lf 1695889)) (node (lf 101717107859607) (lf 109957203279944) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690018337) (lf 1130525565012131902) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522881) (lf 8191327237512327004198) (lf 3522881) (lf 3522881))) (node (node (lf 85232590831888008332066826) (lf 1116978477548617756) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 1117019159478976602) (lf 1597507) (lf 1597507)) (node (lf 13355938164155175485482) (lf 6051198665889813790732) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3441021)) (node (node (lf 2751766563) (lf 126450683035688) (lf 2751766563) (lf 2751766563)) (node (lf 5033730061) (lf 1103489670241091596) (lf 5033730061) (lf 5033730061)) (node (lf 2039929) (lf 7453232284685629177876) (lf 2039929) (lf 2039929)) (lf 1026915279751708683))) (node (node (node (lf 13221601413) (lf 109963377180726) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 8412670160794827784246) (lf 3154468903) (lf 3154468903)) (node (lf 52232909905995) (lf 137999715794980) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178785) (lf 7969741127546529169444) (lf 3178785) (lf 3178785))) (node (node (lf 3288604689) (lf 139654620758136) (lf 3288604689) (lf 3288604689)) (node (lf 16644513974) (lf 116554273046612) (lf 16644513974) (lf 16644513974)) (node (lf 7181475939) (lf 5460866824533992112136) (lf 7181475939) (lf 7181475939)) (node (lf 3539285) (lf 7453340386469849055280) (lf 3539285) (lf 3539285))) (node (node (lf 103914386186381) (lf 819749693805658152) (lf 103914386186381) (lf 103914386186381)) (node (lf 6778691653) (lf 1144039658134257764) (lf 6778691653) (lf 6778691653)) (node (lf 17114718439) (lf 738667307118886924) (lf 17114718439) (lf 17114718439)) (lf 12214951990)) (node (node (lf 30239724216359) (lf 7379517379178834346028) (lf 30239724216359) (lf 30239724216359)) (node (lf 1827023) (lf 1130507970007253012) (lf 1827023) (lf 1827023)) (node (lf 2007261) (lf 6125012669280108625942) (lf 2007261) (lf 2007261)) (lf 1144019866924613643))) (node (node (node (lf 13422952585) (lf 126456722931776) (lf 13422952585) (lf 13422952585)) (node (lf 1450033) (lf 1116992771199942710) (lf 1450033) (lf 1450033)) (node (lf 761941) (lf 1130534359494672422) (lf 761941) (lf 761941)) (node (lf 3244331) (lf 7969876235535350530084) (lf 3244331) (lf 3244331))) (node (node (lf 10403111059) (lf 8264916049926136627228) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956087) (lf 1026937270387376212) (lf 69823350956087) (lf 69823350956087)) (node (lf 9003074083391570215076) (lf 738665108095631368) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457381) (lf 1071964475802632260) (lf 3457381) (lf 3457381))) (node (node (lf 4228112411) (lf 1026920777309929512) (lf 4228112411) (lf 4228112411)) (node (lf 15436726466) (lf 1103473177297993736) (lf 15436726466) (lf 15436726466)) (node (lf 2007251) (lf 765688907835981836) (lf 2007251) (lf 2007251)) (lf 17046683659)) (node (node (lf 1333091880732508196) (lf 8486403088396713525292) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14295916691) (lf 1130507970141470742) (lf 14295916691) (lf 14295916691)) (node (lf 1148555360443678942) (lf 747682203089240090) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 136348770959450)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469851164) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 1144008871808548908) (lf 59926403964941) (lf 59926403964941)) (node (lf 9003002017000365523092) (lf 137999715434528) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260681) (lf 7453367395972985421850) (lf 3260681) (lf 3260681))) (node (node (lf 774704907479523466) (lf 139652204838996) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 20669825044) (lf 8412724209487914467392) (lf 20669825044) (lf 20669825044)) (node (lf 140202833862863) (lf 134703329247300) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522871) (lf 1071957877524906022) (lf 3522871) (lf 3522871))) (node (node (lf 84023517546408279781031942) (lf 9150485866255372320796) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356162593) (lf 1144040757645852758) (lf 35738356162593) (lf 35738356162593)) (node (lf 2040037) (lf 909828288926007304) (lf 2040037) (lf 2040037)) (lf 3375481)) (node (node (lf 2886000675) (lf 1035944469373550632) (lf 2886000675) (lf 2886000675)) (node (lf 7181262915) (lf 1130484879725854732) (lf 7181262915) (lf 7181262915)) (node (lf 8121147447) (lf 7453178241490100633620) (lf 8121147447) (lf 8121147447)) (lf 105557411561483))) (node (node (node (lf 4630585349) (lf 100067101294636) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 864791191127326774) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709622493385) (lf 1103473179177041956) (lf 123709622493385) (lf 123709622493385)) (node (lf 3277077) (lf 111063023042592) (lf 3277077) (lf 3277077))) (node (node (lf 1433759) (lf 15033253984) (lf 1433759) (lf 1433759)) (node (lf 105015642742935) (lf 1144024264971305032) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287299617) (lf 1103500669115629636) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195211) (lf 972878685991010346) (lf 3195211) (lf 3195211))) (node (node (lf 85772310036618) (lf 85769021243420) (lf 85772310036618) (lf 85772310036618)) (node (lf 6644392003) (lf 1144050653250650202) (lf 6644392003) (lf 6644392003)) (node (lf 7315742765) (lf 7231790286609372577804) (lf 7315742765) (lf 7315742765)) (lf 3359103)) (node (node (lf 6778331173) (lf 1026943867054456872) (lf 6778331173) (lf 6778331173)) (node (lf 12249124504285802479684) (lf 1130525561656688652) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 25233924184) (lf 7969786154746709934100) (lf 25233924184) (lf 25233924184)) (lf 1144008871808172043))) (node (node (node (lf 7231862348606289805445) (lf 123157516910646) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449468967) (lf 1008906378532274230) (lf 7449468967) (lf 7449468967)) (node (lf 12765570287955625000986) (lf 1130496976098770982) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3293473) (lf 7453277329477995986980) (lf 3293473) (lf 3293473))) (node (node (lf 11879456909) (lf 954848888546983964) (lf 11879456909) (lf 11879456909)) (node (lf 21072691242) (lf 1117009263874195540) (lf 21072691242) (lf 21072691242)) (node (lf 15369789635) (lf 630578719991365640) (lf 15369789635) (lf 15369789635)) (node (lf 3440987) (lf 7969903263730184568880) (lf 3440987) (lf 3440987))) (node (node (lf 846763051944411276) (lf 94563771711528) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125908377182341) (lf 1144050653250650218) (lf 125908377182341) (lf 125908377182341)) (node (lf 1144045712428351662) (lf 909804095509102604) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 704523)) (node (node (lf 88859811120682653817520134) (lf 9371765739143089799212) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6510223439) (lf 1103500665894404116) (lf 6510223439) (lf 6510223439)) (node (lf 1810621) (lf 8191093041535610290198) (lf 1810621) (lf 1810621)) (lf 1144030862041055243))) (node (node (node (lf 221195) (lf 116561655005256) (lf 221195) (lf 221195)) (node (lf 11215841098488869093392) (lf 900825485704495168) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101304989) (lf 1130511270018580522) (lf 15101304989) (lf 15101304989)) (node (lf 3457325) (lf 8781559996377811468324) (lf 3457325) (lf 3457325))) (node (node (lf 7748434236364146507923) (lf 7822239228152575868956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523341871) (lf 1117009263874359380) (lf 8523341871) (lf 8523341871)) (node (lf 1612353545167495266) (lf 828752500516749320) (lf 1612353545167495266) (lf 1612353545167495266)) (node (lf 3424615) (lf 1071967774337515594) (lf 3424615) (lf 3424615))) (node (node (lf 6375858207) (lf 105558888153128) (lf 6375858207) (lf 6375858207)) (node (lf 48933166948361) (lf 1103478674856214536) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023635) (lf 882806691430170636) (lf 2023635) (lf 2023635)) (lf 864776894657298443)) (node (node (lf 58827026571307) (lf 954857684774584364) (lf 58827026571307) (lf 58827026571307)) (node (lf 51132995625029) (lf 1130525562327777302) (lf 51132995625029) (lf 51132995625029)) (node (lf 3162371) (lf 972862187813208090) (lf 3162371) (lf 3162371)) (lf 1144037459983581280)))) (node (node (node (node (lf 1597573) (lf 12214255656) (lf 1597573) (lf 1597573)) (node (lf 11068532859376786292772) (lf 9150593961442522431532) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12618104422856315822162) (lf 16443179040) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3195149) (lf 747687700647411744) (lf 3195149) (lf 3195149))) (node (node (lf 253963) (lf 15435874390) (lf 253963) (lf 253963)) (node (lf 65424633159703) (lf 9371972915721065496640) (lf 65424633159703) (lf 65424633159703)) (node (lf 139653010940062) (lf 16845832272) (lf 139653010940062) (lf 139653010940062)) (node (lf 3473723) (lf 7453367402570055188518) (lf 3473723) (lf 3473723))) (node (node (lf 12215107735) (lf 8486457122796149047324) (lf 12215107735) (lf 12215107735)) (node (lf 106115691421873) (lf 123152416637018) (lf 106115691421873) (lf 106115691421873)) (node (lf 136354878750920) (lf 7969849198544423469064) (lf 136354878750920) (lf 136354878750920)) (lf 3473785)) (node (node (lf 12013838499) (lf 6040502312) (lf 12013838499) (lf 12013838499)) (node (lf 13826089098) (lf 1103472078054785036) (lf 13826089098) (lf 13826089098)) (node (lf 7986798679) (lf 765693303332274196) (lf 7986798679) (lf 7986798679)) (lf 9329000488))) (node (node (node (lf 2483200005) (lf 11543429164) (lf 2483200005) (lf 2483200005)) (node (lf 8707709976289488486540) (lf 900819986804178998) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1117015867454554312) (lf 1130500274499485732) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3277079) (lf 909834881834975264) (lf 3277079) (lf 3277079))) (node (node (lf 1187857) (lf 15301689444) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 1117002666804461640) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12986944727638820388896) (lf 134704670638160) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3178833) (lf 7969903260431649685546) (lf 3178833) (lf 3178833))) (node (node (lf 18143888236557) (lf 1008892085552283676) (lf 18143888236557) (lf 18143888236557)) (node (lf 1728707) (lf 9371972933313251541088) (lf 1728707) (lf 1728707)) (node (lf 1941733) (lf 7453160222693544607756) (lf 1941733) (lf 1941733)) (lf 3506559)) (node (node (lf 125905692565637) (lf 125351439925288) (lf 125905692565637) (lf 125905692565637)) (node (lf 6376005711) (lf 134700106776596) (lf 6376005711) (lf 6376005711)) (node (lf 1121531563521802424) (lf 972878684514615316) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 100064886964278))) (node (node (node (lf 1122313) (lf 136351656640566) (lf 1122313) (lf 1122313)) (node (lf 12819243183) (lf 1144014369366687798) (lf 12819243183) (lf 12819243183)) (node (lf 1810525) (lf 138001058676774) (lf 1810525) (lf 1810525)) (node (lf 3211559) (lf 909828290805055524) (lf 3211559) (lf 3211559))) (node (node (lf 1543675923) (lf 85769020833820) (lf 1543675923) (lf 1543675923)) (node (lf 12953559213) (lf 116555346821204) (lf 12953559213) (lf 12953559213)) (node (lf 1603340847750594628) (lf 828743704423596040) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3277151) (lf 882809992917844030) (lf 3277151) (lf 3277151))) (node (node (lf 8117414155484147122316) (lf 1035922479140667432) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8412670170696942895236) (lf 1130484879457419272) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15973843120) (lf 7453223273088327909388) (lf 15973843120) (lf 15973843120)) (lf 15033171979)) (node (node (lf 126455515504802) (lf 8486367059599694495788) (lf 126455515504802) (lf 126455515504802)) (node (lf 1728595) (lf 137998775877654) (lf 1728595) (lf 1728595)) (node (lf 69826975096895) (lf 7453250300183650320406) (lf 69826975096895) (lf 69826975096895)) (lf 136347495612427))) (node (node (node (lf 1269899) (lf 125357748158536) (lf 1269899) (lf 1269899)) (node (lf 11879702701) (lf 9150539929242110165056) (lf 11879702701) (lf 11879702701)) (node (lf 53332690034775) (lf 1130525563669954602) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244337) (lf 828755801064947750) (lf 3244337) (lf 3244337))) (node (node (lf 117108525670547) (lf 8486322014807327686684) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691372703) (lf 126450683035734) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007335) (lf 828753600028393480) (lf 15504007335) (lf 15504007335)) (node (lf 3441003) (lf 1071975470918910040) (lf 3441003) (lf 3441003))) (node (node (lf 12819095703) (lf 1035933474257109032) (lf 12819095703) (lf 12819095703)) (node (lf 1646789) (lf 1103486371437723656) (lf 1646789) (lf 1646789)) (node (lf 2056371) (lf 7453340366678639755276) (lf 2056371) (lf 2056371)) (lf 85767678558219)) (node (node (lf 7181000739) (lf 9150539918246993887276) (lf 7181000739) (lf 7181000739)) (node (lf 12544200349672429731860) (lf 1130493676758532122) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3227907) (lf 7969732114849716273178) (lf 3227907) (lf 3227907)) (lf 136348770959466))))) (node (node (node (node (node (lf 155653) (lf 109961632350236) (lf 155653) (lf 155653)) (node (lf 95668988559498) (lf 94565114232876) (lf 95668988559498) (lf 95668988559498)) (node (lf 117112149942421) (lf 138001058578458) (lf 117112149942421) (lf 117112149942421)) (node (lf 3449251) (lf 7969759136447480545306) (lf 3449251) (lf 3449251))) (node (node (lf 3020136461) (lf 14227783764) (lf 3020136461) (lf 3020136461)) (node (lf 12953460881) (lf 1116998268757917760) (lf 12953460881) (lf 12953460881)) (node (lf 52232909938767) (lf 1130514568956166192) (lf 52232909938767) (lf 52232909938767)) (node (lf 3424565) (lf 7969786164642314584102) (lf 3424565) (lf 3424565))) (node (node (lf 116558232961156) (lf 864776897476165660) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200551833759) (lf 1144037459110920278) (lf 140200551833759) (lf 140200551833759)) (node (lf 16040911015) (lf 7453250292487068925960) (lf 16040911015) (lf 16040911015)) (node (lf 3482023) (lf 8191327250706466537534) (lf 3482023) (lf 3482023))) (node (node (lf 10625612834976808796176) (lf 1026930672914726952) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14564270277) (lf 1130514566271811592) (lf 14564270277) (lf 14564270277)) (node (lf 2040053) (lf 8191264172823892541452) (lf 2040053) (lf 2040053)) (lf 85769020735495))) (node (node (node (lf 1597587) (lf 737320) (lf 1597587) (lf 1597587)) (node (lf 130304007577771) (lf 1035922479409578028) (lf 130304007577771) (lf 130304007577771)) (node (lf 53332287348809) (lf 16442327072) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211535) (lf 792724797103849504) (lf 3211535) (lf 3211535))) (node (node (lf 1187979) (lf 15301640282) (lf 1187979) (lf 1187979)) (node (lf 105015777091751) (lf 8265096218100487585864) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690051161) (lf 1130511271360757822) (lf 53332690051161) (lf 53332690051161)) (node (lf 3408193) (lf 8781559997477323096102) (lf 3408193) (lf 3408193))) (node (node (lf 6107144219) (lf 1026906483659030556) (lf 6107144219) (lf 6107144219)) (node (lf 106115624304816) (lf 1117018059967332442) (lf 106115624304816) (lf 106115624304816)) (node (lf 13355938164705535475786) (lf 8781559980984648679432) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3375485)) (node (node (lf 12013887651) (lf 139646433148968) (lf 12013887651) (lf 12013887651)) (node (lf 7315529803) (lf 134702523580428) (lf 7315529803) (lf 7315529803)) (node (lf 16712130743) (lf 7453223277486374420500) (lf 16712130743) (lf 16712130743)) (lf 94564040146951))) (node (node (node (lf 13221568645) (lf 136350985551916) (lf 13221568645) (lf 13221568645)) (node (lf 3288719399) (lf 9371846809433940754486) (lf 3288719399) (lf 3288719399)) (node (lf 1117015867454554312) (lf 1103489671851704356) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3277083) (lf 1071967769371164704) (lf 3277083) (lf 3277083))) (node (node (lf 2214731785) (lf 139653412798566) (lf 2214731785) (lf 2214731785)) (node (lf 12886417590) (lf 9150620998433449492552) (lf 12886417590) (lf 12886417590)) (node (lf 15101296856) (lf 1103503968992739416) (lf 15101296856) (lf 15101296856)) (node (lf 3424597) (lf 855785096081817648) (lf 3424597) (lf 3424597))) (node (node (lf 10478164982626875817996) (lf 9371981903129110954012) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5704851525) (lf 1144037459111002208) (lf 5704851525) (lf 5704851525)) (node (lf 61030076833871) (lf 828747003226963980) (lf 61030076833871) (lf 61030076833871)) (lf 1138728)) (node (node (lf 125355869642884) (lf 136347495776296) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695947) (lf 134702523645972) (lf 1695947) (lf 1695947)) (node (lf 2056413) (lf 7969876226739257507860) (lf 2056413) (lf 2056413)) (lf 105559156588555))) (node (node (node (lf 9664798852) (lf 12885639232) (lf 9664798852) (lf 9664798852)) (node (lf 12819226791) (lf 8486529194683838267446) (lf 12819226791) (lf 12819226791)) (node (lf 6510321749) (lf 134701315129382) (lf 6510321749) (lf 6510321749)) (node (lf 3457321) (lf 7453340379872779288612) (lf 3457321) (lf 3457321))) (node (node (lf 10403094675) (lf 7822194192156302082076) (lf 10403094675) (lf 10403094675)) (node (lf 4362592303) (lf 1008922871877861460) (lf 4362592303) (lf 4362592303)) (node (lf 15369789605) (lf 7453160220494521352200) (lf 15369789605) (lf 15369789605)) (node (lf 3514795) (lf 107764488208452) (lf 3514795) (lf 3514795))) (node (node (lf 4228128799) (lf 100061329932328) (lf 4228128799) (lf 4228128799)) (node (lf 126457663258818) (lf 137997836353544) (lf 126457663258818) (lf 126457663258818)) (node (lf 2023669) (lf 747674509326467084) (lf 2023669) (lf 2023669)) (lf 868359)) (node (node (lf 22542605918217) (lf 900814489246040108) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839151171) (lf 1130500273559961622) (lf 5839151171) (lf 5839151171)) (node (lf 1720444884026638398) (lf 909809593470238742) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 7114276875)))) (node (node (node (node (lf 286739) (lf 123155772080156) (lf 286739) (lf 286739)) (node (lf 59926672416811) (lf 1035922479141044268) (lf 59926672416811) (lf 59926672416811)) (node (lf 9003002018649834406084) (lf 1130525562596212762) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178761) (lf 999900282681540634) (lf 3178761) (lf 3178761))) (node (node (lf 6346382602072256233604) (lf 126458065109076) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 100067571941522) (lf 105560230543424) (lf 100067571941522) (lf 100067571941522)) (node (lf 105784551419033653416149022) (lf 1130534360165761072) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359031) (lf 101166210482214) (lf 3359031) (lf 3359031))) (node (node (lf 10256632915856606773254) (lf 900805693421453340) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1144019871287591070) (lf 1144039658134208598) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 2040039) (lf 7969786148149640167432) (lf 2040039) (lf 2040039)) (lf 3506547)) (node (node (lf 1335331) (lf 116554273030184) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 1130522262853320712) (lf 1663051) (lf 1663051)) (node (lf 8523817079) (lf 6125012668180596998164) (lf 8523817079) (lf 8523817079)) (lf 94560953106439))) (node (node (node (lf 872488965) (lf 868392) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 1144008871808679980) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769429) (lf 134705073340448) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178773) (lf 909820588183601184) (lf 3178773) (lf 3178773))) (node (node (lf 1302667) (lf 17046683738) (lf 1302667) (lf 1302667)) (node (lf 135802102669479) (lf 1008916274136924232) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332689952801) (lf 1103512763341062206) (lf 53332689952801) (lf 53332689952801)) (node (lf 3547567) (lf 7453277332776530870314) (lf 3547567) (lf 3547567))) (node (node (lf 87421711769747) (lf 1144000075715493916) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033730115) (lf 1144040757645852762) (lf 5033730115) (lf 5033730115)) (node (lf 1941613) (lf 6124985642184786214924) (lf 1941613) (lf 1941613)) (lf 3473789)) (node (node (lf 6778298403) (lf 7114276904) (lf 6778298403) (lf 6778298403)) (node (lf 6241738765) (lf 1130514566540247052) (lf 6241738765) (lf 6241738765)) (node (lf 206716307161176) (lf 7453250299084138692628) (lf 206716307161176) (lf 206716307161176)) (lf 94565113888779))) (node (node (node (lf 11074183301) (lf 116560447045686) (lf 11074183301) (lf 11074183301)) (node (lf 4228243499) (lf 8486457137089800208438) (lf 4228243499) (lf 4228243499)) (node (lf 52232909840411) (lf 1103500666968145956) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 7453250307880231714852) (lf 3211553) (lf 3211553))) (node (node (lf 5436088337) (lf 774704900767809564) (lf 5436088337) (lf 5436088337)) (node (lf 136352328261814) (lf 1008922871206690900) (lf 136352328261814) (lf 136352328261814)) (node (lf 6778806339) (lf 5682227753418909384712) (lf 6778806339) (lf 6778806339)) (node (lf 3359063) (lf 7453367408067613327408) (lf 3359063) (lf 3359063))) (node (node (lf 121506572230797) (lf 864785690750451752) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377182403) (lf 1117019159479009382) (lf 125908377182403) (lf 125908377182403)) (node (lf 17114718415) (lf 747674506507845644) (lf 17114718415) (lf 17114718415)) (lf 12885426187)) (node (node (lf 56628540153895) (lf 8264961094718503436332) (lf 56628540153895) (lf 56628540153895)) (node (lf 1958095) (lf 1103489670777962516) (lf 1958095) (lf 1958095)) (node (lf 2007229) (lf 828747003898052630) (lf 2007229) (lf 2007229)) (lf 109960491778120))) (node (node (node (lf 109960827576452) (lf 12885770304) (lf 109960827576452) (lf 109960827576452)) (node (lf 35737416622121) (lf 1144014369366818870) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241820701) (lf 1130500274902138922) (lf 6241820701) (lf 6241820701)) (node (lf 3260715) (lf 8191237164420267802660) (lf 3260715) (lf 3260715))) (node (node (lf 12013723795) (lf 8412490002516081475612) (lf 12013723795) (lf 12013723795)) (node (lf 4228309039) (lf 9150611997831264501844) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 747672307484590088) (lf 1892455) (lf 1892455)) (node (lf 3506533) (lf 111063023091786) (lf 3506533) (lf 3506533))) (node (node (lf 6375596059) (lf 1035927976698888232) (lf 6375596059) (lf 6375596059)) (node (lf 1646665) (lf 1130494775062216712) (lf 1646665) (lf 1646665)) (node (lf 2007219) (lf 7969759128750899150860) (lf 2007219) (lf 2007219)) (lf 17046790270)) (node (node (lf 1333091880732508168) (lf 900814490588217388) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 116562394103954) (lf 1103489670912180246) (lf 116562394103954) (lf 116562394103954)) (node (lf 1148555360443678910) (lf 765696601867157530) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 139646433181707)))) (node (node (node (node (lf 1138821) (lf 136349911810076) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 8412724198492798189612) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834291348) (lf 137999849668640) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293449) (lf 909811792493494298) (lf 3293449) (lf 3293449))) (node (node (lf 774704907278172292) (lf 737366) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 20669825044) (lf 1008911876761583680) (lf 20669825044) (lf 20669825044)) (node (lf 140202833862815) (lf 134703731900490) (lf 140202833862815) (lf 140202833862815)) (node (lf 3359035) (lf 7453340380972290916390) (lf 3359035) (lf 3359035))) (node (node (lf 100066162565266) (lf 954848888681562140) (lf 100066162565266) (lf 100066162565266)) (node (lf 175926223028272) (lf 136347495776342) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876169) (lf 101164197216264) (lf 1876169) (lf 1876169)) (lf 3408249)) (node (node (lf 6644129827) (lf 116555346772008) (lf 6644129827) (lf 6644129827)) (node (lf 7181393995) (lf 1130485979237498892) (lf 7181393995) (lf 7181393995)) (node (lf 8523800679) (lf 7969687075554907602964) (lf 8523800679) (lf 8523800679)) (lf 5771689995))) (node (node (node (lf 1409392645) (lf 105564659515436) (lf 1409392645) (lf 1409392645)) (node (lf 6936768500368374268044) (lf 9150449851752004452406) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 136904298930389) (lf 1130494776941264932) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162391) (lf 118759604551712) (lf 3162391) (lf 3162391))) (node (node (lf 1695903) (lf 136354475212896) (lf 1695903) (lf 1695903)) (node (lf 135801968320663) (lf 1008916274136957000) (lf 135801968320663) (lf 135801968320663)) (node (lf 12986944728738600517712) (lf 138002265931850) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293515) (lf 7453340383171314171946) (lf 3293515) (lf 3293515))) (node (node (lf 86871821664394) (lf 1116978477548650524) (lf 86871821664394) (lf 86871821664394)) (node (lf 1614019) (lf 8486529217773582450784) (lf 1614019) (lf 1614019)) (node (lf 893029) (lf 7453151215494289850380) (lf 893029) (lf 893029)) (lf 3383707)) (node (node (lf 6778363941) (lf 1117015860944044072) (lf 6778363941) (lf 6778363941)) (node (lf 12249124504285802479628) (lf 1130534357749841932) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16712130777) (lf 882806691967041556) (lf 16712130777) (lf 16712130777)) (lf 1144008872681259052))) (node (node (node (lf 73735) (lf 125356540198966) (lf 73735) (lf 73735)) (node (lf 7449600047) (lf 1026920777310191670) (lf 7449600047) (lf 7449600047)) (node (lf 12765570287955624935450) (lf 1103478676869480486) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195173) (lf 7969786163542802956324) (lf 3195173) (lf 3195173))) (node (node (lf 11879456905) (lf 85767678656540) (lf 11879456905) (lf 11879456905)) (node (lf 21072691226) (lf 1144030862041071700) (lf 21072691226) (lf 21072691226)) (node (lf 15369789603) (lf 7969624018563054534664) (lf 15369789603) (lf 15369789603)) (node (lf 3473755) (lf 8191264192615101841456) (lf 3473755) (lf 3473755))) (node (node (lf 990878240020267148) (lf 94564040146984) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026937276696404162) (lf 1103458883646619656) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1958125) (lf 972854491231813644) (lf 1958125) (lf 1958125)) (lf 1138774)) (node (node (lf 88859811120685952352403462) (lf 864785692495446060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53331750412361) (lf 1130525562193559572) (lf 53331750412361) (lf 53331750412361)) (node (lf 1126034063100707004) (lf 828753600967917590) (lf 1126034063100707004) (lf 1126034063100707004)) (lf 123151745466379))) (node (node (node (lf 352267) (lf 13422477384) (lf 352267) (lf 352267)) (node (lf 11215908654132681342992) (lf 9150485886046581620800) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832803997) (lf 1130514568553513002) (lf 14832803997) (lf 14832803997)) (node (lf 3522861) (lf 972867685371740196) (lf 3522861) (lf 3522861))) (node (node (lf 1220629) (lf 819740900128636956) (lf 1220629) (lf 1220629)) (node (lf 8523341855) (lf 1144030862041235540) (lf 8523341855) (lf 8523341855)) (node (lf 13208400242012121219110) (lf 7453223270889304653832) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457383) (lf 118759604551760) (lf 3457383) (lf 3457383))) (node (node (lf 10671579287) (lf 105559156588584) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852041) (lf 1130500272620437512) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023603) (lf 909828289194442764) (lf 2023603) (lf 2023603)) (lf 954848888546885639)) (node (node (lf 3020251171) (lf 954857685043019820) (lf 3020251171) (lf 3020251171)) (node (lf 51133264076821) (lf 1103512760656707606) (lf 51133264076821) (lf 51133264076821)) (node (lf 3187075) (lf 6272631660065350516762) (lf 3187075) (lf 3187075)) (lf 125351439925259)))) (node (node (node (node (lf 1204363) (lf 12885426216) (lf 1204363) (lf 1204363)) (node (lf 11068532857727317475340) (lf 9371954890327439704108) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1777753) (lf 16845832224) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 792723697592205344) (lf 3244301) (lf 3244301))) (node (node (lf 385035) (lf 868438) (lf 385035) (lf 385035)) (node (lf 1396180759832092710) (lf 9150620994035402981440) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 1144037465621381278) (lf 134704671424600) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3506491) (lf 882796791798988838) (lf 3506491) (lf 3506491))) (node (node (lf 100066162565266) (lf 954848890023739420) (lf 100066162565266) (lf 100066162565266)) (node (lf 106115691389105) (lf 1117015860944044122) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930565173291) (lf 8191210127429340741640) (lf 59930565173291) (lf 59930565173291)) (lf 3506553)) (node (node (lf 15235063971) (lf 123151745466408) (lf 15235063971) (lf 15235063971)) (node (lf 13624688778) (lf 1130493675819008012) (lf 13624688778) (lf 13624688778)) (node (lf 7986798647) (lf 101165002129428) (lf 7986798647) (lf 7986798647)) (lf 139646432772107))) (node (node (node (lf 4630683653) (lf 11543461932) (lf 4630683653) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 900819987072614454) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123159866671304) (lf 134702523777060) (lf 123159866671304) (lf 123159866671304)) (node (lf 3293463) (lf 972885277557686304) (lf 3293463) (lf 3293463))) (node (node (lf 1140957193) (lf 136354743648356) (lf 1140957193) (lf 1140957193)) (node (lf 9076626847213796245654) (lf 1144024264971337800) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709958095064) (lf 134705073340496) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244369) (lf 8191264189316566958122) (lf 3244369) (lf 3244369))) (node (node (lf 51129505521691) (lf 9150593952646429409308) (lf 51129505521691) (lf 51129505521691)) (node (lf 1859779) (lf 1035951066711900256) (lf 1859779) (lf 1859779)) (node (lf 1941677) (lf 6051225687487578062860) (lf 1941677) (lf 1941677)) (lf 3539327)) (node (node (lf 94569074278532) (lf 1144039658134208552) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449747535) (lf 137998641659924) (lf 7449747535) (lf 7449747535)) (node (lf 2089211) (lf 7453340371076686266388) (lf 2089211) (lf 2089211)) (lf 100064886997046))) (node (node (node (lf 9740061023700435124228) (lf 139650191573046) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16040468655) (lf 8412724203990356328502) (lf 16040468655) (lf 16040468655)) (node (lf 6510321755) (lf 1130507971215212582) (lf 6510321755) (lf 6510321755)) (node (lf 3227943) (lf 101166076264484) (lf 3227943) (lf 3227943))) (node (node (lf 1812111379) (lf 1116978477548240924) (lf 1812111379) (lf 1812111379)) (node (lf 12953559197) (lf 1117009263874228308) (lf 12953559197) (lf 12953559197)) (node (lf 1603340847750594596) (lf 7231790284410349322248) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3318163) (lf 104465953325118) (lf 3318163) (lf 3318163))) (node (node (lf 990895282651824268) (lf 94565113888808) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1026937276495052932) (lf 1130485978969063432) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 974947) (lf 738667310071709708) (lf 974947) (lf 974947)) (lf 15033524320)) (node (node (lf 126456052375714) (lf 864785693569187884) (lf 126456052375714) (lf 126456052375714)) (node (lf 5839167571) (lf 1130493676490096662) (lf 5839167571) (lf 5839167571)) (node (lf 69826438225983) (lf 7453277321781414592534) (lf 69826438225983) (lf 69826438225983)) (lf 139646433148939))) (node (node (node (lf 1400971) (lf 126457259802696) (lf 1400971) (lf 1400971)) (node (lf 12953460911) (lf 9371900858127027437632) (lf 12953460911) (lf 12953460911)) (node (lf 53332690034767) (lf 1103512761998884906) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260721) (lf 7453250308979743342630) (lf 3260721) (lf 3260721))) (node (node (lf 117108525670533) (lf 819740901202378780) (lf 117108525670533) (lf 117108525670533)) (node (lf 140200686117047) (lf 7114276950) (lf 140200686117047) (lf 140200686117047)) (node (lf 1958119) (lf 7231871349203642138632) (lf 1958119) (lf 1958119)) (node (lf 3457387) (lf 1071978769453793374) (lf 3457387) (lf 3457387))) (node (node (lf 14966579351) (lf 105560230330408) (lf 14966579351) (lf 14966579351)) (node (lf 13490495625) (lf 1130507969201946632) (lf 13490495625) (lf 13490495625)) (node (lf 1859795) (lf 855760900383555596) (lf 1859795) (lf 1859795)) (lf 85767946993675)) (node (node (lf 90068884478223274941366282) (lf 94564040491052) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544200348022960848916) (lf 1130494776270176282) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3252619) (lf 828753601236353050) (lf 3252619) (lf 3252619)) (lf 10469310492))))) (node (node (node (node (node (lf 286725) (lf 116558702215196) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 1144008871808516140) (lf 1417261) (lf 1417261)) (node (lf 121510599237781) (lf 1130507970409906202) (lf 121510599237781) (lf 121510599237781)) (node (lf 3514795) (lf 7453277323980437848090) (lf 3514795) (lf 3514795))) (node (node (lf 80999653353768227677749252) (lf 14227816532) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 864788446912544912) (lf 1144019866924793920) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 69825364451415) (lf 138000521101360) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473717) (lf 855785095410728998) (lf 3473717) (lf 3473717))) (node (node (lf 954848892909928580) (lf 9371810766343270563868) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 864796144030826654) (lf 1035953265466703958) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892581) (lf 7969759126551875895304) (lf 1892581) (lf 1892581)) (node (lf 3359091) (lf 7969903274725300846660) (lf 3359091) (lf 3359091))) (node (node (lf 10625756950164884652048) (lf 109958276907048) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 119310502109321) (lf 134699301863432) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007269) (lf 8781559983183671934988) (lf 2007269) (lf 2007269)) (lf 85771235967004))) (node (node (node (lf 1597603) (lf 15033172008) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 9150620983040286703660) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769431) (lf 16844980256) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244303) (lf 101166210138144) (lf 3244303) (lf 3244303))) (node (node (lf 1302673) (lf 15435874394) (lf 1302673) (lf 1302673)) (node (lf 105015777091735) (lf 954873079279550536) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690051105) (lf 1130514569895690302) (lf 53332690051105) (lf 53332690051105)) (node (lf 3440961) (lf 972868784883367974) (lf 3440961) (lf 3440961))) (node (node (lf 6107160603) (lf 1035913683047989276) (lf 6107160603) (lf 6107160603)) (node (lf 106115624272048) (lf 1144039658134208602) (lf 106115624272048) (lf 106115624272048)) (node (lf 13355938164705535279146) (lf 972852292208951304) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3391869)) (node (node (lf 8338730055520019054755) (lf 123151745499176) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436432397) (lf 138001058463756) (lf 5436432397) (lf 5436432397)) (node (lf 17114783975) (lf 7969732111551181389844) (lf 17114783975) (lf 17114783975)) (lf 94567328858156))) (node (node (node (lf 10000375941) (lf 139649520484396) (lf 10000375941) (lf 10000375941)) (node (lf 4228259887) (lf 954863182332723254) (lf 4228259887) (lf 4228259887)) (node (lf 52233044189259) (lf 1130514568150859812) (lf 52233044189259) (lf 52233044189259)) (node (lf 3375389) (lf 828753601907441700) (lf 3375389) (lf 3375389))) (node (node (lf 3288473609) (lf 16643981418) (lf 3288473609) (lf 3288473609)) (node (lf 136352328261814) (lf 1117002666804592712) (lf 136352328261814) (lf 136352328261814)) (node (lf 1859683) (lf 1130534362850115672) (lf 1859683) (lf 1859683)) (node (lf 3473749) (lf 909828291610361904) (lf 3473749) (lf 3473749))) (node (node (lf 10478164980977407000588) (lf 1116978477548781596) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 6778593349) (lf 9372063005305799114848) (lf 6778593349) (lf 6778593349)) (node (lf 69826438291535) (lf 7453178237092054122508) (lf 69826438291535) (lf 69826438291535)) (lf 11543085067)) (node (node (lf 1368103) (lf 139646433312808) (lf 1368103) (lf 1368103)) (node (lf 14966972619) (lf 138001058529300) (lf 14966972619) (lf 14966972619)) (node (lf 2056381) (lf 909808493958610964) (lf 2056381) (lf 2056381)) (lf 1008911876090232843))) (node (node (node (lf 109960827576452) (lf 123158187999296) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040452263) (lf 9371972910223507357750) (lf 16040452263) (lf 16040452263)) (node (lf 794717) (lf 137999850012710) (lf 794717) (lf 794717)) (node (lf 3162411) (lf 7969849213937586257956) (lf 3162411) (lf 3162411))) (node (node (lf 12013707411) (lf 774704903586414620) (lf 12013707411) (lf 12013707411)) (node (lf 8523358271) (lf 9150593983432754987092) (lf 8523358271) (lf 8523358271)) (node (lf 15906676901) (lf 693629111553441800) (lf 15906676901) (lf 15906676901)) (node (lf 3391845) (lf 972885284000301124) (lf 3391845) (lf 3391845))) (node (node (lf 6375612447) (lf 100061598367784) (lf 6375612447) (lf 6375612447)) (node (lf 15436677314) (lf 1103472077786349576) (lf 15436677314) (lf 15436677314)) (node (lf 2056437) (lf 828755799320117260) (lf 2056437) (lf 2056437)) (lf 868363)) (node (node (lf 26940786663433) (lf 900814489514475564) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107586627) (lf 134702523662358) (lf 6107586627) (lf 6107586627)) (node (lf 140204310257855) (lf 8781559988681230073878) (lf 140204310257855) (lf 140204310257855)) (lf 9329000538)))) (node (node (node (node (lf 548883) (lf 125354795368476) (lf 548883) (lf 548883)) (node (lf 24741897609229) (lf 94565114265644) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834406036) (lf 1130534358689366042) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211529) (lf 7453340374375221149722) (lf 3211529) (lf 3211529))) (node (node (lf 702640716170477700) (lf 14227947604) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 2523172) (lf 1116998268757950528) (lf 2523172) (lf 2523172)) (node (lf 105785658228184424664121374) (lf 134702926594110) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3408183) (lf 972878685722574886) (lf 3408183) (lf 3408183))) (node (node (lf 10256777031044682629126) (lf 8265042150715703230492) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1144019320927797406) (lf 126450951569494) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1892553) (lf 855785093397463048) (lf 1892553) (lf 1892553)) (lf 3539315)) (node (node (lf 2617548835) (lf 1008922871206674472) (lf 2617548835) (lf 2617548835)) (node (lf 6107553867) (lf 1130525561388253192) (lf 6107553867) (lf 6107553867)) (node (lf 8121147495) (lf 6272586620770541846548) (lf 8121147495) (lf 8121147495)) (lf 94560953106443))) (node (node (node (lf 1409359877) (lf 16643981352) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577741) (lf 9372062976718496792620) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526426865737) (lf 138003608223776) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195157) (lf 972870983906312224) (lf 3195157) (lf 3195157))) (node (node (lf 1433739) (lf 125359358771296) (lf 1433739) (lf 1433739)) (node (lf 105015642841239) (lf 109958277021768) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332555800609) (lf 1130534361105285182) (lf 53332555800609) (lf 53332555800609)) (node (lf 3457353) (lf 7969786166841337839658) (lf 3457353) (lf 3457353))) (node (node (lf 711654513434574986) (lf 1008892084881145884) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5570601027) (lf 136347495776346) (lf 5570601027) (lf 5570601027)) (node (lf 7315742821) (lf 6272559594774731063308) (lf 7315742821) (lf 7315742821)) (lf 3506557)) (node (node (lf 3020234789) (lf 136347495645224) (lf 3020234789) (lf 3020234789)) (node (lf 7315480589) (lf 134699570298892) (lf 7315480589) (lf 7315480589)) (node (lf 25233924214) (lf 7969759133148945661972) (lf 25233924214) (lf 25233924214)) (lf 94567328989228))) (node (node (node (lf 13221666949) (lf 12214517814) (lf 13221666949) (lf 13221666949)) (node (lf 7449468971) (lf 9150539923744552026166) (lf 7449468971) (lf 7449468971)) (node (lf 50033349713947) (lf 1130525563267301412) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244321) (lf 7969759141945038684196) (lf 3244321) (lf 3244321))) (node (node (lf 5436219409) (lf 819740897712603164) (lf 5436219409) (lf 5436219409)) (node (lf 16644571321) (lf 1035944469373567060) (lf 16644571321) (lf 16644571321)) (node (lf 7181492323) (lf 630578716770140168) (lf 7181492323) (lf 7181492323)) (node (lf 3359067) (lf 7969876242132420296752) (lf 3359067) (lf 3359067))) (node (node (lf 103914386137229) (lf 900814488306286632) (lf 103914386137229) (lf 103914386137229)) (node (lf 125908377215173) (lf 1144040757645885542) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114718383) (lf 765688905285763084) (lf 17114718383) (lf 17114718383)) (lf 14227767307)) (node (node (lf 88858040197222780681601030) (lf 8412535047308448284716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040845519) (lf 1130514567077117972) (lf 16040845519) (lf 16040845519)) (node (lf 1941725) (lf 7453178242589612261398) (lf 1941725) (lf 1941725)) (lf 116554273030155))) (node (node (node (lf 1138699) (lf 136352327729216) (lf 1138699) (lf 1138699)) (node (lf 35737416605737) (lf 7822320312737077985344) (lf 35737416605737) (lf 35737416605737)) (node (lf 761885) (lf 138001058709546) (lf 761885) (lf 761885)) (node (lf 3309867) (lf 909817290051633188) (lf 3309867) (lf 3309867))) (node (node (lf 14161207443) (lf 774704904928591900) (lf 14161207443) (lf 14161207443)) (node (lf 4228309023) (lf 9371972926716181774420) (lf 4228309023) (lf 4228309023)) (node (lf 61029808365607) (lf 792708304429383688) (lf 61029808365607) (lf 61029808365607)) (node (lf 3539301) (lf 972888582535184458) (lf 3539301) (lf 3539301))) (node (node (lf 4228112407) (lf 1144014369366392872) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852101) (lf 1103475376321282056) (lf 48933703852101) (lf 48933703852101)) (node (lf 2056439) (lf 7453277316283856453644) (lf 2056439) (lf 2056439)) (lf 85771235426332)) (node (node (lf 1333091880732491784) (lf 9150485875051465343020) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1744981) (lf 1130514567211335702) (lf 1744981) (lf 1744981)) (node (lf 1148555360443547838) (lf 101165404782618) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 139647305891930)))) (node (node (node (node (lf 1204357) (lf 139648446742556) (lf 1204357) (lf 1204357)) (node (lf 59926672416805) (lf 8486511174787770613804) (lf 59926672416805) (lf 59926672416805)) (node (lf 48934106587159) (lf 138000118136864) (lf 48934106587159) (lf 48934106587159)) (node (lf 3326217) (lf 8191264180520473935898) (lf 3326217) (lf 3326217))) (node (node (lf 139275) (lf 15033172054) (lf 139275) (lf 139275)) (node (lf 1499191) (lf 9150593972437638709312) (lf 1499191) (lf 1499191)) (node (lf 139653010940110) (lf 138002266783818) (lf 139653010940110) (lf 139653010940110)) (node (lf 3391803) (lf 7969849215037097885734) (lf 3391803) (lf 3391803))) (node (node (lf 10604437650) (lf 954848888949997596) (lf 10604437650) (lf 10604437650)) (node (lf 175926223028256) (lf 1144050653250650198) (lf 175926223028256) (lf 175926223028256)) (node (lf 16711983305) (lf 972878683709308936) (lf 16711983305) (lf 16711983305)) (lf 3424633)) (node (node (lf 11208532131) (lf 1117009263874179112) (lf 11208532131) (lf 11208532131)) (node (lf 58829979639883) (lf 1130488178260787212) (lf 58829979639883) (lf 58829979639883)) (node (lf 8523800663) (lf 738671705165398036) (lf 8523800663) (lf 8523800663)) (lf 6040125451))) (node (node (node (lf 2483134469) (lf 109962706092076) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486564) (lf 9371810780636921724982) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 136903762026697) (lf 1130496975964553252) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211543) (lf 909831583300042784) (lf 3211543) (lf 3211543))) (node (node (lf 1695919) (lf 139653010145376) (lf 1695919) (lf 1695919)) (node (lf 7010591510958326464662) (lf 1035937872303833160) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12986944728738600517664) (lf 1130525565817438282) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3457357) (lf 7453367404769078444074) (lf 3457357) (lf 3457357))) (node (node (lf 1286173) (lf 1144000075715526684) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 1026943867457142880) (lf 13624713411) (lf 13624713411)) (node (lf 7315693613) (lf 666609716033650700) (lf 7315693613) (lf 7315693613)) (lf 3408255)) (node (node (lf 88255274378863047984037892) (lf 1144037459110920232) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695823) (lf 1130485979774369812) (lf 1695823) (lf 1695823)) (node (lf 16712130745) (lf 909828289731313684) (lf 16712130745) (lf 16712130745)) (lf 864791188308672523))) (node (node (node (lf 188423) (lf 126456051843126) (lf 188423) (lf 188423)) (node (lf 11879702699) (lf 1144014369366655030) (lf 11879702699) (lf 11879702699)) (node (lf 12765561280206010400794) (lf 1130500274633703462) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227941) (lf 855785095276511268) (lf 3227941) (lf 3227941))) (node (node (lf 96766755176584) (lf 1008892084880736284) (lf 96766755176584) (lf 96766755176584)) (node (lf 172627486654490) (lf 1008922871206723668) (lf 172627486654490) (lf 172627486654490)) (node (lf 1876069) (lf 5682263782215928414216) (lf 1876069) (lf 1876069)) (node (lf 3490139) (lf 8781560002974881234992) (lf 3490139) (lf 3490139))) (node (node (lf 990895282651873428) (lf 1008900880973791272) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 954873085387358340) (lf 1130480481410842632) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1958065) (lf 6272631652368769122316) (lf 1958065) (lf 1958065)) (lf 737291)) (node (node (lf 127005875298467) (lf 8265006130714777223212) (lf 127005875298467) (lf 127005875298467)) (node (lf 6510223433) (lf 1130534358286712852) (lf 6510223433) (lf 6510223433)) (node (lf 2089087) (lf 7453232285785140805654) (lf 2089087) (lf 2089087)) (lf 125351037157387))) (node (node (node (lf 614411) (lf 13422510152) (lf 614411) (lf 614411)) (node (lf 11215908654132681310224) (lf 8265096213702441074752) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 123160135106716) (lf 138000118448170) (lf 123160135106716) (lf 123160135106716)) (node (lf 3178801) (lf 999889283538616356) (lf 3178801) (lf 3178801))) (node (node (lf 5704491029) (lf 8264961085922410414108) (lf 5704491029) (lf 5704491029)) (node (lf 96114251527134608588390430) (lf 9372062998708729348180) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1612353544697692198) (lf 7969732104954111623176) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3359083) (lf 122058139484240) (lf 3359083) (lf 3359083))) (node (node (lf 12819095707) (lf 1008911876090232872) (lf 12819095707) (lf 12819095707)) (node (lf 1477229061658452036) (lf 134702523547656) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 2056419) (lf 101164465651724) (lf 2056419) (lf 2056419)) (lf 954848888546885643)) (node (node (lf 7181017131) (lf 8412670155297269645356) (lf 7181017131) (lf 7181017131)) (node (lf 48933972254741) (lf 1130534358420930582) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195139) (lf 6493992588950267789338) (lf 3195139) (lf 3195139)) (lf 1117018059967332363)))) (node (node (node (node (lf 1335435) (lf 13422362664) (lf 1335435) (lf 1335435)) (node (lf 11068532859376786243596) (lf 8486529189186280128556) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53332287348821) (lf 138001460477984) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260685) (lf 101166075904032) (lf 3260685) (lf 3260685))) (node (node (lf 253959) (lf 16643981398) (lf 253959) (lf 253959)) (node (lf 1396180759832092694) (lf 1116998268758081600) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 1144037465621381278) (lf 138003206307928) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3522875) (lf 7969876236634862157862) (lf 3522875) (lf 3522875))) (node (node (lf 1269787) (lf 9371900838335818137628) (lf 1269787) (lf 1269787)) (node (lf 106115557171377) (lf 1144037459110920282) (lf 106115557171377) (lf 106115557171377)) (node (lf 59930564976683) (lf 7969876220142187741192) (lf 59930564976683) (lf 59930564976683)) (lf 3539321)) (node (node (lf 11476983971) (lf 125351037157416) (lf 11476983971) (lf 11476983971)) (node (lf 113263322349706) (lf 1130494775330652172) (lf 113263322349706) (lf 113263322349706)) (node (lf 7986667575) (lf 909808493555613716) (lf 7986667575) (lf 7986667575)) (lf 819749699509993516))) (node (node (node (lf 9463472261) (lf 125355869110316) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488437388) (lf 8265042165009354391606) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 136354476007636) (lf 138001058660388) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162395) (lf 111056043720736) (lf 3162395) (lf 3162395))) (node (node (lf 2214731789) (lf 139653278580836) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651826838) (lf 1008916274808094792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709958095064) (lf 138003608223824) (lf 123709958095064) (lf 123709958095064)) (node (lf 3342673) (lf 8781559999676346351658) (lf 3342673) (lf 3342673))) (node (node (lf 15944730714125) (lf 9371954881531346681884) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 9150621011627589025888) (lf 15235375299) (lf 15235375299)) (node (lf 15906676909) (lf 6125012663782550487052) (lf 15906676909) (lf 15906676909)) (lf 10469212171)) (node (node (lf 125355869642914) (lf 126450951569448) (lf 125355869642914) (lf 125355869642914)) (node (lf 6375989323) (lf 1103472078591655956) (lf 6375989323) (lf 6375989323)) (node (lf 893021) (lf 7969849205141493235732) (lf 893021) (lf 893021)) (lf 1008906381418037302))) (node (node (node (lf 9740205138888510980100) (lf 109964048269376) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745452199) (lf 8486511180285328752694) (lf 11745452199) (lf 11745452199)) (node (lf 6241869909) (lf 1103489671985922086) (lf 6241869909) (lf 6241869909)) (node (lf 3260711) (lf 972878685588357156) (lf 3260711) (lf 3260711))) (node (node (lf 5570207763) (lf 1144000075715117084) (lf 5570207763) (lf 5570207763)) (node (lf 12684992669) (lf 1144030862041104468) (lf 12684992669) (lf 12684992669)) (node (lf 1603336999258325028) (lf 7453151213295266594824) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408225) (lf 972881985465417790) (lf 3408225) (lf 3408225))) (node (node (lf 1302559) (lf 1116987273641295912) (lf 1302559) (lf 1302559)) (node (lf 1026937276696404100) (lf 1103466580228128776) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 974931) (lf 7969732107153134878732) (lf 974931) (lf 974931)) (lf 15301640203)) (node (node (lf 126456052433063) (lf 9150449846254446313516) (lf 126456052433063) (lf 126456052433063)) (node (lf 6107603027) (lf 1103473178237517846) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640414) (lf 909828289865531414) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 123151745499147))) (node (node (node (lf 1663115) (lf 13422641224) (lf 1663115) (lf 1663115)) (node (lf 106114751766673) (lf 105559156768832) (lf 106114751766673) (lf 106114751766673)) (node (lf 69825498701915) (lf 1130534359763107882) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309873) (lf 7969759143044550311974) (lf 3309873) (lf 3309873))) (node (node (lf 85771907383428) (lf 9150404801462079504412) (lf 85771907383428) (lf 85771907383428)) (node (lf 140200686117039) (lf 136347495645270) (lf 140200686117039) (lf 140200686117039)) (node (lf 16040911015) (lf 7453232278088559411208) (lf 16040911015) (lf 16040911015)) (node (lf 3539307) (lf 7453367415764194721854) (lf 3539307) (lf 3539307))) (node (node (lf 14966841503) (lf 1116998268757737512) (lf 14966841503) (lf 14966841503)) (node (lf 1777865) (lf 1103489669972656136) (lf 1777865) (lf 1777865)) (node (lf 1859763) (lf 7453367388276404027404) (lf 1859763) (lf 1859763)) (lf 85771235835932)) (node (node (lf 783720904639398026) (lf 1008900880974135340) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12544200349672429617172) (lf 1130496975293464602) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3260675) (lf 7453232287984164061210) (lf 3260675) (lf 3260675)) (lf 94568469331996))))) (node (node (node (node (node (lf 548869) (lf 10469687324) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 1008900880974168108) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307415701) (lf 1130514567479771162) (lf 119311307415701) (lf 119311307415701)) (node (lf 3547567) (lf 909828290133966874) (lf 3547567) (lf 3547567))) (node (node (lf 95118293082253) (lf 123159530176596) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282388643) (lf 1008911876090445888) (lf 12282388643) (lf 12282388643)) (node (lf 69825364451359) (lf 1103500667773452336) (lf 69825364451359) (lf 69825364451359)) (node (lf 3506485) (lf 882806693175001126) (lf 3506485) (lf 3506485))) (node (node (lf 116558702747780) (lf 7822320292945868685340) (lf 116558702747780) (lf 116558702747780)) (node (lf 1144019871287656622) (lf 125351439925334) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 16711999717) (lf 828759097586614280) (lf 16711999717) (lf 16711999717)) (node (lf 3391859) (lf 972885277557784644) (lf 3391859) (lf 3391859))) (node (node (lf 87046201075363972919820304) (lf 1117002666804314152) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13490495625) (lf 137997836746760) (lf 13490495625) (lf 13490495625)) (node (lf 2007253) (lf 5682272796012252938260) (lf 2007253) (lf 2007253)) (lf 1144000075715018763))) (node (node (node (lf 873787397950750852) (lf 15301640232) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 130303739125901) (lf 9371981911925203976236) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526426882121) (lf 134704670638112) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260687) (lf 909818389160312864) (lf 3260687) (lf 3260687))) (node (node (lf 1433745) (lf 868442) (lf 1433745) (lf 1433745)) (node (lf 135802505339063) (lf 9371900862525073948744) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332690018385) (lf 138001460625470) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506497) (lf 999890383050244134) (lf 3506497) (lf 3506497))) (node (node (lf 6107127827) (lf 85769021210652) (lf 6107127827) (lf 6107127827)) (node (lf 106115490054320) (lf 126450951569498) (lf 106115490054320) (lf 106115490054320)) (node (lf 13355929156955920744490) (lf 8191327221019652587528) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3416479)) (node (node (lf 1351717) (lf 125351037190184) (lf 1351717) (lf 1351717)) (node (lf 7315480645) (lf 1130507969470382092) (lf 7315480645) (lf 7315480645)) (node (lf 17114783927) (lf 828753600833699860) (lf 17114783927) (lf 17114783927)) (lf 1008900880973791243))) (node (node (node (lf 11074117765) (lf 105565330604086) (lf 11074117765) (lf 11074117765)) (node (lf 7449485359) (lf 8265096208204882935862) (lf 7449485359) (lf 7449485359)) (node (lf 51133398212635) (lf 134701180911652) (lf 51133398212635) (lf 51133398212635)) (node (lf 3490077) (lf 7453232293481722200100) (lf 3490077) (lf 3490077))) (node (node (lf 5435957257) (lf 17046683754) (lf 5435957257) (lf 5435957257)) (node (lf 136352328261814) (lf 9372062992111659581512) (lf 136352328261814) (lf 136352328261814)) (node (lf 6913040483) (lf 1130534363252768862) (lf 6913040483) (lf 6913040483)) (node (lf 3490133) (lf 972878686393663536) (lf 3490133) (lf 3490133))) (node (node (lf 86322065875085) (lf 1144000075715657756) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042054213) (lf 9371981942711529554020) (lf 55531042054213) (lf 55531042054213)) (node (lf 13503584176538449985582) (lf 7969687071156861091852) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 11543863340)) (node (node (lf 30239321546787) (lf 1144050653250650152) (lf 30239321546787) (lf 30239321546787)) (node (lf 16040714443) (lf 1103486372243030036) (lf 16040714443) (lf 16040714443)) (node (lf 2007277) (lf 6051225692985136201750) (lf 2007277) (lf 2007277)) (lf 1026926274868150283))) (node (node (node (lf 13422895236) (lf 125357211287616) (lf 13422895236) (lf 13422895236)) (node (lf 16040583343) (lf 9371981917422762115126) (lf 16040583343) (lf 16040583343)) (node (lf 6510321693) (lf 1130525563401519142) (lf 6510321693) (lf 6510321693)) (node (lf 3195179) (lf 8191210142822503530532) (lf 3195179) (lf 3195179))) (node (node (lf 14161191059) (lf 774704903854850076) (lf 14161191059) (lf 14161191059)) (node (lf 35738356211759) (lf 9371954912317672259668) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369543845) (lf 7453178234893030866952) (lf 15369543845) (lf 15369543845)) (node (lf 3424613) (lf 999906881764573252) (lf 3424613) (lf 3424613))) (node (node (lf 2080595991) (lf 1008906378532012072) (lf 2080595991) (lf 2080595991)) (node (lf 15436726472) (lf 1130493675550572552) (lf 15436726472) (lf 15436726472)) (node (lf 2007267) (lf 7453250294686092181516) (lf 2007267) (lf 2007267)) (lf 1138794)) (node (node (lf 26940786647049) (lf 8265042159511796252716) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295916739) (lf 138001058545686) (lf 14295916739) (lf 14295916739)) (node (lf 140203773386943) (lf 738675003700281370) (lf 140203773386943) (lf 140203773386943)) (lf 136347495645195)))) (node (node (node (node (lf 548899) (lf 126454307012636) (lf 548899) (lf 548899)) (node (lf 59926403964965) (lf 1116987273641672748) (lf 59926403964965) (lf 59926403964965)) (node (lf 9002984002601856041108) (lf 134701180551200) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227913) (lf 7969849208440028119066) (lf 3227913) (lf 3227913))) (node (node (lf 774698310208405636) (lf 136353669906516) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 2523156) (lf 1144019866924826688) (lf 2523156) (lf 2523156)) (node (lf 105785658223678075989245982) (lf 138001461477438) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3424567) (lf 999900283486847014) (lf 3424567) (lf 3424567))) (node (node (lf 10256777044239291965446) (lf 900805694495195164) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1581121) (lf 1117019159478976598) (lf 1581121) (lf 1581121)) (node (lf 16711999689) (lf 882806691161735176) (lf 16711999689) (lf 16711999689)) (lf 3252619)) (node (node (lf 2885984291) (lf 1026937269984591912) (lf 2885984291) (lf 2885984291)) (node (lf 6107521091) (lf 1130534357481406472) (lf 6107521091) (lf 6107521091)) (node (lf 8121147479) (lf 828747003763834900) (lf 8121147479) (lf 8121147479)) (lf 94567328481320))) (node (node (node (lf 2483101701) (lf 17046683688) (lf 2483101701) (lf 2483101701)) (node (lf 103915460010125) (lf 864791190053584950) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526963769417) (lf 138004682096672) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227925) (lf 909823886718533664) (lf 3227925) (lf 3227925))) (node (node (lf 1695883) (lf 126458870415456) (lf 1695883) (lf 1695883)) (node (lf 100617327796375) (lf 1117002666804428872) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555735073) (lf 134703328395332) (lf 53332555735073) (lf 53332555735073)) (node (lf 3490121) (lf 909828291207708714) (lf 3490121) (lf 3490121))) (node (node (lf 86871888846986) (lf 1035913683048022044) (lf 86871888846986) (lf 86871888846986)) (node (lf 5570650179) (lf 139646433312858) (lf 5570650179) (lf 5570650179)) (node (lf 893035) (lf 828743704692031500) (lf 893035) (lf 893035)) (lf 3539325)) (node (node (lf 55528357437477) (lf 139646433181736) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436383245) (lf 137998105182220) (lf 5436383245) (lf 5436383245)) (node (lf 206716307161176) (lf 7453277320681902964756) (lf 206716307161176) (lf 206716307161176)) (lf 1116987274916986924))) (node (node (node (lf 13221798021) (lf 12214550582) (lf 13221798021) (lf 13221798021)) (node (lf 4228243495) (lf 9371900852629469298742) (lf 4228243495) (lf 4228243495)) (node (lf 12765570287955625001034) (lf 1130534359360454692) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3277089) (lf 828759099465662500) (lf 3277089) (lf 3277089))) (node (node (lf 9731940489) (lf 900805692213231644) (lf 9731940489) (lf 9731940489)) (node (lf 4228210715) (lf 116555346788436) (lf 4228210715) (lf 4228210715)) (node (lf 6913024067) (lf 7453115184498247565320) (lf 6913024067) (lf 6913024067)) (node (lf 3391835) (lf 909823887121399856) (lf 3391835) (lf 3391835))) (node (node (lf 121506572181645) (lf 954857684640038952) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111478853765) (lf 9372063008604333998182) (lf 117111478853765) (lf 117111478853765)) (node (lf 140203773452495) (lf 101164465258508) (lf 140203773452495) (lf 140203773452495)) (lf 14228217940)) (node (node (lf 88859811084653856798556166) (lf 819749697295401004) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465225) (lf 134700107169812) (lf 5436465225) (lf 5436465225)) (node (lf 1941693) (lf 909809593067241494) (lf 1941693) (lf 1941693)) (lf 1026937269984591883))) (node (node (node (lf 106507) (lf 139650862661696) (lf 106507) (lf 106507)) (node (lf 91880723694654925561987088) (lf 8265042170506912530496) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101305045) (lf 1130507971483648042) (lf 15101305045) (lf 15101305045)) (node (lf 3375405) (lf 8191264186018032074788) (lf 3375405) (lf 3375405))) (node (node (lf 12013756563) (lf 7379517370382741323804) (lf 12013756563) (lf 12013756563)) (node (lf 8523341879) (lf 9371981933915436531796) (lf 8523341879) (lf 8523341879)) (node (lf 65428391780391) (lf 909801896485847048) (lf 65428391780391) (lf 65428391780391)) (node (lf 3359079) (lf 999910180299456586) (lf 3359079) (lf 3359079))) (node (node (lf 6375596055) (lf 954868679756480552) (lf 6375596055) (lf 6375596055)) (node (lf 44535120437257) (lf 1130496974085505032) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023651) (lf 7969786150348663422988) (lf 2023651) (lf 2023651)) (lf 819740903416971292)) (node (node (lf 1400875) (lf 9371846803936382615596) (lf 1400875) (lf 1400875)) (node (lf 48933972369429) (lf 137998776270870) (lf 48933972369429) (lf 48933972369429)) (node (lf 1148555359906676926) (lf 909811792090497050) (lf 1148555359906676926) (lf 1148555359906676926)) (lf 1026943867054456843)))) (node (node (node (node (lf 1335429) (lf 11543085096) (lf 1335429) (lf 1335429)) (node (lf 59926403915789) (lf 1008900881645305900) (lf 59926403915789) (lf 59926403915789)) (node (lf 52232775720983) (lf 138000520839200) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178765) (lf 8781559990880253329434) (lf 3178765) (lf 3178765))) (node (node (lf 253969) (lf 15301640278) (lf 253969) (lf 253969)) (node (lf 34638307581975) (lf 1026926275271098432) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160269275294) (lf 16443179088) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440955) (lf 8191210143922015158310) (lf 3440955) (lf 3440955))) (node (node (lf 12215050386) (lf 8412670146501176623132) (lf 12215050386) (lf 12215050386)) (node (lf 175926222913568) (lf 1026943867054456922) (lf 175926222913568) (lf 175926222913568)) (node (lf 2040009) (lf 7453340364479616499720) (lf 2040009) (lf 2040009)) (lf 3449251)) (node (node (lf 11476967587) (lf 1144030862041055272) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385788735498) (lf 137998104789004) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523800631) (lf 747678904554356756) (lf 8523800631) (lf 8523800631)) (lf 125351036780555))) (node (node (node (lf 4630618117) (lf 116559775957036) (lf 4630618117) (lf 4630618117)) (node (lf 8707655931444491223180) (lf 7822320307239519846454) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 136904298930377) (lf 1103478676735262756) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227927) (lf 972881979022753824) (lf 3227927) (lf 3227927))) (node (node (lf 927837191354318986) (lf 126459138850916) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 9076653869361651925158) (lf 109958277054536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12986944728738600452128) (lf 1130534361910591562) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3490125) (lf 909820588586516522) (lf 3490125) (lf 3490125))) (node (node (lf 18143888236565) (lf 8412724189696705167388) (lf 18143888236565) (lf 18143888236565)) (node (lf 1663171) (lf 9150612004428334268512) (lf 1663171) (lf 1663171)) (node (lf 892973) (lf 7969660049559096819724) (lf 892973) (lf 892973)) (lf 3441023)) (node (node (lf 125905692565667) (lf 1035953265466703912) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465227) (lf 1130488178797658132) (lf 5436465227) (lf 5436465227)) (node (lf 16711884985) (lf 101165002522644) (lf 16711884985) (lf 16711884985)) (lf 954863185889493046))) (node (node (node (lf 319495) (lf 12214681654) (lf 319495) (lf 319495)) (node (lf 11879702695) (lf 1116992771199811638) (lf 11879702695) (lf 11879702695)) (node (lf 12765570287405265141786) (lf 134702523793446) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162407) (lf 882806693040783396) (lf 3162407) (lf 3162407))) (node (node (lf 1204243) (lf 1026906483658653724) (lf 1204243) (lf 1204243)) (node (lf 21072527386) (lf 1026937269984641108) (lf 21072527386) (lf 21072527386)) (node (lf 55531981545509) (lf 666607513789169672) (lf 55531981545509) (lf 55531981545509)) (node (lf 3539291) (lf 8191327243009885143088) (lf 3539291) (lf 3539291))) (node (node (lf 990895282651873420) (lf 1026915279751708712) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1026930679425286276) (lf 1103463281693196296) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941681) (lf 828752500785184780) (lf 1941681) (lf 1941681)) (lf 1138778)) (node (node (lf 100067236438178) (lf 8412580083304722071596) (lf 100067236438178) (lf 100067236438178)) (node (lf 12396644407632502259728) (lf 1130488178931875862) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 69826975227999) (lf 828755799991205910) (lf 69826975227999) (lf 69826975227999)) (lf 9329000534))) (node (node (node (lf 1155211) (lf 123158724870216) (lf 1155211) (lf 1155211)) (node (lf 106114751783085) (lf 954868681233039424) (lf 106114751783085) (lf 106114751783085)) (node (lf 1826911) (lf 1130522265135022122) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 8191327236412815376420) (lf 3211569) (lf 3211569))) (node (node (lf 10182981046450943836164) (lf 8412535038512355262492) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691372719) (lf 125351037190230) (lf 106115691372719) (lf 106115691372719)) (node (lf 1892579) (lf 8191093033839028895752) (lf 1892579) (lf 1892579)) (node (lf 3391851) (lf 999917876880851032) (lf 3391851) (lf 3391851))) (node (node (lf 14966579355) (lf 1026926274868150312) (lf 14966579355) (lf 14966579355)) (node (lf 14564270277) (lf 138001058430984) (lf 14564270277) (lf 14564270277)) (node (lf 2056403) (lf 972878683977744396) (lf 2056403) (lf 2056403)) (lf 954848892238331932)) (node (node (lf 7181033515) (lf 954857686116761644) (lf 7181033515) (lf 7181033515)) (node (lf 12544200349672429731908) (lf 137999044313114) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3219847) (lf 7453223280784909303834) (lf 3219847) (lf 3219847)) (lf 136347495776267)))) (node (node (node (node (lf 1597579) (lf 14227767336) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 1026915280154820652) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106603593) (lf 134703730999328) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293453) (lf 909817289648668704) (lf 3293453) (lf 3293453))) (node (node (lf 385055) (lf 17046683734) (lf 385055) (lf 385055)) (node (lf 1396180759362191382) (lf 1144019866924957760) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 139652943691934) (lf 138003608961118) (lf 139652943691934) (lf 139652943691934)) (node (lf 3277119) (lf 909818389563260966) (lf 3277119) (lf 3277119))) (node (node (lf 2080612379) (lf 85767947468828) (lf 2080612379) (lf 2080612379)) (node (lf 869299194305118384) (lf 1035953265466703962) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61030076604459) (lf 909801896888844296) (lf 61030076604459) (lf 61030076604459)) (lf 3187075)) (node (node (lf 12013854883) (lf 7114244136) (lf 12013854883) (lf 12013854883)) (node (lf 5436432453) (lf 1130496974353940492) (lf 5436432453) (lf 5436432453)) (node (lf 17114800375) (lf 972858889278324756) (lf 17114800375) (lf 17114800375)) (lf 864785690750451723))) (node (node (node (lf 10000343173) (lf 126455380754476) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 8486403093894271664182) (lf 1433647) (lf 1433647)) (node (lf 136354006204616) (lf 1103486373316771876) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195163) (lf 972888576092618784) (lf 3195163) (lf 3195163))) (node (node (lf 3288473613) (lf 15435907174) (lf 3288473613) (lf 3288473613)) (node (lf 9076653868811560468630) (lf 9150593976835685220424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101313244) (lf 134706147213392) (lf 15101313244) (lf 15101313244)) (node (lf 3375445) (lf 8191327239711350259754) (lf 3375445) (lf 3375445))) (node (node (lf 18143888187405) (lf 1026906484061798428) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 9371981940512506298464) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 6272586616372495335436) (lf 1957999) (lf 1957999)) (lf 10470121500)) (node (node (lf 1026915284114751620) (lf 1117019159478976552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 1130494775867523092) (lf 7449731147) (lf 7449731147)) (node (lf 25502253148) (lf 7453367392674450538516) (lf 25502253148) (lf 25502253148)) (lf 100064887128118))) (node (node (node (lf 79791760605864921497911300) (lf 116561118134336) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819226795) (lf 9150593966940080570422) (lf 12819226795) (lf 12819226795)) (node (lf 761947) (lf 1103492970520854566) (lf 761947) (lf 761947)) (node (lf 3309863) (lf 999900283352629284) (lf 3309863) (lf 3309863))) (node (node (lf 1812127763) (lf 6715389547731715719196) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 8412724220483030745172) (lf 1564735) (lf 1564735)) (node (lf 1603340847750348836) (lf 7969660047360073564168) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3440993) (lf 999903583229689918) (lf 3440993) (lf 3440993))) (node (node (lf 2214846491) (lf 1144008871808172072) (lf 2214846491) (lf 2214846491)) (node (lf 15503843529) (lf 1130488177992351752) (lf 15503843529) (lf 15503843529)) (node (lf 811091) (lf 828753600296828940) (lf 811091) (lf 811091)) (lf 15435874315)) (node (node (lf 1035927981531652258) (lf 9371810775139363586092) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5704933443) (lf 1130494776001740822) (lf 5704933443) (lf 5704933443)) (node (lf 1720444884563640382) (lf 972878684648833046) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 123154631229530))) (node (node (node (lf 1155085) (lf 136352864600136) (lf 1155085) (lf 1155085)) (node (lf 12953460909) (lf 1026926274868330560) (lf 12953460909) (lf 12953460909)) (node (lf 69825498701911) (lf 1130507971886301232) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375413) (lf 828759099599880230) (lf 3375413) (lf 3375413))) (node (node (lf 954848892909928580) (lf 7822284264148849655836) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200686117023) (lf 1026943867054456918) (lf 140200686117023) (lf 140200686117023)) (node (lf 2023655) (lf 747672310303211528) (lf 2023655) (lf 2023655)) (node (lf 3285391) (lf 909831583702794302) (lf 3285391) (lf 3285391))) (node (node (lf 999903581552459926) (lf 954873077803057192) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14564270217) (lf 1130511267736879112) (lf 14564270217) (lf 14564270217)) (node (lf 1728691) (lf 7969876222341210996748) (lf 1728691) (lf 1728691)) (lf 1008892084880637959)) (node (node (lf 95669055742090) (lf 1026915279752052780) (lf 95669055742090) (lf 95669055742090)) (node (lf 119311307530437) (lf 1130500273828397082) (lf 119311307530437) (lf 119311307530437)) (node (lf 3285391) (lf 828755800259641370) (lf 3285391) (lf 3285391)) (lf 100066027552796))))))
set_option maxRecDepth 524288 in
private def p29223 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3fe2801c7210c7d40065d981f91ffe30bc05e8fc904b201bc10285bb043e080c6278021004a00d47f48c0d0272021430b85f30c7a400418580b302fa05e41ce8cc717ea32dc06f844b025140060fc8fd51fff17142e08239047a01ec12f8ffc9f7707e42e285c10b76028c05280a7061609f47dd8239047a3ff60cb82029f7707e405285bb014e0c2c13e8c8b061e281405480a3040a17140678399198230bc1938b8f196e3f24151805300ea31a412181e51f753fee1e2849e9ff304a4050863f1fef1c8431141f983f232827f8c0df00aa3fc27fac5bb061602dc7f6c30f076a060c0508fbd0c913f9603c812e83f316ec7f281f919160c6c1858fe1814a0a120fccfcf18fa07e41038c4f04122ecc023807704823f946178fc91fda2e3c7f7813501160294502812f052a0a941518c0d17ea31a406f81911fc13fbe02980c91f9209040398fef02fa05e40ba8cc717ea30347da8ff381be02847f8c6210c4618942f985f70bf6192431f8637030a04a423c810c9fdf09042dd830d06160a8c18785ff18d13fb60238feb819e018a7f4c1751f3d3f960fc8fcf18fa16ec05380ad047e098c12c8c691916081c1048c4f1766011c04581351fca0c1c1878c2f1fc617fe0f280c91f92060c32785ff0cf609d27f2c0a71f9e31f40fc82591916081c62782091766098c6348191047e02c414a82a51fca2fd27f3c057039a195c2f9860b018a3f247f0800300b53f9602381bb00423e7c606816701be3f847f1c063171d3f8602b81e5021607347edc6390dfe19727ebc10b00b63ee6319871f0c151e2e32586038e4218b20fccfb919420c6c645878b03f2180c2dd81bd189e07846348fd705460c327dcc78b0b763f5c185478b8f163ee27ebc1f90c06098c12c8c69191607840de8c4e9f731e94052817d02ea331c7dc8fb29fab0c6c6504fcf80f63f3a79dc07d1e753316300865e8f1702ac059817d02ea331c606844b1fa907e62dd895f12a607e40be8cc5198d07e64ad878f1f9e31f40fb81f90c0620f429684c90f161e344a985bb12be3f3416f8fd7060e0c2c14a80a704c609646348c8b039a196c2fd86251fb6028405f80c517663f7e5c78fdd807a018a7edcfb5072a178c2918fd98e6a1bde39386f69faf3284187895b0f1e3f3c63e81f70f161e344a98fcd063630bc64580c91f820ed41ca8fd5873232da7e9c2a502253f4632f80a10c0218a27e7c25f03fd3f367e48c2e837b06f400b81c29f970e140334fc982ba057c0b08c0d17ea3f0e03c8fc2813b027c04e8fc7832207327e2c49f198d0c261848bf49f8703a40994fc184de3efe05086751f7b1c7c3104fbb819a09bc33a85f30c4202841db8fb29f7330346178fb90b8a170c22588e702ae0554022808e9f7304d409b813917aa2ecc7dbc04501153ed61de8fb39ea232da662c48512a128162dd80a5014e0c32304c1e5102d180e3018cc50b6e3282301c6090b7628b451482df0a0a2894266859309e21bc430187370bbd1826662841b0b760b7c7d586090b1e28127d8c32706151bbe2e085750aca010402184e88c130b7c662841b1f5616ec51585ab0e2218243778505144e13342784fab8b16177c78bcf170b55331666285111f5628a27d7c33306c93eb600c802503753eae66285bb145a14145128593099a3eac39b86030de213c27d5c5bb145a0b7c2ef4fa98b263e9e2ef8fa58e6218247d1c7230b7d3e8641c842710693e7e03c8132998b0b7c6624f9d8792127a662c5bb1e3228ac66289ef0a12289c266858d0b5a3e6e38886090dde13c2662c5bb198a3e662138a049e33162c78c4f9785463282184c2a519410c1e18480b1060d3e56059830a8d2315242f546078c0e1a427c9c2d30d26182438885ac9ee73dcc34941a1833e06842c0460587f21b1c2d786050e353dbe2328f6e9f23161c2e94f8f8b1617827b3cf670d253e361478f8b8e263e2639386809f0f1c4c2d74f858c061c542d54f838e2a180c35283129ef316fc25b8f790e493e062d18583058216e27bfc199004d3df62cb85e08d171ccc3454f7b89661b047bcc7270db93dde0c083148d071a0c18a86030d493dd63988f738e6619fa7b8c28f033716fc0cd86829edf0f5425947098e121582361c7170d851b3636687330c893db62dd859f0bd53dae36a86e30d353da639986cc9ecf1ccc38846cb8e661b2a7b2c7170d053d8e141827b016d154e2a985d29ec30b6c2e94f5f84ba07f236fc7150e2e1b7a7aec41f1eb70f6c1fb4f59802a008c1aa4f5781a6018a7aac38900cd3d4e07280fc9ea301f41e1833707393d3e07e802103813d361388f4b8cae3d2638f86749e8f029405484969e8b0f240bd84969e870b642e94f418dfe18e227bc4f709fe160279fc5bf0dce066e38b8728833306640cd85809e7b0f0c1b04f3b878a0e7279cc59f09293cde1e680b69e6b160c2cf85b89e67034c0324f318e3e1ae224ccb8308962e3224ac49901661252797c5bf06261c9439386a29e5b117c1c9852f1e57113c794c5bf0d9a3c9e39987229e4b09840ff4f238a5e0e4c2924f218b5a136c78fc7130dcb1c9c3724f1d88be14dc10c85bf0ce21c0c3954f1b88be0e4c22a4f198b5a177c78bc7111e2b1ccc3984f13885e16c2788c5910b5d3c3e1f383e9004d3c3617082d09e17116c23c83e1089d3c2621183d506e9) (q (ReplayFast.packedGroup 6 0x2741348309102e4054133901d20ae3f3c80585bb060e0c3418780b302fa154427e8bdf18a2419c6338055048219f4834c3bd20d140ee13385c50b8616ec0aa903b0546281418681d70156005c04586090ff940ee2e285c302aa304c5fd8bbf026e1ff280ec5bb02f20a94186501584d20c2413385bb02ea3fa41868021002a0a8c5d98b6b03763f8e0f38c329f6f033c81d4f4d81c63fa25c8c0a501563eda304c6091e9a2e4409b8b949e9b04fc09c8bb68c132eec5fb813d172d027604e908304ce2ecc00a8fe9102e07843044bb38b76018c03380a90a1a1542304c83b008240e45fc81230ff9027604e90831f9e17142e190091e9a00547f4900b0c122ecc0f2907716c6011c025815716aa2d6409f87fc9fa705e47e94f4d9f9e3f8c7f4900b2106402404e853f05be18245d981e520ee070c5af4845a03a15420e1c5c50b8615942dd8577108a20ec78c812310861ff42db81550206070c273840a8c1318245b74bb384ce090c02b85bb03222ecc1da855109d63d348184fe3a106099c804809d0486071402b8fcf0b76008400d802321160294059817d0aa20e742758fe302ea022c80581bb20ee40544a9895b1f7e0e5481f4fe38036008c059839d0042090c0e280570256402c0dd907712a6256c7df83951fc5422e011801b0042420c1339009013a090c0e280571f9e16ec185830f037641dc4a9895b0f1a3f041da83950aa20e742758fe3a07e31ca04ed08304ce090c7e785c50b8616ec0ae8097210a0c341858295054a0c3c82b80791f3e04bc010801501c6056c0dd8feb20ee3f8c04e5089984205845f6508785be419282bd05717ae057c5ec508582ba30540af816117fa3f0c5f0508384d20c22840c10b01be03645db454580ae189c32e80a10a8a074a7fbc1fb01423fdc333506f8e3e19922fdcf5118e517ce02b8247014218942fd865b0c4217cc33a906ea0ff07d47df507d80f6097c0ff8203040a062c5d9506f8b7641bc7e3507b8e1e196a83cc10b17c141de0f081e516cd41d60bc82a5023141ce32690718e1e183a82ac05703ca4152833c0b920cd41be14a830720db0c3c13a506b877e41a67a88c6082230154050900f0221419e06280bf16d63f745ce5065851a3dcc16950638e661a4a830c0b30619417e03e8398a0bb0a3482dcf8b0b59416603b808ea0af05840b38bf6a033199c80c8270a0ab00b402d50538e4218627dfcfbf04e1414614a8fc69e4f15842df8f270e09413e310812501413e967d285e0a09b3e947c7504ba08232f2824c0470115411e0fd8659208b1c84333504380ae40c2820c3c9205940fe6308b83206203147a6503d8c421c7c30b503b80ee00f404550398b8a170c01e803f02b140de31280a0a06b195c81850338316080a818c191039d40be2e285bb0af215b415d8327060d40b62dd849ea0570084101502984be080a813c3bf204b3d4464150238c6e042a810cf51180d407e02d8003021540761da867ca0370214137861920331c8433b5017807e018a80ac5c50b86055c5cf8c3517fa30546398c79042604e422588e6a027403c05050118e1e18da807c6370e1e189233ec0a10c5209cc300c6010cf940368068c0b02de2f5a806c16702d62fc2805c07100e62ff2804c0cd018a2e1a803c71f0c65401601e808e9fe701547f94fbd80aa00bc061805b01423ef43054ca184c60a8c0eb46438dfe190a2fbc5c50b7602947d843098b8215620fcc5c50b8207e42fb807706123eec1318ca1046a40060ce820299433eec7e68ca09fbf0c3c0c14fd583622bfa7e6c5bb06360a8c1834fbb8612313c2fb8fbb18d23f340f18fde9f9b3f347ea4ff9852a0c3c7f74fe39e9609ba7eac309189e31a40c680570bee01dc7dd81f90b763f8c6458259044231f403982491ff23f541868295039a196c3878625016e0ed40504fd583f217dc1108c7d049201cc02b85bb02fa331c7da80a10c4a17ec32d8fc7052a3f527fcc5f7185e3eec0618fde9fab3f541834fe38612313c634818d0bee01dc0fc82050b8a1704134823504be080c0108fe9181a01c47f18bb3019230ba7f1c25f0bee01dc7dd83b51f6a02dc0be8cc69767090c02b85bb01423f04312830f0bf60c1c32d829503990c262fb8fbb03f208142dd82250456011c63e8c8b00e60904184815d02fa05e46638bf5185e3ed402a80c9014218942fd865b176631a47f18fc11f8e3f9e1878295060d3f8e0f28fe2861317dc1848135008e3eec7cbc07701192ece13181951f2e075a2ffc16702150c2661783091ff22e3a184c5f703f2089463e8bb304c631a41158c8b048216ec1848307061e17fa184c5f703f208ac64581e5044a31f40c88241052a3f9c1844ff98bee011c7dd80629fdf09bc7a581cc9f931c7c32b4bb38bee07e41158c8b044a31f40238fbb0b8a16ec18583271fde3f8a2fbc5f7015640122fbcbb303f23ffc61780bd04b201bc2e285c3200231f47fc900502fa05e40ba8cc717ea30340ab813901be01547da8fc90b763fc4050824918d2075c14a810b0c6618d42f985f70c9218fc0c2812908fa07dc4a3500583f23ffc12c85bb20093fe60fc8fff04b216ec7fc90059faa0c2a7fccbb303f230bc0108fe9181a04e48008c7d0b8a170411d819518d2092402b8025017a3f2403780b302fa05e41ce8cc717ea32dc7da80df0896) (ReplayFast.packedGroup 6 0x16c305860d0e3e1c843108619220e026c121824918fe31bc83390eb040608145d38021010a442609a8130a20f05d460e80c302ee32a40ae80531ea2329403a83bd014144161cc8ca4a20731fc14b8be29f2704d47e1815d17b62f647ef8f92a203057405280b10b8a170411d8c111fbe0a1287fc249032201cc2dd86270cba02840e984eb0a8615447da8cc6a1fb16ec12c908aa1f71b6c3364c39987231ac7fec07b1ff943e615290a6a1ef307418d82cca1a3065c86850f58bb6155462750f382f60452878c39d190543be0cb8238a1db03847e950e5847e43ac628824d21c943ae03b822103fd43a61c1843ea1cf41ac872c55518d1438e85290e19f160a3281ed03d0141437e0238225032e06ea86ec62301413cc605083d71e62188286dc0c31825436606d80d917f63f0c5ef50d798d60b3c63f50d580f64312869c135027241245d250d180f6087c10050cf826a060a857d073030532860ca8ca0a15305e408950a380a602ec042805d20e2186a84bc0df0215421e22d83e108f21142840c5bb02ea096418541e983d2198c38c412f80f217142e18257050a0294068812f1f3e038c0ad431784da0c5a81cc0790b8a170c00a804b008e42ba3b1c2e506251a4e2e285c1047a08ec1c6c25504050bce61685db05e3155461741a9855206a40bb817502ba02cc2f082f30d260b041878fc30b76231c45388c520720bc43b18bf085e316ec46382f101b24332178c0c3114e1d942dd88c700a60aa403c85e1052a042c31986390e3e1bfc32486272002062409a847d026232a401182f1073a02841c68cb4a073229c2dd88c7185a1d8e23e90a9116106a62f082f30d260b041878053055201e414a882b0b7604bc7cf813501ae038c4638765114e23143b19001177640e40d4810aa07305bc0b690991f1d1a063938694835300b431986390e3e1bfc315866b01ee117485287130e4e1c9434086950b7e0a3416982d7041e06a417881faa003014c06181610306042c5d9d0110c991d8e179869305521d942dd88c71f8620ac2e28bd901861d8c5f1832303ce421a3b1c2a91f862f6403c812f026a1784187882b0af215b418d90a3057e42745ed825702c60bc40d481ad2002060c5f090810c9d1a4e17985c5064e15e42b682a91f86178415c825905763fa401081d905be16ec46382d30d261ccc38890a50a162312179c82b0ec621ac179831303ce40e2179d0970d450aa62f0882b0b8a0aa45ff82f316be07946018bfb05463014191876285e70aa41798bb70b8200fc03180a717661562154c2f3176e0aa4850c03f1ead0aa65af90a114d6428417985e10af215b42dd82a905720b0446388c5219b0a3c34486ab0e3a4292154c2f3176e038441585c50b860aa45fd81e317f2012c07e815700ee034485d42a98bc20aa460150a18b76433412c830b02fa428460550cd980a1d8e2dd8762a1970ccc1b050c98cda1b6c30f50c797f24306068822b0509420637f866b03f5412603b80d1045641222b2c7150d490bce2b282f3207316ec463886b05ca41922b2c2f3105616ec60182cd0aca2d7c0f381e317fe2fec7e68c050ec7231c172886a8acb03cc2e185650aee1d8c85f840d082210d43b3c04300cd1d8e2e285c302b240e47f546ef85460c8a179c2f316be1d8c5fd86ef17f2419416f90c08ddf20ac0d881e111722ffc3778f568ec71d943b387630b76231c1798b5f18061784079829510560aa41518bd7180a05b484082f10c721bfc33590c117f206a40d681fb17fa43160ce825d040543062e290c11eae0c8a179c5e118060b0407985bb118e1d9446282f30e4e430e38990a485e7014c2f0829510561a0434a828d05a60b5c0d481ad03c60bc417981fb17f619a4154870f17ae18dc84050c181e617142e185650aee013c023841102b242fe44680f5102142f62508494a17708ac04750b984ae075a85bc5ad216b16fc38987270e49198e3818662a167005401e90af82b604c22f0d0af0bc142c62db82c8a15f16ec42b82ef118d42b60529016a157038408b50a98b8612fa7c9c5c50b8602c40528f930509429e2dd831b060d17862f08856a14b162c2d650a380f204cc09785c50b86008400a80e303763e4e115815a964f14040ee46cf8e4e1b3a2f0d0a50b2e20ac7c982d30d261a5c34e87330e2e1aac33f868f0e760a3414d81b103962c9c85185e0964f3df48538507164e121458650a7964212145834f938b2e3e4a852c5bb118d428e2dd8b51165a121458950a18b76231c453848511351c5638b8714a13f18a4050509d980a3f0c5f4509b9f86300a84cc735212f1c9c34a82d28d831c9c3605095840631ba849c30f14613d263328f4904dd42462dd8a2b05ca276a823c191208e3f1a535c31b180528c62dd8a3105c20bbc54f4a318b7629ac1728a30a11f165423f85e0a11b32941df8caca0cf01e4833508b82ea0c32833c20103fe00840588f9e9f8705cc7e1502f80f240ba81dc079005600b45d38bc9205f038c0a38130a02b1ccc3988f8e9f632ff428f8c06813b0274841449989322d7a04ed0150b76099c04e85c504d23ec2243c125090e302a80ac267013a09a42dd80b302f21544281902e838709041218c50813b09a404e830904ce14fc16f8817202a40ec83382a317f62ecc5b581e71866012c0dd802103852ece01f8bb2a0cf))) (q (q (ReplayFast.packedGroup 6 0xc4488c8c55221243ac37f8b9d0c3a02120f8d11f21b6060c800864f21b21bfc5df861d205e02145ce4003816602c42dd90d5224e043c88e8002821f01cc03a85fa800743541738bb502ea057402981f118de3054061861901421894087870f0006408a30cd0d5016602c42dd825305e631f2087cbb521aa3054061817518de449c173815d014a02c405580530c42189438f870f0c2e192431b810b1f26035c1878311026231ac09a8285021e081404241f1a2260b9c5da817502ba014c0f880032076042c125901283e3444c1738bb502ea057405880ab00a607c4098802101ae042c31c86ff0c4e0284125824d03b2140c65641f180b207c4888817503e22eec09a9127023a06a40ae80530142043c0fa86189777092c1208c7e83e304d4893811d0352057402981f12226043c0fb80a0821f0b9c5da815d00a616ec31086250c4e1c7c38786ff0c9218dc085810f01b22eec8848185207311fc4554bbb972e40bc5dd41f1826a435408e81a902ba014c03f80bb0c3208140f8820d0142188438f86492202065481c81ba8c3302ec0ba815d0166014c04290a30c320dac39086230142092c1268cad0a060d9a893d0d505ce2ed40bb817502ba029405880ab00a632a46168c79018601cc125912701421884312871f0e1e185c32486371f26042c187831101ae000c06c8c8902622f4c1428135205e08140428bb0a24f05dc885d10b224b3d4465a510b816602c42dd83bf05e6331a173c2e702ee0a5404d8c6721aa31e408e81a9016602c405581d7004a1ed41ce8cc70a3e32d2173c09b02ea057405980b10156014c88590db18b6304c834911f224631448338203040a0084012819702620e74619813518c201d417387210c3202145ce90eb18aa0c4412281e71f810b9e311864b01420b9c0c15123813604740d480b3016216ec7a88c610a3e31a4890c4fb0aa1447e015802d173a40bc5df511d87820bcc7da511b84a631f288bc31104e9443e1708182a2170a540588b26a06712ac1eb4bb59f86026c5ef90d517c204740d480b301561ed45fa851f07322fb23dac0b301620e462dd82f389fa154204dc11d035205dc0ba8fc302ba02c4055805301360bcc5ec8be917e2030c12791070f6a442c5da80a117261884311862500561c7c390870f0c2e17d432d8a6103c62f6c8688be103220e44098813503ea0212530c0b101563f1c0e6903317c11ed67e1817505e62fa41278bd90186026c2bc856d038a0afc02985c506462f8c0f283110f6a443a179c05905e62984888c0c32012305a530c2f301363f0c0ba85790ada071415f811d035205dc0ae80b30162014c53081e503c631fc6448c17187243fc37f86390c9e442488c8f9294c3026c0ae8a61049e259287ac0b101563f1c0e68fd7a06630524b2c053203e1b6c32f81cd001600147eb42f3813605dc0ae80b10156014c1798a61049e43d44b2901f0db6197c7e381cd206631e280fc0530c2618ec80f50f585e62984127809b02ba02c402980c301762e5c81790eb1776305406c8fc71fb6042a528c3c11f692596179809b1f8605d42bc856d038a0afc2dd896512da026c7e181750af215b40e282bf02ee170c242847d097e29424b2c2f301363f0c0ba85790ada071415f896494c3026c7e181750af215b40e282bf02ee057405580530b7640ec60e8ca90186016c305860f0c221c7c38786ff0c661934884810b021e296406b847f21e90bce08e81a902ea078c88882f30162078c889809b1f8605d42bc856d038a0afc08e81a902ee0574059805314c243fc37f9119222e05dc17891090aaa331a88cc5bb05ca296288bc05303c6444c08e81a9016202cc0ae817701363f0c0ba85790ada071415f8a6121fe1bfc055851f222e0e6465a511781363f0c0ba85790ada071415f85bb0bb629648848f5118414426327863902ba02ac029810b021e035c23c90f5826204d40c24a618b8616ec60891170b8616ec6268555189e298462442f3a236078c889809b1f8605d42bc856d038a0afc0bb85bb146a44241798c11223243d4626511b83c6444c04d8fc302ea15e42b681c5057e0c3c88482f31822446461a827f20cd44660bb85c30b76445e8688c790aaa31f463a8a61897e176c2558a60a22b1bfc34f4c11982a434460851138186031c61242f3849e026c08e81a902ee057405980b100a643fc37f86390c9e1a7c17a82f31f27057405580531f25442604d811d035205dc0ba815d016602c40558053183a310406190d118de43fc37f86390c9e3e4e085818301ae442204dc11d035205d47c98297013607940f18c7f22233104882d0d118de02cc0558555195a147c8824f9382ea3f0c02985c50b762f645f480c3049e3e4c191910303ca0c4488782ef0f91443e7e18bd902ea2fa4188817717e2441c0ae910d8142188438f867504e93e4e7e18bb5172600ac0bb8bf1220e05d45f4824f17b2030c0ae80530162442c05086230e4217d4310871f0c92182c30b811d03520294055805b038e0e44098813503060214187820505090e467e180b30156008c06b839d00220e445f64bb59f8605dc5f8910702ea2fa41278bd90186057402980b122160284310871f0c92182c8178bb5005a016c0f18bdb1f264122885c07300de2f848758b92a20f0ef47a88bec813705d405880ab00a60a5c81d8c1d0186) (ReplayFast.packedGroup 6 0x11e481c42e782ba030c0c18135031218640be8003014a02ac0298bb701be04e408682e717623134023808c976f2fe460582e7021a035c06c8bb71723012c07e461985c6030c001815d016202ac02981e3174a182c307871f0e1e18cc32686790312060c30c8bff048609bc102820703fe2ff230cc13502fa057406f8137027204341738c8917622f4c121826f040a2e42173c5bb08f211fc4d742e383e20a540be80c302ba429c64f82e3187a2e94307870f0c9a06242558c9885c7000c60180710186057405980ab00a643448698c6d1fe2092405083bd073232520f8c17d0186000c0ae80b30162014c2a281f103520b9c5ff8bf921a22ff487f86ff0c9e300c0c1831b026a0b8a0f8c15d0a8a030c029807101be425c80086330c7204d409c871f0dfe0b8c30586270cba2e940f8831b0c312e9602981e3005e016a30ccba5209230f2084c09b0186000c0ae8053021218642a28c33180a31fc06f9097200218cc09a81390e3e41a45d3860b00ba41240178c409867057408486190a8a026c06180b101561714127896503c630cc0ff8f9301be400409a813905c60c8c1678b9f209230d27c9c003016202ac0ff81a917fe2ff42aa8c0d0a3e4082619c61902ba0424061824f12ca078c2a2809b000617142e18c3317fe2fe4115815704fe0b8a619c5c501be400409a82e3177f09fc19146198212000c04d80c301622fec62d80df0c3240045df8b9c8213000c04d80c3016204245fd8c5b0c322e747c98bbf826a04dc5df8b9118660b3c6284c33840a014c875822518aa30cc12281e7005e09bc02d90710cf13e4e30c8b9d00062fec04d80c302ba02c405581830c9e0bac16786ff18a219ec10181ff21d6065c1028c551866079c137461980062fec038809b0186057405880ab0272060c32782cf0dfe314430e81ff040a00ac04241098006030c0ae80b300a617142e18297180a425403880df021204d40aa81570c32060c02283230c9a1c3c2fc860f1f260174008836b06520d827c9c0a5015600bc85d8c4082130a5c084409b8b760c3c04d8295060e3e4c14b8619021341a4001810902fe16ec85e8495094240ea85ec0a5015600a4015808d174d40ee0018c0501860574029805d0c1e1c3c326903b0309425605880ab0316064484a503b814a02ac135c13702722f241358ba68c3316ec14a8307052e030c0ae813520760614326870f0c1e1864834cca706d602cc1b790cb194540ee00185bb052a0c1c08490bd02fd18662e285c30006055c2dd8295060e0a5c602810902fe11dc061805300ba018401781e50c32440a80fd0bd03093e4e18785bb01360a5418382e118b509ae022808c81370c3c061800302ba0294058805301360b8c5fd8071212e18cc31c871f0dfe185c3058627203e02841358c33005e016c0f38c55050a43941028f93173909ae06180a50156014c135805b005200ac5ce90490116315411281c284d7000c5fd8071061e030c05280b104d631548248285173a0814811c02b1f25407e8348c6702fa316c18890e718a90b8e001815d016602ac2a282e317fe06a41738bf921a2155460683991f610b9e061800302ba02cc05880530b76078c0c68965203e094436d8c0d0cbe408a171c15d0a8a0b8c061805300e2425c31986390e3e1bfc30586270cba0b9c5d081f10056078c02d454581860794121896485cf014c0ae90970c721bfc32e86330e3e182c30b82e3018602cc05885bb05ce15144b2805b04a200140178bb520470744809c4eb0aa1151606180a50162014c0f18285040a404c2a282510aaa2ed2809c071016202ac0c5800504062e7c7c9c13901091516313807102ba028432e80b3016216ec0e984eb0aa22ed42a18545165e048c4a34bb598fa434462742e780a6057484b86390dfe19ac32e862700e2030c05980a5016216ec0c882490142074c27582850aa208140fd90ff0a860b3c0be8cac85c7030c0ae80a50162014c1718071212e18cc31c871f0dfe182c313865d0cd60b9c0f281e303e243ac14290c1040a30d40c882490aaa07ec05081d30a86313a0f8c15d016602c42dd8c390322092405081d3204e13ac2a88c8a81370c3c00185c50b86055c04d82e300e217142e1800302ae014c0ae82e3212e18cc38f860b0c721bfc32e82e703c6079431b870f0c82037c09a80b103e204a42258619187232240f7817d21ad186605890eb2182313461a817d059e3102173c0c302ba02cc05880530b76259402d824304920944002802f1872074487584eb0aa231f2171c0c30006057405882e312ca090c1248bff21d62ff2171c003016207940f182e683e3000c0ae805303e21bfc31c9097204107c6061861103e20b8a173d0c717fd07c632e85c50b86000c0ab80b301560e6401780050162311417381e503e10b9e061815d016602c402985bb12ca0744127825109d632942a88fba85c717142e1800302ae02c4029805b03ca078c0988c4503e343046414131816602ac1cc409b800604d4061810902ba02cc055805317f601c406f90970c7218dc37f870f0c4e1904094809b0732318204dc07102ba15e42b6844b18ce05f415f8c5b21260b8c1ca80a08007057405980b1015615e42b68fc302ea05dc04d8bb505ce000c15f90db18b6319c609911f224631448338203040a00840128131073a04d4630807503e2)) (q (ReplayFast.packedGroup 6 0x2c40558053027631a46068cad198e3ed403880a10c421c7c30585f918fa080c0cb8ba5189d17e600182cf181904ee098808d02f20444001813b18ce32a460582e30006302c038815d016602c40558053040600940c58197073a313465a81e3005e0efc5cd413b826202340bc85c50b762e5c191813b175628c42fc8c1318b6318462a85db151d17e60588bd30bf207940f18c3897a717140bc8323016202ac2dd818b031a42541018c390bb630546398a8f8622112c54745f987820574029807101421894387865b0b8a05e419181c7039a0a545f485db17a617e4610844b02112fa627580b3016202ac637820317b700941b44bd38bb617e41888bd3021117e603883c10b762a3c2fc8bd38896320a5d5c5c5011a05e419183c1000605742dd8bfb180a2fdc5ff85db03ca0c443e485f8827702340bc8b970782000c0ae807302762fec6028bf717fe079418885f8972f0f040988003172e06a45fd8bab1ea23ec25d5c00302ba02cc05880ab00a6080c87590d1004a062c5ca8bf900de00ac0f18b9b814219ee0e3862109d61c7c305867a972f0f04098808d02ba02c4055805300e20284312870f0cb604ec5cb8c13182a304410181e3004243d414a8116972f0f04098815d00a601c4050813b1462189c37f86d90c421c7c3058617011a05e400180b101562e5c5e985db1736112c63981ff21d608148118baa97a701c405880ab18de07fc875820520462e9a5cdc13102ba12342558c75000602c42e285c30b7643ac8688157126a04e45d28b9a972f17142e185bb18b6318462885db089643ac0ab8b9d027224d2518c0b3016202ac1c5839d004a080c2fd413b878204c40ae805300e2028431187210d62199c31f808d02f202cc055839900e20f040ae85bb03e20b3c62d9095194a112c28f81fb165e0e5c2eb813a83e30b3c60e4131811a05e400180b10186031405d8bf7183a2e5c60b408d811a000c5eb811117e202ac05980b102622f841018025073a2fb42258bdf032e2f6c0f185c317b22fbc25f84ab1349071e7e881ce826302340888bf1220e2f7c530800317ae01c40ae80b30162014c2dd824902622fd42a884eb038e073c32f86db0c5202840638bee838f07942aa8be2826302345ef824902222fc48838a6100062f5c038815d00a616ec0988bed0896147c59785d717b2030c05086230e4218fc33386b103f60e5c09dc537001a0cbc1988f27027604a2088c08d000605f40bd8be917ae2f7c08881e503c62f8c5ed90d103e10446046817b17be05f45f48bd90af215b415f811121260424530800317ae01c412780c302ba02cc02981c70cbe1b6c31480a1072a417c5f641c7849e0b840e64111811a05ec5ef8a6100062f5c038817d17d2093c5ec80c30af215b415f815d016602c402985bb0222073c2758a310aa22f8c5fa8f5117da0efc05086210e3e185c0e34a3194c2000c5eb807117b2030c5f4815d00a61714134832314620bc45fa85430bf1298605880ab031606441018be08223014c046817b02fa2fa40018bd717be2f640618111049e195c38f867514c209d48814a6182f602340018bd702fa2fa432f86db0c3e071e0e381f1859e2f820e3c00302f62f5c0388bd9018602c405581ff21d608148118b92822301c4127815d016602c40558a610cbe1b6c31480a1059e2f841018025073a2fb41db8bee811b02340e381f102212e5e5cb90eb059e3052088c08d022230722fcc25100a6031488642f1848602cc05885bb0aa213ac0e782e79e9609d2088c08d145e30b417381c700062fdc08885f905e2090c1248c17182a2ede13f8fce85e3000c5fb807102ba02cc05880ab00a616ec60d831b182e03141788c2f0aa213ac13a86790e1e196c0e790311fad0bc660b83c120fa17cc60a411180062fdc06f807102ba07940f18c1b182e304408890a685cf023400182e7145e0bc45fb4a2f82fa3072178c0df00e20b9c18781c7011a05742dd8c2d145e07940f18bb7060e306c60b8c1102230a54889824905e20f040888417185216dc87b4bb782ba02940588053212a31fc620828521a243042aa9105040a31bc5d38cad049202ec1e08ff6945f0234173830f0bf2307233dc36306d6017a31dc7270e0e158230cc3a5194917e60e3808d016216ec18382951ea230842fc82430492305c60a90eb172e0e9461245f980a6057487a865f0db618ec84b42e7838e02340f8c00303e22fda171c2cf18f107c614b824f02ba014c84b86390dfe197487a81e503c6305c1678c10838f0234609410985c2446204dc5bb145e0bbc547408d8136042404681c703e20a548538c5883e3026c084808d02fa319c0018bfb0186057402990970c661c7c3248189095631920e3c0b3016216ec8908308811b05f4061800302ba02cc055805303e20b8c30c808d0c9a193c38786ff0bf2183c32d86270cf60b9c02d81e50392071c5ff8c8900e2037c0508011077a0ca487842e781860574059805300020b9c0f281c9191202841de905f19050b9e06180b30162014c030836b05ce30e41249031174313ac1b342e781862e82046c2e3018605740298189030604d417386330e3e182c33a8bb700b600a4015808d1743090c13a408d814a02ac0468ba0976f05f40f28c8909563212173c15d018606242dd82e302fa000c02982e703ca2ffc64480df021a) (ReplayFast.packedGroup 6 0x1c8435881210b762c9c2478c4d001a176c5978abb06be2cac2cc84cd0a26145c29789af164a2cc40f18f20801b05a41da80b5015e0484038800c891f3d4431386ff0db2188c39086b1189a05a41da80b5015e0484038848f001b003465a8c2518f1123e2ed848e964f188438f860b164d31361678112964f014c5934bb582461cfa5d7c0a1201e04325cdc5bb04ce44824b2c11d0b76057c82b8c1d05620c321cec07d073919ee185831b1931197e123825118a918a65d7812518e917ce030907303110bce2dd82f289df011c04942f384ca0bca276c3cd1981121e001902c82430484001904082271894387865b18fa01ec8628c6905be04c40018053176a09540f1818d040607340108295052e044c5fa444d852e25921c7c245049e3152129c5bb04c2448210ac5bb0006071e1e6849e82433d4433d8121018e32f2092c25521d50486092867b198e32d41df81211952071c63c851f042a319c5cd8308842b049433d8cc7038e31e4038811d0b76049c64481e5138a121c2f94127800616ec12c81270615071e038800300a616ec03d90c504be319c101830d04a2062c0cb8295189a078c0e6865f0db618a417380a0824319ec09090d505c5048633d82e30cf6319c0928cc7077e01c40b4805304a60284223844d024232240f2807b04a63efc10282010316065c0e38c4d09de13b410a8f26824301ec31187210bea188438f86170cf601c4029825521d607fc1018bb1040a062c0158085071e04840084cb79f9a3262656c1f9195919ee7a8867a873301f405a8398951f0b3c639467b824a112c65b8a5102d601c465980c70cf62a3c63982cf194a098c12c8c6119063d2e0f285f2951f170412a85588cf7112c65980c7024a32dc528816b00e2000c02985bb151e3d2c029807b218a080c63080250316065c1288c450142078c017867a951f112c65980c7024a32dc528816b00e2000c02985bb151e3d2e639824d01421894387865b059e3ed4186830b052a3d2c63082a319293d2e0298fc703ca325418d8c82951f02bc092844b196e29440b580710006014c2dd90c504063184010818b032e094462280a103c61894387865b039a0a54089830d145e0a5c65247b5a0e219a2173c15f185905fe0f282e71f8d049e18d8c9e801b014c862820318ce065c127800d189904960928123024e1ed40bf8f4b04ce2a3c6544f4b97e2000c2dd8a8f19520c341858295061e4004616417f811a05fa61ac207013905fe0bf844b0f6a049c09180030b7628bc6528267061a0c2c14a830f200230823dac1250f6a2a3c6548267203a327a5e9c3a517612a3e03882cf18f201ec862826103e2080c6338cb50316065c1278c4d03c632f402985bb018e0edc0e384eb079615423dac44b02fe02346528267203a32520bfc44b024a01c41678f9300f6431413082030316065c0bf81f180f609841018025078e0e720bfc0530b7632cc6308c450796031c1dc824f03c6154427581c6811b01f41e38398801b02840f1802f0c4a41c402f4003800600340638c09001a0314061808d182e05fc7e68c1a82ff0034061808d21aa07c460a400d811a02cc058800d1ea20e4461a400d8f6a00340be8a8f02fe3d447f9417f951e1ed405880b3011a00340be8c1102fe000c86a900b02ba014c05086210c461c7c390860b0d622f4c7a882cf194a41a46128b27800e0172547c7b5016202cc046800d02fa30440bd90d51e962c9a006c08d21aa00343da80b1016630440fc824d151e3f34636400d8f6a02345478fd702fe000c86a900b02ba014c050800d1f9a07e47f88f510006023486a900b02ba014c05086230e421ac4310871f0c1605fc80f8c251929407e05980530652001c1b0836b00b93fc6046826ba1aa31b2006c6230e421ac431f900b02ba09ac094800d1fe20b3c6568f51184a32927f8c6270dfe1b646378c1518f231f42ed848d095631d2135c0a5015604d47f882cf04d630727f8c5bb18de31e463e85db115528be5f8844b17d905fe04680b3016205fc0be8c11145e3fc47a883911fe70b3c8464ff1a1aa0e447a54c119822092c12683911959304686a8c6f07222fe2517c003011a4354805815d00a602840bf81231822188438f864902ba16ec1678a2e9823189438786370c421c7c324817d011a43546378c1118293f9e1b583609e9717ec1df8c7c9e632fe47a54b278006023486a900b02ba014c05086250e1e18dc0588be1212e0a54593417f8006023486a900b02ba014c2dd8f931fae3f9c0bf87b503f2093405086210c4a1c7c38786490c6e048c7f88bf11e6230b27f8c123011a43547c980031fce05fc3da81f9049a3f5c805815d08963d446108ff317d93f9e04690d51f2605e41678fb49faf02cc058839114a2442a7dacca91ea2112c6524f938bf6112c63c4f4b98de09346564a2fa03e28ba798c1831fce425a627c407088530e6029810c986b023486a8003186706a4614cfb11819309628f83969823000c04690d517fa0574029817b17c2443c84b4bf98496446a5f4c29503ad2f4e1678cac975712ac7984b9b9f9a327a5cbc62101412a3e18487b58f6a0232518cbbb048a31ba2fcc3bd204104ee2aa8bfe811b02cc2dd80b122420232088cf51194902360468179022204c6098825104a6316a098cc69049e32b2088c131011a05e4088800302ba)))) (q (q (q (ReplayFast.packedGroup 6 0x794226435f8186031460b426b80f2000c09980e318d62f0482a8c5082e32eec5188c6a8223001c0d4855504d632b40b8851f022105c6135817104aa31ba135c555000609ac1af90d504ae123c82f84ec86bf3d442aa813104d6000c2bc856d0b760d7c7e1848f057e127c12a8fc3000e06a42dd81090d6218e42fd912518c22fb42ed829703ea09e44e8463980f2000c09980d71f86001c0d4805300ea0efc28f8c5117c20a5c08586390dfe189c05080c318291ac6003810900f2000c09980d71f86014c63e8cc70f4a01cc52886390dfe189c35880a086bf000c1af84ec8d63030c617448f8b8a170c24744ed800e30ca135c00703521ac427690d504d631d428f8f5119651f965f09001182913b600386b109da042405a80af0aaa000c0988c091f8604cc01080d704063d44889839089db02d405780070352000c27683c5181232cc099851f0042080c63a46b1816a02bc2aa80030fca1ac4099802112cb14040ec47e5800e0f2408485550262031c05a80af00061ac47e181330042035c1018f5107230ed400381a900a60e4403980a10c4a1c3c31b87a50a3e31843148bec8f4b014c5fa862918d10e461da80b5015e014c1c88c5117c201d414b80a1201e41e2358c007035230347a88fb1180e04941d28b948cf705b45fa8bed0cbf147c5f04629852e042a247c0791fca04cc07180b701a2056a0b8c00700063014637807902e10e460038003180e31cc0b8d02b026504260b6817117e23f0c6054007800e030c0628c170212001c0618b268213001c06280bb018e321465382cf0c51017e24f8ca8800f001c02f80031ea232cc1de904a8137042404d42158b8a32b463e807b218a31a41918c2f03ca0c444b9416ba04e322a090c3b504a5001e003830900be04840898c64824308540b58241000616ec09082e784ce0c3414a830b061e05fe029817e82d70484133821500be000c2dd830d052a0c2c187805318ea01ec8628fcf04063194102818b03ca090c7f7412180be05ac0904275831608041028fbe8243001c184812100be0b9a090c21500be319463a8ca7049e01ec130820303fe05a40c582050241085602f80071909017e02f83bb076e123c10a8fb280bf001c2e0805f0ab10486038805301421894387865b024207947e081cd052a042202fc05f07962e6a02fc05f02270f2c179405f800616ec1e5811304ea0f2c03880530b76017c62d825303ca090c63784fb0aa202b40538fbf040a08241038ba71882011c047405f859e09d412283cb04a6017c27d836b06de0d8c1998c7084eb001c1e5825321ad017e038805301421894387865b0c421c7c33a860b18a231bc0f2805f000a0734170827485c704c432f8fba824f070c1248c54800f001c86a8257024e0ed433d839105c632b41df86b085c72944001904105c51ac682f8cb28cf70ed41dd83b705e63eca0b5d0d502d50b9e1678ca684d70f2c6604127824e001c65b8127194e0b3c093800721aa31d20b5cca7059e31d2093c00704ae000c093816912c9044e24f8112824f049c1358007000616ec12b830b02d604847b1827f0fca07d43d2412782d6001c00181270cf64104654412780e2014c0b5800704ae304405086230e421ac486a81210b7615540938c6f195a3d441738ca48cf7435400185bb093e0b8a093c6270dfe1b6400390d50242049c62646198c322e9a0b5c00704ae435400185bb02d60b7c1868fcd12ca0a5415883cb03f201c40298c6d049a0284312870f0c6e425c5f3426b800e3f3413545d7965e2c6423f8afa891b09fc047416b82d60f24089416b800e43542aa8f31024201c402985bb0142188c39086b102d631bc6568f510792329465482e78a3e2cac597832f0662175c1d083a31e4d05ae00390d50aaa3cc403880530142189c37f86d9024231340b582cf079231e20b5d0d5024f176c24682cf09563052089c16902d632a2003c003000e044c2aa8a512095044e1da902d091d001e089800704b2000c2dd867a8227000c09390410225049e003855503f2096400185bb06160c6c62c800320822c9c00185bb04b20c2c18782e7024d2c9e00185bb04b20c2c18d8c1a85cf01c402982510142188438f864909560622089c16b05cd00361248fc6800f001c65380030b7600341da849f0aaa294466383bf224900360b4800700e2014c2aa81310142188438f860b18ca0b3c63a90d1174a3122003c007000616ec24f83c9000f04840388053001a123c0898ca918b605ac7a88ca50aaa04c465680a10c42188c38f87210c161ac459583291fce001a247c3b9076e4492089c00d0aaa04c47a8807102d2014c050848f059e189c37f86d902d204845938112891f0b3c7a886270dfe1b640b48121000616ec089848f0bb6123455d84a706be17ec63b8377073e31c21afc25500f607fc007c281016d0036090807100a616ec1da800d195205ac7a883cb194a04c465680a10c461c8433386b11656003c197833106be31bc28f8b2f03f6175c29b83a11e4d2f4e1d28ba696573094637835f874a04945d340079ea232940298329000e0cac02f8ca303c631041bc84e7009e0d5a006c3b5024201c40298169079604c405086270dfe1b647a8835f001a31341678b27891e176c1ea848c891f32d463c812517a50d7e0b483b518ce31a42ed848d0956304a006cf510c46) (ReplayFast.packedGroup 6 0xf47f5409780be17142dd8323038e0b3c2e184bf18d6305463c8c750622112c2558a8680bf017c6038097013e04945ca83a51811025e134813a80bf017c05880ab0006094c5bd8097026631ba04bc05f04a6316c6528555195a147c8468131212a015c0018b7b00e2057405280ab012e028431187210cce07ec10290050c32329a13ac0411ead09c601e8f5684a7094c0018b8300be02c405582cf026631ca129c05f016202ac2e285c30af215b412982bf04e20494101815702d6000c5b58b5b16c62d5414b813911f60e4c479427183f2017a135d0ad0c1107e60d480a51fba07e2129c05f02f6155413580a504a509ae2e184bf000616ec5c78499171a2e1c5b185db09562c72129c38100d107e61678c75074a2e7a0d4c003059e2dba099c16b0405017e02f807b04aa080c092816b000604cc5c1416b81a6005c031413380062e1c1d28b5482131764224405f80be155404f9041021232947da8cad0a3e04466548c1d0b8612fc65384ab16310426167809f98520aa204bcca701963072046c00316c6032c5c3406b808601aa02fcc7518e6000c5b7839f074a31c45cf80431fd5001e2258c9e800716ec001805f0222025c131830b061a0c3c14a82b1000e023482b809f078a123a046c08d000f017c04b80030b76098c18682a306161714193810900be025c00185bb04c60c34158829506160c3c86a848f000e027c1e681f88213017c04b80030b76098c18682b121aa0444806827109d9025e7a8805f0006025c03c8133004240a404b8fc300be042400381f8824f1bfc31840078222001c0d490850a3e4222084c05f000616ec133830b061a0c3c14a81c7013f01e4001813301ae3f9409a8fc30222027c800816f1859027e5ec816517e1025e0848111012e027c02f80070006014c2dd8bfb17fe0794093807b1f9e097c101820506160c340c58ff8824f001c0888097013e017c00185bb09da0b9c5fe41119ea2444c02f8111000616ec131830d05624354093816b00f2000c09980d71fca04d402f85bb061a0a54185830f000e06a40fb87e482d7001c0d481f717f9049e02f8111000616ec131830d05460c2c2e28127064e01e4001813301ae00847f2813500be16ec131830d05620a54185830f21aa014c24787e501520ed40398ff5014205ac5ec412780be044400185bb04c60c3415180071805044602f85790ada04440938fc306be08fe84090fd06360aea093c0c3000e2fda088c05f000615e42b685bb022208fc185830d061e0a5412980791f863f9409982bb026a008406b831b0406049c3f2425380be000c2dd823f0616001c5fd824314d62ffa088c05f0006044403c8133004240a4129810900be001c0d4805300b209ac0fc8b27077e41ac2a185fb03ca07d481f426b84a60ed45cd805e84a7044402f825304be09ac039807518e509ae00381a90212017c088825304be099c59381f900a60284310871f0c1609ac28f8f4b18c1094e03c80030266035c0108fe5026a3f0c02f80530b760c2c1868203061e0a543f2807301421884312871f0e1e192431b818302162f62088c109000e2ffc6038bfb022208561db8c08822307940038c0700ea017c00180530b76028483e862509da2ff438782670cb64144186410980be001c00185790ada16ec12c830b061a0c6c84d82ba80bf001c0018109180a01e4099802300be0e6c652405f800e042484e8c0500f2000c09980d7004204441af81a900ea017c62d90d518de05c428f8cad04ca0854129816f195209c61e682f284a7014c0b580a0842b0ed4179416b80a61894387863717d2042a02fc0070212427402f81611839017e088810918fe001c6028079000604cc0718bc906be4154305871f0c42090c03a80530b7602841da83bd00bd04260888109011b02341844109800e06a4129810921aa13b47e1867b04a6042486a84ed00f2000c09980e301ae008c010811106be3f0c5fc80530b7605ac5f68bcd18e600b4039821501420ed4528849f1969085602986210c4a1c7c387860b0c6e0174085836b052a08520b5c253021243542768079000604cc07180d700460084088835f1f862fe402985bb00ea05ac05083b5077a0efc7e2416b800e06a486a80530c42189438f870f0c1618dc0b5851f178241e4016829500ba0dac10ac1d7016a0d820b5c6210e3e182c0298bd5005a01741b5850106c9042600380030b7605ac7ce810882d70444129813104e20d7c7e1816b0f4a40920b5c2530262044413880791f860d7c00181330042035c1c88007035209d40f7848702d60efc1ca8214890f419c102807500f2000c09980d71fca04d41af8fc300a6028431086250e3e1c3c30b860b0c6e121c314911f010a2e7402d82251fc518a603a8a30890f014c5f1862918a909d631c84870d6109c60038003181a13b45ff8c0717f601d41df827120820422138c1e5018a01ec003805301421884312871f0e1e19d432d827117ae0a5c13a81cc84e30794062807b174e0084100820504e12e9e001811496570c440c1465f8cbe2fd2593cc8318d6147c6454a31840a07940298fbe872302d4101839084a70f2c17981110796094c03c80030266008c2fcc4fb06d1094e1c78007000616ec6038bfb093e001c1298bfd035201d45ff81e5018a014c0848c0b0bf241fa224c449088a3c9a3d2cc6117da)) (q (ReplayFast.packedGroup 6 0x28606f816700e2015c09486410c7e1c3c390860f0c46192c03080a1038f06141e98efe811b0234135409b8cd2199c38787210c6e188c0fc810c811b023404d8ce71c0a37340b685451bdd044e0e38113011a09ae73d8253859e37f2125c1391c4d023614b808d1b99044e0e38113038e026c11fc2cf1cf5026e04d8215859e3aaa04dc2cf02d2376404d8d0283f3120c05041c79d263b247068eb31a2e35e41218071032207940628209024b40640fd41139bfa339c7028d451c02015c12781e500de0824823409b8a8a38aa046c297059e3762003c05f0af215b40038fc3047d001e02f85bb011a0c1c5db808d000e017c853811305cd001e04d82a900be09642dd808d061a05f485385c50b86055c092800704d624c2003c05f0b760c340be8006824b000c24c81f88137017c04690a705ce026c089c03d00be09642dd830d01560c1c502848c8137017c04690a7180602342e285c300be055c04d90a704b216ec186817d060e31b425f827f022607d44734113822630b409c8bb0822716ec0fa8a11140e042623f89fa8137017c12c85bb061a05f48538006811b017c12c85790ada16ec04682bb02f20c2c5db809b00be09642dd856d0af2023415d817906160b7c1388109022611dc15485c50b86055c06985bb202e18244988947088e09fc4768537209a251428b806882270aa42e285c302ae034c80b8609000e24c2084c393011a026c06985c50b86055c2e08c6d202e18240fa810911cd026e173808d852a017c12c80750b760c6c87c830b20ae02ac052817d011a049402f82590b760c6c18580a501363f7402f82590b760c6c18580a502260a1204dc2950136017c12c85bb06360c2c0be80a521f2415c088807500062dac5c68b6f077a09240c88285040a07ec0e3866683f3000c5b182a90b8a170c0ab8b55027224c204dc08d00be09642dd831b061605f405280ab21f2415c03a809b024b43440928fcf071a081400b806300062d7c5b1849916ce2d5406f8035027202f404281290c2e05c638f863c8137017c12c85bb06360c2c052809b050a3f74089c5c50b82042613a823a8137000c10a408d80be09642dd831b061605f405980a521f2415c088826900ea0b7c5ef8bd717b229845f88a2f077a0a14102809b17c202341248a8b03f62cbc334866d06261c3c36d86a30cb61acc39381d3072e1c1c2c9832f0662158204dc05f21f209642dd831b061605f45eb8a2f17b209a416f85c50b8604940ab8b93027224041d683ab1e5d023603a85bb17c2197c124855117de13ac0658fd103a5017e04d8c9500be026c647405f80be04742bc856d1f86026c15c85e1011a171418f82528137017c00182b100be000c125808d03f243540b885c50646017c08980751f86000c5b9900916b62d8c02a816d062204245ac80d905e205dc5c683bd01421884312871f0e1e192431b81890216043414a847901350bc60018fc316b6015403a85bb1fca04d40c1864f0dfe189c05083b5077a127c5c6410980062dbc5b985c50b76170481780e316aa08e47cf82092122274c0bb89df0a3a14840848b8c8563044c5bd424b82262e0a0fcc05f1f8615e42b682bf0b8a023419182c28227092c0fc85c50b86018c7f580a50225092e07190ad1f3d027e06c810a811b017c158805f013e023485c80211f3e04742f0824b002e0294031424b813e43540018b83042b2dbc2aa851f171d023602f8215011904be011835a811b027c02f8003170615545c7800321aa2dbc28f83bf04963f0c5ad805516c6058c03a8257170e023405086230e42199c178812f040a07ec0c78b67074a43045aa42f18c4e1bfc34f824b00062d8c0b18295061e0bd42ed8b8d02ee4102173c00316ed027e02f809f0563000c10a8b7a84a70e4c04d409f80be3f0c2bc856d057e027c10acf5703f300fc03c85c50b8642ca089c15b1fc9044602a805717bd027e08e85e11f8601e400185bb16d62e0c5ad82970aaa2e3c28f8b6f04aa080c0108f9f072605dc52c85db1719017e02f90d50222044c04f411180be04440898308835302940b5c0a9093d0446088805f0352095c0b58964835343540d441c78e42188c04680a0822332940018b7b01a6329c1cf8ca3012f010c031405f812e301c02f8c05071e2ffc5fb8309180a2fec10a80750192058c02b83110cfa08140888bfd024301ec792411183ea0aa204bc09700be32941848c5b024204420c5c2610aa104ee020806482430f340018b7b0b76329c81680b1014a15440e38bd2822330740af807118fe032402b824319520ef405086270dfe1b64225853f0b8616ec65384bf022212ac58e848b0b2a177c39887350e661c9c391869505a214741d085be812f017c184809704c201ec101819703fe081402f838f02d201c409d8c6119063114610805703c20c4406481211f8104ee02f809700f6098410181970316005c2dd81f9014a02cc2a882530276000c5b58b63201241dc02b831105e1094e00b800302762dca0fcc5c10b8a01ec13081ff0406065c11e8017040a0e3c0b48071000604840fc83cd016e033c1298b7283f31714191838f02d201c40fc8feb04a7000c5b58b63201241dc02b83111f8107e62e185bb182e322422584bf190a12ac54382e51639025e54781f9012d071e01e813b8a1a019204bc097151d04ce31380a08263) (ReplayFast.packedGroup 6 0x167420a81930536181c2b046a9880e139c350c33306b11a7e02280928d3b063c01781fb0f6a016a01ac035031e1a5604290c903f5197614a82a50bd2375232ac5bf0cb60c522f6c05b1f7217a2179c23120b10ad614d868b0cfd07e61208207031e071e80c81fa82a71954334408d83f2071c0b7808d1d66359c71583111c0204e40b481531a060794015825282a7359c71583111c0204e405f80710486054a046c16f0486071c0c882b5208a19dc0468e0d1bde351418880bd041209ca046c16f011a0a540c88243038e0ad4334907b039a07940f090fb0c3e0bcc2b9c2cf1a2d0bce24080bf04120b3c71a8e6302720104179808489030b3c6bc42b583f60ad41048d44871f038408a42f58bf63d9414642bd81c22e4215ac1fb059e08246bc41c7838e07e60fc8ec8838f04c40b7808d038e38047598d0302d238ac18885ed1b560a542a28dd91d660c440f28243057a0734002818d056a094a15ec2950a8a37647598311018a197466286190c26060c5d282b5826a0ad472541c782de090c0988057011a0a540398191057a345c7068e3503ca03142a2815f041600346f08dbb0cb2197466290450c32184c84f81fb040e398c15a8135018a071c03042bd857a07941678ce6857b0644039824300ae0a5400686590cba33148228619222a07ec167820719ce37bc6fb80c5071e0c442a281631b220bd46e6909f01c20ad409a8187090243cc70a42b581c2011c07e423f856a15cc15e416f9bfa08fc749409b82de026a1d0c05307410e5e120839682ff090c0bf469182c23ef2347c3b920651a2603790a28cf7012c7a7409f82c2027a33ac161187115160b085448933000c24c4673809606ea2fbc0a70bed016e029805a80bb014c02e406180a601820e6c057039907ee03981fa825301c4094408580de02120e8c05703a1074e02b81d2839f015c0e7410d80aa0432085c055021519c638b87088cdb1c5c37846678e2e1a3a332c7170dcd17fe39385fe8cab1c3c32a462f8e1e18ba32fc71f172d17be38f85ee8cb71aac35446578d561a72329c6ab0d11193e35586728c8f1b8c37046418dc61b5231fc6e30d8d18f637186b68c731b8c35746378dc6191a319c7030df518c638186f28c5b1c0c35a46298e061ab2313c7030dd117ce39985f28c4b1ccc37a46238d421af2310c6db0e01186637f864e8be31c842f8460f8e42194a2dfc72f0b7d182639685be8bff1c942df45fd8e5616fa2fdc7290b7d158638685608beb1c2c2b045f38e0a1582008c5fd002117c62fa80108bdf17c400842538186014c12945ed80a6057c06281e5005a04dc12945eb84be080a006c057001917a606f80550bfd17862dd86908bb301ec7af45c180963d4a049c07701250e6e03e839a840701ec10141fd80f607f20ffc07b03fd080603d82008b7316ec2f745798b7617aa2b6c5bb0bd1150e2dd85ec881b161c206408b80ee022a048c077012113a62c284e88827161c209440f8b0e103a205c587081510462c384108a43160c2dc412d80f204b2003c38b000d147619b8f3c89df010479944ed80062e32247c003171512360018b828917000c5bf448780062dca225c00316dd11260018b6a888f000c5b343d380062d8a1dfc00316b50eae0018b5885e3000c5aa412580062d7a046c08d024a3a4c7648e0d1d66090c03881911c6a03241d58d79041204e40fd866d0db6187c0428029005600dc1788d1687573b2471a8e0d1d6604c468b820b215636ea1cbcf4903f5082e0f280c902be0644038824300ae036c09b802d20aa182c306860f0e3e1c8438785f10c7a195c332862d0c9a004409490311f8e07ec07b8185099e0f942cd820b08c63c9a129d0af00b504960fc8125011a094c7008e7b1a0605a47158311072e42ac6d543a189620dcc2f94397818a04dc8579054872b1a141c8c7030ce1094e092808d04a60b3c6738def071e42ac6c8438f83ca031412290550c1e1c3c33c9116871b031482a426b85b208d2092c1f9048a09ac0928e0100e238ac06483110262359c09c8153871e0e320a8c1530ba205421c7c0290082392c0f0821320350e366b382a980ce0e1c154435f87723ada092c24500e6064409882cf1a8a37bc10481fb0cce1c8433b812503c237dc198c041065f0e040334309861204e409b8d328613354409e8d9c824b0914064831104dd023604681251d263b247068eb3048601c40c88e35019204c46bc8209027207ec33686db0c3e021401482f3806e0bc677e821586f6019a092c12503f308547024125826209ac0928e011bb2359c05f8e2b062204e40fc42a99d6e0ebc75a41f982d202845d98182824b06440398245059e35146f780bf04120c440fd86670e4219dc1394113858638c2050c16900ae0a5c84b408d822602347498ec91c1a3acc68b8de1014203140c8807103ca090c09281f91b760114062819103ca090c02b81351c6a0aa45d2805b00c2398c018836b1dfa0ac619984e706ad0aa606f8167018a01c4305860f0e3e1c3c31986650c9a30e40fd818504163c2c22d8f28811f01dc102808e83f3037c062819100e207941218057005a4154305871f0be2413c00883b5065207e2050c0c5032201c40f282431c6a028409a8125824a01dc102820709de398a0fcc05703f20da430584eb0e3e40d20fcc05b00c200c41b590cb1df9))) (q (q (ReplayFast.packedGroup 6 0x43740c283d11b8a43b46f14691805234e487686908587015c121819103c20cc41618029065d1a46699803b042a35f2198c2a7199e0cc46ac438d999e338c01990ed19b90b0e06f80710192333c10481390c5607ea153c0c9027208c61048694817f37bc0018e2a801337f40048e7a800b0234098848d017e3a047028eab1a1238bc0028ece838f19240c1828d1f121a8c189411f8b6e0b3416482a7061e0a5409a9000800b030c0af8077000a376c152817921da36bc09b811f03c6394402381c70585047e01680c302be01c4124856100b60c3c305811f014e0732002c0710492064402b80df000a078c7288047038e08c40188ecb09ce06f40e08205004a07ec82290dd076a0bce1bc836084630174305865f0bde0ed41dd83290bf23b520e3cc8106d60dbc1b98ecb1da2139c2db851909c613fc1ff81990381001606f807106820a5400280311d96071c305806106e642c476841c78492015c7e4865f20860ed427582f2800b09240c8805700b6182c7e4865f0bde410c1da83290009047e063824900ae016c30586ad0cbd02fe098808d017e39ec68180570486079406282311b5643b46ec8e2b0a8a0a5475b90ed1bb238040b3804500e201dc1c681c707760ee405380a51d7a047c75d438d8cbe1a443058e4b00b60184018836b06e63ad43548eb88463031470080710486015c16f80db005a38ac0af8137071a182c306861102e2197c3018619025203dc0c282d107ba117423d869b0c82113a117c231045e174a089c511037902fe359819100ae04c4246808d0226029c05480b9105607840f28cf31702339c68f8cef008e02fc66e82a7010e05340a781bd09ca174a05fc15f026e036c1208073017e07ec13681830c92197c1dd83b91a46348427d85e70aa102fe33480bf20220a54152810b19c50e861d08373061e01840e6860a8c2700941ab41278c16049c30941138d66064402b824100e604c403b808d105607840f28cf319ce347c023800302be03340f981128d6f160c2e946b58952105c0c28bb302191ace0048dfc8d5b0ee4356817d1da51ab61da83bb016e099c76a41c78772071c0be8eba838f0ed41dd80b704ce3af2047c08f038d1a7e1fa80f6838f03240e341f3876a0ee41dd8d211a4605f40f9462b82be19ac82286430c3243740948185076a11ec2508d2102fa125a05fc66b208a186486e818307720eec05f41938772348c2f38d20824f180483681cc8023049c00840bf9a42348c18785e7060d000e00481910482023400181e103ca064c6108c1f1aa233bc70f8e31041202fc02081fb21f6187c11b82a700ce04d41c38085006e38e2179c33306d1064e0f2862a8227427c87d86ac800700240c88113018a000c0c98d5084df016c0158d72839b06447e481cd052a0c1208fc5e70619000e0898009011a047c718805721da373c1a08295000500162758368800743b46e780df02ce1aac70f8047018a000c120807305e6029c05280a91c7a001409a826f0c16401c0b8865f021a04a424183bb1c82390c2f3849e84df016c030803106d60dcc71c86a91c7d0016062869f040a09bc00242f3808e307c358814d029e0bca358c0471f2d047e08986ab1c3e011c06280090322015c1208073011a367406d838d005a182c3068fc920de17bc30181cd208607ec26782950b3608141ef8135023e022c32f80a7014a0c3471e83bb0772390c2f38e408d5f0ccc1b143df87be03da356c08f03f51aae0628241040e1a721efc28d07be19e62f9867e822700240c8824100e618ac6a88209017e044a32ec5e706150bce17985d28c5704c46774397807a3e5a089c1fb072e19a4187907b039a0a5408942379aa20c2411b8d9c8b83196c2df41938412064a11bc033010908ce11b85cf0465138e199837906b10d060068fdb0bd107ce13380b6838f06440c9c241038d00260468e27105619e467e8e890192057c12082df03e635840048209027200ac34490ed010a0dac6ea86170c3a064c30c8ea1030a16dc250844083e719e467e81e71c8e03246308c5f0482011c271820504da07cc6d481bd09ca024c0a6814f0ba507ce029815f00e604dc06d802d030607cc32686490bde41c4317832900ba03dc1b5834107da3a64273835889c73a2472382df09c617046d490ed1baa037c3158ea10b6e0b241668295061e4002315c15f032619240c284b11d3d170672384e31d12170483a8dd4823305e408c42c3805a057c02e86110c323f7c16145c1805a036c744805302be01cc16f865d06d617047508e9f0b6e0dbc3158e990cbe0ccc1da83608cbb00b474482df00ba182c80381930cba42c4750462b8c56192407b818507da128422145c1805a036c0af81930c56192407b84290309138e0238e8918c2317c09a8137054e36a20c9d007032617a2153c67b0b8203f427180e70b020a9c2da82c88cf33a2412080c9026235841048139006a391c020800921da019c85680631baa029c33a8085006e0dec74c467581be057c30d861d2022186408581830c0f0a54137c30f0609002612080c91ac2082409c803502be01cc6d480db0066021430d86170c3a18bc0b8906f0c3203dc09481fb030a0f7422e828d001219fc32f8f6908f6113a002c24100e609bc1cb8679000a41c402d456182be04dc0168252882b139c0de419381be401c837867503f6) (ReplayFast.packedGroup 6 0x19a4822907b21ba074c1da8ba086ff37bc6a28d9102a204fc408432f9a8a00ac1248191042a113402d81fb1b9a182c1068fc91bee00341708def04a604d409f82bd1b210c260b18dee82a703440a9882a84970c742e9415383c6049c6fb403580fe05bc001815301a20b3c6bc8e351dfe04e41d78efd032209241188205006a105473141538496054a153c37300ba064e30a862307ad054e03f816f02a6078c12481910006064c1678e631af200ac71a81390462081410881bd09ce3bf4153864d20e201741b78efe854f09a40c181851e5e12bc77f4193859e064a0a9c24b02de01fc124807300ae054c1678d790056016c30586110cbe186471a8139030a0f4477f4215849201cc02b8669208a41c483d90dd00b6018482183b5006200ac1b584eb0d5e35f20a9c00302de01fc167824902a638d4107808f1b75083e124819100e6015c06d802d026e016c305860d0c2205c47e485ef0c061864094800d2086133c0c283e50b36083c1ef4193824e398a0a9c20504561a74731408f808a416203fc16f0006054c03f8ce701a6023c6e682371c0d023e0c980d304b209240c8807300ae023c142820503f619a4822901121ba07cc70a817d214237bc6c88305052a027a0f9c3b91c25064e0b08dee811f0c6c703407f80fe02940698cef1a3e023c67182a51a21023e0af8259049201cc02b808f060a0c2c14a85e91e8204cc1dd8192811f0c6c688407f80fe023c67190751a21026e82283bb21b9023e68880df04b209240c8807300ae0c6c04d8ccf19de04e4047409b8636037c12c8249032201cc02b8cef0136023e315808e813701dc0b38249032201cc02b8215040a07ec82290dd03e6347a047c2a7050901fe12c809b00fe023c0bc82370612405c0a8832f02be38c2197c249032201cc02b8e31065e19240c1830f050a08140fd8785208a02dc1da90dc865f01cc32f83b50f0a02da184c309046f3f4c00a8062811f09240c88057074208dc1848035011e05f46ee80df1cb213bc718837f1dda1ad4777408f80ae064412483a1046e0c2401a832f1bba004c00e82590492064472c8e31037608140fd86690cd6404430c808e865f0e8412c8249032201cc02b80b7076a197c86e8649208a07ec102847b050a3f7c6e74309827238c211bc07f04b201cc18d9017050a0c2410281fb0cd6411487d861921ba187c11b8085030a00cc1e88dc48137026c1388d73054b05e412c831b054a0c1204dc2490322015c1d081311a7235cc12c807306360a1410281fb0cd240442f48295202e0c2404d832f1b0511ee124807300ae02dc1da9037202217a414a8e31016e3fb4182409b8cd6190c06f809b02510e860af81671b9d0a9e10281fa82a7000c0a980d30ae6339a0a9c16f0492000c0a98ce71bde09c46a282a7027e405c6c842a7806a09d46fb415382de000c0a982a70ae6092401a82cf04ea398a153c139059e38d20a9c57302a61202125c16902be38d210ac1351f6e022c6778045026e33720b7c0031cf60a9c6fe8e7b042a33f40b78d611c4e057c12580bb0056014c03880351c8e3a7c1d0805d0c16184432f861907a206121d0c36b06de3a64158c04f056105be10a8cfd1bfa01c473d800301a2389c0af80c302de0e840938e4687430964029818f1d120c6c14282050aaa3a8c74f824d07763fda1c6c3bb0cbd0cbe0be8304841f116c029865f0d3a11ec1078f2a865301147cb42a981a2049e0238126842b37f400181531c4e358409c82151ac202f473d8035054f09342aa8ea2842b09d4723420b85ba14ec11d415384e2000a093c22b20b100a60be8028817f063c0fd81530369023e0c186070bd1001603187fb007e0542001c0051d8a00140018eae811b00ac09c8252806f0f241b4402984ce3cda004c3c906cd000e0028e0700120644121808d041200140018139054e08c401480371a220854770408d800a381c0028d7300060024002808d0262344405f804503ca1aac0af80c90486396404780a7014a3bac1d08eed024e016c0188ee109ce101c27141278192090c093408f817e01140f2808e823f0f241b040bf841636d2002c08d05be001405f8e811c0a3aac6418c811ada09240c88e2f02be04e405e80351ca20aa4684802b0462081410883291b5e43b40258ddb01be06f4273811f1d963b441b8805d0c160b0c0b88128865309240c881390462084401580bd006a057c038805705be036c0e381710bde197c0948329076a0b0c7f3805c858702f430886190306117c79742a99ada3a041248e051c5e04e405e80351ca20aa48768ddb0082018c76780a700ce42b405e81390cea0b0c01b837b1d950b0e0428205075e06ec0de8ecb00420d3408142a99ada3a041248e051c5e04e405e80351b5e3a04124815f01b601c402b82df038e401c0b8865f02520aa4161810d0232376a161c3b509063b4c0be849f1d9e179c1dd8ed485530a54152810b1bb500d61068034846300ac05d8694817f00140468009048602fc06482a91c0235140c8820903f619a4838823119ce0794015805a8463090c7008d45032208c46c8803f065d08c6064813f006608c2154c2c305510cc62df865705a10b0e0f2882a85530b0c6b38d0310560784725804105510b0e0c8815f00e2032412180571056078419882c3071a1a441048139006607ec33590450c32)) (q (ReplayFast.packedGroup 6 0xcee2988fa30c4a1492197c34d08250c262fe86330a4d0b0e312866e857b083c158c6971eca0a3a154c7150b590a96210860485331a0410742718d8211fc36e84b284df11f4229425b80e201d40b383dd0da21b0c1fc42598b1616ba129c25f061508de26984d1004d05b6233816c801f09e400742298dae085632b820f80e201cc16b416788ba059a0fdc54d016d07ce2b28314828b03d40a241cd8c9e086a0e4c42102dd071e16f8314837f418c322417b9f46418c16b417184fe15620b4c07500e605a20b7d0b50b5d05b6038806f0302050a0b4c4c90a4d059e1ee845482bb097c8454153802a06ea086c33306ee0d82085c0491f2d036e2c281c0817b11c40ad409781a6025a050c31102c6094a04dc16d052e042a046c04920b1022e23985d2800b0cec19c85808007000c00280c7018638f2002c005000500d6081803388e6055a002c005006602f40658d80806735440608e3c800b04c467780cb1a3d000e0b78003006a001404680331d5d02162a5856c80ff0f74227403384b2380418d808503c6392c8608d671d6e00ac03f8dab009600cc1d78eb509ce06f40e08205004a1a241b5837306b2101c75c407f82ba02140f18e4b063609648608d671d6e380409e83af1d6a139c06d807f00e2015c0b385e90392054c10281bc810b0b7c7008269013636ac8768dd902ce037c0458d670056016c305860d02e2414c0198085025214dc1618e2a811736ac8768dd901be059c18d825900e2015c06890c1008a392c0c6802f174a17b4305860d0c220a5414c900702e217bc3078619021a0f8c0458129060a05f475d8e2b08f20612045c135011608140da828f099619e204dce01013602840aec2a51bb10286016805b0c2218643058171200e036c16f8167021a04a4168869b0c8238ac7858184813704dc715408d806a3abc01a8e011d6605a40b7824f000a01c402b80031056078c72582a91ace026c025808d0142376407082bd020611cc0ab8229063a06f4166851509ce16dc43e8eb506e23ae2046c02b1e821844099808d00b9026e72582a91ace38040b4824f00e2015c6d580db027a01fc0508dd91c563adc1d78eb5009e139c0a98205013606fc0c28021095643cc75d415380561a2404283cf2079026e09e80db005601c4326864b0c9241c431790030cbe017407b8129079e0a3422e853706860ec431e8686811b0f3c75b407f805618d47a090530c06184404280f700ba08141a181bd09ce3ad2019c1391c55001601a8e010006340c0028eaf04b2034c18d8237214209c41428dd91b56359c102816701be00cc09e8e2b010a186c30b861d0cea40440b8861902fa0434094818508f23aea002c003006a340c0b78eb3000a38040698269214209c46d58d67006604f403f809b20a602340428537051a027e1ca8218813705a4127807100ae18d486e80a1076a3764031801306be02dc0bd8eba80ff38041388d67214236ac09e8169049e01c412d8ebd00fe359c8508dab00ae023486e83bb1d6d02360199053035a0212002c03500060014681407f84ea392a002ce01214236ac1388d67027a034c002403582de015c0018073049201fc01a808d01363514015809f03c637dc7038def1c260ac402e860b054a15546e68e1702c20e3204fc02b00b6182c7038191049241bc0fd820504b20c6c7f081cc8137023412c809b03c637dc703831b2181026e0468e0704b2092418d90c11bee2e9404d860b02ba073204dc259049201cc02b8ba50c16197c0e681f302fa3852046c08d02be38c404682a507410236124819100e6015c04d808d03c6027c6b98e590056054c0548e311dd604e41d782311dc2081402784e7037e00940e3903720e201741b58356838f0eec77884fb06f20d8a0a9c25900e6054c84f813321f618640fd8205050a0c3c71881390305054e2aa8eeb07763bc204fc2df04d2085405281c7041e09bc0158139013e08c402e82110c2218640a98182838f0c6c12c8073213e40dc3109011054a0c1418582950baa17a42a385551bc9027e1b582150152029418d825904d2083c1378139046208141e78309013e0a946f1409f85be0c140e38295200e027a184ce6d1b8a19cc01281bd0a0a0d8a137ce3d077615547214215863609640398285040a07ec334904520e24374107802b046201741e781391c79083e2aa8d8107763612046c09b0119049e1dc865e811b0644124821503f6049c16f808c8337066c148408d84de184430c82691ae638c404682110272054e0c284651e5d049e0c88249042a07ec102825906360a9414280a5039a0c14305829500b60d040158d388137096409386110c32054c0f1809b061e0c6c72c8e31219e41220a9c249024e182c0c8906f03f608140a98e310612083c6da430981a2023a0a9c1270c1609240c8906f03f60814068825906360a12093c0d104b22e9404d831b024e396204dc0d104920644039805721820a14102855503f639b404d8e70806b00d4706830900fe00d4001816f02a60cbc70642b19c260dac1b782b11c210cbe6f78d45005609240c8807300ae0cbc02e860b0c2241bc32f861903f6020c0c283d11c250cbe19781e31bee3514124819106fe0f7c09a8231040a06f42738e11075e384a1efc04b0492064415e8dcd052e0f7c0fd82050ce6008407e43df86d609240c8807300ae) (ReplayFast.packedGroup 6 0x18b41d9416982d206cc0e686fc8587086c16181688fe30bec37047e9835e14d420a47e584ae07723dfc021002a0702150c2a103b506560ca81da814300b4050449b879a05f42f3849a8eb72014401842d102518163ad86051be11ef6237840c8f3b16642c78595169d0e5e06783968dc7162c3ce45d989f61b8a0cec19d0bb11eee0748fd28f731ee40d681b111d51ee646581b311ad0d76238835c8cb315bc2b385750af6068412b81d88c1f183c32c47b780d2019c054801906c11ed629984d88d2b163426386950b591ebe26387258e4a16b23d6c36b087d1e9622e83dd07ed1e7678b85dc8efb3e0c2d8476f837613a23b5c5870b0610e23b0c06f00ea35823adc13f026e351a3abc2e70ba51d4e7cf81508e9f0b9427145f180e606442f847498af610422a2c2970a891d1e38c85b08e8707d4786473388ee12f2398c53503660a4c397c6ab09bd1cb6124904289c7138c852472ba0b60a3a394cc350895001e003848c8e4f16ac392c5f30e211c8e264852d09b51c8673981e31d491c7e7c4829287a316141e847178b161772387c2e51f1d1c360d8828c8e173e342d847098e12335c664813919a91c263848ccd027a3392384c13f026e332a383c2d904fe0c9a382c53d0ba51c0e18d85551ed91c060f081e31a151bfe1748f7d06261bee32d873a8deb174c23983548de707940f18e4e8c43172c31046f1871201a20d2c57b0afe06920e7c18d04a2073a374c47308151b6e01e86da8087010c7e546e78032007c0128f0f081d1b8e1e583628dc3169c2bc46db819e019236cc1f30b611b4e16e8157017a038c7cf46cd8c661b4a364c80d01ea222234ac7130dca13620a1c6cd028519a62a485a50ad9046e299811a8c2f00fc03345f58d560a3a2f0c6c90ca60a4224ec4c909b10bae2ae8668842311c425f412f8b4e0bec2a1411b868a1362057c5231fb21772047c5cf0b9a055c047815481570054097407d8092024a036c39f1d0d00ce01987470d221cfc31582110ead00ce036862b00fa01ec01987af0fd20bac3fc40838b4a1782019c7530c56020c16d803308ee046c2cf856d0bea1482019c08305b618ac01980af015612742cf8521092e15b42fac3bd0b061a542398552893b18ac05780ad01560c3424e8edf05de1daa08dc11b0fbe11fc3f6411b88f212143f84083815e02ac24b862b01061d5c23c875a810701e47058bb50ead00ce04187bb00ee01e408d876f05b600cc3de87b908f21edc1ee8f2d0f7d0ef628b843a8237048c3de845b0f3a185c3dc8f29210d020e31587bb0d221dbc09180830f3901b6315874700da17d408d83bd0edd07262c781c8877b1eec108c123010701dc03c80831a85046e08d862b0e8e01b42fa83bd0eae02b403b807b003a01e423081231bfe350c6e582110b7e195c169829703ae37ea1dec77d077a164422f90b688f714d42df865308f51b5629f85b88beb1a443ad44b78bea0bb631f83f685d707d41c98eae80db1d1c34a806d05da0baa23dc1b305190bb6176873e877b14c43c242ed80ee01e416d847302b203cc3ab845b1ee211cc16d852b1f210bae3a482eb08c61d3a175c74f08563c4438985370bfd01b63a3846700da185c7d18f690f76048c84387b880db046c315806d0e8d020624b85b880db1644233807d00ee01b403d80790a6e18242ff86470e2616bc21287d708ce07d41988dff1bae359475782ed05d6020409c847b076e0ef425b46c79b36363c09c8d2e8d870a3c329871d0b5d1af629787ac8d6701dc009807b003a070411d46af8862102a356c4db0d57189c342461f85b201dc03d827f0c3d1a4616d807700f21a42354cd95027234a234fc53702dd1a767c4828c8c3707d430d462b8c560b2230dc07b0c361a7409c813d1b311a7630d807700f634b409b8d4c8d2b02b4055807d0b760c3402f463580ee01ec03c8123010618d46a082071a7d1a4623881568c5718ac16d80348cf30e4c29146758726113a315c0ad003a075c08d86750e7e1d2400d801301fa1d0c3ab81230c561d0c051801300c6007403c8dc919c2072c0f187611b8e141c0e0462b8146004c03186790c560a5c0f190648cf301dc03c8ccb027e339233ac7490e7e006c00980fd015a00740eb811b00f21d5c14781230cfe361c6c59063052e0b4a335c3931c9519a61fc8643851e18f632986c8806b01dc00d801300f200d40a8463580ee01ec03c8d3b1be608246fa462f802600740dd411b8156006c08d462b80ee01e46f48d8b027e34f2310c0db0475187e29d82388c3b17f431384d88c3701dc03d80791a7e37ac09f8d8c8c2f14c43df460d88fa11421c6c38d07ed181e2e883268c0b04f46a9425d84ba06740ec457384ae15ca301c98f068a25fa2f6c5310a823ea2198c53103ea0cc22b9c19503b111ee06f847a8a8f164c2ef45259dca0dbc77944ef87960d9a271d0150e21133e78f85ac89970e941cf8d30893f42d478844838096040a240c03b0d3d11ee02a8bae82e705cc074811a860b05d412f8304889b034482c4415898e136a1f2c3db083a0fe21f1c46f0ba50f7e237840a820f038c0964101820e005408043d18a72174a1e7c58306bb0b7429d85d286a70d4c00c835c8743012419a8354871b18fc304437f8a5a05a21bbc6c10dca13642af83f686bf121422b42d585ca0b521a0c1a70519))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4740aa4c4198061ad261cc6cf0c1930ae23b85428c5b11a461543b187ba0e4c214834307aa0fdc1d8862d0d8930d62c890b6986714dc29789ce985f14dc29789f6985b005c01283549857119422f8ad4985305bc2ae838c980714bc601460d87ba183250bc52f0a6e285a571c52f15c5309623e89d2977710ac5dd4c218b2216345254c1f835a0bd2553cae7085e2a9a53ac591053529b65368a74983b09b41894c1b96360f745724a6d885e29b260bc8b310fe10a44474765982e1d94608888e982f306c5dd8c1698372b2c57284271545305e55f841f160115166ef8e8d1a2a3b1c71985451db9305608a823e8edf009400c84d10edd0f1682f83c5078e2ed2609c44108153046212842f10e5303643b842711291e2e71b8f0109563c0a07bc0f70f160612605cfa31ed23c6a604c65308ca16fa515c52f0a6e28aa603c425085e2ac2602c52f0a6e28a2601c53714192c9e1ec8b2694fb11fc53e4bd587b2102a222d0a50f4e1c4478a844517a92c9e593841097ff069c82e4bfd835a0a3220ac6ab08292d7e23e8b5e97f706cc0d8895497f303442ac4bf7890a11f45804bf581e63dc25f8c45f162d254e0d9895296b316342c78b1093fb01341ab42a985522e9a4f3ca1b035a26d22d7c4cd0b5d24ee4f3842713f912b60d689b0894b11b4232893a89470ba425284ad09460c5437d8f7c894b0ba47888b590e22129478a8f7c97df11945f748d588da23525f7c46d126d2fb6232846d12792fa62328b38867b14e419e4be78a822e9c7ec854682e314e482f839b078e05c419e4be38a7605c25f0cf830b59133e29684cf09392f7e1f08ad085db0bb43754bd987b62bf24a5c1b30362252a352c6650d492f5e2c6816e97ab15042c985dc963b11742318b1c960710845814bd38a6617fa321c64307f92f3623f85dc8b5f109c7cd85ae9793166c2f944f1899a15042784bc18c86096a5ddc421085a2aaa5dbd0e11e212ed62cf856c97672ecc342828c9767132431384da976315b429f8522833706cc0cd4baf8bfa18cc5d3433d804a006419e4ba7899a15042914ba18992187250fc5330a6e287a5cfc0f305d50cf619e83350edd2e76274851306a92e6e07a82ea91ff11b447f4b97830219525cac26904692e4e2648b9186921ed2175c2eb0d852e3e0f08312971b162c2c7892a971703d47b84b878a5e1aba542c58f15092e0e2c685ac96ff06c420a4b7b8a6642da5bbc0f50e552dce2d3854296df03d414743098a5e0c22557caaf166d2dae297816e96cf0d24299838c96c714bc2ff41bf837e083a0e6c0f5039920460c0881096bf11fc57b4b5b8d2e162c7c24b5985d207ca5aacf6b05ad2d3e09182d68cb3163c32c40a18042008c0508202843702c4059821a965f150458f415989063e7c0ac4b2781e60a3a557c41d16112ab61668c3a951f003c2ac4725899a16343924529899a164c2944a8785ca42947b382d094d73dac0b34a618c7e1baa52cc6cd08a9086e10d82028f531ea439b4a51884210b455646f9a1c216c2154c58b05521be2518c67f051928be23e847f1591281607a881493bf1c7c389480181ea20024bfc47d09c50a961ed82a48a4b149468a48f3803207023f9c3c70ab11f8e13e823c8ce30b5c7b9828c8a5319c426685410a511eae1a38f5c854b03d42c782a483e707cc78847a98e2a4292338c6710df11e9e2ff90c28f2f10a42158ac48f1b167c2a14765885210ac20e8aae8ec310a420e88728da71094441468f8d1e129c2588c2a8d6b162c0b746afa16a16c2347cc270956330a344c2c519351966212816e8c4311c436945f782ca1ad22f8c5c70c4105fe0618184818b03140bf44f980ae17c21afc3e106bd09be22d826e87cb032c34743b380561a22150c46f0d5d067e0cf82a0825b05dc09642c385d23df212dc46307c9073622e825a833b03442fb416980e201d4810409989f2196202dc05b013201bc03a853b0a7205a40de8d5882d314e429d87968133026402d806f00e614ec29c81bd0f2e3552050c0b50739026629d8099004a0e7405a81fe813314ec1cc81fc80b70734161805b0b9a12fc3b2853b0a5601d403780730a721d8475d8eb71c5612ac3d381690fdd016e29d852b0a724164023803d012204d404a8001013201d4037807301423aec7258d030f1a38ac02d86110c32061425583b2814341640228047007a005c048819d03fa097c12a8797026a01d47288cf31b46391c73181e50142387a161c2c30152417a161c53b058641623cbca050f1b06c40d687a88cdf418c10742c380320e6a10dc02507390736295807100ea01bc0398477039a1eac29c87f30366086c3378f6908a61f8a0e6c52b00de01cc4b282c30f1a069c2df81cd11e51e362ab807300ea392c0378d670a7214ec7558797019e1e323cbc06f00e601d46b39059007a1e3668181e714090b0e29d82c30ec3029c0ff42c38a7606744b285390586155c0de806f00ea35643b085391ada078450242c3833a14e4295809120b2005c01e8047008a07f412f8255026a01d4037807312fe277c3cb878d058628163cb81b30f19277e4ef8cf303ca39424efc1e103c634224bfce471d2636a47408e2719fa079c0504965878a417a184c4cd061123ee1e4810c91e714ec3a247ab8a761eaa3fcc1b304350a4e0798292897710c425d43b38bfa) (ReplayFast.packedGroup 6 0xefc102827f00aa121c19182412012420c17b88448353139c0d444f98eca123a1d5cae5157e2c6c1a1863d051900ee86f804705b60c3c29c85850ba6122c173844b075600ec56181bb040a09fc0b8848700be12341208ca1065611240aa90091fd209cc06b84f90ced2b0e16d8155045f00940108f9f1fd202cc1ce805e835314140c582db0a7206a4043870721be14e428281a904fe0c8c16f830f0db601dc164829505ee0be4650822f116a2f8c2a2ca730886126c63f80c4845f110c13f830f045e305c05b8be306230f340628bf719822c6a117cc5b09c506a6023854720b1062e561831108e6062c36d85390b0a08bc20881a90af613a2117c14d0a8906a6023858515860c44239818b082215dc11784bf03524162587cf0f18252b0e2c2818b062214e4561844108e6102c573c5770ba52b0e188847303160534220841294df2fdc57e847f163527b662a89ec949b106c2614a2f88e212f24eac79d161d1dbe1898207150d0c46188874f88e210fc261455184ce154234fcec10bb63afa095c12b02a911362268a2c8a8f03444f74311999614145618311015f29b43168a4d18fa162c2a3869f015d151e60881ad184a2752188c50519961dbc2a3862d0a72062c2828ccb06222b0a2a3c0d1050a02d41b143118ab214fc3b28311180a3e8c78a82e50a8d0c463a78fab087228bc5378e3b06223b32561cccb0a0a286e5398ae7143628ac3578ac299c30b9418a4c81990230723b7cccb031614e43b740c59a4e3afc76b80c51d51337652885310f4d0aa629882a89997332c66bc50506c92f7e10182610ab12f665ef8bd915b5332e29c84d1031613a41158505199529be1a18a6e999713bc2ac4cc9935a0ec44c34c818d3a1a8a63ed0e314992f5e39a87370d821c5412c8bd6982325d423e8972831714140c54c0d8a5e2bca537c2e514dd1bce0d6867084a7094c67886f31c892b0e2268aa1138e31f459845ed98223032214c4290f2e17b45614ae799022b9a63ac2bb01db03b42c04bd7935a1e944ca49ef9652156239cc1ad03ea270a226c1f516a1062e024818b089a1ce2144c2e517c102fe01781e3017d0a1e14382888e7314e466485588dc727b450c842913f117764f78a2c815f286c05785dd0e9e28a42a08a248bbb31d44ed40af8dc628a451285dd1432301426685930e7202ba50dca1b145a289c515846517ad33260c5804920b22ca605380a90aa12b564f08c16954f286423e8a0e84a7094c66b418b89ce062a144c289004d2a5613281d894fb21c4215887694df29f453745e38a5e0bd22eec5dd0bc6164c1728a9a8e731ce43238f1508ca12cc1d18fa28317062c19a839a8a8b1ea416682e68317062c23982dd0db614e42c282cd0ead12e623283d50971062e024818b05ba1b6c29c858506aa009454a8aa7046a151410187a904be017a553c27903b2001c2e9454580920d5401282dd046a097410180b104be110c7ac86db0eca04541668544945f28bc56a4a9580920d5401286db08e2156413c81d9059a110c3b28495152a316c77b4a95859a20bc37ace8d1cba078c68a43b18a5e0ec2129c1e703c233e20c5c2dd0a72332c29c858504c2062c10180b3078e0094129805f0de921b665b886c94f311cc787802701f21032526c62d149a2a52539ccdd19922a9a2a3c5e30a8e2ca423e8b3c94db29b45398a7908522a52536ca6d085a10ac5374cdd958e2bd42148b44999310b42158ac0949b29346644c7785ca0b4256acacb090a2b5262dcc771142121444a47618ec2316a66bce7f0de6341a66ac04d02052936546847d1529290652b8a4d1482315452f46678cce1cda667c4710d6d333607280e70b011a0e341828c9997155411a4cc9951a29e462a8a7299832b6c55c83d519812d6614686530e3a2d62663c9b303962cf2310c0b7010e18824d1c58f134530561668c1496b316b48528b58962316345884cc585ca3c62660c34308523c1a3d4c4710ba51c5e3d48716997b021c11c4cb790be10844304cb5910a10844494cb3911a108444d4cad995a223a4f7cf9913dd27c62168882907320dc210883893c32784216842113c527864f8842713c129465288aa5084e2b3a656c87f083e2272397c72f051932a622f85fa994f132408d4ca58366438a651c45f11512c3e2c98b0e8c9f117c0b7463d8c7a1e9210ec64f0439327e24885b897bf0f745ef4c9988e61032366c6cd1e3532562128896991703cc2064c899ec60c9a642c5230d9a114a641c1b3176714b45d94c0b88be302a5eac33f17a91d1e3a384da839311a40e447478c4e1d1a393c5910e4d31962108894963b319433f4ae7963a2b9a4d2c45f1349254e0d889529903118c22d8adc98ff22ac375c479113d18e631c86ea98fb06b41368f1c821311f408442c3858631e67ba828c98ef11f423f889294fb11f453e4c758a822762376c1b11765193e32786ec98e71b3429146ad8d5a0a320e3c477038e1e3250fc52f143d31c6002836889bf0d243d28a6109bd31be1a18f071e0a0e946bf4c6d82aa055c635c045020531a61d8888098b7316c4384c6198c221da040c0b504c20202633c0ed022d111622282a898cb3da42284c61883e225262dc423110509c621482711eb931561a183d508523dec3d24c51804200941f54c4d86863d72624c1ad0df12ec623b8bb0988b)) (q (ReplayFast.packedGroup 6 0x55c071848283230234166809f05ba081401d8539026a11c412481b9036e019c12c821f0ae608c413484430aaa06445368a73182e162c14442318736417c01184830461092616e8539055108c6059875283233ac47768e8d1aee345477c82490322147c11842f1a0be017a0e9c2190a7208ec03d858509c2074c34985d2855306ec139c4d303a509665ef8238843314e411d823d09d209e4269820284271e7458841bb847608f413c8202813f141404f40af85ca09ca04fc1bb013e106c05784c2838707d410c41bb813e070c2ee8331180e2cfc0dd858d20b5070e04682130bda027e282808d038628ac12c8aa1145a271c226826d035a027c5fe425984b20ec422f8c49135d09665138a110b1a193a0e1c08d0386084e60282a904260b9421c89bf138626b41c98be684272a7454d8a8d03ea15041c9845f0675070e046803b0426096438e865b0e263e2421482590e263e245fe81c312e60e4c4bd421384b21c4c340821313b2274c4ed852f08890276243809d05e1084e866821304a910e60d68c8088530b943b7828c876305bc2c68c1f13810cc65a289c7035a0cc21d5c46505e9081e189828d040e0b42198c28d0a6e3022188c1ef150d0c362ed8e5485c70b9464042a993ba25745128a2905ca164c26685410bbe1cd439b873b1f1219b432d828d171e13ca151c2e518390a160d382f483a714e40e9427b82b21562109c11d01e60542106ced91dce176c774420984123ab46b7820d1ca508261048207042635aa104cd5d0412393212ac2e505a5070e4bd82a912f1062e29c87f3031506ee4f3828c833b010403340ad8096056a051c0a3015a0a120c3c25503fd056605a8158815f11cc238876508e2023423984590a0a286c05782e5030d05660548284811b00ec29c82db011a11c40ab815b02b23d345df408d85b600ec29c8585011a11cc2e9819d04fe3ffc7a8805e833b14e4239815883170cf41ce409d9f9e0274104844a82b3161416d85d30aea062c0dd84e8811b0b6c01d85390b0a02340ce85d3037609fc7ff823900be086c050815883770b6c0ab815b045e19ca0cec08d05b600ec29c819d04fe06dc1868238833b1d940468153090602340a98459034e0b6c01d8151023a3e7c0ba8177064606ec0ce8a2b116a231c4488c69115506ee462884303ea19c20cec44321a214142aa8331030d054e0108152811b0b6c01d85390b0a02342e9857509d2062e0ab815b00f208bc0718f4d009a017c19a8026818b0e6c268833509d1023622c853900760b6c0d48505018a0c8416f818b14e606ec0ce86e3011a10a456d418b8316061e0e18a170d6a2d040c38a1883870eac0e18560818b1d9406241bb942e1e9c3718b41030f306c59e8b1b03ea061a0cec42b185e1e9a062c03b018a14e416d81a908b2062e51586af15ea062c5a240c58a7200ec16d81a90a0a0c3c0dd8295088609ec29f8b2900d2155419182df0aa23f3c24d82a31e320c440628aa7067e27540ce827284f714e401d82db03521164171844304f630142b08c1f09f109ee1d582df0646125413d43ab89c611f4620427b84f60c6c0ff878b0663180434f41d3802e00945ce41bb8a7200ec16d81a908b2141417184590376074c35a811d185e2e7c0a842e3888e12641d541d38376429435a8713185e30e460141bb8ac206ec0e1c08d06622cb20ddc1bb08fa0bbc52041bb85de295a0d4c27f047906762ef81ad17ad062e5a88ac707622cc20c3c3930a51037e1648706807700ec06f818b0b0a14e416d84730ba615d4274834b19ad037e0c585850a720b6c01d84730ba6037c0d48187033a0b8a0c3c6db0316161429c82db08e6174c1e984a121be112c0398577061e04d418d8ca1090e11240e1900900ae06440dd814721da0b2482b829505ee420c0c3864d0c9241ec32f81d3076a404a171c0470e0e416206fc18b0b0a14e416d803b08e6174c36d813505ce06a418d848707a64024171812502aa1104876848f21060efc24d80df0bee13b2171c57708e6051c0ddc4e7082106a62c2853905b611cc2e9817100bd0236602856108fa3e942c98331169500ee0c582db0a7200ec28281a908e2053c0a581bb00920d540128545011909ce63c85de811b14e42a3808c8377116429c8505061e1b6c27484d30a8a06ec193809908720b8c6dc8e091d1a345471982731cb9151613f83a1846a0c362f583228377116436d820103761d9418d82010db6156418d82df061e2a542a8826701660c3421c82950622151445a43118a7e3eac18841bb861e0c8c04c81bb05c729cc56a8cdd182d06ee22181bb05c60e843068a2b0d5e1132306c60109321ce42b04601888e429438986cf0b1605bc6178c03059e18322b0ca0f13f22a9c4f644f9932a33244e14499943206b44d94447942e1ad21d0ce0f1a323a5471b82731b790b8e7018d051cfa38b46d6827383c615820ddce4d1bf20b3c73241a98a72141416d830f0db601dc09a85850ba615d4173844709d20e8402f831b090e0f4c80481a902aa0494876815f077e037c0dd84a1030e192c32890030c0204a424c84f9040a021c11a82730052097417144f99f9e1ca20ddcc4f09f106a61d0805f1eb23fa201dc18b05b60c3c36d85390b0a011c86f81a908e21ea427383d305ce112c282803b00e6051c092815f0592120c01080e10376) (ReplayFast.packedGroup 6 0x2ac2c18c19013603a425085c9050212fc8798be502c21eb4061866d0c2218640c2813501ad03a6055809b00c6161c13f8c6b13aa1ebc64d85830b0e10f206bc10b1f2e324400c8c9707360e7c64940ab84fe0414055827f040a0ecc09a85830b0e0b3408089d5027e3062055c09b0b0a160c1b585550a3213ac0558bad197e035c2808c6281af02ec0f181cf1f92182c5d240ab8b060dac2c3827f06e60b341d8409b815609fc08280e90156026c10f85f104fe035c1d780f18b0603c2082c583059a2e8a074c27f01d103c61668c9081d3160c1668c9681af16142c3804f06b5031e0268104813709fc04d40ab84fe08ac04dc5831559018e2c1827f059a026c0708be501c630042c287bf1876018c0108c19018602ac64880c701ae182c0c6900718ae17a414a90b8815716142c380aa81af018c04d85850f7e30ec0718c011832030c038802f00a6035c063860b0bde0cac7a88c92818f09f464b409b803600842e485630ad6172c2c18569050209e413f82cd13aa03a40788be5013602dc0958175057232340eb89ed052e315a04dc56b0ad203a4078806304fe160c16685850f7e30ec4ca8c9b192e031c06b8023002a161c1be8359013503a62c1827f059a16143df8c3b13aa03a460085850b0e306439b81370d9206c43fd409b8b0a160c2aa85191542026c3058ba504fa140462e409b8b06161428c84eb01360f0c2808c5f073e317204dcfc9200e078c04d81d1039e1cb414a8cab060a31ea550c4eb17e62fac13e85010c162f747e481e3039d1a262c1868893ab160c1668bc2932b09fc20d85c909862652153c0c7054d1ebe3d780bc932b16143df858313aa1ebc5564063802a0a0413f80628f5f16142c189950f5e108459b81b1136526562c285830b0e1074212899493ab161405e8bbd179e2ee425889d486d30f2c1b4406380c62a6e2c182cd16e917c601280190be12a56350843f196129ce1a98ba88d4301243504a6d85ca211a52cc94b12ed1e66069806a8f1f034c034478b8a5e302a3b6c0f50f15186e03b807902a21db43c7861b0f311ab67888f671e19181630286ac8eef11b4234877694af10c42614a4188e22842516c46f08620cba3efc45f08ca1f7a105c07700f6082a3f6c4310f79113e1c9852f18e6113a3d9c467172d1aa63548d88827b35246f3813d1b2911461f084508f1304f46a546358fda1ecc31a87889453007c0098356944f1e640fa852893bf06c44ef90a485170094011828a944b14ec35b4a1b8a5e11b42ff46ed8a5a1bb250cc5bd0ea528462dd85d2941f03447cb49f988ce17fa4e3c585138d27b62c389e7909603d43ff49dd8b06161c21f49db8a6617da0e8c18d03c607424cacaeb036226524ecc59120b912b65fd84ad142527567ea899a938f08ac0de49c3875e325a3d7c5850b0e2b7c0d8898c817b160c44e85871106270c1f780bd0a1a1ebc44c49c38b0a225a3abc5350ead1ebe2c687ae9383106c3478c23095212c465d49bf898e18724bdc0c704f925ce2968ba08d4316142c386a0908b06cc45d483998b631fc45a47f38fe60e4c791855f14b11fce297839308be321216bc1f505ad1f8e0d890e28f530b84786831303de2e523cec08704791e2e2358f708117161c16e808a8edf0adc15d817918ea04523abc1b30bed0dde1bb8f868c27005c30947498a0a22b4412850b11661d243a9c1b10bed1d26282873b8a6622b207bc5cd0b9e055a06cc0d902c203da394c5cd0ba208e22edc4730bb51a4e026840a8ceb0f8433a46778e5219dc349473988e6104239bc5cb0b920552394c13f0d251bee09f81371a7909861308202888f166c0e584468d3f1a7c69546e380320192356cd371b2604e46cf469f9b1604e46cb46939a9e04dc6a14677827a37b2339c1b1035a2732336c02f00b90aae0ee81d90556068232fcccd01f9194616d81568c9f11bc261464d8866130a325c4270b1e16ac324cf8b17f918361ab802301f900ae015805c8c03120c0c44573802a008c1ab4335807e040a04cc0990ae613a214fc3351e75015602a8057053d09ae29d826a84cb09940ee45f7a0ba156c35645df81ea11ac17544bb88de12ea2eec8391085176e787840a8ac31744206455185b22efa2a3c46d0d5d14a603d807704661e3a0cfc19f06d231c401282ab03b505fe254816502fd147e17d82c889f30b7c61544f388ca06c429982f4893b1bec670449988ca17fa0c1c0c30306120e839805c88c711cc7b043fd88d60ff2226cf890be617fc22c8b26888f0b8414d44458e9213a221cc50315290f462dd83d0885314b424e427d86de00c402e427784fa09dc05b40ff809a3d6407f43fb8b3e15b4133878c876310fc64d433b88d23132198cf6319120aa62e785588513124c25f41fb8a9607ea138c4910109096617f82fd016d09260c084670969086611e823b04ee080a0e9c47d1ef906e604387e2836f01e403b81568323118c13840bd885a21ca04fc2db017902361ee83fa800f1414003403b88ca1962003c09f05ba023401d85390b0a001c10c81b9059a06443d4806705cd064604f803b05ba001c10c81b7032200d40dc8473161d025e1708682800f027c16e8191007611cc1a585390b0a139c11d823d0ba6097404b839b000d0646282808d059a027c16e803b0a7216140c881d30372019c3ab423182b6))) (q (q (ReplayFast.packedGroup 6 0x27ca12ec2dd0e09095e1b480370ad902b612e8256808f011c05642bb86021534370417992de07244b840b18ade15f42ba857b0b0a0aec0708115016205e45ef4989814e042a12bc1d904ae08d21ebc3d713112f7e26981d903ad2f762978ad88d631ac411c4b9d8b4e0c0c5ce45e18bc2225a5d7c52f07262eba5edc3d919152f5e12484f91eed15a6456842b11111266299849881d3117c26480e8834315a40d04bcf88be2452352c2d90d492f362d484408f17048c3c54989931210944c6421d802a022410e4bbf943632a448a46938d2610325ddca1f0bfd2eae242870e975304bc1e687f0831f11840c745e18842222217cc2f9016d0fe61ed80f50bc20fe2485c46d08be242a0e9c2ef03a6048c84c4ba585be1542555c41b13f12426157847d090a2aaa483c909120d2e7e43c8b9f103928c61f08a3088c7161c2314b5587260f840918b5508a91a56263858d0d29050e0a184549747048c1f0878a9743048c78d490d88da11944864b9f8dda21f21d4c3a9173e0e941cf8d70973f3b841d78d72875335d477583a91dc52e7624985428a3f10e428f8326964f0cfc58849e3867e2c9c393493b927610944f14b999f860552488c49306460a0c7b181fb193d2426488842112112e5e2c790b68f6b034404846ab8d5613721bbcbf901210bb6234834906ee156c2ae82ed0f6928c60d884c7179228c212fc20304c2097c2bc4a8f84e22a3a076c0ed02292e56079872a971f14cc6544b6985b60c9a33cc52f0cf12d6e0f08b68942311bc5084b4b86ba41625a2c2dd04692cf629790b686ef14cc1bb4b378a6626fa598c1650309120e061848303092cbe2d08520964b079c6804a5788de295a58ec58d0b2225aa588c47308251aa60fa8b34827b04f43544921925a2484242893c82f7048c0bd413d827a04fc09b8d3a961f01bc03a8d4495f710c44cdc46f08250f5e210842b13350eee1dd83d691ab119446a43c78a6605ea1cec3c70739137626381b109b92ac623e847915612be687085aa95eb43cc15f485990962164210884c843b3fa40a841af8a6a09b40d7821c882b06c420a870c8a470f84091852295ab14cc0d8872e8237131c08d44b7868e12da563c5430c8e11dc124431585ca0c52561c52f12352aee72e8ec703c23a322b2c0c910150c5618a85652149063e0918b1d051d06360c7818d1cf92ab607a88849553223c07a8812954f3e8c831825495430604670488d911214b4446481196b609521d6c8111161093e09b8ce0817f14dc299852f00060eb41d18d691af633446b18d5b049e02fa075c0eb215110661f0848508312a6e5378b3082ff00c40bf4a058b2a2f320e1c531038519d622f867483730b6c0dc4081816202020a2c46b02891fe62378a048acf159c54d409d9ffe0272394c0bb005509ae13f826a842716a410941a98a7606a22a2c53b0a89086616c8218837714ec0dd44df8a66137a17ec5350ff1020617e80808427162c10941a985b206a2159c98319590abe5548abb08fe2aca08bc1bd0382065c394404b80963dfa002c023022e0abc159800486330c642e94a9b8ade15f42ba86c694fb098c0ee4811902221aa1bbc465069210ac1bb46398c723c22536c53b01151fa62a487f08d4b14ec13f849b03510c5e3f486a5062d2816219840c93f311c426149f181e63112382c5850e0907ce17082d3026e07ca4f6c5b70e0d275629d8f429387131c2998f3f02350f8e2c383e28a070b6428143fd81ea0ff234ac695067e2e0c389844d0e21265629b89f89307260c21389f0930721c421088728ec31d846308886901701cc7fb46cd8516001215dc2b90576098c0d0452387261b3429147af83661a7232ec2e5211d16967b18438893706f40e0853b21dd099e133817d0bce126c2d2865d05b63d340ad41038862040a32ec26702fa19723d6c16103091696328830a893711c424d44fd89fa09922a7c5a50922153c2b647378b1a4172396c00506c1180e301872d0686260a396c3490c050ec640780f5111505fe1b8817f20e60ec2369c5330a5e2d22363c00506c919de5378b448cdb19b433b8ced03c6388a33bc1e703c233aa336ce1b19d2079470c408f8a76023a10ec21d09b517c65928b2f164117be2c7858d15f217bc2828af68bdf163c2f787530a5a2bea2f7c58f133117a6011801901f910762f488b3111e107444e45e98bd2319444345e988561b4a2b4c5710afe0ae2281c27f063d132e23580f50c850ade0648fbe83af15f42b782b683a3074417781d688730b6c19141278196049a1e1c36b0a390ece27d84ee834306840ec430586660c12010c02104050d6e0b2835a8763030c02e439b8c2a188c1f242f386660bca076c0eb01d90d6e1dc8baa865703341eb42b185620b4a182c3790bb10a5e0fd8558850329f45dd827d885e221a13cc805101610ac409422b8cee1b1a0fcc2e5132d075e0e882e110dd0746536885a839f311c62183af173104ae5028890820b20dc07a87fc81d30f8422740d789963702055c0ab1b8a0ea469a40ab875e0e7c699409b819207e2031c063013609fc06b8a9a80c7018c13f80ab0b0e0cd407440f1879610e42818bda81d317242c182cd04ea275464d84c30f5e30ea06bc0d70262010c07889c31745035e2c182cc8157026c13f8a9a8137160c13f82cd01d21724261858700c6) (ReplayFast.packedGroup 6 0x101c07f435985de205209ec13d0e11035e2a0882e815702ac06b8dbe8047008c1ac4725919625544f1895c8e4341dc224469f8a72134c274413d827a078c34f4701913a22a424288c88dbf347466983af1a490abe24a82ae8d671acc67f83711d351ace1b9836d19f51ab600c8364855f0abc77b46898d121c0467a81e51ca51a267418b251c91198639081e306de39a231dcd011d3a0dbc75244ff89fe1cb2157c909055e2ac456045fb801213bc5da44b7899212da2e2c0b520c107b633081ec89e313d422f846d126a13c449745af88ca117c236892c8a63109c44b450988da117c47344f588be17ba26cc58f0b5d093e12a824f051d120621784b90dbe3c4a223c46915b111164fb8a03067627aa11dc33f098a13a203dc07b00ee08ea214c52f177d0fce29d86b287e3119485b43ef8416003c3ce80b6865b17442e78444860f119449642cb88da30d2163c4c909b22f542f9417982ee3fea02ac47f1edd00460088857002205e444d84251162302c43e8cb30b2216b43898f890e2a0a3c0798a2d114e2e3c45c401182f216a4008885900aa00440bc884d084e144c42440558022214c426858f00aa1ffc29690b708c2213a02ac01102f2214c296841b00aa117c42742798a2628e202ac5fb1ee20cfc0798b10802301540bc80110b2216b438a85131f4214c413c84271952224a13ccca910e9004602a81790b2216b438a8a1f002232a445140dd900a10844034055858e05e406e82790b2216b43898f89051e00443648a1b0b521d6c402850907de1c9440740118b2216b43898f89051e2764388868b00aa286c00842798b2216b438986e508de106c39580f308260cfc2148279145a286c140c807084e200a13cca1b101903762d482c70b2205e42d687131f120374140827916de221c2338c350a26223206ec2cb08b20372163c179058e0c1c2c885ad0e3a196c388868b0e261a047c482dd026a0a341478055034e0044196853d0f510cb644483f301bb14bc61a4011807216b438986f709920dfc26781ab0c760374196801109010c1e2c885ad0e263e2420d84730596161c14780f30f7a15dc1ae42cb8b2216b43898f890dca106c14780f3082617b45fd834d17f10b1e2d4817910da16a416382cb0b0e16541ae830703a2323a165c865084a21820bcc17910ae05e4435882b0b2216ac388868b0e263e2417083f0854332a44d5417982f220641508c4910610a860bc85b10e260a8450d87fe854305e440c85a90596111c42982a116d6291c5c34447899214b40d8874687e316441468be103c229d211bc6db0c2e056a0bcc23702f20fc42c885ab0e221a2c389850509ea286c223880e89eb286c3fd43f18b2216ac38887190c62206c28283f08947200442f43f18b8a21a42af81cb09e908de2d48179059608dc15085050b2216ac388868b0e263e241f884a317fa111c41f44a3846e05e42d482cb05421ab41f8c5910b561c4c7c4881b17fa20ca150c4710b0a0b74344835d18260f4211bc74302f20a8428985a90596110c72e81790a0a09cc0ed8e8d09462f3c1f840f981f603e411b42a182f2144c2d484730a0a14e415082cb179a39744b584a31d1a1f94132855892d716442d587131f121c444b584cd17922f6c1474bcd82f2144c5e646ad8d5a205a5b5c2dd03e711cc0f94743834e2762150c5a902f20a8422c83f08947078c0f08d150f1e3b1a1f8c59116d50a8616e81f38a260f420bcc17907e20a842c885ab0e263e24147868103e62032150c2a107e216442978bf302dd0a861f881790b2216ac3898f890542128c5fe883c894705e41f882a10b2216ac38986810e86255a150c5a905960b7429d859509460a8434483e300860b9a251cb8717d2128c45649e388ce1aba1f8c9e307e1304e1c482e687e316442d587130dca1c8c0d883f1103d0a8623982dd0a760a824f1cc1308b2278a609c52d0d5d1a263448c9d06b90a861f1857705ce1044150861682f3219c2c8852d216e11644f186ed02f10fc62968f110e2216441f8816e95b332a456c4b0f88ca30d22e2c869099a2f222cac5bb14d90ce619c840a85db10ac17643bb819a0eea20cc59508310ab60388b0e81d70ab4075403d8b8a170c01e803f02b5151616c8544824f0594093444f88be113a3f9c45f0fe5278e2d887131f121b9426489e308512fee296842917f60cfc22c841298230d0c19d87a515ed302e213889a97e311945f84c098c5a1aba603c427113d3016236890487e3132426783f10be5300e20d84c308393006236845f12612fee85b858f0b22213249cc46d127117ee2fd90b70cca156c2c7859109b2294a328c471013e038c3284bf9992a22b25fbc46d12812f3e23484651319258e2c88962960711b4581491988d2246248dc46d08d2246a581c469179d298e2c7859114a52246236880c8f1316442c68a628df722442158b028d3f1a7c37d87891bd12fce234845f15ad2fae2348bea9223179c4884beb88da245a48cc46d12312f9e52e842b1495236629788d897430f745d04be597fa275a523c46508d2291a5efc2c9063d23d623688f4976f11b4234891c91ff11a447f48f588ca23d249cc465127127ce234846d11e125e623688d692d726f44b589590d5a25e2358c6b104690f461e8800692e314dc29789ea8dc306b45db46ad83ea1ab2180c46908be)) (q (ReplayFast.packedGroup 6 0x20403e8051050601a429c858501aa02fc22c82e70632014404080d51f5e026206ac5390b0a0c6c18e817100be174c22c80bf817e162c4b540bf816205ba04cc3210b9e13a404c81d6816314dc420407d8aaa1fc2028c5050b52014411d808100fa0b6410c853d05b208f42a2801713de3e5a03ec08100fa035417d832481271acc058832c80fb020402885850b5214e40c5807d040203fc2dd82bb05f6169c097880508823d1c0488069041202fc04982ab03b2100c34f421985f60c8a05fc0bf0e4903fe29c807d040216a44b780fe840304842ac40ff8882084c10480fe80fb14e404080510b0a16a423780d50b760aec17d85a7173a3f9426188e5055608043b384c30e1201f4144861b027a1cfa100c6b3082215f448a40d5842616ac38c86310e263e2438a80d501ff142442090b681ab14dc10990b709e22ff415040938c0a1ff2028c051010216a400382fb087101461fe85390b520144040844304e6080407f80d50fe2024c00c85d881ff25bc06ac209020a1c2a028c5a901fe14e406a84e909a6014416c83a080a3031406a85a9010213a426982010202014400a809300ce10fc26c82bb03b2244a028c0d5010213a42be84d300a20aec17d81d9125d014608084e909a2134c4b789ef00d2014401387770d7a1ad431a40d58b52035407fc2db0595035629c8c2d01aa0b6410c823481ab30b404085a900fa03fc15d87f1173a07f40ec843f0ece14a406a40ff80fa03fc29c8c2d13de01ac10084d98b5210fc10481051b62337c6d281e7219a257a0bdc9af02f6237224fc46f14990a062368280885f16a4215c51305650bae17d832084f30e0c26140818b5209e4040801104770b6c0f9408185d609e400885a904e608ec040826a847708ec28282eb148e30cc3d4423b84f216a411d82dd03e6004411d83fd84e6151211dc279002208ec16d85a903e50fde44390b6867716a44bb408192ee0204101423b85d618b411d852f09b2127a11dc2eb0a7218b461a862d0b2230bc50b85370b5a10ac506871307ba1b04393823b07ed0bae13c85a905960b6c00842cb8a721614520897684f3144c13c82cb130509e600882eb04d607bc0d483970a0a0b2c13c8c210b561c4c37b8f8904e60a3c85f852f0676264426685270726262a19dc27f03b616a421742eb8a0a0b2c13c8c210b561c4c7c4833b08da0baa19dc8e311a10bae2d58c2f216909e61758421085a0cec13c42eb85960cec4f9850504e6076c00885a905d609fc0d48397173610bc46642eb85960cec4f9850507fa144c17580f5068623ba1fec3fd0e2616ac2c684cb11f10ff67c486c107fa23345fe88de89b316a4240c5130ec90cee16580110902144c2c885ab0e263e245b786c104e60cec370854511c10cee469833b119d12062d4842d0902144c48344818b222dda165c513059510be16482528597004416585a901bd0b2e26c89d909021414395842f12e20b2a395c50509b212044ec8a17059513664ec84810a0a2c7446a85ad0e26136421789e289b327ac2ff4481919620c44658481161e2362240c8cb0e5613644ec8a17106a14143f285910b561c4c7c4828f0f6a0f54240852f144623b40e5813f1ac5232e624872b8a0a2c742d587130e56232c50d895a8e57276429b88d512c113664ec84d90a0a1cac47482cb859624342c6859111ea26aa486c6490b5923a6395890d11b2119439586ae91b314144ec88e911b211b40b7490d9892136246cc58d0b222972395c9d90e5614dc49d89d9085e285a395c9710a6e14bc4e785b109b21c6431480110a6e236429787110d1614142c8872b01e6288c0e58a7505be0c8c501832d067e3c2246cc9d9142d0b2e165842f121a30d44e442cb91d20b2c4e544d993b2141458e88d5216e27644f58505163a16b438985390ab214fc46c899509b127ae29b895493c726044a68995119d25863578c3512ce10bc4b049d98a26141423789b1801212fa144c559051203524d5cc3514ba10bc51f43078e2a32a43898a1b060e17fa4d2c5d10479238e5fe88e29313144c2f642198432262410149778a26001a4bac90f14e22a8455e496f81222ca41bb496b94561aba0fcc1f912dd2106297884092c7162c85b895d8a6614dc4ab44d992b2256c4a884d9129914a603b8689041214a23f9c1f50fe503562aa80d4925f169c57a8b72922b0e3c15f4239826208e2392c2090d121c9211cc2750471244e3448209129e31bc4a64909872622a2472c57b09d20ffc87441fb903620b206ac0d503f5238647188e5067623822f2c53b0bca179c54748e7936200ec4ce488d8fca10e21f7c53b07dd221e23289a490eb25dc4ba82ed12dd1ea63d486ae8fe7048c3f947a98f5242da42cc85912260f8448a48718b1e258a436c4c9099a26da435caaf15d521661ee83db123d20ce1a48b3690372094212882084b72bf412d8b1a8573169c15c90f30a8520660908fcf0af120167f2817502ee150a214c91b08d21c4c38a842889bf163c2c685ef159a137c582479d8a661e72298c53110f120061c3840a8f7b163c2c68b048f5316342c88be6856f0f0415b479d8a6e28823adc46916cd077e05a81de8e8721c41a488788e5b14cc29b89f48d7b14dc35e467794de19dc54d847916291ace29c84e88c77139c28c415f8d6618ea092c15f02c204947e183be8e13) (ReplayFast.packedGroup 6 0x94403780c106b6397a017c2a905921774017417b8b52024c0ae855505920c920aec5b90922124c7b182a917bd02b60498003015a05743f48a1f11ce2fbc50f90b70b7e16343298bfd1439057600180ad17de05744ae8c3512d105760018bef02ba16444e686730a6e0bd20aec003143e2fbc85b40bf8f1242da056c003143e024c05687f10fd214fc0ae87bd017e26e446b899d134e21b429140bf907a06b457c8a57017d05c61f0844e82bb000c04980ad0fe214fc097847711221fa40ae81710f7206b44dc87f3134d05c600186c90bc2137c361415d82ba23aa07cc54f0106152417f82c9066102b600180ad12ae26e44bc88d703ea26745aa89a6815b02b441e8bfd0cfe3da483180f90c962e7c25d8477117219d445140f992462c1c57b812305ad02b65f580f9015a05742f086e082bb27fc15289f481f323dc52482a514a502b64758917124610843704093800603e40498171015a05743698753136a27142328f710d5e25cc079816f88362c9a0aecb3917d205ba056c09301f2000c0ae80ad03621b4c0bd84c90df61d1a0bdcb4305da2bca0b8c09302e105be369816e81ab133c04cc7130e220cfc226409381aa026404940d582f603e406a88dd0a6611b40c6c9a3216d035604980d502f603e404088dd132e27140c5c0f50bea2e4a0bdc0f90126000c4dd809900061b4c4a08bf701aa2e2c576417181f22fb40ae809304d607bc299875302f505be32c8b0a82bb03e400188bc81f3024c13581ef214a1c4c3408ba505a103de0ae80f681ab0b6429d827f04d606a41f190d5072e1c8424340c59162109444d40b185922da204cc4710d2214ec2a884bf037200a45f14093800602c4049879d0eae1d4c4af40938162026400180c5194a1f8c0498954818b329485287130dca1f8c52b894d194e256a04cc0b10006020404c40b1800622f4001883d214a1c4c7c4800317fa209a056c99705da26d204cc95d214a1c4c04c8ca5129e028e23485fe8133263c2348962812711944b140818a661d4a02ace5d08621462028c2db17bd00be18f8a7d15760e24129401b8712094c0ee84fd04c60aa418f400d8d9206cc08240038a0a144c04080550b76006c00180510b5214e404982dd14da09cc056800d08860b340dd86db0eca149437a881c801b16ec53687650b7629b413982dd040a14e42d3829509aa02b42218767059a345437a8e5d1d1a00bc12f818d1d6206d4307800c812714e400d80030b52024c0f98faf09d20cb407c80f30fbe1af47b84093803616a43b285b1016216a43b2852f1811015604c80028037144c0018aab0006015404085a900a203142d887130d020b2c04982bb08e216ec12e8b9d0ece0b3406a801d0036028c0ec8c1504a60b7c51382d081ab0d2c1a885a70b7616144fc828707fe075a062c0030b521d3a058c7130d82111429b87150e26111c2ff40558676000e001818b1311000e001818b01a9000e05885130bda02c40018513018a0154040841b0a5601442c285a908de2e74508809306a20d2c14384bd02de179410082cd07d20ae2062c52f0fae109c3e540b18b621c7432d871b0c8e020402a85a700a2144c0588055000614ac04080510b0a16a45088093059a169c402834b06a214ac062852f02e20ffc203820100ee08ac3c242018b4e16ec2c2828703af13842c041719dda0e8c77940d58b620c1c49c86ae816314bc1d688b1097229c45eb890e80ab015428980d500a2429438987111e2a1c7432d86811f12144c02a80b105021e9a058c52f0162109c5388bab156d02c60b881d680ab01540588547102902c629788c680ab084c2d5871d0cb61c6c32387110d961c4c3408f890a2601440c580b10a5e25d402a8171083208020c5c2190aea000c29c8051010216a40c583e301270b3404942198a72062c27440558a5e075c02a8a92840324c458c85d70491062e2898fae82e3093c493416f8a6e3e82058c5af0d69000e5818003031614bc2898a508007062c0b885b10e3218a404080b102de09cc15d81d90406169c29e80c5100a14bc10083a70005080629780030746144c1ba8aa482e311a40b8818b0842080433f86531ed21c742d6858d0bde2c345d08924840314bc5b7892682e31abc058853d0b621c4c38886c10402163c1ed8f5b067e13a426285f282df16a40b8848102dd08062978b9b124d05c6109805102de16b438987110d023c541008b0302e22f7410c8289175632da10ccbdd04322b4c579851b054108060b78421042601442d6871d0cb61c4478a87131f12106c058823b055608042e8823485572dbc49542358a7a1d8c1348311046908ee47f81d70bfd0806399870e83af14bc540416f8162084c29e80511606075c1008bdd02de048c5614201960616ac38986c104760cfc27484c50b561c445cd88590be505be0b7820110223032150c3e10be50a265668ac9175e2b3a11dc7a51eb62e6c48f421995ba2d3c48e4209955a2022100c52f12062e6c53b40b18b5210ac58180b10d5d075e2d884290d5d062e85b858f0b1a24945c58acc82e305c42c5858d176e250c5c58aee82e316b421490b681ff02d47ca40f98af603e439c40518a26014205fc41b0b52193c159405180a217b405f846f149a014206acc07110102fe2d482b300a102662d4800680fb11cc07d815a80a31414028827f00a2)))) (q (q (q (ReplayFast.packedGroup 6 0x3a1a16bc0cf1abe00ac74582d7019e357c175c3af1d150b8674583af05af3a1c168c3a5053e3a220c9c4a11e8d049e01580a918ae31641be84ff001100ae0158e8b1d1e12ac712402b8056049c74483370326357c06882d083273a3c01581271d120cdc0c98cf901a60b4673f8247073a3a420c9ce8b0772043405c8193021a1ca2093ce8b024e39fc06883a51abd049e74582471d220c14036402b9d163a3c1dc802b1abe033c0688e7f05a233e47128e8b021a02e402986bb0d7241c4093800100b90b46086832b1d1500ae712806f1d163a3c015812705a20b4e1d28e8885a3014c67c83810a3900ae0868e8b0172182c1d783a51d0e3a2428e837b005633e2086ce8b01520dac0868e8d06da432c743410d81520b440868e8685a33a2c1b78cf90597033c1d78d5e82730e7c7444107826a04e40838dfa854b0a94146421b84363e7a15cc5bf0cae0bd40d38f2f05a209a40f7826684830bc42e940518482014215bc47105b606a402386a4854f00b415342678a762d1211ac3e1046900a6014807704cd0ace0d380028557165c14d86671ef908ae160822a8553127432e42a5834e006a150c58d1679070e13681c2852b131c14686850c4e14cc26d41c3835a070c1ca8bfc851314bc5d341d595f220b2030c0c300c1056e1ac87fe81c7056c0ab80e3066906de4a58a59035a275a0b7c5170c2d03e61c3876680fb13540ea807d0036013c0da850d06ad01f60b781b70b520b3407c82dd0b0e0d742bb82e700fa1fb403340f983aa0cfc144853301f107560b782dd0a7606dc239858715ce10420b7c4d5143e06dc0ea816f08be254a0b7c0f902de1aba0eac4d5143e17da0dbc4d5036e0b740e4ca1f03ee17da0dbc1b709aa03ec286833306ad06de14a847309aa16a4150840b0aee06dc00d8a6d037906de239840b07ce15dc07d8587059a07240ea81b714f10a8620d80f30e150a7600d8be303790a56058801085132864443428788be2eba140c6ab0e1909ee0fa8842843f087c0de4273806201744bd80c31c510666628819884cb399c68d81e31d2d008e00a802284c716d4363425f94fa09947b6425d86ce0d9405486e284a30024277856c849f0e24400424d908a210a0e4c571039109261b384ef04f5084e109808a82e311f40b8423b8bd21b9a11ac479089d08ae16d82ea833714d40cd4219871a157c30e4213892a13b2100c825104220a40c8881c8343168c2c181a1047d07fe1a4881e83ef06cc0d8881683e70e3c5cc41d788663e020e4c57b0afe1dba0ddc469106506461a28639023502261ea819080fb022403e41b981c231b20dac02511e506ae14789f105a5063687687bb02a902c62d4818d04fe02c404c418d89aa062e0de801a81ab03542d6417b8592140a0b8c47f123d05765ff8038813300e40d389da807305ec04c800300722fbc5cb8003003602640bd803917de05742e087a715fe248c5858f7705be42dc04187bc82bb29fc32c8a90807302640018891007205ec5cb817b0f4e02640018b0b160e3e8c85b86250ab6057201cc03900060264236817b14c642da01cc1710072000c04c88908073026400188f71246298c250817b05ea0b8479781c90bfe3dc401c865501921a3406c829c82f7000c04c852f117105c600d80030132219a097c48502e10266299812f0286117c2f78c010b5a133c2648098828714cc3a990b70aba163c4cf88d30f162662097cb03025e14cc2fb8753028603e41a484d7216e3e8c312899302bb15742d385ef07262ec479641438a66006c0bd818b02861d5c2fb846d035605740c68b8d099d06364a387830b162a1c1728315124e138c78c8be102ca122412685648317006c0bd818b08da3014481858b02ba133a0c5c5330f4e2a1485b417b8a6605ec3a981430eae11b4234891b176e1dcc3ba858b150e0b9418a81f709c63c645f08165056d05ee29988ff0f4e241453d818b153d057619f83450b5e242c27a8b9515f5050e29987530f4e0632097c01b002103e685b855b0c3903a61a2872e818322241a18878817f0d143a140ad881a1a4c306840a812716ec231408188c2050a028c0cb06b500be23583f88037024c00d802f0fe20bec2aa8438805f024c00d85a9005e14ec13f861f0372014417f8296805f0204001802f012602b400180810a9a07fc50f85490a961e2482f80c0815b020400180ad005f287c017887107ed02b60018093010202fc7e78a1f14c602b4334896501830fc42568a13162e2cd4354866a817f287c04185790b1202b43a983f6815b287c05f846517f212b457c40818126006c348808105f62ea45ce85a48103024c00d85a901021a4416d891104210206348815d05fe0b6c10884910592322202ac42d1735006e00d809300aa015e17d855080ab16a406f801a805f287c3a9401b8126006c09784770fe214fc056802f036606c44a9895101d2256a017c7e917661cdc45f401b803602b4001808112ba23543ab8c351291006e01980930b5203e400d80ad102e06cc64187371379006e0568003003616443398bb310ad006e01980930b5203e405681b1006605ec00d87af0e2616ac20d864f0dda32ca00dc0930b52000c00d82c9093e015200dc2ff00661464017854b0bce3d8c26082c9003500be1b58a7d05fe00cc01787b506363d8c7228e1d1aae398472d849100ae) (ReplayFast.packedGroup 6 0x6f20c2c1b112cd050e15a828e80a7014c209413f85820b9a046c007027e023428589b0811b11c42378345020a20dc41d808d0d8a189c08d850b107d04fe09f846f0c9904fe2c1813f06ba11c416e84d5000e0d141a98237091504fe06b8007036213541a98345020204fc6d98da10b6e06746e18cdb06e6370209fc50b000e0d1414083b0800f21f400388790dda035a003c511000e2e7c43f8505054221ea003c13f08b2050c075800707a218b42ca82db106a21740e180d6828721fc43c8a1901ad04fe401887f173e141443d858d0b5a041e50d871281fb094c06b404d809a17a407e89fd09c2333206bc22501ad034606b80d108d2207a068c1d5104e035c2de882d01a21a5441440d1820e207c41680d70b7a075441385f7034e0342083c46901af035c083881f03fa20b42108820820f0754413853303fa20b408387a7027e20ba083c82d03aa050c41340d790420754413853301ae207c0ff821881af07ec1008583030a03cc0ea8827042620a408384c71932035c2b8857f0a2e1b1a109c50b040107ee0fd8201905a075441385330d6a20bc17a81a7007201242dd8a6d103e07fc61441fd83aa209c28581fd105107ee0ea88270426142c414418583aa061441341d581d614440fd882d040220b415981d48403163c4104107886610d410040d78b7620ac06b8106844b117c41142138ff611b40fec9c30a2e207205dc163017502261a1808880ff117403f408d88ba02320fbc52d058d07b60e28660831f0b741f7412381ea0f74091818f09f20ac20e4c1ed034e2614297898703920bd20f6c98700062e7a0e4c9db10f2119407589808347331c52f410b89ce042c0d440558c5a01540304193899a19e20c2c5331ee105fe0d3803882f706c413687af03d9053e1a28ad4829b0b7c0bd409995520264364412f964606c44d6403b886a00ec28988bb029a053c21a803b025e10c425282f4829f00ec21a85330a2622ea097c4350076144c45d8533007610d4239889d086222cc097853b0b2a232423f8a6d042615dc127414d836220b2097c431086a00ec289824d075622ca01dc513029a225c09788b90a5e00ea0a6c12f083604e42d8413f8b2a072209cc4990e2504be2188513025b22b42998753104902161e48084824f11a43d58a610235046608c8322821b14444bb40eb81d61304289851113b210fa083c82f104604bc41540ef92122312075c5050a260022073c33d1e75039616683a881c30c3472f40d180fa00e2067c673129206cc4b4404983ee0122065c6db01c502e60c086d90b620b7c563871a811f072c015406d8aae1ada030c061011e2b7a030c06d154601842858ae1131a0d14140408f8a220182036c51700c32b943168ae300c101ae85287131f120a92030d0b70b1e2b2a028c3791f5d012641e81ad104d01161b4828b18e100ae7128e8b00d6357c0308e870056042c024905905ba01147a88e8918b20ccc047835708e61c12022ce8b1ea23a24036836b00d6357c0288e8b095605940228da700560dec67c80b9005a120a028cf511d1201441db8e8a817304d4085405180a23a340228da71d1612c405c82a719f102e67458f511d1201b41c3806b017101460288e8e81731b6c6af40619ea20182028cf511d1223ec0288e8680d701146d3813f1d160bb474582d3078601ac7468e8b1c4a12c405c8cf906f61472035ce8b05da032c015838500d5032e7458cf9075e3a1c06587290c2a0e943118e89019e0a7c74740cf87ca3892065ce8b07860b4a05dc0c91655023e1d283550092357a030c1391d15011674580451abe0e94068404580560ca462c8c5700c2023c6af802b008a2d2a047c06105d6023c74340b981761ca416886111d1e1864598408f88e2130c47d821080c33a2c0478e8d019e018474780b91d0e1d24199803680c301840658dd301c202e466a8e868197023c746841701963a2a05cc08f1d1a3a2c01580b91d1e389480b8cf901ca05fa065c4a7112902e671280b91e8a374a05cc0cb017233e2065ce8b011e3a3425880cb12f6184430c87ad01cb04d4072408f9d16023c07340e580560ebc1948d5e811f03947438061005631641d78d5f029a051c0a7808f087903961c180e481cf0184080408f811e1ada072c0e500c21d8474640e58876018674580611d1a039c075887701ca0ccc74580611d1a039c253811f1d1d03960728e8a81d700ac1b683731d0e33e4026806481cf3a2c1bc80e59d0e0e7c068cf511d11033e2588e2480c30df403040b98056405a030c4071d0e1014745802b18b211041d78d5f008a0ca41e7905880a7040407e80e7081501461cf8e8a80570b846af80cf19f2034473f80b91d1e3894745810d00a239e4015822504a60e6c030405180a601cc028402b8056029c0d181fc817300ac08680b91c4a03ac0938e8705ae33e413986110c3206140838d5f1c4a03bc6fd81371b4e011401580e5032603f2077c193005603bc09641079c4a02940834193824e3a1c74582cb026a049c743802b1c4a03ac08680b919f209cc3088619030b064c0c240eb82c6058474280eb1ba5041e09f810685e312c4300402b80563a1c093c0a905e500ae0938e8d05ae33e41708d5f1c4a3a2c25880d11cfe00ac08682730c2a188c1dd839f1d223a2419b84fb006d0b86170802a820f041c6d342ed875e)) (q (ReplayFast.packedGroup 6 0x21408e80eb0f9d04760388073036619c2042c01f086e021410284330e7a0b6c23880cb022f045c234805b199d045e039816920ce112a07dc07100de051207bc0ab01ee1fdc1bf82150df903de07587f4815702ac3ac40e1845209ba055c0710eaa1d441149086811327b400f408580e201bc0df814480f70bdc17c405384fe14ec14b404fa1de08f2026c5cd038201ea022c97d11b606044d940378dde0c9a01acbc3178a174a00fc50b0a2e1edc28b80890b6a02ac00f8761091e3e042c186cd06c9007e2858037003e01143748b1101f60b6c01a85db1f0206440d2857708c60f9c2b881870446089c191825701ed01162858050806f007c2398037008a139c2054045806e007c2bb84e508c500de00f81bd006e1ba42bb8a6c806f06d4027837906ad007e00f80370262067402082750a2a045c07c8052806f007c01b804f09ce06d428b8356806f145c11d8037008a17645da4045811200dc055883909da007c2c185110cf6103c2bf850b04c5007e01b80ab01ae3e041878045003e20e402690ab02de0384288808481c3374473b8e6b1c4233dc061816100620dc41788e74809b20e4209840f0b9a15ec274804d010b06c442988ad101a228c0e988bc809b39ac7a88e6f073e39d200fc0450156022401b80d7003e3e042c180f9009a0c6c04280e1069e283c0ad81d5023a03cc204824b0a5616bc7b8411d81f23e04026808501ae03841a78a0f003e011428585150156057c09e811d10720cfc2d7819f0da205cc342862708a2228c26e88a4833f3d940b9cbfd0e1a09fc41e415f901a20244078a310ffd056e0b990ab027a04640ad82648233248423f81fc81c3142c7d740858fca42e4283850f0c25013607c8037010a01347c08089003e07542c18501033d013607c8045006e02ac06b8689009a0de441c800719ee0dcc73a40859f02319c85585610231013607c80d70d1200dc055801f1f0219b402681b10a2e3ebc28388ac809b108c25484b1000e06c42878515116e214c0e58ea6808b00dc7c085830b3e2ed42dd808509f6011201bc089006e02ac7a384951e7217447c0804d0c56077a026c0ab01121c0c24a4037809a0f9c01b811e809b103420580ab0b063ce424a85bb0a2e0132055c64f13f2142c080851701ae007c7c087b70a3a0d9c0708faf06ca02a400c8f9703da001c0af81cb13ce02aa0f6c9190762001c4458343083e190a0cfc1dd016a067a0efc323010a09620eac4ed091e105c1df40378a1e00da0cdc10101c704c407141879f9e061c21c401f81ae142c28b801e828713940ea401f9f0221cc0cd884d0b36072c00f814303be09747d7815e83bf213412f82ef113d007e00f880701e603d444181db86ca3ebc373401f803e142c28b819b90e614440a78b0481bb06c406e419194fa223207bc23d01ee08ca00fc517003d02462ec8be2803f024400c80671f0213ac01281db003e21cc004836709de3ebc51780a90bb62f8c0af85110ec241640de81ed0dbd049e2888352812313ac1b24089832214842b88b2f0a2e02240488761081e1ba4056c5e906c9022605680d70362144428b8191011214842b88f35024e27e41ef8707020206f46d24127855e36e430b8524815b035c2888f8110a6049c05641918a2e2cbc7d740fd85b22892070c36506ce00940ef40ad8a2214842b88091015a03f40448b2f01c208140cd89b70322307a07ec459081618b2070cb2f01c21c1c4ac40e18122022459780fd03620a4434286270e462cec5978f35118603f40d880890e3e1cd414886850c4e1c8c0fb80910a42423c50282df0a0606f479c80e083ef2cbc58640fd812214845978f3516662c145a3847f01fa3ce477b40fd960a2ccc211851710f102b60488089165e0cfc38385170a2202b40de80fd143a28044f489590362108c72e40fd8a220cfc0448b2f01fa1c1c28881bd165e0224048833f015a145c0d6873110f239742118b0481fb1cc44db40ad96661cc450a40918a4215c4048846f13f2145c28880ac81231c1c0fb89f9020214440de851701122cbc7c0835301fa02442608965015503f6053828303ba03f20fbc5170f1e181c26141918a6614dc2888a1c8113022459785170a220616414887b029e22da093cb2f1f02049a044c089165e3e0406b8127839600ac53e87e506490226288851701e614842b88b2f1f0202243fc818510aa21344298191000d02262888f810112292428b8a37165e292c522819100c227e40fb88f08113144428b8f8106a621342888517024e3e0442480f503f623dc4fc808914b507ee20f83471dc9049e29080f30ae22cbc79a8f8114aa299c28b8511148629940fd8127149d07ee4b681b10ff206440fd41f79f0203d442540dd835a27fa062c0dd018a26245fc40c5818a07dc20d852f050a27e401c40dd83ee03742c78b7a81bb226c06e8bb30362206a06ec52d01ba07dc20d8973067e2fd44cd40dd83ee32cc21785e10a5a16a420e841b216e163c441876d13f20372062c0c51966302c52b800683ef117c0ff85ef0426229c2d687130dca106c22c81f70e2107fe10981ff114617bc2d687131f12116420d8003034e0804149832e8427117c65a420181d614c20ffc46508be22820fec4791269078616182e90dfe078415541858a22296c0c281fb8a661cbc14a834514ba143c51e41d58a76) (ReplayFast.packedGroup 6 0x12d4211805a808b129446081a7032a0b140158045012e178c534409181d6013c288810d0126069c28280910716037c46084a5051a1a143298f890c6616fc351810b01f60a245a0410b8a5e2d4207dc289128a2a8454e4091821a024c075851109ce069c28285af092a024407d8ee71dde0e9c17a40fb96b219da07bc3b30ab1037e0d38b58812f072c04b897c808b037c0224085809e24a40428a828127144404940df9182068c0e58a33030223f2048c511059a013e075853d0b0a187c16c80f701be1444289810d009e03ec03d824108ea042c220823b012103ee28280f70a7a09fc4f7404f8a7a09fc2ac80f7021a0b6405486b104c2005c7cb804e8157090c05540f781ce037e28880de81df038401c40bb8b2a00ca000c163048a02ec30c800081cf169c289850504a100ce28980330a721414124405b90e62b14266805a80671444019834d0a0a18ec049c00300bd00ce01985050a2613ba019c0330d66144c2828fad06c900ce2b7856d01ce15e417f87f1006603ac29c80931e8e0a5c18d8377075103a600180e1834e01ca06cc0c50b610006000813281ab000486e40ab800219f2045c2210c0d021628288c113422c4c04580851611022e07585a715fa144c091887315a216ec29d808b12522c041ea8b130302116c29787b30bfa3de416f863308ee1b540c940a18baa015c1b5850b0bf502562db801e80e310cc00f40579156015c0388b9f0a2e017a042c52d082901c62898070810323044998afd15b62f642cc80f50be61afc12d40718a222ae202bc5a900e202040428505156a163404a81c917061c4434580571476072c0a6829a812b02042828ab50b1a16a44f285ad0c920722042c0710a26020604080750035020605888a280eb015c0de407180e22e7c00180eb034e2acc23282f50a5e2ada038c07100ea17bc0758b210a5e42dc5f98891086227e203ac07100ea069c0018b1708ca2c8429790b70b1a143458f4075851a194c38e85ef0b5901ce06286f880e301cc3ab85330bee069c01c80710b2a18b42f790b680e71d5c2f785ad0e263e2414681a70072004429980710b4e0aec5ce820b04e21882038ca0d00e22e5c4fd407189920c042f780d480df03ac45d853301a206c414686850c4e2dfc460850d01d2001a02fc071118a01bc45d84c90a5a017c454845f19521824332864100e62e4444740739152165444e87010ce901c646288a910262e8c44e406f915203ac459845b118a14bc1c986090c823c2c44e405f81de328c462827b00be0c2445d85051181017e4218c831189016e55c8ac5046a2afa000c05b00020a6438985ad0b1e01c4039879300be1f5202dc00105321c4c02d405f836219c202dc50517061d7a010c1010b0e197a000c00100ea017c010877b0f021de41148f0a8043017c042805b0fba00843e1405b810a1d2c02d805f01ee1d64230807100ea05b40c086450c6e3da435381c708a5017e000805f00de02043bd845d0ee90206230846b0f9901be07b805f08b210cc25e847701ee01c403a820f057a1a6c07986410ff20f6422b875480bf03dc038807500be11bc21984bd08ee085436b84530ea9017e0df80010e7a03ec3a6405b8ed2017c03780710fba01d402d835f0fa5016e07b805f00de016c3ee84610c82182428885330fdd01be075808500e201cc03787c30fc20b5434b8f650e1a1e52037c05b010201bc3ea846100e214cc553408180e201d4114835e80df02143e0405b80021dec02d807100ea0d7c3bc405f800201c403a805f0f0e1dec137805b8dae195c02d405f810a01c403a806f00be1fac3e4818101020f843ed405f8042119c07b808500e201d43e1826f0c82182429985110f8d016e000808500e201cc16a8770804306fc0b640018002083c34d86410fce000403880750fb20f8422f845480030214050805f00020084038807300b60b5417286810d460c4c3a0826d0e89016e038807300b61ec202fc0210f3e01c40398671035a1e4202dc6f30f3500061e285bb0042160c09a8095000201d4039805f01b203840a4814b028e05d42e9805b0c5a0fb40f98fcf1bb236ac0558e2a81c300842cf807100ea01cc07040d98042167c038807500e60364070c8191c0103667b6878d0042017c2dd8583026a0254000807500e605240a5814702ee174c02d81210c5a36ac71583ed03e63764055ceb7095e036202fc59f00ea01bc03988191acd008603a806f00e6017c0558f511ace0ab4070878d07f600847f440e180be01bc03a8f51015620e46c140ab80be01c40378073015605dc0be82ad1a7e07c47b6849481570f2424b405f8156017c0b4807100ea01cc070810f0116089c1e28e00821f18b40388073078d038602f816900e201d428887ef0fc21194107805b0d36022c32081670f9d02ae02f816914da01c403a80ab0fd61f4411481668157017c0b48a6d0c5a02ac33780e11f4614cc28887e081c301c403a80e0815701c403a80730f8a1f740308a6b05a9017e0a5805e814311c4050805f879e05a4117810f0bd6080c1cc805e814301bc0398745041e1a641c882fd01d61d72042c0ab01ee007c21b8433010a047416d84710196028408b87a0814301d4039813d02d2112c24680a1043504f623883ce823b03dc08e801f08361cf40e68754823b02ac07b801f08661d32042c01f0866))) (q (q (ReplayFast.packedGroup 6 0x2a3400e890100722a2a019c033125a2c6c58c8039820e0362019c039034e01cc01940398072012c019c4a500660bd4591852d1659012e01c812f006724cc28288c1009622ac59684cd00660202025c18105522bf201aca0d194a2c8200ec01d00be00e40d3801321c622aa017c17f21c5007600f802308660074003841b005e247c564851109960d1c57b402f803e008c00e841b006a2024288802f114606cc0464035803e008c219888480630284455402d8a22228a011c8a101ae144427988a2803b007c21a8437112622841048bc11109000604280350b0a172c2e38001008206f406d81970471000601180350712007401680f3000201dc2c185871552107401a85830262027c166402d800200d401685850b96160c2e38c4b049a04c411e401d806a17242e585870336171c01685cb003a08f400085850b0601fa011c001006a00b42e485850b96160c2c385c7033a1b6c065823d1552018c03f40018b0e011429f800108ee00c438b8023025500c601880350b92172c2c3819d019600e2018c0310046018c5e8800108ee161c022853f0b921c5c26186fa80630e2401a40018002008e2c380350b92172c071401d826200d2000c0930b06161c21e8063003a024c2c380450a7e00b401180310096321c6138cc3197203341dc868f00c203d43bf893d00023eaa025c58707ea2704030403180c6161c02285850b062f441eb803113be1bea011c58700462704030804b00ba2f2a025c3870069008e01a8387196100760498587008a1614003801d0ed6330c65c804b0d1e32c40308023018e2f4407a805a8097161c00e858519721a3c03083470095024e2e484be80ef01dc1d980350b06161c1c4841d193501de01a85c900ee0e2427d89b081230db40034085805a171c2ac40778b92130a031c587020100d601685c70ab2161401a81b5079617e201ac02d0b8e156406b80f10069017621080bc806b00d402e8b6503ca30c202ec1e716b500d60168b71186e078c629402d80ba00d401685850b06161c03181bd00ee2d9412689e1087e2e2203bc585037a00b42c180d30f321b6c032801906c2073c0ac818b04990176016851d0b0a160c2c38063037a01741a981cf049a006c07240358b0a08140de802d0f1e00d403b8b53170a00b428e86a117020e7c5be4077805a001c2c2858700ba2eb41b78a7280bb00b42c285830a32161c02e8c470a021a846318caf03c6180a02ec02d000e0dbc1b9802d0b06161c54a4035806a081401685c90b0a160c2c384c30c5a1d9462582170d5e093201ac02d13b900c62b4886a805b17242e585870062038c0188035026a0dac13485630ad6160c02e82cd05920c3c18d8077181e2d9461f81630122060c0e2802d057e025c5de40778062160c2c28093006a160c02e801b059901762c28c3b00c6012201ac5c90b96161c4e38230806300c404c8587020216142b1856b0b06017401a82cd06360afc7e180a3155201dc5b08b7916ba04dc1678b6d010a2d9403187b8814717242c1858716ae034c3788c0317a102662c1805f038a09a406c87190cc607ac06b40358b0e04042e485cb0b06171c01a8b75155201de13a803880bb160c16480768063161c080836b0b92172c2c185c700be0264250827901462ee401a8bcb018600c402e82cd0c220c3c18d86190312058c5e340a38b0e01142c286c90256329403181048133161c2c181010b0a10f420e809917a1025e2e485cb0b0e3f0c0dc409380c60932048c05f01ae07a406c40778b9216142e585830b0e171c0808076810b161410f407f849a2ef203bc099006901d62de841480ab16dc72b404785ca06aa022c047008a0364389862d17a50116022801181ce0042022c0d90e26003c023862d008a015406285de80ab004c023807500c2217c06280b88097015449b404596c624fa007c011001e011403b401d885a09f2007c0d90e36191c38986cf008e18b4062800f06062dcc23b80910966012c2ff83a30a5e2ba403f8b20801f01dc16e83f30026011c29d82bb00ea003c0c780a9003a0a5c16f82690109024639d85fe810b18b406c87130e3a196c04280c500e61df40d88874810b17fc18980798a5e2a5a025c13901b1003e03b82dd07e60aec03a85bb1ffa01e4031800f0f7e06d40cc801d07d60704025821c80f314ec16e8cbd052d01de023862d01b21c4c0738bba808f03bc00880d90e2601dc15d8b9d00ea09c407584710b760b740c7835d07e6018c05b8047010e126a03bc07701d6287c051407781d61cb42ff8bf30f5e0c0203ac59f0b4e004402f40538e2a32a2008c013002101362998414802703a400982ff0aa2062a009c013031500762a183cd0af1004e03a8013010a02a4029401385b601e400e801300ee01340ab408584ee01d42d4808480eb024403a80b10f12057203ac075007102462a4829c810b0b6c28f4033808a00ca02dc119124205c449540458126069c03980910a22024c0d38513008a02ec075862d00b602145628af1165a0a343cb83430c790216075862d0bc5016e2f18b40808b024c075804f0a0a144402280eb0a2212940278093034e0bd4042805b0a5e2d02042c52f1539016e0758511094a024c0d382f500b60604297894480b7144404981a7051a1a1c32380910b4e03ac25285051182144c34182df0af22dcc042853f08ee) (ReplayFast.packedGroup 6 0xb200fc01f03ba008e0308030803f035c01581cb003e016403680d7007a00d4018806114ca008c0bd89d10a7603da00fc0350089006e00d800900f60244018806100da00b42e2801e80f703e403cc02f0089006e017803500ca0ecc00d4065806a002400380d30d5a0192022c0070011006e01a803d0012156429d81431cba006c256400780a2001c04880451a1d001e77280071a29007e1e583c91dce0834253801e804b00bc054802506c5002e00580fe8023097c008407783420042039c00b094501c600581d080df002c0db406d9e6a0042035c4370021018e2d9801080c3168c008405f8b42004202ec00b10bd016e005830a80af002c4324055801621ba029c00b10d1013e0058846808f16dc00840318a420042011c00b146900862198010801b002c43040098022145c017800904ba344a004c02f00123bcc0238faf1dc50026008851100423b8c004800c804300440938009805e004421980090bf620e477a401f8022144459c8031136a00442888b390502142c59f401d803a008a007c1f90017004400f85b70022008400f800f00160ef2007c021001e040401780350093097466c80511b66001c6db400f802200d4010801f0092003c21d4049802200d428882db0042007c0de843b009211c45b48c3d00d90086008801f0b6e1c1c0278011003e16dc3838071000600a424a85110092008472f404f82260042025cfaf1db2001c76d402180421bac45a4021890a008201fcd0d1caa079c761402d8022142c1b3402188fa225200ec0110a2e0044288802100220074200850b03b500862b98a29007e184c1998026803b004401a840f0dd200742d080ac803b00d420585c3004200740164021881e102c01f86e90b8615f4010403f8022145c00880190a160d9201ec511002100de2998031137d003601e80c08017013c0258037007e013c02580eb0016007c00681bd0d92002c1a9803100a900de01b800a809f11c416d80f302aa08440bb8f9f042203cc23882db02aa027c0078177005200540b59058809701c4008400786de001a023c371000d01161b98006807f0224008403d89aa02fa01ac517002100c61a28006805f142c0084029806a004200dc3d5000d002e0058aa88023017c005c0e90022006c01480c500162c2c2c785ab0e26250450d8b48805300bc00dc01b007a002c008801b006200fc16e80d90e261a047c4847100521b4c0238078807f002c00180d90e3a196c3888f150e263e24022803f17560a8c4ff4045969228840e18a98807f002c5f2401b825a0384008801b01b21194389800b007e2d8c54b403f81b21c4c2ff86d305ca25fc001401180220114077859501b21c540018a1f195100f6007818a806316a4068400b81b21c5400540298006014c06c400f809e11c400780290262194404f84c3007e040a014c47104fe00c421c809d090e021c8418029042100de21b801e801f0b6c2388037046e0adc04a800e806f11c416d8237056e003c0438691040a0c3c164827f087200dc0c6807b076a00c41e98125090e112408880c90155003e2388b6905ce08b40074039829e001a01ac59f0a16145c12840338b9a2692000c0010d9900c600089d4805b0004363401d800213da009c00101d900160008004801f00047a1400b971e000e0078863003a000c00f841b0026001c45080d70016228c05081b110721a7436e8f6e803b000c00f841b002600740038433109e2214449859d08d20f6c45384b70059007600185110006004c018801f0836001c01e8039051a1a1c31f801d18222b5a00ec001003a00c4001822b115600d4275801300660b0416d847303ae154c58b849516be17c477d4039934e004c0018031003a00cc16081a7035a00e4504403d80060074009803100660b040038533068a1cbc0d38953007309ac0d4808b01f900d6001800b0026001c2858b1f029e26a2019c13f007a019a018c00f10c5008e1b280510671004e28b8002801f000c018800f002620ec0d982e301ad004e102883b0026007400188a70a5e1444451851705ca023415c84651141004e0188002801f228c005c5110007007402f80031156003c05d88a30016000c02b805f0b1a16b438986e50235002e00e80031156017c0078595001601f43ab8a0a8017007400188ab00be003c2ca80bb00262a245048b1f01b2020c389871d05be3e24340865b040d000e02f8003194a175400e89770006002c0fa805f00262a1c5444003806a007401982dd00be036438986811f12004c14681a700062a240118471008d00d600e803305ba002c02f80d90e2614b43408f89003a17fc22c8047007100ce00989d300be03643888f150e1e042402f8a0701d600d4504400b80be036438e865b0e223c5438986810026007409a804b0066274c3d183150ec633143878165048e03241e08c7701aa202c801800b02520952019c05f01b2012c00e85d512ee32943898f89002628245448bfd00660a32025c05f01b21c7432d87130d023e2400e804b0ec609a463b81ef0682099a025c013151500e6431801380be004c03588aa806b036438986e509aa254c39180348047017c59090a50e262fc45b1401d81de008c037802d01de008c03780d7003a218c40485170a160234452847b098e0c5c0a081ae80671c7432d87130d0233843b1809b18ed008e011801d0066)) (q (ReplayFast.packedGroup 4 0x1447778ee7073e0022000c02f001a000402780d700a600440e585d500e20aaa000c0d70002001c01d801b003e0064445401f800e00ec425401b8036226442680198032007c010401b801a006c0f080208037001c1ed841b007a1d6c429400d80360064006802300ae035c428801f115d008e06b802310a1003600c800d0042035a008c05500a60044047402180320084011c0291186023c53e87e5032a01c401f40218052216a006c47f001a226406b884d003f072c174801f0055000600c800700c60b9c00083648033001c7aa8019006a1bc40548362803f29f43f28195007d006e017801b000e01ac014825d06ce17140258d0c8037001c010801b020201ac01480490256279c17480728037001c035802900361b6c0218617042205440bc83a88037001c03582e700c6000408f8210800f00bc01e8009006a001c00d802d004a00cc0138023003e01b4067806f05d2193c30183531db217141b34027801200d40168007004a00cc011801f007a033c03780dd00620782012c13b0c5e3eb40a98041004a009a019ce5d01223ebc72b4031890a000a016c035005e01e4032803d006200b400d40318276010401281c0805b1b6c01984c2803f007c018805f00c9007e00f805f0061007e01e806d003e035c5a386ed1699007e00f80b5006a) (ReplayFast.packedGroup 3 0x1a803d005e061401e8029000222f445c82870005000600081bb00ba001c2c98005001206c40574009800206ec00380050b261754299800308be003c7d34007837601340008029132d000601a8001005e0072002c0350a82035c01e88b900ea00da000c04700520024003806b005e0034173836706ca159c00580050001002e004800700d600bc00682e700220d9a000c00100c202cc0058012801300bc0044013802608fa008c001016a002c03b4009806a002401c80d6801b00040348067014e029400b801503b2045402d823e801300f401a8897117a22b423f84950a3a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29223 : (runProg 6 (evenMask 217) (s29223,get4 s29223 0) p29223).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  intro h12 h26 h28 h29 h30 h38 h64 h76 h80 h84 h90 h93 h99 h102 h104 h107 h109 h116 h117 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s29223 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4738 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5280 u107 107),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2169,(R Z6254 u28 28),Z2169,Z2169⟩,⟨Z3326,Z7337,Z3326,Z3326⟩⟩,⟨⟨Z261,(R (R Z4848 u12 12) u76 76),Z261,Z261⟩,⟨(R u120 Z1224 120),(R (R Z5621 u107 107) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2409,Z6510,Z2409,Z2409⟩,⟨Z3564,Z7582,Z3564,Z3564⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4983 u109 109),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1597,(R Z5800 u107 107),Z1597,Z1597⟩,⟨(R u116 (R u99 Z2649 99) 116),Z6814,(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,⟨Z3824,(R Z7787 u104 104),Z3824,Z3824⟩⟩,⟨⟨Z774,(R Z5131 u84 84),Z774,Z774⟩,⟨(R u116 (R u99 Z1854 99) 116),Z6006,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u121 Z2964 121),(R Z7022 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4095⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,Z5302,Z1105,Z1105⟩,⟨Z2245,(R Z6328 u80 80),Z2245,Z2245⟩,⟨Z3382,(R Z7408 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4876 u12 12) u76 76) u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1369,Z5652,Z1369,Z1369⟩,⟨Z2454,(R Z6568 u28 28),Z2454,Z2454⟩,⟨Z3613,Z7619,Z3613,Z3613⟩⟩,⟨⟨Z606,(R Z5022 u107 107),Z606,Z606⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5824 u109 109) u117 117),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2738,Z6871,Z2738,Z2738⟩,Z3868⟩,⟨⟨(R u65 Z853 65),(R (R Z5163 u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u38 Z1926 38),Z6060,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u121 Z3046 121),Z7087,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1132 7),Z5452,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6368,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3445,(R Z7476 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4896 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1427,Z5692,Z1427,Z1427⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z6688 u104 104),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3708,Z7684,Z3708,Z3708⟩⟩,⟨⟨Z667,Z5046,Z667,Z667⟩,⟨Z1714,(R Z5848 u117 117),Z1714,Z1714⟩,⟨Z2836,Z6921,Z2836,Z2836⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5186 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),Z6124,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3197 126),(R Z7147 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4829 u12 12) u76 76) u107 107),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1171 71),Z5493,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2358 62),Z6428,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3509,(R Z7530 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z415 65),Z4925,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u29 Z1554 29),Z5769,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u116 Z2589 116),Z6748,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3762,(R Z7742 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u7 Z710 7),(R Z5090 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),(R Z5970 u80 80),(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z6965,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,(R (R Z4032 u12 12) u76 76)⟩,⟨⟨Z971,Z5248,Z971,Z971⟩,⟨(R u57 Z2095 57),Z6188,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7259,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4627 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4743 u12 12) u76 76) u109 109),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1079,(R Z5286 u109 109),Z1079,Z1079⟩,⟨Z2180,(R Z6276 u104 104),Z2180,Z2180⟩,⟨Z3341,(R Z7358 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z290,(R (R Z4862 u12 12) u76 76),Z290,Z290⟩,⟨(R u121 Z1277 121),(R Z5626 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2418,Z6524,Z2418,Z2418⟩,⟨Z3570,(R Z7591 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z493,(R Z4993 u107 107),Z493,Z493⟩,⟨(R Z1602 u93 93),(R Z5805 u107 107),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u116 Z2695 116),Z6833,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3837⟩,⟨⟨(R Z783 u12 12),(R (R Z5148 u84 84) u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u116 Z1864 116),Z6014,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z3018,Z7054,Z3018,Z3018⟩,Z4120⟩⟩,⟨⟨⟨Z35,(R (R (R Z4763 u12 12) u76 76) u84 84),Z35,Z35⟩,⟨Z1113,(R Z5308 u117 117),Z1113,Z1113⟩,⟨Z2253,(R Z6336 u80 80),Z2253,Z2253⟩,⟨Z3388,(R (R Z7418 u80 80) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4881 u12 12) u76 76) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1375,(R (R Z5672 u107 107) u109 109),Z1375,Z1375⟩,⟨Z2461,Z6592,Z2461,Z2461⟩,⟨Z3619,Z7627,Z3619,Z3619⟩⟩,⟨⟨Z621,(R Z5027 u107 107),Z621,Z621⟩,⟨Z1659,(R Z5830 u109 109),Z1659,Z1659⟩,⟨(R Z2745 u61 61),Z6887,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3876⟩,⟨⟨(R u26 Z866 26),(R (R Z5167 u84 84) u109 109),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u38 Z1931 38),Z6070,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3071,Z7101,Z3071,Z3071⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4801 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),Z5467,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2306,(R Z6384 u104 104),Z2306,Z2306⟩,⟨Z3469,Z7497,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4903 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5753 u107 107) u109 109),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2512 57),Z6713,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3715,Z7699,Z3715,Z3715⟩⟩,⟨⟨Z686,(R Z5058 u84 84),Z686,Z686⟩,⟨(R u38 Z1729 38),(R Z5859 u117 117),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u120 Z2856 120),(R Z6932 u80 80),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R Z3992 u12 12) u76 76)⟩,⟨⟨Z922,Z5210,Z922,Z922⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6136,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 Z3205 126),Z7175,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4467⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z4833 u12 12) u76 76),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1182,(R Z5504 u117 117),Z1182,Z1182⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6448,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3521,Z7542,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z424 65),Z4930,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1560,(R Z5775 u117 117),Z1560,Z1560⟩,⟨Z2611,(R Z6779 u80 80),Z2611,Z2611⟩,⟨Z3780,(R Z7747 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u7 Z719 7),(R Z5096 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),Z5978,(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,⟨(R u121 Z2952 121),(R Z6977 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4047 u12 12) u76 76)⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5253,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 Z2119 121),Z6200,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3258 u128 128),(R Z7294 u80 80),(R Z3258 u128 128),(R Z3258 u128 128)⟩,(R Z4644 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1086,(R Z5291 u109 109),Z1086,Z1086⟩,⟨Z2187,(R Z6296 u80 80),Z2187,Z2187⟩,⟨Z3355,Z7371,Z3355,Z3355⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4867 u12 12) u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5632,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2435,(R Z6538 u28 28),Z2435,Z2435⟩,⟨Z3579,(R Z7596 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z519,Z5000,Z519,Z519⟩,⟨Z1614,(R Z5810 u107 107),Z1614,Z1614⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6842 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3858⟩,⟨⟨(R u1 Z823 1),(R Z5152 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u38 Z1877 38),Z6032,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u57 Z3022 57),Z7062,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4769 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1121,(R Z5439 u117 117),Z1121,Z1121⟩,⟨Z2279,Z6350,Z2279,Z2279⟩,⟨Z3417,(R (R Z7447 u28 28) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1384,(R Z5679 u107 107),Z1384,Z1384⟩,⟨Z2472,Z6614,Z2472,Z2472⟩,⟨Z3663,(R Z7648 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5032 u109 109) u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u1 Z1678 1),(R Z5837 u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2781 62),Z6893,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3880⟩,⟨⟨(R u26 Z879 26),(R Z5172 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u38 Z1945 38),Z6092,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7124,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4251⟩⟩,⟨⟨⟨Z87,(R (R Z4806 u12 12) u76 76),Z87,Z87⟩,⟨(R u7 Z1148 7),(R Z5474 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2318 u61 61),Z6404,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3473,Z7516,Z3473,Z3473⟩⟩,⟨⟨(R u71 Z363 71),(R Z4911 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z5759 u107 107),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R u121 Z2541 121),(R Z6726 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3737,Z7719,Z3737,Z3737⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z5064 u84 84) u107 107),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1758,(R Z5871 u117 117),Z1758,Z1758⟩,⟨(R Z2877 u117 117),(R Z6940 u80 80),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R (R (R Z4015 u12 12) u76 76) u107 107)⟩,⟨⟨Z941,Z5221,Z941,Z941⟩,⟨(R u38 Z2032 38),Z6154,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u126 Z3209 126),Z7212,(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4587⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4839 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1205 u56 56),(R Z5594 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u126 Z2390 126),Z6464,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3531,Z7556,Z3531,Z3531⟩⟩,⟨⟨Z436,Z4956,Z436,Z436⟩,⟨(R u29 Z1568 29),(R Z5784 u117 117),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2634 u35 35) u52 52),(R Z6796 u28 28),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,⟨Z3787,(R Z7758 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5118 u84 84) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1833,Z5986,Z1833,Z1833⟩,⟨(R u121 Z2956 121),(R Z6993 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4071⟩,⟨⟨Z1027,(R Z5268 u107 107),Z1027,Z1027⟩,⟨Z2141,Z6224,Z2141,Z2141⟩,⟨Z3317,(R Z7303 u80 80),Z3317,Z3317⟩,Z4672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1098 u30 30),Z5296,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2210 u35 35),(R (R Z6310 u28 28) u80 80),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3373,(R Z7398 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1361,Z5642,Z1361,Z1361⟩,⟨(R (R Z2450 u107 107) u109 109),(R (R Z6552 u28 28) u104 104),(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3594,Z7606,Z3594,Z3594⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z5016,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨Z1634,(R (R Z5819 u109 109) u117 117),Z1634,Z1634⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6852,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3862⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5157 u84 84) u107 107) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z6046,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3032 57),(R Z7070 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4775 u12 12) u76 76) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1126,(R Z5445 u107 107),Z1126,Z1126⟩,⟨(R Z2289 u107 107),Z6360,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3427,(R Z7462 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z334,(R (R (R Z4890 u12 12) u76 76) u117 117),Z334,Z334⟩,⟨Z1390,(R Z5685 u109 109),Z1390,Z1390⟩,⟨(R Z2480 u64 64),(R Z6674 u104 104),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3689,Z7674,Z3689,Z3689⟩⟩,⟨⟨Z654,(R Z5038 u117 117),Z654,Z654⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5842,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6911,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3885⟩,⟨⟨Z909,(R (R Z5179 u84 84) u117 117),Z909,Z909⟩,⟨(R u7 Z1986 7),(R Z6110 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3120 u128 128),(R Z7133 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4336 u107 107)⟩⟩,⟨⟨⟨Z141,(R (R Z4811 u12 12) u76 76),Z141,Z141⟩,⟨(R u71 Z1163 71),(R Z5487 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2348,(R Z6412 u28 28),Z2348,Z2348⟩,⟨Z3500,(R Z7525 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4917 u84 84) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1541 126),(R (R Z5764 u109 109) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6738 u28 28),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3754,(R Z7733 u28 28),Z3754,Z3754⟩⟩,⟨⟨Z703,(R Z5068 u84 84),Z703,Z703⟩,⟨Z1762,Z5960,Z1762,Z1762⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z6953,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,(R (R Z4023 u12 12) u76 76)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5242,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2083,(R Z6176 u80 80),Z2083,Z2083⟩,⟨Z3230,Z7232,Z3230,Z3230⟩,(R Z4615 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4843 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1212 120),Z5615,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2402,Z6484,Z2402,Z2402⟩,⟨Z3547,(R Z7568 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z473,Z4961,Z473,Z473⟩,⟨Z1585,(R (R Z5791 u107 107) u109 109),Z1585,Z1585⟩,⟨(R u116 Z2643 116),(R Z6808 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3805,(R Z7765 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R u71 Z748 71),(R Z5122 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z5994,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u121 Z2960 121),Z7003,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4087 u107 107)⟩,⟨⟨(R u29 Z1041 29),Z5275,(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R Z2159 u58 58),Z6240,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3321,Z7316,Z3321,Z3321⟩,(R Z4716 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4739 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5281 u107 107) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2171,(R Z6256 u28 28),Z2171,Z2171⟩,⟨Z3333,Z7339,Z3333,Z3333⟩⟩,⟨⟨(R u38 Z267 38),(R (R (R Z4859 u12 12) u76 76) u107 107),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u120 Z1228 120),(R Z5623 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2412,Z6512,Z2412,Z2412⟩,⟨Z3566,Z7584,Z3566,Z3566⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4987 u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1598,(R Z5801 u107 107),Z1598,Z1598⟩,⟨(R u99 Z2658 99),Z6823,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3830,Z7791,Z3830,Z3830⟩⟩,⟨⟨(R Z779 u12 12),(R Z5132 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u116 Z1858 116),Z6008,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7024,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4105 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z4760 u12 12) u76 76) u84 84) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1106,(R Z5303 u117 117),Z1106,Z1106⟩,⟨Z2247,(R (R Z6330 u80 80) u104 104),Z2247,Z2247⟩,⟨Z3384,(R Z7412 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4877 u12 12) u76 76) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1372,Z5665,Z1372,Z1372⟩,⟨Z2455,Z6572,Z2455,Z2455⟩,⟨Z3615,Z7622,Z3615,Z3615⟩⟩,⟨⟨(R u29 Z609 29),(R Z5023 u107 107),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5826 u109 109),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2740 u61 61),Z6873,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3873⟩,⟨⟨(R u65 Z854 65),(R (R Z5164 u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1927 38),(R Z6062 u28 28),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u121 Z3048 121),Z7089,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4221 u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4782 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1135 7),Z5453,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2294 u76 76),Z6370,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3446,(R Z7478 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4897 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5700,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6690,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3710,(R Z7688 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R Z676 u30 30),Z5050,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u38 Z1723 38),(R Z5849 u117 117),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2837,(R Z6922 u28 28),Z2837,Z2837⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5188 u84 84) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6130 u28 28),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u126 Z3198 126),Z7148,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4439 u109 109)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z4830 u12 12) u76 76) u109 109),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1172 71),Z5494,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2360 62),(R Z6430 u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3512,Z7533,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z418 65),Z4927,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u29 Z1555 29),(R Z5770 u117 117),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u116 Z2590 116),Z6758,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3763,(R (R Z7743 u28 28) u104 104),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5093 u84 84) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5972 u80 80),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u121 Z2949 121),(R Z6966 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4033 u12 12) u76 76) u117 117)⟩,⟨⟨Z973,(R Z5249 u107 107),Z973,Z973⟩,⟨(R u57 Z2097 57),Z6192,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7278 u104 104),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R (R Z4635 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4744 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1080,(R Z5287 u109 109),Z1080,Z1080⟩,⟨Z2183,Z6284,Z2183,Z2183⟩,⟨Z3351,(R Z7359 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z294,(R (R Z4863 u12 12) u76 76),Z294,Z294⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5628 u109 109) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2423,Z6532,Z2423,Z2423⟩,⟨Z3572,(R (R Z7592 u28 28) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R Z514 u12 12),(R Z4994 u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1603 u93 93),(R Z5806 u107 107),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6835,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3840⟩,⟨⟨Z811,(R (R Z5149 u84 84) u109 109),Z811,Z811⟩,⟨Z1871,Z6016,Z1871,Z1871⟩,⟨(R u57 Z3019 57),Z7055,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4121 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R Z5309 u117 117),Z1114,Z1114⟩,⟨Z2254,(R Z6338 u80 80),Z2254,Z2254⟩,⟨Z3412,(R Z7428 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4882 u12 12) u76 76) u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1376,(R Z5673 u107 107),Z1376,Z1376⟩,⟨Z2463,Z6598,Z2463,Z2463⟩,⟨Z3620,Z7637,Z3620,Z3620⟩⟩,⟨⟨Z626,(R Z5028 u107 107),Z626,Z626⟩,⟨(R u1 Z1666 1),(R Z5831 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2772,Z6888,Z2772,Z2772⟩,Z3877⟩,⟨⟨(R u26 Z873 26),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u38 Z1933 38),Z6080,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7112,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4803 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),Z5468,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2310,Z6386,Z2310,Z2310⟩,⟨Z3470,Z7506,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z343 7),(R Z4904 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5754 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u57 Z2515 57),Z6715,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3716,Z7706,Z3716,Z3716⟩⟩,⟨⟨Z687,(R Z5060 u84 84),Z687,Z687⟩,⟨Z1746,(R Z5864 u117 117),Z1746,Z1746⟩,⟨(R u120 Z2859 120),(R Z6933 u80 80),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R Z3999 u12 12) u76 76)⟩,⟨⟨Z926,Z5215,Z926,Z926⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6138,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 Z3206 126),(R Z7178 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4500 u117 117)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z4834 u12 12) u76 76) u117 117),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1187,(R Z5505 u117 117),Z1187,Z1187⟩,⟨(R u62 Z2367 62),Z6452,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3522,Z7543,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z427 65),Z4931,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u29 Z1564 29),Z5777,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2613,(R Z6780 u80 80),Z2613,Z2613⟩,⟨Z3782,(R (R Z7754 u28 28) u104 104),Z3782,Z3782⟩⟩,⟨⟨(R u7 Z720 7),(R Z5097 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1818,Z5980,Z1818,Z1818⟩,⟨(R u121 Z2953 121),Z6978,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4048 u12 12) u76 76)⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5254 u117 117),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6202,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R Z3259 u128 128),(R Z7295 u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩,(R Z4647 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4749 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1088,Z5292,Z1088,Z1088⟩,⟨Z2188,(R Z6300 u80 80),Z2188,Z2188⟩,⟨Z3357,(R Z7383 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R (R Z4868 u12 12) u76 76) u107 107) u109 109),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5634 u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2437,(R Z6546 u28 28),Z2437,Z2437⟩,⟨Z3589,Z7599,Z3589,Z3589⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z5012 u107 107),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5812 u107 107) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z6843 u28 28) u104 104),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3859⟩,⟨⟨(R u1 Z830 1),(R (R Z5153 u84 84) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u38 Z1879 38),Z6036,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u57 Z3029 57),Z7064,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4155 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4771 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1123,Z5441,Z1123,Z1123⟩,⟨Z2280,Z6352,Z2280,Z2280⟩,⟨Z3422,(R (R Z7449 u28 28) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4887 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1387,(R Z5680 u109 109),Z1387,Z1387⟩,⟨(R Z2475 u64 64),(R Z6656 u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3668,Z7654,Z3668,Z3668⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5034 u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5838,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6895,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3881⟩,⟨⟨(R u26 Z882 26),(R Z5176 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u38 Z1948 38),Z6100,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u116 Z3105 116),(R Z7129 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4252⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4807 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5475 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2319 u61 61),Z6406,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3489,Z7518,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4912 u84 84) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z5760 u107 107),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z6727,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3738,Z7720,Z3738,Z3738⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z5065 u84 84) u109 109),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1759 u102 102),Z5954,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6942 u80 80),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R (R (R Z4016 u12 12) u76 76) u107 107)⟩,⟨⟨Z943,(R Z5239 u109 109),Z943,Z943⟩,⟨Z2035,Z6160,Z2035,Z2035⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7217 u28 28),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4840 u12 12) u76 76) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1206 u56 56),Z5596,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u126 Z2393 126),Z6472,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3534,(R Z7557 u104 104),Z3534,Z3534⟩⟩,⟨⟨Z440,(R Z4958 u109 109),Z440,Z440⟩,⟨(R u29 Z1569 29),(R Z5785 u117 117),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2635 u52 52),Z6800,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3789,(R (R Z7759 u28 28) u104 104),Z3789,Z3789⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5119 u84 84) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1836,Z5988,Z1836,Z1836⟩,⟨(R u121 Z2957 121),(R Z6995 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4081⟩,⟨⟨(R u29 Z1028 29),(R Z5269 u109 109),(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨Z2149,Z6230,Z2149,Z2149⟩,⟨Z3318,Z7308,Z3318,Z3318⟩,(R Z4679 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1101 u30 30),Z5297,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2242,(R (R Z6312 u28 28) u80 80),Z2242,Z2242⟩,⟨Z3375,(R Z7400 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1363 u25 25) u28 28),Z5645,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R Z2451 u109 109),(R Z6554 u28 28),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3595,(R Z7607 u104 104),Z3595,Z3595⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z5017 u117 117),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1637,(R Z5821 u109 109),Z1637,Z1637⟩,⟨Z2726,Z6853,Z2726,Z2726⟩,Z3863⟩,⟨⟨(R u65 Z847 65),(R (R Z5158 u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z6048,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3033 57),(R (R Z7072 u28 28) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4776 u12 12) u76 76) u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1127,(R Z5446 u109 109),Z1127,Z1127⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6362 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3428,(R Z7464 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4892 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1391,(R Z5686 u109 109),Z1391,Z1391⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6678 u104 104),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3691,Z7675,Z3691,Z3691⟩⟩,⟨⟨Z656,Z5040,Z656,Z656⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5843 u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6918,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3886⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5182 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R Z6112 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7139,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4812 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1165 71),Z5488,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 Z2351 62),Z6416,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3501,(R (R Z7526 u28 28) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z392 1),(R Z4919 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1542 126),(R Z5766 u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6740,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3756,(R (R Z7736 u28 28) u104 104),Z3756,Z3756⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z5069 u84 84) u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1763 u102 102),Z5964,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2939 57),(R Z6954 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5243 u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u57 Z2086 57),Z6180,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3231,Z7242,Z3231,Z3231⟩,(R Z4619 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4844 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1217 120),Z5616,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2403,Z6490,Z2403,Z2403⟩,⟨Z3548,Z7572,Z3548,Z3548⟩⟩,⟨⟨Z484,(R Z4962 u117 117),Z484,Z484⟩,⟨Z1586,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1586,Z1586⟩,⟨(R u116 (R u99 Z2645 99) 116),Z6810,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,⟨Z3806,(R Z7767 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5123 u84 84) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 Z1848 99),Z5996,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u121 Z2961 121),(R Z7004 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4091 u109 109)⟩,⟨⟨Z1046,(R (R Z5277 u107 107) u109 109),Z1046,Z1046⟩,⟨(R Z2161 u58 58),Z6244,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3322,(R Z7322 u28 28),Z3322,Z3322⟩,(R (R (R Z4733 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4741 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,(R Z5284 u107 107),Z1076,Z1076⟩,⟨Z2175,Z6260,Z2175,Z2175⟩,⟨Z3337,Z7347,Z3337,Z3337⟩⟩,⟨⟨Z268,(R (R (R Z4860 u12 12) u76 76) u109 109),Z268,Z268⟩,⟨(R Z1229 u84 84),(R Z5624 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2413,(R Z6516 u104 104),Z2413,Z2413⟩,⟨Z3568,(R Z7588 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R Z491 u90 90),Z4990,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1600 u93 93),(R Z5802 u107 107),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6825,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3833,Z7804,Z3833,Z3833⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5134 u84 84) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1859,(R Z6010 u104 104),Z1859,Z1859⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7026,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,Z5305,Z1108,Z1108⟩,⟨Z2248,(R (R Z6332 u80 80) u104 104),Z2248,Z2248⟩,⟨Z3385,(R (R Z7413 u28 28) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4878 u12 12) u76 76) u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1373,(R Z5668 u117 117),Z1373,Z1373⟩,⟨Z2458,Z6580,Z2458,Z2458⟩,⟨Z3616,(R Z7623 u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u29 Z615 29),(R Z5024 u107 107),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5827 u109 109),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2743 u61 61),(R Z6874 u104 104),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3874⟩,⟨⟨Z859,(R (R Z5165 u84 84) u109 109),Z859,Z859⟩,⟨(R u38 Z1928 38),(R Z6064 u28 28),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u121 Z3055 121),Z7091,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4783 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),(R Z5464 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2297,Z6380,Z2297,Z2297⟩,⟨Z3451,(R Z7491 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5703 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2507,Z6700,Z2507,Z2507⟩,⟨Z3712,(R Z7691 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R Z677 u30 30),(R Z5052 u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u38 Z1724 38),Z5852,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2842,Z6926,Z2842,Z2842⟩,(R (R Z3983 u12 12) u76 76)⟩,⟨⟨Z917,(R (R Z5189 u84 84) u117 117),Z917,Z917⟩,⟨(R u71 Z2018 71),(R Z6132 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3199 126),(R Z7158 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4443⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4831 u12 12) u76 76),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1174 71),Z5498,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6432 u104 104),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3517,Z7535,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z421 65),(R Z4928 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u29 Z1557 29),Z5772,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u116 Z2599 116),(R Z6764 u80 80),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3776,(R Z7744 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5094 u84 84) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),Z5974,(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,⟨(R u121 Z2950 121),(R Z6972 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R (R Z4035 u12 12) u76 76) u117 117)⟩,⟨⟨Z976,(R Z5250 u109 109),Z976,Z976⟩,⟨(R u57 Z2100 57),(R Z6194 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3256,Z7282,Z3256,Z3256⟩,(R (R Z4636 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4745 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1082,(R (R Z5288 u109 109) u117 117),Z1082,Z1082⟩,⟨Z2185,Z6292,Z2185,Z2185⟩,⟨Z3352,Z7364,Z3352,Z3352⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4864 u12 12) u76 76) u117 117),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z5630 u109 109),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2425,(R Z6534 u28 28),Z2425,Z2425⟩,⟨Z3574,(R Z7593 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R Z515 u12 12),Z4995,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1605 u93 93),(R (R Z5807 u107 107) u117 117),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6839 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3841⟩,⟨⟨(R u1 Z814 1),(R Z5150 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u38 Z1873 38),Z6020,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u57 Z3020 57),Z7056,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1118,Z5312,Z1118,Z1118⟩,⟨Z2256,(R Z6340 u80 80),Z2256,Z2256⟩,⟨Z3413,(R Z7430 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4883 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1379,(R (R Z5676 u107 107) u117 117),Z1379,Z1379⟩,⟨Z2467,Z6600,Z2467,Z2467⟩,⟨Z3656,Z7639,Z3656,Z3656⟩⟩,⟨⟨(R Z646 u93 93),(R Z5029 u109 109),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1668 1),(R (R Z5833 u109 109) u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u62 Z2777 62),Z6889,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3878⟩,⟨⟨(R u26 Z875 26),(R (R Z5170 u84 84) u109 109),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u38 Z1934 38),(R Z6082 u104 104),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7114,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4804 u12 12) u76 76) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1145 7),Z5471,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2313,Z6392,Z2313,Z2313⟩,⟨Z3471,Z7508,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z344 7),(R Z4906 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5756 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2518 57),(R Z6716 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3733,Z7708,Z3733,Z3733⟩⟩,⟨⟨Z695,(R Z5061 u84 84),Z695,Z695⟩,⟨Z1752,(R Z5865 u117 117),Z1752,Z1752⟩,⟨(R u120 Z2860 120),(R Z6934 u80 80),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R (R Z4011 u12 12) u76 76)⟩,⟨⟨Z938,Z5216,Z938,Z938⟩,⟨(R u71 Z2023 71),Z6148,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3207 126),Z7182,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4559 u109 109)⟩⟩,⟨⟨⟨Z194,(R (R Z4836 u12 12) u76 76),Z194,Z194⟩,⟨Z1193,Z5588,Z1193,Z1193⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z6456 u28 28),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3524,(R Z7552 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z428 65),(R Z4933 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u29 Z1565 29),Z5778,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2626,(R Z6782 u80 80),Z2626,Z2626⟩,⟨Z3783,(R Z7755 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u7 Z722 7),(R Z5101 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1829,Z5982,Z1829,Z1829⟩,⟨(R u121 Z2954 121),Z6986,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4052 u84 84)⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5256,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2136,Z6212,Z2136,Z2136⟩,⟨(R Z3260 u128 128),(R (R Z7297 u28 28) u80 80),(R Z3260 u128 128),(R Z3260 u128 128)⟩,(R Z4648 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4750 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1089,Z5293,Z1089,Z1089⟩,⟨Z2193,(R Z6304 u80 80),Z2193,Z2193⟩,⟨Z3359,Z7385,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4869 u12 12) u76 76) u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1341,Z5636,Z1341,Z1341⟩,⟨(R (R Z2448 u107 107) u109 109),(R Z6548 u28 28),(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3591,Z7601,Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z5013 u109 109),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5816 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2706 116),(R Z6844 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3860⟩,⟨⟨(R u65 Z840 65),(R Z5155 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1885,Z6040,Z1885,Z1885⟩,⟨(R u57 Z3030 57),(R Z7068 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4159 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4772 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1124,Z5442,Z1124,Z1124⟩,⟨Z2282,Z6356,Z2282,Z2282⟩,⟨Z3424,(R Z7455 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4888 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1388,(R Z5682 u109 109),Z1388,Z1388⟩,⟨(R Z2477 u64 64),Z6664,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3675,Z7661,Z3675,Z3675⟩⟩,⟨⟨Z652,(R Z5035 u109 109),Z652,Z652⟩,⟨(R u65 Z1692 65),(R Z5839 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2790 62),(R Z6896 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3882⟩,⟨⟨Z887,(R Z5177 u84 84),Z887,Z887⟩,⟨Z1977,Z6104,Z1977,Z1977⟩,⟨(R u116 Z3106 116),(R Z7131 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4319⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4808 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5480 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2320 u61 61),Z6408,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3491,(R Z7522 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4914 u84 84),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5761 u109 109),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2560,Z6732,Z2560,Z2560⟩,⟨Z3739,Z7722,Z3739,Z3739⟩⟩,⟨⟨(R Z701 u80 80),(R Z5066 u84 84),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1760 u102 102),Z5956,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6947,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R (R Z4019 u12 12) u76 76) u109 109)⟩,⟨⟨Z958,Z5240,Z958,Z958⟩,⟨(R u38 Z2041 38),Z6168,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3211,Z7221,Z3211,Z3211⟩,(R Z4599 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4841 u12 12) u76 76) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1207 u56 56),Z5610,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2396 u102 102) u109 109),(R Z6476 u104 104),(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3545,(R Z7558 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u26 Z459 26),Z4959,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1578,Z5788,Z1578,Z1578⟩,⟨(R (R Z2637 u35 35) u52 52),Z6802,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,⟨Z3801,(R (R Z7760 u28 28) u104 104),Z3801,Z3801⟩⟩,⟨⟨(R u71 Z745 71),(R Z5120 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1839 u35 35) u52 52),(R Z5990 u28 28),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u121 Z2958 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4083⟩,⟨⟨(R u29 Z1032 29),Z5271,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z2151,Z6232,Z2151,Z2151⟩,⟨Z3319,Z7309,Z3319,Z3319⟩,Z4687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1102 u30 30),Z5298,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2243,(R Z6316 u80 80),Z2243,Z2243⟩,⟨Z3376,(R (R Z7401 u28 28) u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z311 7),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z5648 u117 117),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R Z2452 u107 107),(R Z6556 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3596,Z7608,Z3596,Z3596⟩⟩,⟨⟨Z599,Z5020,Z599,Z599⟩,⟨Z1643,(R Z5822 u109 109),Z1643,Z1643⟩,⟨Z2729,Z6859,Z2729,Z2729⟩,Z3864⟩,⟨⟨(R u65 Z849 65),(R (R Z5159 u84 84) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6052,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3034 57),(R Z7076 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4778 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1128,Z5447,Z1128,Z1128⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6364 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3441,(R (R Z7474 u80 80) u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4893 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1392,(R Z5689 u117 117),Z1392,Z1392⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6680 u104 104),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3696,Z7677,Z3696,Z3696⟩⟩,⟨⟨Z657,Z5041,Z657,Z657⟩,⟨(R u65 Z1704 65),Z5845,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2816 126),Z6919,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z3975 u12 12) u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5183 u84 84) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),Z6114,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z3191 62),Z7141,(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4344⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4826 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1167 71),Z5489,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 Z2354 62),Z6418,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3503,(R Z7527 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z396 1),(R Z4920 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u126 Z1546 126),(R Z5767 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6742,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3759,(R Z7737 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z705,(R Z5071 u84 84),Z705,Z705⟩,⟨(R Z1764 u102 102),Z5966,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2940 57),Z6955,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4027 u12 12) u76 76)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5245,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u57 Z2089 57),Z6182,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7251 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4623 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1222,(R (R Z5617 u107 107) u109 109),Z1222,Z1222⟩,⟨Z2404,Z6492,Z2404,Z2404⟩,⟨Z3550,Z7574,Z3550,Z3550⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4964,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1588,(R (R Z5794 u107 107) u109 109),Z1588,Z1588⟩,⟨(R u116 Z2646 116),Z6812,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3809,Z7770,Z3809,Z3809⟩⟩,⟨⟨(R u71 Z751 71),(R Z5125 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 (R u99 Z1852 99) 116),Z5998,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u121 Z2962 121),Z7010,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4092 u109 109)⟩,⟨⟨(R Z1072 u117 117),(R Z5278 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2162 u58 58),Z6248,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3323,Z7326,Z3323,Z3323⟩,(R (R Z4734 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,(R Z5285 u109 109),Z1077,Z1077⟩,⟨Z2177,Z6272,Z2177,Z2177⟩,⟨Z3339,(R Z7356 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z287,(R (R Z4861 u12 12) u76 76),Z287,Z287⟩,⟨(R u121 Z1276 121),(R Z5625 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2417,Z6518,Z2417,Z2417⟩,⟨Z3569,(R Z7589 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4992,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1601 u93 93),(R (R Z5803 u107 107) u117 117),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u116 Z2694 116),(R Z6829 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3835,(R Z7808 u104 104),Z3835,Z3835⟩⟩,⟨⟨Z782,(R Z5136 u84 84),Z782,Z782⟩,⟨(R u116 Z1860 116),(R Z6012 u104 104),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7037,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4119⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z4762 u12 12) u76 76) u84 84),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1112,Z5306,Z1112,Z1112⟩,⟨Z2250,(R Z6334 u80 80),Z2250,Z2250⟩,⟨Z3386,(R Z7417 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z4879 u12 12) u76 76) u109 109) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1374,Z5671,Z1374,Z1374⟩,⟨Z2459,(R Z6584 u104 104),Z2459,Z2459⟩,⟨Z3618,(R Z7624 u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u29 Z618 29),(R (R Z5025 u107 107) u117 117),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5828 u109 109) u117 117),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2744 u61 61),Z6878,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3875⟩,⟨⟨Z864,(R (R Z5166 u84 84) u109 109),Z864,Z864⟩,⟨(R u38 Z1930 38),Z6068,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u121 Z3057 121),(R Z7097 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4800 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),Z5466,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2304,(R Z6382 u104 104),Z2304,Z2304⟩,⟨Z3456,Z7495,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4900 u12 12) u76 76) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5707,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u57 Z2509 57),Z6708,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3713,(R Z7693 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z683,(R Z5053 u117 117),Z683,Z683⟩,⟨Z1726,Z5856,Z1726,Z1726⟩,⟨(R Z2849 u56 56),Z6928,(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨Z919,(R Z5192 u84 84),Z919,Z919⟩,⟨(R u71 Z2019 71),Z6134,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3204 126),Z7174,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4447⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4832 u12 12) u76 76),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1175 71),Z5502,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 Z2364 62),Z6440,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3519,Z7536,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z422 65),(R Z4929 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1558,Z5773,Z1558,Z1558⟩,⟨(R u116 Z2602 116),Z6773,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3778,(R Z7745 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u7 Z716 7),(R Z5095 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),Z5976,(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,⟨(R u121 Z2951 121),Z6976,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4036 u12 12) u76 76) u117 117)⟩,⟨⟨Z982,Z5251,Z982,Z982⟩,⟨(R u121 Z2117 121),(R Z6196 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3257,(R Z7293 u80 80),Z3257,Z3257⟩,(R Z4643 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4746 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1083,(R Z5290 u109 109),Z1083,Z1083⟩,⟨Z2186,(R Z6294 u80 80),Z2186,Z2186⟩,⟨Z3353,Z7366,Z3353,Z3353⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4866 u12 12) u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5631 u109 109),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2427,(R Z6536 u28 28),Z2427,Z2427⟩,⟨Z3575,(R Z7594 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R Z518 u12 12),(R Z4998 u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1606,(R Z5809 u107 107),Z1606,Z1606⟩,⟨(R u116 Z2700 116),(R Z6840 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3854⟩,⟨⟨(R u1 Z817 1),(R Z5151 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u38 Z1876 38),Z6028,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u57 Z3021 57),(R Z7058 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4767 u12 12) u76 76) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1119,(R Z5435 u109 109),Z1119,Z1119⟩,⟨Z2259,(R Z6348 u80 80),Z2259,Z2259⟩,⟨Z3415,(R Z7438 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4884 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1381,(R Z5678 u107 107),Z1381,Z1381⟩,⟨Z2469,(R Z6610 u104 104),Z2469,Z2469⟩,⟨Z3658,(R Z7646 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5031 u109 109),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u1 Z1677 1),(R (R Z5834 u109 109) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6891 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3879⟩,⟨⟨Z877,(R (R Z5171 u84 84) u109 109),Z877,Z877⟩,⟨(R u38 Z1937 38),(R Z6084 u104 104),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7122,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4805 u12 12) u76 76) u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),Z5472,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2316 u61 61),Z6400,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3472,(R Z7512 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z361 71),(R Z4909 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u29 Z1461 29),(R (R Z5757 u107 107) u117 117),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u57 Z2521 57),Z6725,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3735,(R Z7718 u104 104),Z3735,Z3735⟩⟩,⟨⟨Z696,(R Z5063 u84 84),Z696,Z696⟩,⟨Z1753,Z5868,Z1753,Z1753⟩,⟨Z2868,(R (R Z6936 u28 28) u80 80),Z2868,Z2868⟩,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨Z940,(R Z5218 u117 117),Z940,Z940⟩,⟨(R u38 Z2031 38),(R Z6150 u104 104),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u126 Z3208 126),(R Z7196 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4567⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4837 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1203,Z5591,Z1203,Z1203⟩,⟨(R u126 Z2386 126),Z6460,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3527,Z7554,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z430 65),Z4954,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u29 Z1566 29),Z5782,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2631,(R Z6787 u80 80),Z2631,Z2631⟩,⟨Z3784,(R Z7756 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u7 Z723 7),(R Z5117 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1831,Z5984,Z1831,Z1831⟩,⟨(R u121 Z2955 121),Z6988,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4064⟩,⟨⟨Z1023,Z5257,Z1023,Z1023⟩,⟨Z2140,(R Z6216 u104 104),Z2140,Z2140⟩,⟨(R Z3261 u128 128),(R Z7301 u80 80),(R Z3261 u128 128),(R Z3261 u128 128)⟩,Z4651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,(R Z5294 u117 117),Z1095,Z1095⟩,⟨Z2196,(R Z6308 u80 80),Z2196,Z2196⟩,⟨Z3372,Z7387,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1358,(R Z5639 u117 117),Z1358,Z1358⟩,⟨(R (R Z2449 u107 107) u109 109),(R (R Z6550 u28 28) u104 104),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3593,Z7602,Z3593,Z3593⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z5015,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5817 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6850,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3861⟩,⟨⟨(R u65 Z843 65),(R Z5156 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1897,(R Z6044 u80 80),Z1897,Z1897⟩,⟨(R u57 Z3031 57),(R Z7069 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4774 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1125,Z5444,Z1125,Z1125⟩,⟨Z2285,Z6358,Z2285,Z2285⟩,⟨Z3425,(R Z7457 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4889 u12 12) u76 76),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1389,(R (R Z5683 u109 109) u117 117),Z1389,Z1389⟩,⟨(R Z2478 u64 64),Z6672,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3677,(R Z7673 u104 104),Z3677,Z3677⟩⟩,⟨⟨Z653,Z5036,Z653,Z653⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5841,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6897,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3883⟩,⟨⟨Z897,(R Z5178 u84 84),Z897,Z897⟩,⟨(R u7 Z1981 7),Z6108,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z3117 116),(R (R Z7132 u28 28) u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4332⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5486 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2321 u61 61),(R Z6410 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3498,(R Z7523 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z387,(R Z4915 u84 84),Z387,Z387⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z5762 u109 109),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨Z2570,(R Z6733 u80 80),Z2570,Z2570⟩,⟨Z3741,Z7727,Z3741,Z3741⟩⟩,⟨⟨(R Z702 u80 80),(R Z5067 u84 84),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1761 u102 102),Z5958,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6949 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R (R (R Z4020 u12 12) u76 76) u109 109)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5241,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z2055 u56 56),Z6172,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3228,(R Z7228 u28 28),Z3228,Z3228⟩,(R (R Z4608 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4842 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1210,(R Z5613 u117 117),Z1210,Z1210⟩,⟨Z2401,Z6480,Z2401,Z2401⟩,⟨Z3546,Z7561,Z3546,Z3546⟩⟩,⟨⟨(R Z462 u12 12),Z4960,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1584,(R (R Z5790 u107 107) u109 109),Z1584,Z1584⟩,⟨(R u116 (R u99 Z2642 99) 116),Z6803,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,⟨Z3803,(R Z7763 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u71 Z746 71),(R Z5121 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 Z1846 99),(R Z5992 u28 28),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u121 Z2959 121),(R Z6997 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4084⟩,⟨⟨(R u29 Z1038 29),(R Z5273 u117 117),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R Z2157 u58 58),(R Z6236 u80 80),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3320,Z7314,Z3320,Z3320⟩,(R Z4715 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1103,(R Z5299 u117 117),Z1103,Z1103⟩,⟨Z2244,(R Z6326 u80 80),Z2244,Z2244⟩,⟨Z3378,(R Z7405 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4875 u12 12) u76 76) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z5649 u117 117),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R (R Z2453 u107 107) u109 109),(R Z6560 u28 28),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3610,(R Z7618 u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u29 Z602 29),(R (R Z5021 u107 107) u109 109),(R u29 Z602 29),(R u29 Z602 29)⟩,⟨(R Z1654 u128 128),(R Z5823 u109 109),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2735,(R Z6869 u104 104),Z2735,Z2735⟩,Z3866⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1925 38),Z6056,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u121 Z3045 121),(R Z7078 u80 80),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4779 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,Z5449,Z1129,Z1129⟩,⟨(R (R Z2292 u76 76) u107 107),Z6366,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3443,(R Z7475 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1393,Z5691,Z1393,Z1393⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6686 u104 104),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3707,Z7682,Z3707,Z3707⟩⟩,⟨⟨Z663,(R Z5043 u117 117),Z663,Z663⟩,⟨Z1712,Z5846,Z1712,Z1712⟩,⟨Z2825,Z6920,Z2825,Z2825⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R Z913 u84 84),(R Z5185 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1993 7),Z6120,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z7146,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨Z164,(R (R Z4828 u12 12) u76 76),Z164,Z164⟩,⟨(R u71 Z1169 71),Z5492,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6426,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3505,(R Z7528 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z398 1),Z4922,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,Z5768,Z1553,Z1553⟩,⟨(R (R Z2586 u52 52) u58 58),Z6744,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3760,(R Z7738 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u7 Z707 7),(R Z5072 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 Z1797 99),Z5968,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u57 Z2945 57),(R Z6961 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨(R Z969 u67 67),Z5246,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u57 Z2091 57),Z6184,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7253 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4624 u109 109)⟩⟩,⟨⟨⟨Z247,(R (R Z4847 u12 12) u76 76),Z247,Z247⟩,⟨(R u120 Z1223 120),(R Z5619 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2407,Z6500,Z2407,Z2407⟩,⟨Z3563,(R Z7578 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R Z488 u76 76),Z4981,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1589,(R Z5796 u107 107),Z1589,Z1589⟩,⟨(R u116 (R u99 Z2647 99) 116),(R Z6813 u104 104),(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,⟨Z3823,(R Z7782 u104 104),Z3823,Z3823⟩⟩,⟨⟨(R Z754 u80 80),(R Z5128 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u99 Z1853 99),Z6000,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u121 Z2963 121),Z7012,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4093⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5279 u107 107),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2164,Z6252,Z2164,Z2164⟩,⟨Z3324,(R Z7333 u28 28),Z3324,Z3324⟩,(R (R Z4736 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29223 ok29223)
