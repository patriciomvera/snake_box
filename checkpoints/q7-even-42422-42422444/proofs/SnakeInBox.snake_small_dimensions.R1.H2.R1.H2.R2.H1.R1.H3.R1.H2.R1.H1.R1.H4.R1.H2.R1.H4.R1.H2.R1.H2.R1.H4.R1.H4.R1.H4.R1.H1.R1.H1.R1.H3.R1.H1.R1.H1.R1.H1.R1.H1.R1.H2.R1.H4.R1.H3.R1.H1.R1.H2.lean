import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s21707 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136354743648356) (lf 90117) (lf 90117)) (node (lf 1450033) (lf 7674512144379207122956) (lf 1450033) (lf 1450033)) (node (lf 15369789603) (lf 999890383721447462) (lf 15369789603) (lf 15369789603)) (lf 3391829)) (node (node (lf 1140957193) (lf 9371981919621785370682) (lf 1140957193) (lf 1140957193)) (node (lf 175926223028272) (lf 6493929535256949604372) (lf 175926223028272) (lf 175926223028272)) (node (lf 16175177901) (lf 8781587036667273412678) (lf 16175177901) (lf 16175177901)) (lf 3473791)) (node (node (lf 1279039888305586188) (lf 8486529214475047567450) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 44535120437257) (lf 765694407004733462) (lf 44535120437257) (lf 44535120437257)) (lf 8523800631) (lf 864776894657511452)) (node (node (lf 10847144912193109417990) (lf 5903651732698609958920) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698569923) (lf 765699904562872352) (lf 14698569923) (lf 14698569923)) (lf 3277083) (lf 13690830902))) (node (node (node (lf 1089541) (lf 954868679756480566) (lf 1089541) (lf 1089541)) (node (lf 102266595197074) (lf 6493947545257412608012) (lf 102266595197074) (lf 102266595197074)) (node (lf 1892455) (lf 7453340386469849055280) (lf 1892455) (lf 1892455)) (lf 3318163)) (node (node (lf 14161191059) (lf 8486511185782886891584) (lf 14161191059) (lf 14161191059)) (node (lf 869299194305052832) (lf 7674566191972782178324) (lf 869299194305052832) (lf 869299194305052832)) (lf 62129856913489) (lf 12482723851)) (node (node (lf 1319063) (lf 999876090942701580) (lf 1319063) (lf 1319063)) (node (lf 1495239061920104516) (lf 882787997316579350) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2007277) (lf 1035913683047874588)) (node (node (lf 101166882275464) (lf 7231862342004387381256) (lf 101166882275464) (lf 101166882275464)) (node (lf 1540295950055653398) (lf 8191237162221244547104) (lf 1540295950055653398) (lf 1540295950055653398)) (lf 3326247) (lf 136351925076026))) (node (node (node (lf 13221666949) (lf 1144030862041055286) (lf 13221666949) (lf 13221666949)) (node (lf 11584834533905444192282) (lf 738667311682322444) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9076870067985174806694) (lf 108864000032838) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3285391)) (node (node (lf 116558702747780) (lf 1008922871206674504) (lf 116558702747780) (lf 116558702747780)) (node (lf 46734412161093) (lf 891813891221798932) (lf 46734412161093) (lf 46734412161093)) (lf 958547) (lf 131948911968267)) (node (node (lf 15100813469) (lf 999907976779907142) (lf 15100813469) (lf 15100813469)) (node (lf 5436465227) (lf 6494019610548032061466) (lf 5436465227) (lf 5436465227)) (lf 3187075) (lf 8855464061865049227292)) (node (node (lf 1351106279510458404) (lf 101164197412872) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 122060489244874) (lf 828759099465662500) (lf 122060489244874) (lf 122060489244874)) (lf 3359035) (lf 15301640264))) (node (node (node (lf 80999653353768227677749252) (lf 8486367067296275890234) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12953559213) (lf 101164465848332) (lf 12953559213) (lf 12953559213)) (node (lf 15906463915) (lf 936853183077679166) (lf 15906463915) (lf 15906463915)) (lf 3424633)) (node (node (lf 102814874558611) (lf 1035953265466703944) (lf 102814874558611) (lf 102814874558611)) (node (lf 1630279) (lf 6272613643467817746454) (lf 1630279) (lf 1630279)) (lf 1859763) (lf 7084324429206577840156)) (node (node (lf 15235113123) (lf 828743704423596040) (lf 15235113123) (lf 15235113123)) (node (lf 101553901283135817486237712) (lf 7453376403172240179226) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3244301) (lf 864785690750533676)) (node (node (lf 130303739076749) (lf 909801898499457032) (lf 130303739076749) (lf 130303739076749)) (node (lf 1843297) (lf 855785095410728998) (lf 1843297) (lf 1843297)) (lf 3227975) (lf 131955623329876)))) (node (node (node (node (lf 286731) (lf 139653412798566) (lf 286731) (lf 286731)) (node (lf 11216124826914795126800) (lf 5903633720499123699724) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1859779) (lf 7674638261661448142890) (lf 1859779) (lf 1859779)) (lf 3359063)) (node (node (lf 2214731785) (lf 954868679756546112) (lf 2214731785) (lf 2214731785)) (node (lf 175926222913568) (lf 7674521155976508391444) (lf 175926222913568) (lf 175926222913568)) (node (lf 1957999) (lf 936859780147445834) (lf 1957999) (lf 1957999)) (lf 837755296490422283)) (node (node (lf 103914386186389) (lf 9372063005305799114848) (lf 103914386186389) (lf 103914386186389)) (node (lf 12101532530700077023240) (lf 855785094336987158) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 17114800375) (lf 7084387479601361141788)) (node (node (lf 12416508069) (lf 7305604282303086018568) (lf 12416508069) (lf 12416508069)) (node (lf 46734814781461) (lf 855785095008075808) (lf 46734814781461) (lf 46734814781461)) (lf 3440925) (lf 15301640246))) (node (node (node (lf 1409392645) (lf 112155286896694) (lf 1409392645) (lf 1409392645)) (node (lf 11437512784544503578662) (lf 7305604284502109274124) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 61029808365639) (lf 936845486496284720) (lf 61029808365639) (lf 61029808365639)) (lf 3473761)) (node (node (lf 7748434236364146507923) (lf 9150611986836148224064) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5033730115) (lf 828752501322055700) (lf 5033730115) (lf 5033730115)) (lf 1657386792662138928) (lf 13690830859)) (node (node (lf 1564827) (lf 936831193717538838) (lf 1564827) (lf 1564827)) (node (lf 114912724082885) (lf 8781541974282720559126) (lf 114912724082885) (lf 114912724082885)) (lf 69826438225983) (lf 8265060165114212745244)) (node (node (lf 10994466657705893576714) (lf 7674593206973476683784) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16644833492) (lf 891800694129475616) (lf 16644833492) (lf 16644833492)) (lf 3260715) (lf 116561118134336))) (node (node (node (lf 319495) (lf 1035951066443415606) (lf 319495) (lf 319495)) (node (lf 103916399583387) (lf 7453232280287582666764) (lf 103916399583387) (lf 103916399583387)) (node (lf 66528037642343) (lf 114361558171728) (lf 66528037642343) (lf 66528037642343)) (lf 3408241)) (node (node (lf 2214780949) (lf 1117009263874179144) (lf 2214780949) (lf 2214780949)) (node (lf 97926681079912863791333380) (lf 7674701299961603538964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 811091) (lf 1144016568389681163)) (node (node (lf 1335331) (lf 134705073422430) (lf 1335331) (lf 1335331)) (node (lf 5302214727) (lf 7674611231267590848538) (lf 5302214727) (lf 5302214727)) (lf 3416479) (lf 11543167020)) (node (node (lf 103915728511147) (lf 8191210127429340741640) (lf 103915728511147) (lf 103915728511147)) (node (lf 1826911) (lf 792723701350400036) (lf 1826911) (lf 1826911)) (lf 3506491) (lf 17046683720))) (node (node (node (lf 112710479093893) (lf 981886979388538938) (lf 112710479093893) (lf 112710479093893)) (node (lf 1564735) (lf 855760901994168332) (lf 1564735) (lf 1564735)) (node (lf 15235375275) (lf 891820485338775620) (lf 15235375275) (lf 15235375275)) (lf 3219847)) (node (node (lf 14698373275) (lf 1080990361923141704) (lf 14698373275) (lf 14698373275)) (node (lf 1630402) (lf 7231844335302459260950) (lf 1630402) (lf 1630402)) (lf 958565) (lf 105563585773596)) (node (node (lf 1315106069256880132) (lf 8191020976244990836744) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131956429430988) (lf 936833391868379162) (lf 131956429430988) (lf 131956429430988)) (lf 3162383) (lf 9150422824656682041388)) (node (node (lf 8707709976289488486540) (lf 5534689831825006821388) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1585320401457250336) (lf 936849888703545382) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3195211) (lf 125358956118106)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102259413696566) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 132504104607917) (lf 828744804203675660) (lf 132504104607917) (lf 132504104607917)) (node (lf 13134604255219359170628) (lf 7231979454286396899370) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3490135)) (node (node (lf 5436088337) (lf 1080969471201968192) (lf 5436088337) (lf 5436088337)) (node (lf 106115691389089) (lf 7231817312605183361044) (lf 106115691389089) (lf 106115691389089)) (node (lf 13503521126143398363182) (lf 1071978764487688286) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1080949679992307723)) (node (node (lf 103914654638221) (lf 9372063007504822370404) (lf 103914654638221) (lf 103914654638221)) (node (lf 13758980291) (lf 999900282413105174) (lf 13758980291) (lf 13758980291)) (lf 2039929) (lf 8486367050803601473564)) (node (node (lf 12416508041) (lf 828750301493461000) (lf 12416508041) (lf 12416508041)) (node (lf 1531287650685190164) (lf 936849888300892192) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3211553) (lf 17046683702))) (node (node (node (lf 9463472261) (lf 131948912115766) (lf 9463472261) (lf 9463472261)) (node (lf 16644571321) (lf 8781343810401557757964) (lf 16644571321) (lf 16644571321)) (node (lf 131407143526567) (lf 999903583229689918) (lf 131407143526567) (lf 131407143526567)) (lf 3375461)) (node (node (lf 5704425477) (lf 954875276826345544) (lf 5704425477) (lf 5704425477)) (node (lf 15235326147) (lf 7674593213570546450452) (lf 15235326147) (lf 15235326147)) (lf 132507192107185) (lf 15033171979)) (node (node (lf 1827007) (lf 134700510019610) (lf 1827007) (lf 1827007)) (node (lf 130306155323589) (lf 6272613645666841002010) (lf 130306155323589) (lf 130306155323589)) (lf 140204310388959) (lf 8855392004271011168284)) (node (node (lf 12550774955) (lf 765686710423339016) (lf 12550774955) (lf 12550774955)) (node (lf 2031840) (lf 999887085186564128) (lf 2031840) (lf 2031840)) (lf 3178801) (lf 126456722931776))) (node (node (node (lf 9740205138888510980100) (lf 1080990361923141686) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 855787295844221098) (lf 7305676342096147333132) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 62129454227529) (lf 7305793463174249873470) (lf 62129454227529) (lf 62129454227529)) (lf 3539313)) (node (node (lf 153933775552532) (lf 1035947767908483144) (lf 153933775552532) (lf 153933775552532)) (node (lf 117111747289221) (lf 7674737328758622568468) (lf 117111747289221) (lf 117111747289221)) (lf 2023669) (lf 1080969471201902603)) (node (node (lf 11208532131) (lf 6051162634893771505672) (lf 11208532131) (lf 11208532131)) (node (lf 7449731143) (lf 7674638252865355120666) (lf 7449731143) (lf 7449731143)) (lf 3547567) (lf 116559775957036)) (node (node (lf 103915460059277) (lf 7674728314962298044424) (lf 103915460059277) (lf 103915460059277)) (node (lf 8523604059) (lf 7231979450987862016036) (lf 8523604059) (lf 8523604059)) (lf 3408193) (lf 126457528238156))) (node (node (node (lf 112160656171140) (lf 1080966172667084858) (lf 112160656171140) (lf 112160656171140)) (node (lf 69823216705591) (lf 8191246158425383026700) (lf 69823216705591) (lf 69823216705591)) (node (lf 129757540335786) (lf 936856481612562500) (lf 129757540335786) (lf 129757540335786)) (lf 3441021)) (node (node (lf 18143888236565) (lf 1144050653250650184) (lf 18143888236565) (lf 18143888236565)) (node (lf 15436669122) (lf 6272631657866327261206) (lf 15436669122) (lf 15436669122)) (lf 2007253) (lf 119857237147676)) (node (node (lf 11611185285) (lf 828744803935240200) (lf 11611185285) (lf 11611185285)) (node (lf 16107962577) (lf 8191093047033168429088) (lf 16107962577) (lf 16107962577)) (lf 3293455) (lf 1008900880974020652)) (node (node (lf 3288719399) (lf 6124985642184786214924) (lf 3288719399) (lf 3288719399)) (node (lf 15101321377) (lf 7231979452087373643814) (lf 15101321377) (lf 15101321377)) (lf 3391821) (lf 139652607492186)))) (node (node (node (node (lf 1335443) (lf 1035930175722176566) (lf 1335443) (lf 1335443)) (node (lf 3959873587) (lf 8191029985643268849676) (lf 3959873587) (lf 3959873587)) (node (lf 1099008066820260004) (lf 8191291210914331230250) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3490139)) (node (node (lf 1812127763) (lf 8043735284817523802176) (lf 1812127763) (lf 1812127763)) (node (lf 106115557105825) (lf 6493974571253223391252) (lf 106115557105825) (lf 106115557105825)) (lf 140203907735783) (lf 981879282806915083)) (node (node (lf 846764701413228684) (lf 720652914045222924) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1679437) (lf 7674701301061115166742) (lf 1679437) (lf 1679437)) (lf 206716307144808) (lf 954848888547246108)) (node (node (lf 12416589961) (lf 8191075019440519381000) (lf 12416589961) (lf 12416589961)) (node (lf 1098995421161226388) (lf 7674701306558673305632) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3162407) (lf 119859250413626))) (node (node (node (lf 10000375941) (lf 1026932871938015286) (lf 10000375941) (lf 10000375941)) (node (lf 1414164371814629418) (lf 8191075021639542636556) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1108016365720846502) (lf 999906881764573252) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506533)) (node (node (lf 85771907383428) (lf 1035940071326974024) (lf 85771907383428) (lf 85771907383428)) (node (lf 14161633475) (lf 7674638249566820237332) (lf 14161633475) (lf 14161633475)) (lf 132507124990128) (lf 16643981323)) (node (node (lf 53330676293661) (lf 114361558278224) (lf 53330676293661) (lf 53330676293661)) (node (lf 1062963875027697860) (lf 7305631313796454940698) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 140204243271902) (lf 8855446047466539712540)) (node (node (lf 26941055131685) (lf 891813890416492552) (lf 26941055131685) (lf 26941055131685)) (node (lf 1558297154224275482) (lf 7010528450110397169700) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3408183) (lf 13690830920))) (node (node (node (lf 352267) (lf 864793387868880954) (lf 352267) (lf 352267)) (node (lf 855786745484361882) (lf 7010555458514021908492) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 13282196226605860028488) (lf 7674737351848366751806) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3539315)) (node (node (lf 50031738724379) (lf 1026943867054456904) (lf 50031738724379) (lf 50031738724379)) (node (lf 954875284410613892) (lf 8191291198819703324692) (lf 954875284410613892) (lf 954875284410613892)) (lf 2023651) (lf 1080987063388209163)) (node (node (lf 11476983971) (lf 5534689829625983565832) (lf 11476983971) (lf 11476983971)) (node (lf 62127843418185) (lf 101165405372442) (lf 62127843418185) (lf 62127843418185)) (lf 3227913) (lf 126455380754476)) (node (node (lf 130304007577765) (lf 7674737322161552801800) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101321435) (lf 8191291207615796346916) (lf 15101321435) (lf 15101321435)) (lf 3522881) (lf 119860995244116))) (node (node (node (lf 385035) (lf 9371864826031473524794) (lf 385035) (lf 385035)) (node (lf 17114325179) (lf 8191291194421656813580) (lf 17114325179) (lf 17114325179)) (node (lf 1941709) (lf 909835983359918150) (lf 1941709) (lf 1941709)) (lf 3359103)) (node (node (lf 10477894764999764770828) (lf 9371954907919625748556) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 57729796874311) (lf 828753600967917590) (lf 57729796874311) (lf 57729796874311)) (lf 991351) (lf 131951865233436)) (node (node (lf 1026915284114751620) (lf 7453160220494521352200) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 745555) (lf 747685506053357600) (lf 745555) (lf 745555)) (lf 3424537) (lf 9371954890327439704108)) (node (node (lf 4228243499) (lf 7010429357724455305228) (lf 4228243499) (lf 4228243499)) (node (lf 6913040483) (lf 8191246172719034187814) (lf 6913040483) (lf 6913040483)) (lf 3178833) (lf 136354475212896))))) (node (node (node (node (node (lf 155653) (lf 139653278580836) (lf 155653) (lf 155653)) (node (lf 62126769446959) (lf 8191020978444014092300) (lf 62126769446959) (lf 62126769446959)) (node (lf 1892579) (lf 8781650069469870669862) (lf 1892579) (lf 1892579)) (lf 3424597)) (node (node (lf 2214731789) (lf 9150666026733141884986) (lf 2214731789) (lf 2214731789)) (node (lf 175926223028256) (lf 828744804740546580) (lf 175926223028256) (lf 175926223028256)) (node (lf 15906676941) (lf 999907975907491910) (lf 15906676941) (lf 15906676941)) (lf 3506559)) (node (node (lf 88521223397525) (lf 9150612001129799385178) (lf 88521223397525) (lf 88521223397525)) (node (lf 57729259970569) (lf 828759098526138390) (lf 57729259970569) (lf 57729259970569)) (lf 974951) (lf 85766739247132)) (node (node (lf 15503515811) (lf 6272586614173472079880) (lf 15503515811) (lf 15503515811)) (node (lf 14698569875) (lf 7305703374689027883040) (lf 14698569875) (lf 14698569875)) (lf 3293467) (lf 14227767350))) (node (node (node (lf 872488965) (lf 1026926274868150326) (lf 872488965) (lf 872488965)) (node (lf 34638307680279) (lf 828747003226963980) (lf 34638307680279) (lf 34638307680279)) (node (lf 61029942616135) (lf 855780693203468336) (lf 61029942616135) (lf 61029942616135)) (lf 3375457)) (node (node (lf 12013723795) (lf 8855446067257749012544) (lf 12013723795) (lf 12013723795)) (node (lf 869298094524989600) (lf 720657311219318804) (lf 869298094524989600) (lf 869298094524989600)) (lf 62129856913457) (lf 12885426187)) (node (node (lf 1564833) (lf 720658411603361814) (lf 1564833) (lf 1564833)) (node (lf 1495239061920104460) (lf 7674737329858134196246) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1941693) (lf 1080949679992668188)) (node (node (lf 101166882259080) (lf 738665112659066888) (lf 101166882259080) (lf 101166882259080)) (node (lf 1540295949250248726) (lf 882793494874718240) (lf 1540295949250248726) (lf 1540295949250248726)) (lf 3162411) (lf 139650460008506))) (node (node (node (lf 13221798021) (lf 1008926169741606966) (lf 13221798021) (lf 13221798021)) (node (lf 105016045559979) (lf 6272640659568023879692) (lf 105016045559979) (lf 105016045559979)) (node (lf 62129454243941) (lf 1071965575314260038) (lf 62129454243941) (lf 62129454243941)) (lf 3309935)) (node (node (lf 1237015) (lf 1026937269984591944) (lf 1237015) (lf 1237015)) (node (lf 55530505183301) (lf 936849887495585812) (lf 55530505183301) (lf 55530505183301)) (lf 958515) (lf 139646432886795)) (node (node (lf 15101075617) (lf 134703731245130) (lf 15101075617) (lf 15101075617)) (node (lf 5436465223) (lf 7010528444612839030810) (lf 5436465223) (lf 5436465223)) (lf 3293443) (lf 8855473069064303984668)) (node (node (lf 1351106279510458380) (lf 7231979435594699227144) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 122060489244826) (lf 7010555471708161441828) (lf 122060489244826) (lf 122060489244826)) (lf 3391803) (lf 15435874376))) (node (node (node (lf 81000833945388945089052676) (lf 9150449853951027707962) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953559197) (lf 7231979437793722482700) (lf 12953559197) (lf 12953559197)) (node (lf 16040878283) (lf 8781587032269226901566) (lf 16040878283) (lf 16040878283)) (lf 3449251)) (node (node (lf 120407060603027) (lf 1080989262411497544) (lf 120407060603027) (lf 120407060603027)) (node (lf 5302198343) (lf 6493974572352735019030) (lf 5302198343) (lf 5302198343)) (lf 1728691) (lf 8264916049926136627228)) (node (node (lf 1351717) (lf 7305577260705321746440) (lf 1351717) (lf 1351717)) (node (lf 101553901350691461298487312) (lf 891797395594592282) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3260685) (lf 954857684640120876)) (node (node (lf 6936768500368374268044) (lf 8191291192222633558024) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53332689952801) (lf 882806693175001126) (lf 53332689952801) (lf 53332689952801)) (lf 3293511) (lf 136353669906516)))) (node (node (node (node (lf 548875) (lf 136355548954736) (lf 548875) (lf 548875)) (node (lf 11216124835161333678096) (lf 6051207673089068548108) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1859747) (lf 792726999885283370) (lf 1859747) (lf 1859747)) (lf 3408215)) (node (node (lf 3288473609) (lf 981890277923422272) (lf 3288473609) (lf 3288473609)) (node (lf 106115691421881) (lf 675621314945531924) (lf 106115691421881) (lf 106115691421881)) (node (lf 69826572574823) (lf 999910174930747466) (lf 69826572574823) (lf 69826572574823)) (lf 864776894657298443)) (node (node (lf 103914386186381) (lf 8855473108646722584676) (lf 103914386186381) (lf 103914386186381)) (node (lf 1663051) (lf 882806692101259286) (lf 1663051) (lf 1663051)) (lf 16712130791) (lf 9371783744745506291740)) (node (node (lf 11208532105) (lf 7674539163777948139528) (lf 11208532105) (lf 11208532105)) (node (lf 1531287650685304900) (lf 882806692772347936) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3490077) (lf 15435874358))) (node (node (node (lf 2483134469) (lf 116553870278710) (lf 2483134469) (lf 2483134469)) (node (lf 11437512784544503578646) (lf 7453178237092054122508) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 61029808136231) (lf 882809992917844030) (lf 61029808136231) (lf 61029808136231)) (lf 3490145)) (node (node (lf 1220629) (lf 9371972915721065496640) (lf 1220629) (lf 1220629)) (node (lf 13356277955) (lf 7674584206371291693076) (lf 13356277955) (lf 13356277955)) (lf 1657386792661942320) (lf 14227767307)) (node (node (lf 1826971) (lf 82471224672278) (lf 1826971) (lf 1826971)) (node (lf 130306155323595) (lf 8191291199919214952470) (lf 130306155323595) (lf 130306155323595)) (lf 1720444884563640414) (lf 8412634117704157593628)) (node (node (lf 10994520702000933650442) (lf 747672311913824264) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1835220) (lf 909815092638990368) (lf 1835220) (lf 1835220)) (lf 3309867) (lf 119859653066816))) (node (node (node (lf 581639) (lf 1035953265466703926) (lf 581639) (lf 581639)) (node (lf 105015911276715) (lf 747674510937079820) (lf 105015911276715) (lf 105015911276715)) (node (lf 62129454243913) (lf 1071971072872398928) (lf 62129454243913) (lf 62129454243913)) (lf 3441009)) (node (node (lf 1543675913) (lf 1144030862041055304) (lf 1543675913) (lf 1543675913)) (node (lf 125907840311491) (lf 7305793440084505690132) (lf 125907840311491) (lf 125907840311491)) (lf 811059) (lf 918839882200645643)) (node (node (lf 2617548835) (lf 5460866824533992112136) (lf 2617548835) (lf 2617548835)) (node (lf 6375989323) (lf 8191120065332397817882) (lf 6375989323) (lf 6375989323)) (lf 3449251) (lf 102266124582956)) (node (node (lf 130304007577771) (lf 855758702970912776) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510338139) (lf 855785095276511268) (lf 6510338139) (lf 6510338139)) (lf 3522875) (lf 116561923440716))) (node (node (node (lf 112711552835717) (lf 1008908577555415098) (lf 112711552835717) (lf 112711552835717)) (node (lf 35738356244535) (lf 8191237151226128269324) (lf 35738356244535) (lf 35738356244535)) (node (lf 130857723248842) (lf 7674755369545411149892) (lf 130857723248842) (lf 130857723248842)) (lf 3375485)) (node (node (lf 120409073868947) (lf 1117019159478976584) (lf 120409073868947) (lf 120409073868947)) (node (lf 15436669122) (lf 7305631311597431685142) (lf 15436669122) (lf 15436669122)) (lf 958549) (lf 10469572636)) (node (node (lf 11611185315) (lf 666607518621007880) (lf 11611185315) (lf 11611185315)) (node (lf 15034097868) (lf 8781587012478017601562) (lf 15034097868) (lf 15034097868)) (lf 3211535) (lf 9371783753541599313964)) (node (node (lf 8707709974640019669132) (lf 5682263784414951669772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1585320401457250336) (lf 999900283486847014) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244363) (lf 126458467762266)))) (node (node (node (node (lf 1204357) (lf 918836583665713206) (lf 1204357) (lf 1204357)) (node (lf 16174817457) (lf 7010438364923710062604) (lf 16174817457) (lf 16174817457)) (node (lf 13134604255219359170596) (lf 7305766430581369323562) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3359067)) (node (node (lf 5436219409) (lf 1116998268757803072) (lf 5436219409) (lf 5436219409)) (node (lf 106115691323553) (lf 7305604288900155785236) (lf 106115691323553) (lf 106115691323553)) (lf 110621361578709332299202606) (lf 11543085067)) (node (node (lf 103914386137229) (lf 9150666050922397696102) (lf 103914386137229) (lf 103914386137229)) (node (lf 14698520779) (lf 101165136936982) (lf 14698520779) (lf 14698520779)) (lf 1693419988264583272) (lf 8855301932278463594524)) (node (node (lf 12416589989) (lf 7231844327605877866504) (lf 12416589989) (lf 12416589989)) (node (lf 14295916741) (lf 999900283084193824) (lf 14295916741) (lf 14295916741)) (lf 3244321) (lf 105565599039546))) (node (node (node (lf 10000343173) (lf 136347495497782) (lf 10000343173) (lf 10000343173)) (node (lf 1531963) (lf 828750301761896460) (lf 1531963) (lf 1531963)) (node (lf 135805726941351) (lf 104465953521726) (lf 135805726941351) (lf 135805726941351)) (lf 3391845)) (node (node (lf 10182981046450943836164) (lf 981896874993221704) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 13624729795) (lf 6494019607249497178132) (lf 13624729795) (lf 13624729795)) (lf 132507191877809) (lf 15301640203)) (node (node (lf 1318945) (lf 936836691275677728) (lf 1318945) (lf 1318945)) (node (lf 114912724033677) (lf 828750302701420570) (lf 114912724033677) (lf 114912724033677)) (lf 140204310388927) (lf 9150566931048665137180)) (node (node (lf 12550758563) (lf 792708308187611144) (lf 12550758563) (lf 12550758563)) (node (lf 1794139) (lf 6272640672762163413028) (lf 1794139) (lf 1794139)) (lf 3211569) (lf 131954281152576))) (node (node (node (lf 1122436) (lf 1144040757645852726) (lf 1122436) (lf 1122436)) (node (lf 855787295844221082) (lf 8191120057635816423436) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66527500738633) (lf 7674728344649111994430) (lf 66527500738633) (lf 66527500738633)) (lf 3359091)) (node (node (lf 153933775552520) (lf 1080983764853276744) (lf 153933775552520) (lf 153933775552520)) (node (lf 125907840311429) (lf 8191246162823429537812) (lf 125907840311429) (lf 125907840311429)) (lf 2007267) (lf 1144019866924613643)) (node (node (lf 11476967587) (lf 6272523563778688778248) (lf 11476967587) (lf 11476967587)) (node (lf 7449862223) (lf 8191147086930162090010) (lf 7449862223) (lf 7449862223)) (lf 3383707) (lf 119858310889516)) (node (node (lf 130303739125901) (lf 8191237149027105013768) (lf 130303739125901) (lf 130303739125901)) (node (lf 8523604047) (lf 855774096133701668) (lf 8523604047) (lf 8523604047)) (lf 3440961) (lf 131955086458956))) (node (node (node (lf 112161729912964) (lf 1116994970222919738) (lf 112161729912964) (lf 112161729912964)) (node (lf 12953575611) (lf 891789699013197836) (lf 12953575611) (lf 12953575611)) (node (lf 130857051963562) (lf 999906876395864132) (lf 130857051963562) (lf 130857051963562)) (lf 3473789)) (node (node (lf 18143888236557) (lf 8265123241897275113548) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120453701) (lf 6493992586751244533782) (lf 44535120453701) (lf 44535120453701)) (lf 2023543) (lf 123155772080156)) (node (node (lf 15369347237) (lf 7010438362724686807048) (lf 15369347237) (lf 15369347237)) (node (lf 1728595) (lf 738678306798600224) (lf 1728595) (lf 1728595)) (lf 3326223) (lf 1116987273641525292)) (node (node (lf 4228259887) (lf 6272559594774731063308) (lf 4228259887) (lf 4228259887)) (node (lf 15101206689) (lf 7305766428382346068006) (lf 15101206689) (lf 15101206689)) (lf 3457357) (lf 125359358771296)))) (node (node (node (node (lf 1597587) (lf 1116994970222805046) (lf 1597587) (lf 1597587)) (node (lf 3691405347) (lf 675616916899020812) (lf 3691405347) (lf 3691405347)) (node (lf 1099004218327990436) (lf 855785096081817648) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539291)) (node (node (lf 10134659219) (lf 9371900858127027437632) (lf 10134659219) (lf 10134659219)) (node (lf 106115288670369) (lf 828750302298767380) (lf 106115288670369) (lf 106115288670369)) (lf 17114718439) (lf 1008900880973791243)) (node (node (lf 846763051944411276) (lf 792710508083281932) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 44535388921869) (lf 8191210135125922136086) (lf 44535388921869) (lf 44535388921869)) (lf 16712130745) (lf 981870486714122268)) (node (node (lf 101166882275492) (lf 720650714149552136) (lf 101166882275492) (lf 101166882275492)) (node (lf 6376022087) (lf 8191210140623480274976) (lf 6376022087) (lf 6376022087)) (lf 3211559) (lf 123157785346106))) (node (node (node (lf 11074117765) (lf 1035940071326974006) (lf 11074117765) (lf 11074117765)) (node (lf 1414164371814629402) (lf 720652913172807692) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1071983720075411622) (lf 107764488405060) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359079)) (node (node (lf 116558702747794) (lf 1080976068271767624) (lf 116558702747794) (lf 116558702747794)) (node (lf 15235375299) (lf 792714905257377812) (lf 15235375299) (lf 15235375299)) (lf 1085498367919390896) (lf 17046683659)) (node (node (lf 6510092321) (lf 909831586185822270) (lf 6510092321) (lf 6510092321)) (node (lf 1062963875027697804) (lf 720660609754202138) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 140204243271870) (lf 9150593952646429409308)) (node (node (lf 26941055131661) (lf 909828288926007304) (lf 26941055131661) (lf 26941055131661)) (node (lf 1558295504352788506) (lf 7231889378995314442276) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3424567) (lf 14227767368))) (node (node (node (lf 614411) (lf 7527136375461634375738) (lf 614411) (lf 614411)) (node (lf 12953559227) (lf 792710507210866700) (lf 12953559227) (lf 12953559227)) (node (lf 16040960227) (lf 8191246185913173721150) (lf 16040960227) (lf 16040960227)) (lf 3252619)) (node (node (lf 10404224881745549475850) (lf 1080987063388209224) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1026932878448541828) (lf 936830093333495828) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2023635) (lf 1144037459110920203)) (node (node (lf 12013854883) (lf 5682263782215928414216) (lf 12013854883) (lf 12013854883)) (node (lf 62128917192781) (lf 7453340374375221149722) (lf 62128917192781) (lf 62128917192781)) (lf 3326217) (lf 136350985551916)) (node (node (lf 103915728511117) (lf 8191246156226359771144) (lf 103915728511117) (lf 103915728511117)) (node (lf 17114603743) (lf 936838889426518052) (lf 17114603743) (lf 17114603743)) (lf 3547567) (lf 123159530176596))) (node (node (node (lf 647179) (lf 9371900854828492554298) (lf 647179) (lf 647179)) (node (lf 139650863194298) (lf 999876090070286348) (lf 139650863194298) (lf 139650863194298)) (node (lf 1941677) (lf 8781560015069509140550) (lf 1941677) (lf 1941677)) (lf 3383707)) (node (node (lf 1279039888305635348) (lf 9150666036628746534988) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 44535120453641) (lf 7305658333195195957270) (lf 44535120453641) (lf 44535120453641)) (lf 8121147447) (lf 136349911810076)) (node (node (lf 1368103) (lf 7674521149379438624776) (lf 1368103) (lf 1368103)) (node (lf 14698586323) (lf 7010528447911373914144) (lf 14698586323) (lf 14698586323)) (lf 3490073) (lf 12482723894)) (node (node (lf 4228243495) (lf 7231790286609372577804) (lf 4228243495) (lf 4228243495)) (node (lf 15504023779) (lf 8191291208715307974694) (lf 15504023779) (lf 15504023779)) (lf 3244369) (lf 139653010145376))))) (node (node (node (node (node (lf 286725) (lf 131956831289446) (lf 286725) (lf 286725)) (node (lf 62126769446957) (lf 666609717644263436) (lf 62126769446957) (lf 62126769446957)) (node (lf 15504007363) (lf 828759099868315690) (lf 15504007363) (lf 15504007363)) (lf 3490133)) (node (node (lf 3288473613) (lf 9372062984415078187066) (lf 3288473613) (lf 3288473613)) (node (lf 1441187619047604256) (lf 7010438369321756573716) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15906676909) (lf 8781650087062056714310) (lf 15906676909) (lf 15906676909)) (lf 3539327)) (node (node (lf 88521223397517) (lf 9150666044325327929434) (lf 88521223397517) (lf 88521223397517)) (node (lf 57729796874249) (lf 7674638250666331865110) (lf 57729796874249) (lf 57729796874249)) (lf 7986798647) (lf 954848888547098652)) (node (node (lf 15436406946) (lf 828747002958528520) (lf 15436406946) (lf 15436406946)) (node (lf 981901281160872082) (lf 8191147090228696973344) (lf 981901281160872082) (lf 981901281160872082)) (lf 3326235) (lf 14630469686))) (node (node (node (lf 2483101701) (lf 1035933474257109046) (lf 2483101701) (lf 2483101701)) (node (lf 34638307581975) (lf 7010456379322219577356) (lf 34638307581975) (lf 34638307581975)) (node (lf 61029942616103) (lf 8191237171017337569328) (lf 61029942616103) (lf 61029942616103)) (lf 3408225)) (node (node (lf 14161207443) (lf 9150593972437638709312) (lf 14161207443) (lf 14161207443)) (node (lf 1597507) (lf 6272631656766815633428) (lf 1597507) (lf 1597507)) (lf 62129856716849) (lf 589831)) (node (node (lf 1826977) (lf 747680009367633942) (lf 1826977) (lf 1826977)) (node (lf 1495237412451287052) (lf 8191246163922941165590) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16376496316) (lf 1116978477548503068)) (node (node (lf 1400875) (lf 828753600028393480) (lf 1400875) (lf 1400875)) (node (lf 1540295950055555094) (lf 7674737335355692335136) (lf 1540295950055555094) (lf 1540295950055555094)) (lf 3195179) (lf 12885491776))) (node (node (node (lf 73735) (lf 1035947767908483126) (lf 73735) (lf 73735)) (node (lf 105016045559963) (lf 828753600296828940) (lf 105016045559963) (lf 105016045559963)) (node (lf 66527500755045) (lf 936859785516154954) (lf 66527500755045) (lf 66527500755045)) (lf 3342703)) (node (node (lf 450583) (lf 1035944469373550664) (lf 450583) (lf 450583)) (node (lf 55531042054213) (lf 999900282278887444) (lf 55531042054213) (lf 55531042054213)) (lf 974947) (lf 864793387331960843)) (node (node (lf 123708011454621) (lf 999913474338046032) (lf 123708011454621) (lf 123708011454621)) (node (lf 6376005711) (lf 7305676349792728727578) (lf 6376005711) (lf 6376005711)) (lf 3318163) (lf 9150666010240467468316)) (node (node (lf 1351106279510409228) (lf 7305766411889671651336) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 122060489179290) (lf 7231916400593078714404) (lf 122060489179290) (lf 122060489179290)) (lf 3440955) (lf 16107044936))) (node (node (node (lf 81000834017446539126980612) (lf 918836583665827898) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12684992669) (lf 7453340366678639755276) (lf 12684992669) (lf 12684992669)) (node (lf 16040878251) (lf 999903577860980798) (lf 16040878251) (lf 16040878251)) (lf 3506553)) (node (node (lf 120409073885339) (lf 1117018059967332424) (lf 120409073885339) (lf 120409073885339)) (node (lf 6912811079) (lf 828750302432985110) (lf 6912811079) (lf 6912811079)) (lf 1108019663920054450) (lf 10469425180)) (node (node (lf 1315075282931302404) (lf 7453151213295266594824) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 101553901350691461298454544) (lf 909811794104107034) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3293453) (lf 1144008871808253996)) (node (node (lf 8707709976289488486564) (lf 936823496263729160) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 193520556818512) (lf 891813892429758502) (lf 193520556818512) (lf 193520556818512)) (lf 3457353) (lf 139652204838996)))) (node (node (node (node (lf 286739) (lf 139654083887216) (lf 286739) (lf 286739)) (node (lf 12953460909) (lf 6272568601973985820684) (lf 12953460909) (lf 12953460909)) (node (lf 1876069) (lf 936849888971980842) (lf 1876069) (lf 1876069)) (lf 3424599)) (node (node (lf 5435957257) (lf 1008911876090298432) (lf 5435957257) (lf 5435957257)) (node (lf 106115691421873) (lf 6272586620770541846548) (lf 106115691421873) (lf 106115691421873)) (node (lf 69826438291535) (lf 999913473465630800) (lf 69826438291535) (lf 69826438291535)) (lf 918820090991050763)) (node (node (lf 88521223348365) (lf 9150621013826612281444) (lf 88521223348365) (lf 88521223348365)) (node (lf 99739700883462732043010058) (lf 891813891356016662) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 17114783975) (lf 864776895194464284)) (node (node (lf 12416589991) (lf 693629116385280008) (lf 12416589991) (lf 12416589991)) (node (lf 1531287650685304852) (lf 891813892027105312) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3522845) (lf 16107044918))) (node (node (node (lf 4630618117) (lf 125351037042742) (lf 4630618117) (lf 4630618117)) (node (lf 11437512784544503480342) (lf 8191048000041778364428) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 108203214782563847118798918) (lf 891817192172601406) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3514795)) (node (node (lf 5704425491) (lf 9371981922920320254016) (lf 5704425491) (lf 5704425491)) (node (lf 13624713411) (lf 738671709728833556) (lf 13624713411) (lf 13624713411)) (lf 1657386792259289136) (lf 14630469643)) (node (node (lf 1564823) (lf 765696606900404250) (lf 1564823) (lf 1564823)) (node (lf 114912724082829) (lf 936831192845123606) (lf 114912724082829) (lf 114912724082829)) (lf 1720444884563640382) (lf 8486421093999130017820)) (node (node (lf 102815948431523) (lf 6494019600652427411464) (lf 102815948431523) (lf 102815948431523)) (node (lf 16644833492) (lf 8191291205416773091360) (lf 16644833492) (lf 16644833492)) (lf 3391789) (lf 123158187999296))) (node (node (node (lf 1122313) (lf 1080989262411497526) (lf 1122313) (lf 1122313)) (node (lf 105015911276699) (lf 8781397853597086302220) (lf 105015911276699) (lf 105015911276699)) (node (lf 66527500755017) (lf 122058139566174) (lf 66527500755017) (lf 66527500755017)) (lf 3457393)) (node (node (lf 2214780937) (lf 1008926169741606984) (lf 2214780937) (lf 2214780937)) (node (lf 125908377182403) (lf 7674728321559367811092) (lf 125908377182403) (lf 125908377182403)) (lf 679987) (lf 981890277923356683)) (node (node (lf 2885984291) (lf 5682227753418909384712) (lf 2885984291) (lf 2885984291)) (node (lf 7449731147) (lf 765696606027989018) (lf 7449731147) (lf 7449731147)) (lf 3482023) (lf 11543314476)) (node (node (lf 103915460059301) (lf 7305793433487435923464) (lf 103915460059301) (lf 103915460059301)) (node (lf 69825498701915) (lf 936849888569327652) (lf 69825498701915) (lf 69825498701915)) (lf 3350935) (lf 123158993305676))) (node (node (node (lf 112711552966797) (lf 1026922976333332538) (lf 112711552966797) (lf 112711552966797)) (node (lf 69823350956091) (lf 7453376395475658784780) (lf 69823350956091) (lf 69823350956091)) (node (lf 130857723248810) (lf 909834883848290372) (lf 130857723248810) (lf 130857723248810)) (lf 3391869)) (node (node (lf 981886983818403986) (lf 1144040757645852744) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 15436669122) (lf 7674566193072293806102) (lf 15436669122) (lf 15436669122)) (lf 2040053) (lf 112160655638556)) (node (node (lf 15369281699) (lf 5682272789415183171592) (lf 15369281699) (lf 15369281699)) (node (lf 16107839692) (lf 8781650062872800903194) (lf 16107839692) (lf 16107839692)) (lf 3244303) (lf 8265006130714777223212)) (node (node (lf 8707709976289488437388) (lf 5903624713299868942348) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 193520556703776) (lf 101166210678822) (lf 193520556703776) (lf 193520556703776)) (lf 3342667) (lf 131956025983066)))) (node (node (node (node (lf 1335429) (lf 954865381221548086) (lf 1335429) (lf 1335429)) (node (lf 131954281685164) (lf 7305586270103599759372) (lf 131954281685164) (lf 131954281685164)) (node (lf 13134604253569890156580) (lf 8191210146121038413866) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3391835)) (node (node (lf 1204243) (lf 1144019866924679232) (lf 1204243) (lf 1204243)) (node (lf 106115557171377) (lf 7674539170375017906196) (lf 106115557171377) (lf 106115557171377)) (lf 16175194343) (lf 837764092583575563)) (node (node (lf 720662262378037388) (lf 9372063014101892137072) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14698504387) (lf 7231979443291280621590) (lf 14698504387) (lf 14698504387)) (lf 1693419988264583272) (lf 9371810766343270563868)) (node (node (lf 11879620745) (lf 7305631303900850290696) (lf 11879620745) (lf 11879620745)) (node (lf 14295916693) (lf 101165808025632) (lf 14295916693) (lf 14295916693)) (lf 3195173) (lf 12482838586))) (node (node (node (lf 11074084997) (lf 139646433034294) (lf 11074084997) (lf 11074084997)) (node (lf 34638576115739) (lf 7231844329804901122060) (lf 34638576115739) (lf 34638576115739)) (node (lf 131407143297191) (lf 891820490707484740) (lf 131407143297191) (lf 131407143297191)) (lf 3424613)) (node (node (lf 117108525670547) (lf 1008918473160097864) (lf 117108525670547) (lf 117108525670547)) (node (lf 14161600707) (lf 765693307493105684) (lf 14161600707) (lf 14161600707)) (lf 132507057660081) (lf 15435874315)) (node (node (lf 4362346525) (lf 101166210785318) (lf 4362346525) (lf 4362346525)) (node (lf 130306155323533) (lf 7010483408616565243930) (lf 130306155323533) (lf 130306155323533)) (lf 140204310257855) (lf 8412724189696705167388)) (node (node (lf 102266125508770) (lf 855785093397463048) (lf 102266125508770) (lf 102266125508770)) (node (lf 52232909840411) (lf 828753601907441700) (lf 52232909840411) (lf 52232909840411)) (lf 3244337) (lf 136352327729216))) (node (node (node (lf 106507) (lf 1117024657037197366) (lf 106507) (lf 106507)) (node (lf 855787295844155546) (lf 765688909446594572) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 66528037642313) (lf 8191237178713918963774) (lf 66528037642313) (lf 66528037642313)) (lf 3391859)) (node (node (lf 153933775536136) (lf 1117012562409111624) (lf 153933775536136) (lf 153933775536136)) (node (lf 125908377182341) (lf 891794097059708948) (lf 125908377182341) (lf 125908377182341)) (lf 2007251) (lf 125351037042699)) (node (node (lf 12013838499) (lf 6493884492663606050824) (lf 12013838499) (lf 12013838499)) (node (lf 1712209) (lf 855785094605422618) (lf 1712209) (lf 1712209)) (lf 3178761) (lf 123156845821996)) (node (node (lf 103915728511141) (lf 882780300735184904) (lf 103915728511141) (lf 103915728511141)) (node (lf 12913288357932669026382) (lf 882795693897973796) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3473729) (lf 136353133035596))) (node (node (node (lf 112161730035853) (lf 1144016568389795898) (lf 112161730035853) (lf 112161730035853)) (node (lf 140200686117051) (lf 8781541968785162420236) (lf 140200686117051) (lf 140200686117051)) (node (lf 1974509) (lf 7674755370644922777670) (lf 1974509) (lf 1974509)) (lf 3506557)) (node (node (lf 15944730714125) (lf 8855419052257054507084) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259987013) (lf 7674584207470803320854) (lf 57729259987013) (lf 57729259987013)) (lf 8523817079) (lf 125354795368476)) (node (node (lf 15369281669) (lf 7231799291609604079624) (lf 15369281669) (lf 15369281669)) (node (lf 696403) (lf 828753601639006240) (lf 696403) (lf 696403)) (lf 3227925) (lf 9371927868729675431980)) (node (node (lf 7449485359) (lf 6493920523659648335884) (lf 7449485359) (lf 7449485359)) (node (lf 123709957996704) (lf 855775195645329446) (lf 123709957996704) (lf 123709957996704)) (lf 3490125) (lf 126458870415456)))) (node (node (node (node (lf 1597603) (lf 105557948629046) (lf 1597603) (lf 1597603)) (node (lf 12550824099) (lf 6125012663782550487052) (lf 12550824099) (lf 12550824099)) (node (lf 9003074083391570215076) (lf 936849889374634032) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162463)) (node (node (lf 10403094675) (lf 9150566950839874437184) (lf 10403094675) (lf 10403094675)) (node (lf 869299194305118384) (lf 7231844334202947633172) (lf 869299194305118384) (lf 869299194305118384)) (lf 139654084813030) (lf 1144008871808172043)) (node (node (lf 846764701413179532) (lf 101164465954828) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 42336231399437) (lf 855766399552307222) (lf 42336231399437) (lf 42336231399437)) (lf 136905708437688) (lf 1008892084880998428)) (node (node (lf 96768164659336) (lf 6272631650169745866760) (lf 96768164659336) (lf 96768164659336)) (node (lf 6375923735) (lf 855771897110446112) (lf 6375923735) (lf 6375923735)) (lf 3227943) (lf 125356808634426))) (node (node (node (lf 13221601413) (lf 1117004865827602486) (lf 13221601413) (lf 13221601413)) (node (lf 1414164371814563866) (lf 828752500785184780) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1108012517094375590) (lf 936857586492899398) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424615)) (node (node (lf 116558232961156) (lf 1117004865827602504) (lf 116558232961156) (lf 116558232961156)) (node (lf 1613893) (lf 855785094202769428) (lf 1613893) (lf 1613893)) (lf 132507124760752) (lf 102258474139659)) (node (node (lf 10625756967207516209168) (lf 134703328591940) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1062962225558880396) (lf 828753601236353050) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 140204243140798) (lf 9371954881531346681884)) (node (node (lf 24741897609229) (lf 936849886690279432) (lf 24741897609229) (lf 24741897609229)) (node (lf 122610245066955) (lf 7674611236765148987428) (lf 122610245066955) (lf 122610245066955)) (lf 3506487) (lf 14630469704))) (node (node (node (lf 1155085) (lf 7822284280641524072506) (lf 1155085) (lf 1155085)) (node (lf 12685107373) (lf 855785093665898508) (lf 12685107373) (lf 12685107373)) (node (lf 16040960203) (lf 891817186803892286) (lf 16040960203) (lf 16040960203)) (lf 3375481)) (node (node (lf 10404368996933625331722) (lf 1117015860944044104) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1026937276495052932) (lf 999880488116797460) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2023603) (lf 1144046255204073483)) (node (node (lf 15235080355) (lf 5903624711100845686792) (lf 15235080355) (lf 15235080355)) (node (lf 62128917192777) (lf 7674728324857902694426) (lf 62128917192777) (lf 62128917192777)) (lf 3178765) (lf 139649520484396)) (node (node (lf 130304007577741) (lf 891787499989942280) (lf 130304007577741) (lf 130304007577741)) (node (lf 17114587355) (lf 828755801064947750) (lf 17114587355) (lf 17114587355)) (lf 3227973) (lf 125358553464916))) (node (node (node (lf 647215) (lf 9150611983537613340730) (lf 647215) (lf 647215)) (node (lf 1581121) (lf 1071933684510949388) (lf 1581121) (lf 1581121)) (node (lf 16175177957) (lf 8191291226307494019142) (lf 16175177957) (lf 16175177957)) (lf 3408255)) (node (node (lf 1279039888305635340) (lf 8855464092651374805076) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 57729259986953) (lf 7674593214670058078230) (lf 57729259986953) (lf 57729259986953)) (lf 8523800679) (lf 139648446742556)) (node (node (lf 10846928735012479320070) (lf 8191029983444245594120) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14295916739) (lf 7305676353091263610912) (lf 14295916739) (lf 14295916739)) (lf 3522841) (lf 12885426230)) (node (node (lf 7449468967) (lf 7305577262904345001996) (lf 7449468967) (lf 7449468967)) (node (lf 1876195) (lf 936839988938145830) (lf 1876195) (lf 1876195)) (lf 3342673) (lf 126459138850916))))) (node (node (node (node (node (lf 548869) (lf 136354877866086) (lf 548869) (lf 548869)) (node (lf 11215908654132681342992) (lf 8781316788803793485836) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15504007331) (lf 7231916403891613597738) (lf 15504007331) (lf 15504007331)) (lf 3539285)) (node (node (lf 5435957261) (lf 918839882200711232) (lf 5435957261) (lf 5435957261)) (node (lf 1441187619047604256) (lf 7305586274501646270484) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15906480301) (lf 8191291228506517274698) (lf 15906480301) (lf 15906480301)) (lf 10469212171)) (node (node (lf 86322065875085) (lf 9150666047623862812768) (lf 86322065875085) (lf 86322065875085)) (node (lf 12101532530700077023300) (lf 792716004769005590) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 974903) (lf 1144000075715231772)) (node (node (lf 11879637157) (lf 7231817306008113594376) (lf 11879637157) (lf 11879637157)) (node (lf 1744981) (lf 792721502327144480) (lf 1744981) (lf 1744981)) (lf 3375389) (lf 15033172022))) (node (node (node (lf 4630585349) (lf 1116998268757737526) (lf 4630585349) (lf 4630585349)) (node (lf 11437260579116744491030) (lf 7231817308207136849932) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 57731273252903) (lf 8191291214212866113584) (lf 57731273252903) (lf 57731273252903)) (lf 3440993)) (node (node (lf 14161240211) (lf 9371954901322555981888) (lf 14161240211) (lf 14161240211)) (node (lf 4765294659) (lf 6493992585651732906004) (lf 4765294659) (lf 4765294659)) (lf 1657386792662138960) (lf 589835)) (node (node (lf 1269911) (lf 891795197443751958) (lf 1269911) (lf 1269911)) (node (lf 1495239061920055308) (lf 891795196571336726) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 2089087) (lf 1144000075715379228)) (node (node (lf 90067113590792198824411146) (lf 7305658325498614562824) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16711950549) (lf 8191246169420499304480) (lf 16711950549) (lf 16711950549)) (lf 3244331) (lf 112163071557696))) (node (node (node (lf 188423) (lf 1117012562409111606) (lf 188423) (lf 188423)) (node (lf 103916399648939) (lf 7305658327697637818380) (lf 103916399648939) (lf 103916399648939)) (node (lf 57731273498697) (lf 999913478834339920) (lf 57731273498697) (lf 57731273498697)) (lf 3375473)) (node (node (lf 1237138) (lf 1080980466318344264) (lf 1237138) (lf 1237138)) (node (lf 55531042086981) (lf 101165002719252) (lf 55531042086981) (lf 55531042086981)) (lf 974899) (lf 1080966172666970123)) (node (node (lf 123158188531868) (lf 122053643272286) (lf 123158188531868) (lf 123158188531868)) (node (lf 7449747535) (lf 7453250302382673575962) (lf 7449747535) (lf 7449747535)) (lf 3350935) (lf 9372062967922403770396)) (node (node (lf 97318390292645) (lf 7674701293364533772296) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410617757850) (lf 7674638258362913259556) (lf 120410617757850) (lf 120410617757850)) (lf 3473723) (lf 16643981384))) (node (node (node (lf 95118293049477) (lf 954865381221662778) (lf 95118293049477) (lf 95118293049477)) (node (lf 864795044787617948) (lf 8191210129628363997196) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16040681643) (lf 7674737355146901635140) (lf 16040681643) (lf 16040681643)) (lf 3187075)) (node (node (lf 14698111123) (lf 1144039658134208584) (lf 14698111123) (lf 14698111123)) (node (lf 98531217785703672605851654) (lf 7010483406417541988374) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 991349) (lf 102265050841116)) (node (node (lf 10773348923200854310916) (lf 7674512142180183867400) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 132506252353741) (lf 8191291202118238208026) (lf 132506252353741) (lf 132506252353741)) (lf 3326221) (lf 7084387488397454164012)) (node (node (lf 8707655931444491223180) (lf 999873891047030792) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 193520556818464) (lf 909828290939273254) (lf 193520556818464) (lf 193520556818464)) (lf 3490121) (lf 123159932829786)))) (node (node (node (node (lf 548899) (lf 139654620758136) (lf 548899) (lf 548899)) (node (lf 16174686381) (lf 6493929530858903093260) (lf 16174686381) (lf 16174686381)) (node (lf 57731139018789) (lf 101166479114282) (lf 57731139018789) (lf 57731139018789)) (lf 3473751)) (node (node (lf 3288604689) (lf 1026926274868215872) (lf 3288604689) (lf 3288604689)) (node (lf 106115691389105) (lf 828747003763834900) (lf 106115691389105) (lf 106115691389105)) (node (lf 69826438291503) (lf 1071971067906293840) (lf 69826438291503) (lf 69826438291503)) (lf 1026906483658555403)) (node (node (lf 103914654638229) (lf 9150666049822886068324) (lf 103914654638229) (lf 103914654638229)) (node (lf 12175202411205714526218) (lf 936849887629803542) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 139654621749478) (lf 8412580074508629049372)) (node (node (lf 11879637129) (lf 6493974564656153624584) (lf 11879637129) (lf 11879637129)) (node (lf 12544308434414017740820) (lf 909828290536620064) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3178785) (lf 16643981366))) (node (node (node (lf 4630814725) (lf 126450682888246) (lf 4630814725) (lf 4630814725)) (node (lf 16711688377) (lf 693631315408535564) (lf 16711688377) (lf 16711688377)) (node (lf 108203214782563847118798886) (lf 936853188446388286) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539297)) (node (node (lf 5704491029) (lf 9372062987713613070400) (lf 5704491029) (lf 5704491029)) (node (lf 14161584323) (lf 828753600833699860) (lf 14161584323) (lf 14161584323)) (lf 132507192107217) (lf 15033171975)) (node (node (lf 1826967) (lf 936833392740794394) (lf 1826967) (lf 1826967)) (node (lf 112713566560397) (lf 999881587628425238) (lf 112713566560397) (lf 112713566560397)) (lf 1720444884563509310) (lf 8855355975473992138780)) (node (node (lf 11611234467) (lf 7305676339897124077576) (lf 11611234467) (lf 11611234467)) (node (lf 2031828) (lf 936836690403262496) (lf 2031828) (lf 2031828)) (lf 3457325) (lf 125357211287616))) (node (node (node (lf 4899086345) (lf 1144039658134208566) (lf 4899086345) (lf 4899086345)) (node (lf 102816351084699) (lf 828755799320117260) (lf 102816351084699) (lf 102816351084699)) (node (lf 66528037642341) (lf 130854232637544) (lf 66528037642341) (lf 66528037642341)) (lf 3482023)) (node (node (lf 2214764553) (lf 1026940568519524424) (lf 2214764553) (lf 2214764553)) (node (lf 125908377247941) (lf 7453376399873705295892) (lf 125908377247941) (lf 125908377247941)) (lf 13651122103079349665842) (lf 1008911876090232843)) (node (node (lf 2886000675) (lf 5903588682303826657288) (lf 2886000675) (lf 2886000675)) (node (lf 6375989319) (lf 8781415875692177211418) (lf 6375989319) (lf 6375989319)) (lf 3514795) (lf 112161729380396)) (node (node (lf 95119232770189) (lf 7453367386077380771848) (lf 95119232770189) (lf 95119232770189)) (node (lf 8523620447) (lf 101166076461092) (lf 8523620447) (lf 8523620447)) (lf 3375425) (lf 125358016593996))) (node (node (node (lf 94568470126724) (lf 1035930175722291258) (lf 94568470126724) (lf 94568470126724)) (node (lf 69823350956087) (lf 7674737324360576057356) (lf 69823350956087) (lf 69823350956087)) (node (lf 130857723052202) (lf 8191291225207982391364) (lf 130857723052202) (lf 130857723052202)) (lf 3416479)) (node (node (lf 1286173) (lf 1117024657037197384) (lf 1286173) (lf 1286173)) (node (lf 1884359) (lf 720658410730946582) (lf 1884359) (lf 1884359)) (lf 2007269) (lf 116558702215196)) (node (node (lf 125905692565667) (lf 6493929528659879837704) (lf 125905692565667) (lf 125905692565667)) (node (lf 131956429430988) (lf 6272631663363885400096) (lf 131956429430988) (lf 131956429430988)) (lf 3260687) (lf 9371810775139363586092)) (node (node (lf 3288719403) (lf 6051198665889813790732) (lf 3288719403) (lf 3288719403)) (node (lf 15101321425) (lf 1071957877524906022) (lf 15101321425) (lf 15101321425)) (lf 3375437) (lf 136354072559706)))) (node (node (node (node (lf 1597573) (lf 1026922976333217846) (lf 1597573) (lf 1597573)) (node (lf 1466419) (lf 7674521151578461880332) (lf 1466419) (lf 1466419)) (node (lf 1099008066820260036) (lf 855777394668585002) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3440987)) (node (node (lf 1812111379) (lf 9371864829330008408128) (lf 1812111379) (lf 1812111379)) (node (lf 106115557171361) (lf 693635713455046676) (lf 106115557171361) (lf 106115557171361)) (lf 17114734831) (lf 918828887084204043)) (node (node (lf 846764701413228692) (lf 675616917771436044) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 119860459299010) (lf 7305766419586253045782) (lf 119860459299010) (lf 119860459299010)) (lf 206716307161204) (lf 918820090991411228)) (node (node (lf 12416491657) (lf 7674566185375712411656) (lf 12416491657) (lf 12416491657)) (node (lf 14295802005) (lf 7305766425083811184672) (lf 14295802005) (lf 14295802005)) (lf 3227941) (lf 116560715481146))) (node (node (node (lf 13221568645) (lf 981896874993221686) (lf 13221568645) (lf 13221568645)) (node (lf 34638576050203) (lf 7305631306099873546252) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108016365720846534) (lf 936856486981271620) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3457381)) (node (node (lf 117108525670533) (lf 1026932871938015304) (lf 117108525670533) (lf 117108525670533)) (node (lf 15235342531) (lf 828759098391920660) (lf 15235342531) (lf 15235342531)) (lf 132507124990160) (lf 16107044875)) (node (node (lf 6509830173) (lf 134702523793446) (lf 6509830173) (lf 6509830173)) (node (lf 130305886822541) (lf 7231844337501482516506) (lf 130305886822541) (lf 130305886822541)) (lf 140203773386943) (lf 8486511165991677591580)) (node (node (lf 1417261) (lf 882806691161735176) (lf 1417261) (lf 1417261)) (node (lf 1558297154224275530) (lf 828755800930730020) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3359031) (lf 139650862661696))) (node (node (node (lf 221195) (lf 1144050653250650166) (lf 221195) (lf 221195)) (node (lf 846779546229620890) (lf 828759097855049740) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 13282196226605860044900) (lf 882809987549134910) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3424627)) (node (node (lf 1269787) (lf 1144034160575987784) (lf 1269787) (lf 1269787)) (node (lf 1026937276964839618) (lf 909808495569223700) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 2007219) (lf 1026943867054456843)) (node (node (lf 15235063971) (lf 8190984947447971807240) (lf 15235063971) (lf 15235063971)) (node (lf 53331750395977) (lf 936849887898239002) (lf 53331750395977) (lf 53331750395977)) (lf 3211529) (lf 125355869110316)) (node (node (lf 97318390243469) (lf 7453376393276635529224) (lf 97318390243469) (lf 97318390243469)) (node (lf 140202833862875) (lf 891802893152731172) (lf 140202833862875) (lf 140202833862875)) (lf 3506497) (lf 139651667968076))) (node (node (node (lf 918828892453707908) (lf 8043699252721969889338) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 17114341567) (lf 909804097522712588) (lf 17114341567) (lf 17114341567)) (node (lf 1941733) (lf 8191264204709729747014) (lf 1941733) (lf 1941733)) (lf 3539325)) (node (node (lf 18143888187405) (lf 9150593979034708475980) (lf 18143888187405) (lf 18143888187405)) (node (lf 40136939708425) (lf 738672809240461334) (lf 40136939708425) (lf 40136939708425)) (lf 8121147495) (lf 126454307012636)) (node (node (lf 125905692565637) (lf 7305586267904576503816) (lf 125905692565637) (lf 125905692565637)) (node (lf 6107603027) (lf 8191102054232423186464) (lf 6107603027) (lf 6107603027)) (lf 3408153) (lf 8855446056262632734764)) (node (node (lf 3154468903) (lf 828743704692031500) (lf 3154468903) (lf 3154468903)) (node (lf 1859683) (lf 7674737338654227218470) (lf 1859683) (lf 1859683)) (lf 3539277) (lf 131956428636256)))) (node (node (node (node (lf 106663500726404) (lf 918839882200645686) (lf 106663500726404) (lf 106663500726404)) (node (lf 12550824083) (lf 6272586616372495335436) (lf 12550824083) (lf 12550824083)) (node (lf 1099008066820014244) (lf 101166881767472) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3277151)) (node (node (lf 12013707411) (lf 8412724209487914467392) (lf 12013707411) (lf 12013707411)) (node (lf 869299194305118368) (lf 7305631310497920057364) (lf 869299194305118368) (lf 869299194305118368)) (lf 1974385) (lf 442379)) (node (node (lf 1319067) (lf 936825696159399948) (lf 1319067) (lf 1319067)) (node (lf 44535388872717) (lf 7674728322658879438870) (lf 44535388872717) (lf 44535388872717)) (lf 3113076) (lf 1026906483658915868)) (node (node (lf 101166211170440) (lf 6493992579054663139336) (lf 101166211170440) (lf 101166211170440)) (node (lf 1540295950055653446) (lf 7305793446681575456800) (lf 1540295950055653446) (lf 1540295950055653446)) (lf 3309863) (lf 131953878499386))) (node (node (node (lf 11074183301) (lf 1144026463994478646) (lf 11074183301) (lf 11074183301)) (node (lf 1414162721943142426) (lf 7010501415318493364236) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1108016365720617126) (lf 999907981276201030) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342697)) (node (node (lf 954848892909928580) (lf 981901273039798344) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 46734143692867) (lf 882806691967041556) (lf 46734143692867) (lf 46734143692867)) (lf 132506990543024) (lf 105557411676171)) (node (node (lf 12953329821) (lf 936857581996605510) (lf 12953329821) (lf 12953329821)) (node (lf 1062963875027648652) (lf 7453232287984164061210) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 140203706269886) (lf 8486529180390187106332)) (node (node (lf 26941055082509) (lf 999900281473581064) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610245001371) (lf 765702103586127908) (lf 122610245001371) (lf 122610245001371)) (lf 3522871) (lf 15033172040))) (node (node (node (lf 42334217805837) (lf 8412580091001303466042) (lf 42334217805837) (lf 42334217805837)) (node (lf 12685107357) (lf 936849886958714892) (lf 12685107357) (lf 12685107357)) (node (lf 16040960171) (lf 8191291221909447508030) (lf 16040960171) (lf 16040960171)) (lf 3408249)) (node (node (lf 12550643867) (lf 1144037459110920264) (lf 12550643867) (lf 12550643867)) (node (lf 1026937276964839556) (lf 7305604289999667413014) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1859795) (lf 94568469331996)) (node (node (lf 12013887651) (lf 6493920521460625080328) (lf 12013887651) (lf 12013887651)) (node (lf 101553310987325458780586000) (lf 882790196339834906) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3195149) (lf 837764092583657516)) (node (node (lf 103915460010125) (lf 7674755336560062316552) (lf 103915460010125) (lf 103915460010125)) (node (lf 139653010940122) (lf 828759099599880230) (lf 139653010940122) (lf 139653010940122)) (lf 3162439) (lf 126458065109076))) (node (node (node (lf 9961593105863934033926) (lf 9371972912422530613306) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 35738356162593) (lf 5903633724897170210836) (lf 35738356162593) (lf 35738356162593)) (node (lf 16175177933) (lf 936857581124190278) (lf 16175177933) (lf 16175177933)) (lf 3441023)) (node (node (lf 1279038238836817932) (lf 8855446081551400173658) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729796874309) (lf 6494019608349008805910) (lf 57729796874309) (lf 57729796874309)) (lf 1040503) (lf 837755296490635292)) (node (node (lf 10847144907794593103878) (lf 675614717875765256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295916691) (lf 8191120068630932701216) (lf 14295916691) (lf 14295916691)) (lf 3195163) (lf 589878)) (node (node (lf 7449600047) (lf 7453151215494289850380) (lf 7449600047) (lf 7449600047)) (node (lf 15369789635) (lf 8781587019075087368230) (lf 15369789635) (lf 15369789635)) (lf 3375445) (lf 131956697071716))))))
set_option maxRecDepth 524288 in
private def p21707 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1272643c40b1a69169e2d38345069e31d22d3cc87068631da0d5c14f03ee08dc0d585a70b3a08946844d55856e0ad42724d119a2205fa14cc2990a49354e08885249aa3136467d4d4f852a14926a6c47908e1352e1fe84169a9311d424b846e896b12d42924d47893a100c2384d458b9a16826a1c66705b912460f88425094612426a0c3fd08e134fe201843c9a7b11d42384a77863e018a536ca6d084e29da69dc2191a7308ec696c5c10cd5346615582e89a17007416d41e189da14920efc1e103bd32ee2ac805083cf00d402941e383ce148c0f1476788f6079233dc5f906bd19de23c8524899f15442674675866601ca337c059037205340d446698bb20a0a333c2b1055e1392331c62b07c9196e19086578bea19ca0d4c1ef0351194e0248d0a8b3301242cc4541809615022c0c1f90b01069e02c81a68c9f07cc65d464580aa34b2321c1f71a3101460228050882b13a420a40db80ae036a0bec04902f9019602a806481bb015c06e42e780960b9a030c05500c10c3e02d830e830301240c0430d80b60c32031c05500c50e462758390871f13ac1c7438d89d60e320d5c059035514662738518871713ac1c5441189d21042209c4e9082518f633186568c6b198c31e460d8cc618322ddc6630b7515e633185788c5b198c31a45f18cde17c22d6c66f0b59165e32d85968aeb196c2ba45db8cce1d9a2ecc5db0bb1172e2ed85ca8b1b176c2c6457d8bb615f2315c62d0c55186631686188c2318b430846058c5a18122fac62d0be9179e31685e68b1718b42c545f38c9e17ca2f2c64f0bc918de32786368c8319ec329463b8cf618ea2e6c5cd0c8918fe2e6863e8bfb17342fe46218c42190a30fc6410c3d165633485948a3f19dc28f46738cea147a32cc6730a3d133e32c84ce8ca7194c2674d098092342220cc4ef0831105e2778416883f13bc20f441b89de106a20ec4ef08390e6627883988b470acc17441a98b4606a269bc4830a4934d6204801e9a67026c06345af8c9e16ba0efc1df0a49160602c82370b02036a652c261194934c624383389a5f00c402946ff87e6051a2c0c581035516a624b853e8b0316a42c045ed89b614f22cfc5cd0bd9150e02a8085037e00ac03040118022150c2cf456f806e014a0bfc04902fd01fe2b7807e8ca31bfc13787088bbf12941b045558bbe15522f4c6510bb61764144456b80fe17a42b545998b3201fa684c1f71a1117a633485e88ad3011403f85690cce155402880051a1534b601180648edf01fc2b486670aaa01421b2c3e306c91d9e2b4807e8ec31d9c3b782710ec1342e685817e8cab19bc32a84ce997709fc10545998b3206022d5c6210b55177632d85dc86cb01fc1b28cbb0ad1069e11b81a69a570de41e583b89a5301640d34d2784da0a02692c67d0b8719bc2e145a98c8216a22b3c5fd0b9a159a2b2c5ab0c4215922a2c5450bf9150e31085428a2b1454336c51f0cbe19bc3364d238cfa185633786148cc3198c33045718ae201fa661c6110c5a1a0a300c66f0c01168e2d18cc3040d348627f83cf0a5d344e10c8271047516960d4807f1a2616922cec65b0b39156632d85588b8319ec2e04d1f8066014a2afc6690abd341e68382089953133c28f8ca90ca5346e2a9852e9a1f133c68786309a330164024814f1a3e06a42cd86690b49166668d859c8ae705141514547810a06fc104454580fe151c2b945418b32167c2a085450aaa178c68c456d8ada01fa68ccd1900a1178632d85e09a3f053c0bf4d1d8abe19a42d94d1b8cb615b268cc00705cd345e0868d049a2b19042c04d119a2216622bfc6690afd177e33385de9a2719a42b54d118cce1552687c67b0ca534362a2859e9a17167c03f85450ae134260a7817c9a0f01fc2d886670ad1341601c806e8c9b1a04254854d8a9a1932681c5530a5934061aa83388b7f126429d45518aa216fa0adc15b02ba1392594ccfd07c92bee5948afb084a2c9a67fc5090a3b13b4117851c99e704dc1f34cb381b203ea2a4c5490cda32ca33cc4eb06ea0e321f4c51f07d233cc33645538cf2154c335c66b0a3d33f6674862499f713b428e454f8c56153c2eb828299f314042974cf782760a0a301c5cf0b6f19ec2db454b8c06152c338c6710a3d33d63008cf38cde1892678c379077133be09c8ced850633ae2e88ce98a9219b428f4ce786aa12da28bc4e70a2d3396062822a8caf195c2674ce38b123386331860299bf142429d457b8a9e15ea66ec5ff0c2719ec3094cdb8a9616ec1154cd98bfe182633d860899af141c66ac0c50741334e23c83130671191e29584a70cf219ec3234cd187ca333e33086630c4d333627583750715332e009801b05b133260a981cd0369331e13a8252998b0acc18b4cc38cce16c2660c25d04ad32fe130852482af147c31a86630ce105560aa815709c932f605083848c3b199c30e4cbb8cce17e265bc2ad196d32e615582ea996f0ca418b4cb58a3e0a04336866f0ba132ce273851e996309942924caf84c61492656c3b71957147c3098ca98cf619aa0acc159036918ce337863283830704653c51f0b5e193c3394ca5890e149232ec65d194719ec33c4ca189ce13e428b4c9f89ce13ec28b4c9d86fa0dfc00f4c9b840a12b264cc21904d608e264bc159030932561e58c9386f20eda289c4e70a2523de1ac835d11ed) (ReplayFast.packedGroup 6 0x3a0255bc47b156d39760158e5c93a30bf44e84dc7888a371a53bc08714ed37b61ba8dec8c9f023c32744138886104a749c26f19f135b623e8d6c8c8b02043224cc784b6331a6cac4771b293a4601d81789d1f0f0c27182569b3b0d6c1f24ca7994e3672746c4f91bb93a2e0a283f49d0f33ec21c84371a32062420d41c3994e070a151c13304020a8a6b3ce870d4e11d435b84770d66016c02a83591ace0c8a744c4ff0a553a1e23c86a89d0b142c28e4e8384ea14ea2a0c3fd08ee1062002c0050a812436228844b08aa2432740c2fb18d139fe2218451089e23aa6e2c8e51b8a23820bec14b03f605f273ec37b0785199e27286670593101c00f402f805e0bfc20782c89cf711e4204831108d5394e1328e529cf305440c24ab783620792217c48b0a5a19fc2dd86350452132c2174aa9956e25840ca8aa89cef00f40374e75876a25e2739c5610b2e059a738c37707151976295865d0a2d39be67e83ec9cdb18ac1f64e6b85120fb4734c62b0bad399e0658b0c9ccb09f41184e63840a0a22634cc6906020c0c63f4e61832610626dbc2cf1b6e0e624e8c2f913a1397e0668b0c9cbb06fc0324c6998d2319a72dc47d1c3539664ac82fd1515151617c896a86c715141b14e57829605f272ac48b085916ce2ca85b29ca712042924c69860a31a2728cc6f07e62e82705c6010721274617a89d09673189c2bc80d4887f0fec20c443b887e136421d4a29961603345c54981896a06824aec95d167203d451b495d81ee03c4514494f862611aa2c1c14b0b0525364a6895d129603cc4ad494d929a253c07a8980929b03dc078894c8aab141c1ba8e0b071d001600780050aa9393e59380cd175138f612f8e3c9c9b11f420b4e4b87f21042724c26104220a8a648c4ff1a352b9624285248c8f13f4245864692e303244b84a8395ca03340678a8295cb2a6c0658ae4980725ec600c0c912cd2b164df8b1101962b125fccc9118022fe42118c0299233244641842519093246213842b1921391e2978e458cc61a0a721c26f19f239061408e3f8bb21a126dec2651b7938f607281168b5716ac66b4e3b819a033c5444e3984ea38de12d82a09c6b0e8466c838a9c670fec21e45ab8c12188a2c1c1f10ca515062a0817e8acb180c14141a7865e036e1568316801b025c07a80dc800708dc0dd81a701b6000c0068564834f160c68a85ab0ac6069c00280609c6301bc717c25f0a4915960f785648ae3011c2b84e2d99c2174a715c14107e938a637a80af0fb9389e12d85249c4b1264711c50d0a71105627b8512871313241c484149c43148c08c81171c3f00e40394cc99992350270ec3130679386e1fd84168643111c1fc8411064217d431c46578832105c02186569c33017c70bc6590be60c9a0f4c265090e01b40f44e1584de0a0a709c03d00ed3846316864a9c1f143424d853a9a2334440284e0d981e29840dd8c1e9c1717fc30483a09c1302bc33c45bf8a1a16fa527c1bf149d381e1098e0588ea12fa1c6c0ab0719380e1ac84a69c030fe42748ca89bff142467d4dfd8a1633ea6fdc35b165137e667e83e68a97152c33c4df7858e10426fac47d0a4937ce06c8d2a994312242964bc389ce197e674865f19412ee624a84b8951f2a6c54780f313ed29660de81b914b128fe51f81bb17852ece5dc8af1044a2eca6f8c377071937be10c85b719cb141c6724ded8a0e031405783a119b20e326f5c6590a9a129a6edc6590c6e104269cc2191a7112ae32c854d09552d566ed8b549bd3170c2dc4cdb99b619fa6f3c377195732ac1dc4d3981b234e26f2c26b19d9378e2a686589bc30ddc6d54ddf8a960e2a6eec4e70a29376e52e80f31711376601e80729baf057c0b084e49bab0f2c6e9c6150c4a0f9a6e8c05b0696176a6e7c4fd0a5937361e18cb69b97071c6e4c1530369371e229844f11d13716224844d088a238a691c0431a85327e273866d193d131e1028cb4845b348c1dc4227844e131c1164dc3876a0c322b2c1bb0ac934a601f80bc8acb01842b28d289b8310d40c24d1d88f211b2104cd1d041136fe0ee80729b7b01b408e441387f2104a31dc63b0c6119061fc86409b770f3c6dccd2107ce030631586828177030400980ba9b6f137c20b4db582760f9a6d9c26d1b63147c2e5823c9b5f13b46be42b385660bc26d6c4eb1b57152c1c64da989d6369e2a58ccc9b4b152c1c842df88fa12fa16bc2d7002e0b7a6c7c6590a9a12b232bc2ad05b10c9632b83248a93152432f8d8e9b470dd4300838a9b430dec1cc4d9f84da08f26cec05500b235ea6cdc2130971366626f8419082e010c15782d89b2f0b3c20e4d9587fa11aa6c9c145053d3646200801e9b1f13d428b4d8d84260a8a6c5c13b07d9362620083ff003d361e1aa83ec9b0b0d6c32b83229b070dec1e04d8184ba14926bfc4970a7135f623a85249af708140e14d798b5e171a6bbc313078135d61bc83ba9ae709a41414d71836211b26b7c58d0a3d35b61fe84189ad713e422785149ad313a43354d678bea13a43394d65841a0a72686c05700aa04e407e45e386ee0eea2f0c0490bc61784686856d001205fa6b1c03d00e11556173855500a13586013808b060601426afc40308d53576243833c9a8311dc6a04d5b8026031a6accd17021a00e40ee81db0182355e27885249a6b13442924d099a7e)) (q (ReplayFast.packedGroup 6 0x7a7fdc11d023202746944ff9808202f2442c885115d3fde09181149e97007c0708f4a95070d5c3314991979e29840de8c0e92e32a0c4c8897112c13fd6167833e9fd312542364c059fd23f8a5dbc47d0831293e6028a4f176d3fce6ca83290cad1d7e137826d0ebd3fb613587909fa3038c7e84c1b9fda35b25e5cc1b14ba06fc5e54ff18086105a7f7c47d177129de0168a769fdb11f41fe86571fc53fae156801e9fd33c3c18b4fe78696169a15cc2b9062d2216442826b10ad3f9613682829fc70ff423e8fe188e2054c3ba4863816a03847a6482786d612fa40dc81b104d204613688108ef30be418289b88eeb06d42384675807a19d232ec77907961dd227ac4f50cb9209e4318271104d3f7e136852f1a4a08f272ac26d1caa08f27eec26d0471217628784e4904321741388820903709bc136881a814316ec33f409f813e02842724fdb824a045a7ecc26f0f013a6e1fe847b1d353a8e1368ea29faf0d641914fd187060f0a750c77d04e21e4a747c26503623a840728e8f02620952750cfd11d413f563e983570f893f4e1ae8f3f11653f4623d81b104ca01b40b981ea9d4306c41fe847b08e23a8418b4fcf88f632fa7e6c03b00e512ae1aa84aa86570cac2924fcb81ca0f1a1b1c34106c53f2640584510f8d3f1e0d081e70335244e223891299ab0f4466a4fc589d235aa66ac37919a93ee61638fb88c2f13fc661852a871b0dd428380c50c2e0e8406b860b022e18041c64fc39c7e14b2334c26f0cd23b1a7e0c3790c2d08b627f83d106f208b4295455384de154c7514fbf84de131a7dec3c907e93eee12f827901be094a7dcc2c511793ede16382c511653ed62748df89ecf137c1be8f36859310141644407880e3d9a7d9c4ff018a3a4c661ccc3074116b62d685d09f6304c47124faf88fe38ba7d6c4e90cbd3eae09d8cec8c2f141c06286169f530de430bc61707713e9e27f837907a208b42974fa589d2131a47cc3d111f1179e2f386389f47374c64a4fa1827639be1ad8e6e9f3f19f47cec4e919d13da61ae8ce90c4a192425384891ed23b9a7cacce91bf217447ca45e98bd212b27cdc6270c1a3de2797c205098e33a413486491e5e337a30bc61707413e6600e83849f2f33a42e8813b1bf23e561e48d731d313e4e30886729f230f2c1f34f8f822e04647c6c03901793e2e062867902763ba27c4c35b1b153a1e1fd8e86814b02940634ef789d63bda7c3c5ab07c93e16286853a9f07185c64a4d0186163402673c6250cfa339a255c20509553e0600a80190179339e27f83cf19cd3dfe1178d8c9eeb10fc7ba8cfa9efb0f241348e989ef700f408d4f7986f20f2c66b4f778582377a7bac04307f60b64155818908793dce0df8cb49ee3094c0918e209edf08142544f6d891612a27b5c3551ed30f241f24f67830610f27b2c3c90a793d8e23e843e9ec311f420f4f5f82760a22668c3c91c49145e66885169ebb01cc08d4f5b802a007416c4f59806e06727abc175083d10be280842e9eab0ba421d4f5386b60d743dc4f5189f637727a7c4550896201a7a6c25f04a6048c08b4f4b84a63d2610e821f003d3b6e76d8f429e8f09d414f4f4588ca13927a1c2750a793d060c48cfa9e7f0d6c1ab88d28cc719cc1e786629e7b154c2954f3b84be37d62778df49c8339042964f398cd6328c744c3d11d113cde174843c9d6f0de475b4f3589060b3c70d4f33857a3332798c4ef090638ba797c48909513cb61e78eb29e570f3c6794f298cd613f42458ca31df13c9e1cf86178c1a185a792c2cf1e47120c20b4f2182720f9a78fc4811b013c7620384e49e3713841284f19880205b420c4f178b4610ea78ac3cf07c93c4e15e80ab07313c4604785829e1f11f475d4f0d84023c2e1378cb49e1311f425b4ee389ee3b8a783c4eb0a293c1623f81e09e0713ac6744ce78a56339c1f24f01858e377a77fc3771bbd3bf62948cb49df70e745014da589d6369277cc3cf0a55364620f841905a6364277bc13b1cdd3bd6280826f079e346a6efc4eb1bbd3bce12f81e09de309bc6904eef86ce0fd206ac6070afa0352776c4ed1c4d3bae0628ee98c0e15f40684ee78a1214e2772c4e91dc7111428a4ee189aa1492192c05f06493b7e1378cec882b111420a4ce78912339a76ec38301d60f0a76dc4dd198d3b661638ccc9daf0dd41638dde9dab0f3c6fc46698cd21a12750c2ad1d4132a61bc8ca899c7338c33c44bb839212ea769c44f08a61f12768c4ff07a2346a767c1371cdd3b3609b870e9d9709840f04ec989ce13a44004ec78a0209bc2964ec58036005c05e4ec386ce12da760c6050c713afe28684409d770aec75d4ea982c23aa275ec44908293aee15684169d730fec6754eb787a20eda6b7cd6f02013ad61fc84431bb53ace27e848b0a553ac62768d809d5f06840e3819e99d7142c21b4cdd8f4a09bc3bf4ccf86ee178c66e838a850b33ac142451987da333c28c487d84da21f26dcc3cf04da04e46dc4ead858a33322a5c4eb0a95190628186409d570d9c25f4ea982a61062753c17708393a9627384eb0fc53a8e2458dce9d4305cc20e4e9f8b86326274ec173083d3a6e0b984189d33142429e4da789d60af46d34e97841e12fa74ac2711a263956692852c800707cc00141a980b206a252cc4fd1ca928fe52c8a3e86430b0c1904e8186aa) (q (ReplayFast.packedGroup 6 0xcec00e8d4d03a21dd2827c041209b033c568477585ae11d427682dd05620ab419d8e310ee9412e23a84bf0a82064c61e5049830e15040c28015003a0b72823c35b07d9163e2c78e92a08b11ec2924b2987962ca2553c1bd03762a9a821c481041e12e2658c487196111660118459010218fc2ad4d4780be0c9a4cfcd4708dd25765c480cd161125560658abc92a70bf4634454592ba15124a8c953133e25440dc8954933f06ec0de899ea0830e746164d6593de103c4fd49ad84c235924cec25b04a9254e4a9899d037e26b2543c50d08062a1a6c8c4831b2112ee29184970976408281dc01d0036088278ec50d1e393a9e00d81b1043e350466080eb062d0b5624282d51d4d3f960d8825d00e207aa708c4511c213f0e1368fc31fc9104e27f80c504de0a042c985d282af055c209500f9f721f8a806c4ed20193fa6196836c9a1f343c2084e75829639660f8817e9ac70ccc6b14e1f8a0209c46814dcd88f6342e201846c9987125c5114cbb97da2c4c1128c32970b09d474c81251e8d2d362018b37893611b228ac4e90a292b4e1358cb4959f13c46584a958936100c2868438952709d414e4a8b878e04ac1e04a87893610da2d9c0151a15081e24d8ee680970114023804b12ed053604581ef029a00940dc82070b66059251ac5230231289e1bd8f5694473b9c4bcc13119bd25be27f8cc30a5d25b61ba84ff1a420f3c6614031806201ca4b4c271043208e24b2c485201d12d60d8812b04a90e1e2018fe881ef03dc1c384b492b7120c20f4959865a387a323c4430c8d22b624a8d5e81ef03dc25a486180b2015c5a64733915a2184138882481030204028471b84ee14f230ec2c30821164e2dd860d0b2308ac26683a28b1f38fc70a457f8afe03d40788a348aff289c07b8b368a8b15144fe4575952203cc54e4545953e03cc54944b5946603c4511438781ea2cca09ecaa3140a03cc54b40b381ee03d459d400d872e003204ac0190171020e23b85248053098c08c400d8a8a15bc4b780c90c3a02541f7812f04fa0f844bd8029010604f42c8857f0abe018c18c831b12f2036c1d983bf001a25b204ac3930a8a020c2b7896f07c209f4064861d0266015427883f51a3202544be897712e2012c1a7813d0b22163c2bf85db016625b4094897303e612d44af40b392fa035c5c28dcd1ce902560418545005225bc13e83e1070e04f42c98575012a02ca30ec0cf0a8b15bc4b7861d0e36151409983f51a3204bc54345458ade25bc30e871b1a32151238dc13307ea01747ff827d0e3604bc4ac80c50e051c6e04183e100461cca30ec0830ade25bc02e8fff0c3a1c6c011827d07c21cce09e8cbb0b251c6e1f78969072634644b1839d12b2049c4ad8e7d1b9a259438d461d8ade187409383ef0e66410c39982fd024e34648208a8a8e67049c68c8a948c3b3464041856f00ba3ffc4b7827d07c240ec09e858f0c3a39641f78e7d15a60e9c65b8acf06961cca72cc27d010625bc1f0856f207604f42c8857f208e396404c80dd076632dc1f79044a08f09f4041896f07c215bc81d813d0b2215fc1f78e7d196e411406e8095812a031a822d04505fa25a44b2c3b512c9411656e83b515ad1cce1da87330a920f5281dcd192075410656e839d15a940f66eb81b492df25bc2b79039072e346481e812701ee410454aca9512c54106820904392b20e744b4504185fa40fe0668a8aa07b03cc07b903b92b62a4c17e8a9692df0fbc4b744b5852a149419884b506d940e61d3903797861f1a4b7c56f074e0e5c5e1896e8a8b258c2a2896692df03dc09983f51a3203cc3e3812b12dd2a1e0668e3b05f62a1a54ac0cd150d2a06009903692df2a4c54a82fb12b508ee10c823a92bf2a044b7895e943f016402b8a1ea06f006c16d503582c211ba39bc26508f60782388c73702761c423a1c72108a21d0a453c121022d178601980bc85cf031c009805280171784173800b001e194a39ec73d114e04dc38a473d827604d439e502588ee4092819c3d7078540c628485b70c1208ac7b283a0a05f11d46cd40d581aa0e42816c47903c138461ac82c3094e3844208502b865a0dba814c42b084a310266dc50119b633e2813c4791c5d177e04985de8edf01143b74b85812e03720b0c1b502c211aa540c0cf019a2a025c1cb8517060e74571502587fa11b2811c4970971408624b846c9ecb09a47b2501f82c6067a6b8c4031ae1407627f8cdb1a41406e2718252a033097c129439f86ea0e7a80bc2f718e1405606580c91335404e10c826b0451404624b8d949ae311ec6b84011829600440be4fe787923f9a7f4c4751fd135760368d5c9d3b121474e4d978906365a55bc25d156d39760428e5c9c3b11e470e4e878a163a1a6d5c0af1b55101620282e8a01f05cc21f500d89e20eba16cc04105b13af61ed83f48cdb139c3368ebca0170f5c1fa4f4784b63d1a804c3cd19f111062368159088130166029007a00e0b3c1d7500788fa352a802c10b0a493d5e18983c685a711f41698f56980b11f42778cb11809400e1ff82cd082d363613181451b19000e042800292df033c064896e9e7711f44134c1b88fa0b547ab4c0598363cec23e83fd082e106416a8dd902da30147f18feb072e3f4407181250229306e79d8c1aa00310cc2724fff84c6051408e4ffd84da32d2431cf4910c6) (ReplayFast.packedGroup 6 0x79c005400180fa27d40008885129501f603e836d004a27c40f88a050002252c2b7805303ce35944ad8017004227bc0a5808902fe166c2ca8167037227cc23c833d08ce281c7aa84a3121502262108427030101f6000894b115627b4047802513e207c45028049093e21f44f78089029615bc0298d651ec2005c36a817d0b6a16c42ce85db02fe01f4210818185d627f20bec9ed011e00944f881f10c9e082c4fc81350252045438f4089893e00044a5856f140a359401289f113de052c100819b0002252c45589ed011e07c450289fb05ea27f4029801705d610840bf85a10b3a18fc2da845704161444732400b82fa27ba000ca05001602244f6808b13ea000450383f309660dc2005c181004a27c41a789fd084e0bf400581fb03fe27e21a7c02513e206042d189ff00b626a44fc834f13d20ba400d80c6869f07ec112859908420bba0c0c57114060d3c4fe834b10f501f603e802513e2109c1a78181140604bc09889e9044a27e22b8c12f024a269a012c57113da22ac08f81250246252c4f58a0313f2000402b8a0713ee06340c48a0513ea27bc04581f3004915c62b880cd000202244f48a0713ee04b4093812f031206344fc89eb140628144f789f503e6015c012c0250b9a27f417e834f0edd173621a82ee89270ca41b5435193da22ac4a541ff825a04c477d89e880030d4450281ff13e207f4212800113d203344f6811f024a048c4f58a0313f2015c2948225030216642d0808d0b9a280424983f3093e0dc2000c1fd024227b40448621000107fe022804d03fe26bc4d489e913f2049c09089eb13da015c04485db13ee16c44db435186a20d3443d89fc8c430bf418188e713f907fe0ff812313da03342b8c8cb129507fe465894b03fe015c4f5811f019a27b20ffc94b13f207fc06689f713da06340c4812513ea28144f78a030116128c01283530a5215c43b7862105fa0c0c24989fd13f6108465c49b7831a27d413f84a3041526be4a581ff135727e44d4c123025a269e4f688ed819a27a2473cd1913f50c3e1a082a9061d232e0c889f6915722ac44dc89b13f922ae454812113d122a60928efa9137014c00b82e886cb0d141b241f980b207e42b64051811a0142442c19913ed2206213817e90ff168c4fe47758372190a000c42500021dd243ec19713ed000600080091a2121ee2d189fe90bf097c08e48239a8a05fa40cc24304ca06d207bc0f7151d205e43e88a88e671ccc440826b10a51dae42788ab04d621fa3b2c765104609c442f476584de09b440b47618e6609bc13688188ebf1d843af876504d61daa420ce790345206e40d88848e4f0974393482f905e06f40dc8a0e905f282c0dd8af28dbf1b7c0578750902328a44db40bf808202fa3bac1fd0ad11c9e660812904a1185e15c8317207613922c0c0af0df90a267ce86248097012c1f7828907550e3e137881086c7210443d826b11350a260258cc3074e06ae1ef836b0256289a025c04b08ea12dc24a84890356352c14483a7071e0d8c1e4852b0cfe183433e8581105633541ec88be8b030dd430b80c51f3a20b21c7ccc30f910a2623a81ab1a96012c25b849509120f241d58d5719860a2446f88e709d237e409d8137112a098c393428986c614ac33e86830c560a241f38f9d19e604ec38f8263111d0a267ce88d8835704ac2b78475096e12fc09282bd0096125424483c903560e9c1ec812f08ea330c14488cb11ae23b41bb8e710a0617fc30483a1018a20d2144c581051233ec4b884f3015614ac705867c851308042c084ed1a9e0d8c295867d0d0a18042ec8e7111160dd4144861701920e3a2c0c8bf06f2185c062882a8357330c0d583de86c713f4280882e835715bc23a84b7097e049402583c90eea31a41cb812f12e211d41008cc309da353c3e487a51c861dfa025c1ab0ade11d425b849505de012c0d5812506c6160417e82f9132e269c1cb8c00934f11d425b849505de012c09883630b020bf417c89c7097e06ac82489a9084e08943c54363825e11d425b849505de012c1b182fd05f225ea1b1c12f08ea12dc24a82ef00960d8c17d897e8b0311d425b849505de012c1b182fb0b0204c44e5458188ea12dc24a82ef00960d8c17d84bf0b0208944d5818d1381160623a84b7092a0bbc025836305f6270423a84b7097e1254177804b024a0d8c17d899b01220d0c0c689ab025626340fd805705ca16621b1c12513ca2ebc09780cd165906ae23a84b7092a0bbc02581ab13a20ac463882f713c90ac617d82f313a906ae23a84bf096e1254177804b033206ac62482f3187506ae17a82f9186d012e02581ab13ba04bc0928e4e8357012c23a84bf03323102025c475097e012c0298199006e30d417f8c3c809711d425b84bf024a1254661849f056227644ca82ff012227340f0858107be0f841d39049026204bc09589a7138a012c4bb898903f6015c1b189b9032606ac2a089af05ae119c19d436383b6069c01e807313ae0c641b1458188ea12fc25b8495024a26541ec8581134e41241cb8963025e412e064897698d30c4c23186568b0311d425b8125132a04ac4c487750626118c23389af029e195c1cb89630262025c07885811389195e32b82d68eeb0f1c1c983aa856311d42768525024a0c145d28c6905620e5c82642b188ea04945d2904b05ae413c16e82b1055a)))) (q (q (ReplayFast.packedGroup 6 0x3a0415889dc9a7b08643c34d1589363a1a688c12f025a3a62683c4831b6d029e0538f5c874b3df41d24d01989a310463ac39d1625319e08e8a6f8a460cfa441c88308a221ca51ec8950fba0b043e746f58dd61be422886f494572ebc0648ada812728ac52f809314ad28ae04280871839159e0dc8a3c863b29bc63a831d18cd114e02a805b14550ef61de82b881230f8c048435f81b23e9a1a0c45317550c6e45783d1113901961a0831b06be159c0324cf7993a0e62679c2c71c2d22661bc889899ab0e0c1c0801e94ff04d453f4ccb852608524aac8910e4604e446d470b872e02ea383c3ef06d119ee4aa89b481d703ac1c180a881230d040488dd10cf5194632887070e1533066698f6b1aed32ae13a825b04a1328623a84b88cdf02143374aa7954e0002643c1250a79294602c805514a131a619d8e77067130ce13286fa8c3b111c1fc861c98170c4c0be4c098912187a301c603050512b61ad84ac90eb0e3c43a40f18936357a059c0b3147603c45174c0799d218942e8813b19ee3d941f3451988aa1462600ccb708d52eee06c8bba979309b467645818b021f92398c1350e611946383865082d705ac0b8801e8e0f1c1c5e48714817f332c05f4bc984e21c025e3c0af0f2d2f1637d80af0fc52efe137826d0ef52ef67f687a2977734b46894bb384d608ea5c4ced31f911c1e136826b0e0d2dbe551901515dd2d6627587a895ff2af45c480c916111dae386813b0e391d963b2876a95e709c46904af184e233e242bc4ff0a0e215a4dbc403136d177e27f8ef885630be415844b584ba12d21a3c3470bbd28a67d885be8103134c514402380460202572c475204101c60868070952711dc6a548ad88ea22b250fc055143d2a3e12f8f4a94b7142c21c48d789fe335203fc2ab00fd233646b83cf1199290642081a0910307c44404209851a1492030c08504120182514c4d909c21132164c0b7016a0b224f4c3f9088a27a21dbc3e51a020eda513c1391cd5283e1fc8ed908863b046fb4a0b879e391a503c26b13f528162dd82288b1f0f3c2c74a0392523b3a500c4f71dc927fe06289fc887f142c21f81891c6527a64f48ccc93fb09c410c901c8b1f04e42c749fb843233924fcc4eb1bc114be27f826d1a4e38fc29749f781b232aa4fac50b07f610fc7a08f3693e7121c6c049f189de2b924f7c37513db13ac6d549eb858e3b644f4cec1082127562748cec86cb09841b2495d92ba26d20b2c14b037e00ac2cd859502c926de24d8d5f08e611ec0ac49af89d213ac46149ab893a11aa473c39711d9169602c85a4905f239c4178a0c935340ec6aa49a7879e3ed24d0cb7515f203344d2495b84d63eaa0c3c1870971253e1fc8df68c07180c114494b86b6363a48cc477083d244e12d8a928cab086432a44c587ee1314650846c921f0c3426f8f56921b09b46904433990e34f2012c433004a056c11044b189621492485c37b11eb0c4c54541cf87fa0c34241841f1c3a00ec0e7806e91db010476282dc91cf01744178af1037e2bfa465c05d0376293a455c023005600b44d048a99aaa0ba244dc019003a3d6c6c882dc912b1f04442c7b9058e1eea43fc0411a85115e22b81bf03762dbc5d9827f103d1bde37b80af0fbd21f601e8d4290f7143429e476f90d604ec42c46d584d609c444a464f8696370a31fc1190072045a08dc03f0076046a310c47b1d9517e62408d5688a728ec18e8ba280e300e4038444d9aaa0bb21dcc3cd1ba60ee20f5cfd31e7e23d20d3c471034e07aa0c0c181121a17e4229844d121517e648685f9121d187e23c894e8bf3103448689128b9b00740da45b188f606c412e81ea8b4311d46b680431a95167e24b853a8b330b441cc4585826a33b22b8c265022d15b66198c0f046e2d622b4c01b002e02e22b1c7e1015e1be2299c7d9015e1bc222bc457037606f45e2831f178d115e22b81bf180e0c7c604445797760c7c5de420b8416296c52081b914a910c65878ac3019626f21eac2631b250d96108829c86a324646b7434f8902121c1b64343811e341a197c47b036211c2186c3131a990bae12f8d5681bb13ac6f3406384c60a82003c345010e0c6c1da80dd0b0a34542cf8563061a001c031420b8416302c0de8bc8841706fc0dd8bbe83ff04a47fb41fb896608520c0cdc51b8e39fc477417f873a2b620bec4791abd01461978dd8804f009c1808050811b32941b6408987c20ec203fc2b5073101f61458524804b10c4800400b8a663d12002c53909b211aa000c02500160004500800513fa0c04473400b80022804005834113fe001443f400b801600964a580051135002e04489ed0016015c4f5812711d9002e0008a0100fe01f401289f1001615a2044c001140201fc03e802513e222ac08f8123129627ac4fc805703f615a203fc08d01220d4203ec421000a0bbc4fe400b83f626aa002c02513e2002c4f4812d13f207ec0008a01024227b4048807d12960bec1a180050856281c0008a01001627a409089ed01220d0c09389eb00ae00944f88049025a27e40fd85db0bf204bc50183e300fa252c17d835f06320d9424f807f0c3e108424e852707aa0ecc1da89ff0ede036c01389fa80fb002c17389e8801700045008343004a27c402488a913da02441ce8a03026204ac4fc89eb03f6089402b856d0b3a03344a5802513e2) (q (ReplayFast.packedGroup 6 0x8c40d08025108120ae118812d024607fc69789709053002c2788525103304a4091866d1c560cd451a4723845e2e12390c1371f691c663928d6b0e451c0e6fc8f7d19dd090e12182388deb125c77346a584be35f2005c7bb001626bc33986050cc33824375400b875e002c27687c1204e26bc76b87b88cbf161438f444f827239ba20ac3d71aed002e0058cc3135e197c3e343b7892e16a429c84db02520f0a005c7bb076e33fc1d587c5076e002c20a89af0a120f5c29e8269089e0dd44f686ea889f13b465887a5098e1d3220ac41519fe0eda20ac9af089e198420a88c68cdb0db47154661801626bc33083c907ae33a4312866d11623674460466d935e113c3388ce10cda3b64443466d889e002c33083d7079226bc3388ce119d2189476c8db51169198622783b70f2a26bc74c82690cc219ac2db89fb1055198674c82690ce2338467485b91db227ec414444f876e1e5400589af11c622dc6748625089e0f241eb8d9d11b1113e33585b71d3209a44fd882c876f1e5400589af0bc60edc22788c90cc20f241eb88dd06ea33a46ef8625057a0f941aa8cd28cc320cc10c88c906ea141c7008de111d511ce5d98c9901ae0694487444f9f5a178a1dbc5e3076e11cc46343b78bc626bc1db84159dae22ea1dbc5e3135e0edc4d78ed711790ede2278f510ce2338476c88288123143438d400b8016330c048400b80162f0c464400b8f7a002c048866d135e1f043e383771dfe19ac3388673057a184c330862b082a11fc3df87c319a20eda336c09109ee002a2f1cbc311c913de1b383db09ed1106201844089ef0fd409185a889e7098c81641ef88f22cda048c4f719fe1eec27b800b01221e543e289af0f7a13b40f78cb10f4a1d34263826b0efd07be1bb86f503de1dfa048c4f7001626bc3ca80910f8a1e94797874c81231ef43e284ed135e32c41bb80910dd607be06c866b13ee17043364091863226bc27980d906ee196433589f70a9a184c2e083c90bc63b9c74c848904d237ac254823d03de1e94352809119d913ce27684f28cdb3df411d44f7801613dc32dc1810b7f11e470e453590da113c43844f78f8e26bc2058d6b0f8913ce658870288e73f14464440b9d1a239211ac831089e20ca0b0c161057240f2005c2351986002a11ccd491c162b9211ac2350c2e102a11ac00b1bce26bc11a88cf1dae22fa11ac473046a002c4d784f31192147c2e58ee3118a389445685bf070e0f241858269034a32b4266823889e711cc163800b08ea125c4d784b706aa0014185865a800b11d424b800508d604c426c859e88e708d400589af08e6223a269c20f1bed11ce6fb820115a620b211ac86d10d2134c433400b8f7208d428484f300161474444400b89e6002c23980d7135e19ac2e0853489e7002c11a84f30e3111ce005823509e611cc43244f38256081a11ac2350577126c2868539026214ea11ac181046a22f445888b909ee3c1a11ac18109e6060433682bb058e234c4748e4b0c721814738400b8016137c11a82b90e42126c4db8a5a8e431ee43dd87198f820aec3e084d311a50aee16384d30575190600c8f9888e721b42398866846b08d430bca87152a33144db4235830208d40c084f300160dcc780866c8a6b2ecc4154473858e11cc43842bb9a8a2342005c00b0a6a0c5c15d850909da185a29ac535117a22ec45888b7089e3c1c27d88288a6b002c6628a870a6a060427984d30cd9002e00587b908ca14d43e087bb09a70b1c77f44739a8a21ba232c403093611ca11ac8bd09a622e2005c00b1c1e08d4276850919be3a646eb845f08ca0f240da852509ca099410b87b90a6a26bc3e086410f760ddc163871913ee21c238ccd4513ee21ba320c7190e4219ac1ba8640846b002c7078235081722f445b8a01117108d60058e0f0a6a383c16b89af030219b42798377058e315c5af840b10e223bc474823509ee0fe4687466d8cda239229ac8cf117e234c4688fb71a8913ce46488c509a713dc6ee400b801613b4284903d08f603c43dc87c10f760b1c3e2840b9a8a1f0a005c4d304d206944d788b3103206d40af840b001627a2205cf1d0a4203c2005c1b50816057c16b89af0302002c2358521207a13cc29a88951c7e238441588671186231410c83f919512386163866d91c619b4470400b8a6e002c4988943076a252240cc47b01e220624f4c8cf117e234c50788d0916722cc43280d91b61134e269852108f640f449ec509075d22566398c6d076a2d7a40cc7c70f761f0c44a89e90f81134e16b84d3036a05840af85370936002c276893c89a706bc26984ed0a4a206437544d385ae39ac269846b0a6e126c49ec181128624c44a4893d076a233c7db88be9cd71494619cbc3186539960988d769c9f06c478d832e80ef01dc70980390731391e03b8e1300762462721c31302520f1271fc8c91f722392711c49b1ae1387624d8a870b46357a705c409062d37de23a90229bcf125c817454f8a9e0fb26f0c49b1c4515ce1318572810713bc0414dd387660c5a6e8c0730229371e2428ace9b8b04ec1f54dc388f62b3a0f6c26500da121c0f64db784de36ea143ce69050d36ae15e8a929b27100c24d8ebe9b23187c26f8d769adf0fe422184109acb06cc12b4d4b80823dea6a2c4e91d69279624e846c85630ac44f2901718fd350e81e84708563) (ReplayFast.packedGroup 6 0x253254fc01503092a6674f85b8952b11b4705846e952304a4095853c94c71cd401c85b0931f04c429c495f92be2a644c780cb15c528165538aa48dc704ec3714a0189163dba4fbc475092e058426c8ae508d606d400e8316882b0f5c20a8e430bd927a6286849b08711b8e09a86e293c334b44b449d1827627524a9c13b0a9d254678185d091f7136c1cc4439880634740ac843884a309440948256912f0f441c6482f905e032c4a8485b92a623ec4b5481f912e207c4e182fd18a1207e18182f51389204e409827104de216a409c81304da207a4e6c4eb0aa526de2918371067d26ce6088bd1037a298a4d8cbc3103526be212842317e50e2632c8da51bbe18dc1c445cd8812173418848218a0214b4502867e902b272c63082fb18b90d8e1b1882104da09bc40a497f830a067a47bc1b51a9922f647b88bc92b711e419f43118622353247ec4e909d623f233dc47913c9025e33d8b08800f025c0034955876a27824a9cb6f019e40fa4a4c2f10561250e2a2894d05ee15fc000894301e62a424a1ca9d05ee2a7a498c9a3136606e44d8401b80360b7240cc1311031237601581bf1ce6150a45ec8ef117a0d6c46e48fba02a25fa472c30b06411dce3b98e4891bf060468048cd85ae3fac6a6486d80820b722b2c565119a0f2c46f42b190da0ac23bcc77911c923ae167836891d3052c0b28e5891cb270462482fb1881238e096812f0a7923861ab88fa91b7310c5f78427189d055e0b1815691631de445848d989d6196431b82c5082213246ef48d380161f2244cc375113106b600e820f02d6120412e81ac8edb04dc3b648d1826a1c4a467c12712e1232e0638970919302dc05a8d88905320a43fd48c79e663a7245bc1271a6604846e8489f825e04841fa4857826a22da389c71302761ce2387c70f026a3b3444f44f989f2215a41ac25d1c9d115e1ff883488a7015c229404984d2115a008c0490021164e2838592917f0804465489b802a226a39ac47b1fc91c3e387813b0e6922de09d86f2916330ec62082f31891225e62e89cb05ee315a448c27113f516460628590911f048c29e40a789ca027c05341d783ae01ca445c12d02420a7a444c13707d921f62408e968ec303a41e347338ec21cca075c21f01d521e61098a4090eb225c135887890e3063425e486d92a627444e682ff13b11de63bc89bd05fa30f2435c4ef1a6d21967e8882c90b302ec000483585963c8a155c3fb1c660aac79b483399aa0f02416c17502da007a415cd291ff2106a414c79b04da1eb240ec1350e211dce0918364805318fc03980288ee300f408e41e59b4619f20d6c1ad03c91dbe29184b88e4b04ac1e34723961e03344de44058876101421c4339867221f419d472188fe3b0a38fc0431eb11c362448d028e070de41e889f68dab02d400f44f5879e13d228bc0b519ed13d627a84a10a2d197e1028ffc8a9315243e345e388fe3aaa07dc4951b35003607d800d01fd152664f800b0a9220d22b2c3d1119901b6132806d023114d60a28062871f0e3c40e838f0daa21621c7c87504d60e3c41a44b589d2376a205ca8119ed058624b847502c1002e0058cc3206d08e627886a482c3058411c400b8bc61dfc415840b00161f043ca84e9096a09a474c83c90e421efa25acdef0cd5002e00587230bc5102e41486ea846b11e46ab400b9052002c11a888f11221c3420583a7111a04dc2748df91cde0f241e588871d32390c445440b91223f144494235801608d43e0840b074e20a427485350cbe159409a84e919d233b42e882691cc63a6425a87708a6b002c20583a7105214d43e0440b917e102c3e0870304691c6609a8e628e07002c27484f11ad633a42e881351cc61dcc32dc47b1b0108d632d8dff0469197e4aa870311b5159609c85148a6b1c743b5851589d23ed47be8cec881720a432f871e846b1c94414851509d21c644148515081614d411a826b026a1592392c8290cbe145628a886c8e3322446b588928cbf13a438c465b8016196c1d388890ede1e9232dc65f0cb6102a32fc829001608c41d3888909d219cc315865f079222c445b887110ca3674435465f8ce6186474c81291cfa197c3868859111a37cc445465f8a1222dc603886a881720a4205451591ca223c41684e704d6197a205c40b09d2145444987251066161228ac4f90a2923162b7819c906721cc449826b106514fe091853e91870e9c0a348b398ea3132414c82919fe22ca460c293190d22ee00a81b4916720a4131800b09e2149423c88b2916b04a41ed853c91670ec41ed866c90531e94415882911b6178c45d88e29053002c27888291056409c3e084e9116920ae45985e38bc62e2441548bf978623ba414c8290f4922ee2748f96916b1efc7d087b890531f0445a88290edf1dbc27488b78f7e256c3bf476f89d221ac3b78f94916b20a4459c3a7001522c644888871bf62232453cde913f52226436888f11b220b443dc26b027615962b289fa90df07fc29e48698ade067a414c8290761219e09388a68a6b14d4439483189e2060c64e802490573a343e3482987b6002c414887b0a7a060417784db04623134620839d162634cc09381410732045471585710ce920a64158829021e347c418850d046204b40c08841972a27040668b129063002c4158829021e0fd468f8395016a0994278853903f6))) (q (ReplayFast.packedGroup 6 0x1a1469083a70fe9030e0f28063031a06440c4817b10e6248c417893101861e2c40487b10ffa1f7c13782c502ba1224763867f0b760314113415d89d21f7c3d884b9208612f423f875906aa1f444fb8f730711030e491882f126213b42238ca110061e243d7826f0a02325c0bd84891d8e061433f80150032007444d85bb017a0bc4809822705621e7406184af035a38c40ae87569263234c3d287c10efe32842448f9f1d8d248e49187c308861f02491c45108961ff2417c7ff105e1f12439c1890a8107960c4854103c921563d687f7040a1d520f2c52703ca21543fe87ff0896234a42ac8d3105f114422388048ecf1ec409d87f4851703144918f9483cb06346fb41b98a2208c4031cbc3031208bc0a6806282bb20bc5538a04829b1f1c7a78872812b005404a4063845e05743ad814d192e09f40c68191031224c410581e510aa033c0dc80631a09079664b81e50eb506e65568ab503722aea0f2c78f0242031457b8b0103722c1a0aecc97031a06241308766829b08bc64b818d03120a2c0a687670eb505360968291192e09f40c68191031205744c78931137605320aec18502ba08bc403818903ca2edc4ae84470f8d07960f28541100126ee42a80cd126125761178893978620020a6cb01029a2c1a439cbc31016201c3e38d6d088e200242ac99b16e62e1c0a68b80890b2f0c42a429f87660f7a114c263028a08bc14f881903c1069e24283fd1d1e06c448c81a7061a2d7a050c5010452028467c408384c6020a3b9c22f0ee5219620188ad0b4633aa258c4e90f810efe087826681cf23c4449826d10e501be23e8ebb062e039c16f8213077e01bc095847d1d76219425848d182ee05bc00f44b1841e0efc4688dcb09de099c258902491a30efc037812b08fa3aec76e882c877f11f40738bb708c612da037c47d07fa106423e8ebb00de0efa451ca11044a291240ecc4d0eb90efe1e18383105901be10983bf0a8211f40738df5096e118c0ea846707ba195c72682ad008604bc12c82bd091204940eb8267105a06540c98115016a01bc4ae42599e92096232bc0e708fa12dc2318e4d0832036c0218657077e047c1fa465787b20f0c0b68cd481cf11f41fe8a930a82207406d82ad0cae39f4073882c9143372c25c481d9526036c1ec836a80df0d8c414806f177a1eda1eec5a915260f7406d45e1823a046404e85e08e231c4440e813711411c4e389813711a2228a164c2c9073126164dd89bf076a2612002c3170009046e6e4825f173e301406f811b02a52e7e27686a51b912cde5cf82f5060626520a9c15302f12a2e54583131aba366a265c479166d13162658bb909893776342890c9bb737246a04dd793520ba2320c2630ced055632081549bab048c0928e989ba30fc46d8c11f0785364e23285a31b252e7e5cf82fd1325271618282f91389368e223820a9ad712cc511401b8026006a446caa1132e032c576476b8ed604dc09a888c8e7301fc176471d88ee35aa2d2c019002605e20fbc5630b02122c37b414f829e07dc2d2457f8e3a15fc39c4a2b94562cb20b5c16b03c5030679580c11e5936760b189189b37120c1fe891906263f826c4c47d1e320b4c22b801e9ad70ff44f24cd999b237c26a5c3fd1e4935261858c929a5b0ff430f4d29879e343a040c0811972105a68ec4eb0fc1343e1f280c11d65340627587dc99ef3fac19d4cf386f232b2264c6851a410a16100828487733754695437786ee0ee2220c49b088112d66ef84c909691cf61f683e5079e1cf2559c48918152a9e0008aa7037e2aca03fc56900fd33be05b8d4b0731334616287ca91df13a479441e59016110c403406f83ca177a01dc03b00dd23862d18d19067922f645e890711c223ba0d6c1ad003d00fe01f8178998f0ae423842dd806e0b72545c47904be3b845454c6d866232ba545c3131f9529ce80c821f1f1d292e095866c8b63292c2158a7288e731742158bf4862311cc30f85cb091231b2128c25d036216c403583111e920942219c36708f20c4c5458cd3067600f40e8890f01ce10ca654c3671c0d2a2e189867709aa2a2a26bc1a5047d134612d867709a2135c663812b1e85327e2448d70906b0c4c197883509be399263ac1b104a1304626f8c1098db1a147634bb9834a3f72332ce6d0cc9298e23a8bb89417137c1e140fb88ea03ea0f7c50d03dd0c4620483108093080402444f589fe13d22c8c5070b2127de2758cf2903b09f440e473589fe282a299c0ef0a6508466fb8497042209dc29d85a909ba134409583dd198e27da393c1b10e6a2d7c53180171b4231b4270872698db0c5c1974c4f89e23f3a395cf2b0e55313637e805f0fad20ce7f5883280cb021c0324c4381962baa608c2b908d5232626f88c9073100a60a282630051300e14b852497e70b943dd4bd1892e40925c2c3591ea61efa150c27504b611dc1fe8f471cc20a820d3c25d0362069a5b7c38f05ca1cca4dacc2d185e0bec4da4b5f8e6a00f42d84b37862626aa597c30b15c521761c9885c95c712246ca43bd93ce033459741ef880607bc1de415b8c82056a1dec40309ca37841de84649347126c81241d78076075a4c7cb7315ee03344d148d988a22362488c3db1bc1133e2678a06902f205c4884729892e263c2cf457f86ba0d6439445758afe15d40004aa59c76300a4a6c54505fa) (q (ReplayFast.packedGroup 6 0x104a04dc7fb0f5a1e6c1a187871a7a3b1c33f85bb04de3392047cec70cfa170c64c867f0b76026c8098fc3011e0f4c0a743438f3634f43d687870ff614140ae82cb0d5e1ac4245848d091e109413781b72026180c2dd85d30686349a2d8cbc30ff105763df82e50f0e10840ae44938b0a1bca209ce9b0fe50d3674d82cb8f0e0b2c3fb85b10fea15ac3df42cb869a1eb416587bf0b621fd45e187f919861fec3c385dd09260804172841289272a4c23a8493097d17765e187f90f0e0d343d682cb0a820ff466187fb08ea3504235811b0912215c334434d97861fe4165854108ea16c473c8213045e0d340d042cb8b621fd43df87f3088e0b2c3c345b18b6228a42d88bc30ff2126c66f826908063a1467587ad10aa1e1c17080c50502164c2e945b197861fe42f588650bba1fcc27485b10f5a1fec3aa87f71f7e1e1a2f5c5b1091217743f987ad0ff63e7433e8ec70f0d17765e187f90bba043c3fb45dd97861fe42d887ad0ff61d5410287870a023a1c244809a8b632f0c74287f8855711dc0b441a78a160aac20d410d89361434741810c820f041c0d345a187e60dc22cbc14707e62522087c50b19f611f40878e5a8ad70b94225815c82ff2b440bf8a888ac338a422885628abf261c17a8988882b10543a1873e882b111c225874087af16c453e43b787ae157c80583b7082a0db2032cc8b14f60194646455f87ae047c09185ed2065156e11783ae8ab32ea45d182f71335155e24b880b100e20041fc8e11206d143e7cd8f90887f3e0c7bc442b99d639ec174441f892a21921a9c1ad09123a1a1a6c56f03ce107a1a5c34d06960d4c63d434d98ee0d3464241e583ca0b9437b4419a096265216fc0cf18850b4e51c8a37073a2822165c2e502b9096617e8aca848f23541e888f083af3fc420c40bf817e0d9c16f820f03ae02fc23e84ef05320ff41b386771c9a0b4c784814105960d941338123023e091a0ebc3fd017e13bc33b83671dde075c1078e4d05a63c2410982cb009604c4602812b06ca099c123c46704b1075e05f836705bd02fe2d080bf08fa0ff42a08fef09de35f432b847119923aa412381d709ca10ac64b851b1f8d10ae6fb850e83af32746cc40bf8cae02fa0e3c129026239f205fc8ad1b2a11f41fe854108e2071c0ca81d71b9612cc1008e6108fa0ff420b8cb90ef2125c2a0811b02c611f41fe8417081a127c2158511074e02fc0f28001158e1164554442b8a8211f41fe8417008613bc1d790031e922172207c47511424092124c24901d2243a1b2c47f18d10926189883508fe0d94717852504920f141e3837b18d20d9c02583a886cb13543b043619a660d1e0528398868b34cc433430f89d61e0a154cf25059e23220fccbc510b107d6057878280d3046431f8068839f34bc2f04177902a271462c82fd138d05be0b981a6820f0ff4197816f02ee3a9c18a801e81732a2c0e740398072027408380b882d30fec20b810f9a3210fa086c3fb08ee268c6e48418803b007400b817881eb142c7ba8e1a813709bc720407180e2003a045cbfd191e10ac63f408797fe109c6404071a052236a034c335069e01ca022c72507bd00be1329044805b06fc0fa84a300c1009e1d98cb6801f00b44d2893116ea003c5f483f3005e048c0a38027148a24dc1b58371063211fc1b282991c4e2f7c02286451cba06ec5da8dc917b901164988b75001e2fa41f9802f126e051c01689a502422be40658aaf06e20dac23f829917be02ec1cb8be310e61582017c93116ea003c5f483f3005a24dc017810f1302003c1b88be8805f24c45ba802d005e2692016c00f17d224c45ba856f1a3e0fcc1d883f3005900ce6c183aa805b0eac47d8cfa804f009c01680690066014c4d2403392622dd4013810d005d00b6016800f06d62fa2016c93116ea003c1f98be8804f34bc4d28045001e2fa46b18be312622dd408f81250246048459e8beb17c22be402b80cb155e35640388bdf06320cb404581f317ce0aa41a5856b0c9d003e013800f1a5e003c1aa893116ea34640168aaf0b46345c6988070805b24c45ba802d134900be557802d8196048457c400f801e2f8c68c802792622dd40928beb17ca009c1ce8af8804f24c40908b748047026c0c4400f801e0bfc5f6400f948a003c0118201134a011418f808712622dd449a802f004e155c2ad85590abe17f43228361036e127c6658be103f2407c0e04023801e26945ef8a4500460c7c2b085eb0bf619141a381bb17de2f74233830f17cd003e5228053006a00cc5da8aaf17da103c18f802d001e24c45ba856114ee03d408f8b3c805f0d140928bea801f165c2ee802f001e05a2498c95d15f2032455789311a3e26924aec93105ce2692498c04d0266033c5578d331341226e1d980da8047156401148738ab235845f6482f8a0a09bc2458e408f17142c1d7440186520da41d382d687132f0c5e241e58dd602bc3dd41b999ba1f220d6c3cf1c8a177a0c4c3971ff1057606282ef164e048469982e717522b5406789dc829b1fdc22187f2818713a46804063837206240a681e500c606340c480c302ba21cc491882e82bb05ec0ae8bb7080206120aec15d11a61e943e1877f04de031411385510d0a06b20aec15d088e200c3d7878904de0b9406285930cfe06b66e78489194105763c588090f6209bc06282270aa2) (ReplayFast.packedGroup 6 0x3e42c48ce11c1103e602b8055015e03fa060c2751f0900ce04780330d5a016c21f869e806707d435c84ed0066359c657808f0d0e015c02a8137015e338c07c40338066096c3558d671aad00ce350803309da023c35d8d67195e0304343403380661b7436c86c70d82015c02c821904e209042e584c885471ad402a805905460ae45218a4708ce108c526403388ea012c0198213104d0a8e35a82a300aa016452a846707ad0ae602a8425084e29d42338a508547016c02a8a6d149100ce1898032848f13b40e941f599fe1ae20e9cd670a49073607d821310f2079c0298a9f033506be151894a833f3434343400781ee2a6c5c88b9314662ccc0038b8e82ef074c12a4171954a2232078c27304a5039e0fa86e480ff0cc41b4406584c2148c567814700d60e9c032406b80fe0ba2032c06502ee21f2032ce9b01ce148c035806501e20984567814702ee0cec0e8819f07f5039e291806b00ca09741b680e7039a079c664847100161024158817105b5039e035806501ce122429180f117861f542a0855681cf09842918acf035e051a032c06b04c2148c567814704ba04cc032817707e2360c4cf81d106762f0c403880b0806357c244824705aa3b2432c854d0572205c3ea80e708a2380a15ccced115e0c6c64842478a460984035899f04ba05dc029806503a22f0c40389650a460cec0918231085615220bbc2610a462b3c37f4065986601ac2918acf04c2108424e846f03a2051c03283f3067501960358523159e0984210849d08de07440e689ab07fa0604764840909be051c1f0825d036e04cc1b68bc307e2360c32c86730c6e162c0bb83990156347c08085971156091c032417782460af42b78e4b02ee1f02035ce9b04c2148c567814700d60ae418b82310a920fcc3bc43179a3e166402942b98a462b3c13081471ba2036c18b85690731067e26c846d15ca0484118853111bd01ae03584db06f60ae40cf81d58246321a0d7c3f10a7d067e26f82610a462b3c0a3819f0bc619ec0d781d1193a0b441f9833e833f148c0e4820f13c901ae1308523159e051c12e8403150e048c221846700d604940ea811f1cfa067c26d837f198e10f4418818f0a9226c4168881e833f104c118819f10d205ae68f839880d72a1c221846704c2148c567825d0246100c0a384450306104c1bd837d06fe3274663806b02d511161188fc6882713c401282310a92004c1f980530825110e20182610a4611b421b81cd0392136c11881a3006f347c0298037073110ae5e1836d103626d2209c9b11369103e22184470f8905de40b817687f70f6c4478ebc86a718946c54343820602ea19cc6e30eda1b820ddc2d3170606ec5be8b7f073a2b82188cae91326032c54e40c1879e03046fd813707c20c440608319093e0dbc1ad812512650c46060831906b60f841e7849f06d22512060c3fb06a60f3c27f83390182100c18884e906863cf2188c3fb067203041a9840306221f041ae81ad0687122421540c1888a030418886151f3a37cc480433987f60d4c188849f0a4e0f8419c84cb09be0d0a19cc31309da11e428588f509c60dec1b8833887f70d4c23c80c10622103c40383fb0626302c47a848909aa136c271837b06720d540d643fb888a103c30a8f9d1be6240a188c353082609c420783cf07f60d7418881ad07ca122431286151be612346968e8710891236696884687f7103c1e784ff07f619f4796852b091236542d187c71d721f0a1fdc6151be60d4c1e784ff1e56188c651852b091234b43de435387f636e41a943fb81de0f3c1fd8af10cfa1a0c7ce862b0e550fee1e781371f6a20e21a9c48d01de0fec249888706ba0d4a249ce8507f5104e2098d20891f3c0c222448d881e127c1f088bd0e6a09c441e44499f3a11163128f2a881f13d474643fb87f6103c06088b888271a0c3158f2a881f0d74188873504e220ea1fdc72d06221c5a1a6c20f0bc5069e1fd81a686870c4c0228d76865f142c28d80810ef10c461ae8d2885970314575414f966e1562051c0a3018d05365e1880a814f148c05340a18036233204dc40f0a81023e2d8808f0c420b2a047c7ad01361fd4165847b029a1e6c0478b4d034a02843fc84e70a3e172c64c878681430d0c047c7fb0f0e14040a6879b1a7a20a43d6809b0fea0b2c0db86af029e32640d28dcd0912023c32180a0829f026c3fa82cb0b8235a40a7414d81361fd420182cb0f5a0c440a68e230ff60cbc12e847b0f0e31d41a6821f0cfa328c7818d690fb61fcc3938ebb11a1053620987db02ba1fdc18887cd0f7e2e141b482c1029a1fcc16b845118e1104e6e182ca869b327c7634311862205743fb809b0fea0b2c4b287f308a21efa188c5b106220d0e04d87f50936288a188c09b0fea0b2c0a784e90f5a1fec3c3826f0a02026c3fa82cb06861bcc188879b0e1a35c2188c09b0fea100c27487ad17760c443f3434381361fd40ae87f709d21e1c3fd87ad05960d0c0d281b113c21e6a1a1cdcd03d21224100864d1d8d057604d87f5092a410c165414f92ca1fca0a6c09b0fea2594165409b82ba0b2c04d814d0ff2112426987f6829b057404d8dff08420b2c031814d029e1fdc22587be829f3a740b9820f118905363f984470f7d026e3c3815d0f5a0b2c3fd826f0136053c3fc834d0fe6053427484811de6124a0a7c2cb088a))))) (q (q (q (ReplayFast.packedGroup 6 0xf7204dcbd10136150408d80ba81374044787849720220ff42a08e4d1e120b6c04d882d065203ac096806e85b7393465b8f0885b3120c7fa42d58f9209c43ca400980123c42008c00900210ae60048582854700242ed42838012194a13fcf531fa9091e685880683df2d3429081ee848322141618cd0847b149c661819e83eb142467d8e2509320fbc4388404838318242db8507018a0e942c841bd99fe1fc20cfc7ed033e1f6446c87bc833f1fb41d387f1011e1ef422884e91ed1058e74d800a82bf40940d2854102c60702085c369161d041e52788bf037a2f0207cc32905b101ee266896e80f3140474a405b89de11dc713405986aa0c8202ac7d50df6017c3ad4033980608c2004cbc3021600cc349805500f2016c00481351ace023c35b819f0b1a162c31785d71ebe08046c384be80ab016c02a80591af616bc2ea871880f3016c35c80f9074e1aaa02dc0090d0d015e1e58c9506f2140c1728f268067015c02d80790b0e184c6ba80330d5901e6085800900ae015403c8686806701ec35d86b9001200cc1db86870d46023c68681390b1a162c31785d7050609a474c810587923c8203dc10b00f6057c03d800900b601540828835020e1a3434784e903ea361434841f58d7213b478f4105801201ec34481050b9637720afcd0d0b1a18bc795410b80661a8a03dc0330d4611ec35c8eb10d42015c02c8d9f0216015c02c8d9f0b961a1475186b50b8e17cc35384ff00f6395455986a8821700cc35b815d0b92162c2e2862d0d7210cc085841f0d4e0b54354410b801200cc35186b7033e1acc05f808e820b0024019805700b21a246cf868a80f7016c02a8fd680f304d407e40098d7200cc120800904be091a004c00902be1cdc02b805b00aa09ec03c807b0d2a1b2435e826f16b629940858daf0d8e081410a8c2080f71cdc0af800900f209ec276805700b6015402c807b0d3a1b0c135823b16b629942e3810b0b5e35ec6be86dc80f7057c004807904f6016c136893b00ae01646d9407980ae1b1436986cf0d7e344c2e5868515e5002602b8009079201e403d86c50d7e344c6928af080f701e400483c900ae016435082b90d3d01e603c815f001204ac36d86c90da613b402b805504f61b0c1358a2508c2354c09d8b3480f3057c004812b00ae016403c86d30d9209ec361826b168501e60af8009025601e4362805700b209ec35f8271168501e60af80090256015c02c807904f61af41378b4280f3015c02c826d04f62d0a004c15f0e6e13b402a8059001201e403d8a53021604146be8408820b016403c807b00120154529810516fe057c0fa813b0da507d602c807900f6002402a8a53020a2dfc0fa813b0d8907d60af807b00b201e402b84ff1fbe016413d86bf04e2305203dc1f50d6a01e40af873700f60e1c204407b8e6e057c03c81f50d6a01ec1e7805700aa0164369869d0d9208f42e385af1af60e1c36e407b82be1cdc03d83cf0a5209fa0fac42100f200240af873700aa016415981f504fe0f3c16d82a314a10b6e369810500f609ec02c813b16f507d621082b300f2057c16d81f500b2304c2118c1685b7057c13d42a3873a049c50641f58a5201ee36986c904d61b0a03cc73700f211a4233815914b6056415982a280f3118400484ed2009002619f8467067e057c39b805700aa01642308009145a2db403c8b67096e08545a984a50dba1b4436384ff1fbd01e645d807880130cfc230873702b2015c02a81f5001206d400a8215083e1ad416d8079865a01ca004c009097240aa004c00900f601e402b8055143a28c45178a210922109441141f5867e11840af873700ae07d44978b6b07ae12dc209821506362d421ebc15f07ad07d619f846908c21cdc0af81f50812026c36b84e907ad07d60fa84b708270f3c36e41f587c60d6c20981f50da61b2c1e6861f0d99104e34b869d0c3e0f3434c41f580aa01640fa440980ae015402c842a867f015c02c8a1f16960cfc2098409169110ae36786db0f361a6c36c8d9f1af235ea204c05900ae24b40af84ed08120f5a209d02b065a11d454a8a0b08d9102650f805700b20f8c5988d671aa50f5e02b80590d9e1b6c6d9879a867f015c02c8b4b0912287c0af873709da015c02c845d1aa62cc413f83e316920cb44ac8031151a033c4c1427f80ae015402c86cf0db61e6c34d8e551b3e13f42e386b50b5e107c6bd86d882bf1cdc02b805902be074c13f8e991dce119c5a581231662287c02b8059092e40ac10a8b4916820f8c367869b040a1b6213fc1d302be1cdc28484ed067e0f5c66f805900ae2d0c50f845d0b3e354c10a8b3104fe2d021ebc15f03a60cfc29b805900ae2d3c1eb8d6708d90f5e02b805908061ad41598b450846218219fc46712f1074e09581291d31057e276833f03a61cdc0af8d672069057e02d805700b22d1c39b81b502be056459f849b0d6a1424276805700b611345b0842716c909fe13f86a283a7042c0e9433f88a60cfc0958e98867f04a4229431b89462da2120c7370066090216dca1d1462109451742d58c3a1ad215cc5011fbd09061d3824704be1aac02b805b00b21a8c35386930d420dd412086b7017e1acc1628ccf0d5a0edc35d84ff1fbe395478083c909123644354424189d6329a0facd7b0b5a398a019c0330d720e9c35584ed01f2359c657868681f3) (q (ReplayFast.packedGroup 6 0x1eaa045c1a319fe022a085c23906d1022e0458263034608a41a2815d001608f442180c502160d641c388fe821708a40ae8319034608bc1c3810a847b1fc411483df02ba0c6400581a306ae0f3c117838706d2311a0aec15d0453068c045814504c63dfc0d18229011507ae69a851c837b22c4005415d875640340d1808b04c60d140ae9027047220dc4798369018a07ac1178b0e82bb068c04584f3034620dc43b88f313fe06f2017c1a3005e1fa4123800b0f0a068c01787e9000a1fb42b587ea805f1e140ae87ed034608f43f8802f0ea609bc7d2415d8522068c274827d02ba19c467083a700163ab43ec4291834608f43f8826f13a10926225800a848f0aac6fe421da01a409a017d00d005e022a108d00d005d080e24a84bc83af0b0c81c41b98912122c12341a986b2002a0d0c2c50015067e806865a8117068c0d087ab0de204d40458785018a0e9c3ec85331dd23822045c08b034600140cf86f1011e1fa409c84e9047a1fc476f878481171fb4045819f83421eaa045c08f01161bc43cc81390f7a0d742a7826b0f09022e04786f10f0a06a404581a10b1e1eaa045c7ed03421eac3de819f06ba1fa40b7808b0ea506a637881a9034206e45e1889c83731ef40dc8843108e04e41ae851883731ef43f7808f09f61154289813906ba19920d7d00d13e506a65e1890483432f0c0d087ee83472f0c3f741a183420e9c37889ef0fb106860de852707be023c1e78785018a27f43cc825b045e222c588419b87de0dc20bccbc3201d05d6182800a82c70bf4005415b97861d6a0accbc3100d002e81b815b02b21f0c00588d302d237f2005d0370016058c1d387ba82c7058c1ba84eb0efe14042938159206e06e43d281751de61e5450385b90aa2170c32a8685098905d63d2877f0dd605b609a8e091c5a38520b1c77f0a4e40dc0ac84ed1dda0b543ca89fb0b7218046578660801740dc0b18e850f4a002c3e4808f0efe059609d8db6801740dc0058d1502c71f0c0adc16302b61f220b1c16309d205b40b287c50f4a154c3bf416382c63a6c3e0416da06e058c0ac8eca82cb40dc00287c109d213f40b1815b0ee6410c244816502b23ac481b4165871e340a0b1d03702ca00143e281630e9a08140ad877f105e1f220b2c7c102c613a40ad87c90e9a3e74324867d02ca1f142078a0082cb056c3e4827d02b206e43bf8dcf09123c3425c41638f4a058c3dd81650f8240dc0ad87c909fa05643bf83751c020864776879482cb1e9481b81630f76056428e84d91b4e105a0b1c15b0f9240dc1d3808f02c600143e28f2d1a521a0c0a9862b1e560aa43754163a06e1e941d3808f02b61f243e0838711de1f120adc16302b61e943bf90370016142421081591e32061417788e3018a0594492892b084e249a0b2d037001600143e2815909da1d341028ce915a617443ca8e63026a38bc375415b99fe40da0acd03702ca1f1427680050f82056c352815909d2002c3d286eb037216120b2c1590f4a11ec23b874d001612c40dc84c682b711ec23b87c109d2002c0ac87a50f2a1d343e4826d08ea131c3e24159a06e148c742822f02b61f143e1902d08ee1ee43e084b112460fe40ac81af011d056681b83a702b1056e1c3903682b31ee44f587ba82a709fc04741519b2e0b3c0ba816d0a2e20b20a4c1650406395a09fc21d1ac9046e27784771c5d043e5e187e2820f007471c408b840a289a01ac15b0309007600e81251bc1007609f8143003a04841178bc3052204942d4836f029a023c3c787d50df60d6c0628a02803b00742a081e7003a11dc78c818509de0a640d0401d803a09dc4d6401d978637fc13e808b003a244c60f8107021e0684018803514c205e40a980850292303c70681a8821f05440ac8e911c1a1d6a083cc1f0346066c5e7803102b229843378c0e803b022c6ff8bc305260074460878f09ba041c64b81851956005408f80730ada26443b44107824232ea00ec08b003a0bc46208125024222ca079ca4f020e159c52b408b842237fc0c04087810e022a06dc50d07b61c6a003c6ed015e1f2a002c04b07ba084c74d84ef000e00141248d371b123f44133400587ba35b40c98cfb09b23934003817508fa3c641d283dd1ada001410983d6815328540798ade8137276c59280cd174d001e1ee847d1d36084c0878d6d032633ec26c8e4d0136065400282ef000e02fc61f832f0ac9026e0fd8c00800f35b41ee8007032633ec26d8db107ba064c67d84d9017e026c79283aa81370f7474d819319f613647268007042602fc06d811b028d001e00383dd04260014094827b025a0b8423e8f191d36144405f84ef081a127c2028c1b200632741758e7d1c623d2400f8053013602a41cb8d4b06d60ac2003c3dd000e064c6b64007817e001c1d5411b82363502037c1891195001e1ee8cfb09b22edc0ca8e4d08fa075c17082131d3602fc1cb8f2500e601bc4b88127116e0dac3bc876b000d101605f83aa87bb0f7405f8d4b07550f7605f8f3a8137159404d43d79d3609ec0378fe2810f021c212842317ed0e9676e8832835f06bc7374387845e073219fc9af08e50cb60958114800b3a6c00243218322069a18dc507018a40c216dc3cb1f0d071e8238e691cc503ae17e82f513a5026e0a3876b13322ec422c82d2800b026c8088f0f15260b3c0029011038e) (ReplayFast.packedGroup 6 0x5342318443069e105413681ff0912120474d8ec9030e0b0e65a82010edd09f64f78348833f11ec74d8ec9069e19ac2e0819f082a0b0c0ffc19f082a11ec1a78e9b1d9209f40ff42d39c3e102a161c1b9034a25a420541ff888609b40dd8d02817307fc0a6808f05a619cc16186050c5600bc485810f199a0af405c8cd3198206041aa84df181237aa169cec91a963a92161c14d011e002c1ae8b2883ff06dc4f441f586b611520eecf3502b106ee280840a8183126c060416184be01641a2840b0462031410a8b02810b015448f40578ade015c0cc8cfb09b605aa02bc56f000a016468f83a700160bbc69781e705ce3684017839909b633ec28e819106d611fc19e84b90616119c042832f03fe05841058057136628fc17a8c1280af20a402b873282c30f7c0ee875f18aa316c17a8c64810b0f7c0a3816103762e0c16981dd058602145b88b7705ca07d2161c14707be0ce40ee8ba684c30b0c005414f829e002a121cd1f07320eaa0b0c70f0e22368c19c405999860ec402c803509ee115202cc3b7006a0c640b0893d08ea125c02c8c110b3e2a542318275071d058624b8475076e0c6401a80bf1126355c02c826104b6058430b800b09b2056425b846b06aa239202cc0bf112611d424b824312221ca40ac84d9127a11ac2fc800b0616016425d4243848624f41ed8d7e8487125c23a8319076e355c237853b04860582237c47506320edc24b84d90a1a2b942358159192e3314118807088d3141c267435786ae002a231c2610749038e071802e84532f0c11441b9978606e202acbc300a907e65e181f888bb2f0c441445b9786229222acbc30fa9112e5e1873a888f2f0c3a2444397861ed220acbc30f41102e5e1878e87af2f0c48343c1978624521bdcbc312110d3e5e1880e86972f0c3a3434997861bea186c44700150b267e8802e85830dec01742b9840a3c2c3c142b19b4200ba12cc2c9048d081e18581e1878200ba0efce7d005d077601783d10cb9076e409887483ab11fc40c83d483970b04005419d8b4e0d241a5418985de002c0c082e5030708c462041699506002a0aac0af1dd63822089c019081503ae186802e817b38f4017409f84c60e9203ec25b084500d61ed803480d321b40c483fd013d00d6284853d006a048c1fa4035806a01f41d380bb07de142429e83f304be3bcc0948068806b03ac1db807d074e3b1465e83ef1dce142401a838f017a138408983d7196e3502089c0bb07e605a404e84630226148c0344113830e044c0aa4169817622d47c68a3508c6055619e836c817b027c12380bd002a0882075c3ef0de901f61f983ef00fa3bbc0aa407d80fa0fbc284853d07e6002c01a83b7005e05540ff86751a5e3fa419a812d1de6074c222885b029e03ac18180cf04b1055628483ef1dce01f401a853d03060e9c437836d00623f340ce40eb82aa03ac1da855e81d703ac4ed4155939e0bd44eb407d806a14241f7853d1dce060c1f9800b074e0edc6ff812d0396055442d895f00fa05a428e81d50f1a1ecc37c80c514fd0756102854b0f5105a62b182050896114437b8e290a3a05a43d4889909063ddc0034155806a0e9c36f83b7005e0de40ea407d87de3b9c284853d006a12bc0f0807d02a907566d68750839700d428483ef0a7a3b9c1d383b70a3a014c00a8013002e09e41c282670442061c22d8246830709dc0fd415584f2099a021c987076a273a01ac0350086065c6ff4043806a05cc1d3803500860fcc0ef81cb076e14240aa818305ae006c22181af0441072e1328ffa8307330c284804307de00d41f9818303be2a4420a4183840e0bba021c04305de388c22c4043806a077c01a83b70a120e9c0aa800b03060ac416b80430036121c67b418382e600d601a818303ba076c0c341838a1207541ed8ebd03a60ae46b5834f06da099447081cb1d360e9c05d8d110306002c6ff8455031a25346c982e2882b0e9c05d8d110016250c103845505c7105400542b98a1214f40c38123069e3af20e5c1991bfd0726158800a8307072c0e48186806b060c28481e307b60e9c773853d076e048c75e834f08ce35fc103836d006a231419e41f585c60ae20c1c3a71a5e060c0cec3b70a1207d40ce418383060e9c697846906da1172234c3b70a1225940cec035033911760058d2f05ae0ac455b84598a1211120f6c00b002e0ba41584183869a07b42048e9b1baa0e9c0058d2f076e14240ce80351446238c0c18dc11d7a358c0a7845508b215841db89f9005d11663ee87a908a21cc222ac3a70176216a229c3b7005d00d6806803480674034019444da01a26a2195d00d065505568068154888b40346eb4443a01a348a21fd00d18d910ce8068fce82c340340b0442ba01a1132053d00d014d01f6806807c884b40346574423a01a19da209d00d0d49103e8068e52881340346524405a01a350a104d00d04110f7680688a887af403443f4025a01a00921d2d00d1af90236806808c871f403481e436fa01a32c21acd00d1aa5027e806809e865f40347d74305a01a3c7a17ed00d1c5d0b568068d80858b40343334299a01a353a149d00d1c4d0a468068d5483bf40340ef427da01a32fa123d00d09c908f65e386e68453023c37d8df30f41068e8068640830f4034292415d96362e6c06689c8811711dc4568495030e3c5a017c08b005e))) (q (ReplayFast.packedGroup 6 0x11d4318840b01e30a4c2db88910829028e654808d81560234051810d01e20e9c055808d014606e216fc611074103c60788143040f0db41fa40f181560e9c1f7808d014603c41038c4f029a115402a81a914bd081e05583a7011a028c1ed81b881e302ac0468d2f025e04944b840a39ffe05141318d2f119e045a046c20701560b7c1fa83110146049c05280c703be0e641b68019004e03c40468331087e06d4086899e86230b7c1fa8355074e02ac1ec839909b6137c27182c107ba0f7c0a6834f078e0c440cb8191083610f4449864702b10f7e26d80ab021a098c45a811687b30b7c1fa83a7015615bc045885a878f0f441a7431181360c444be80c913310c4605582f7019e0c421d1c9e712aa263216fc12f05bd0d1e1a38ba5175e058c4cb4347868e0bec17c899a868f26540ba8ba885bf02ac1f782df0732136c27183dd068e05c41d1831106020bcc4ca43a3819e03244ba82f312ed0d1e05582df0732138c26d83dd09be0e9c1f78197029a106c1a3889301920ecc5908b2d05e62c9a1a3c41b11260ecc5d78ba305e62ea216fc56f015634641f7829782e2216c0ba82f90831081e0a283a7029a0a5c16f819f0692056c0dc818708aa11dc0d488931d92081a16fc145021b0e9c205834908a610cc16f810d0182383c764841504d234e216fc3a708160314283834908a60de40ac82df09a20b9420a83a3043203643058fc10b8618541e4823f07760694185871b061313646a642df874e0564219815b08160314283834908a60de402c814d08aa0074055873904920b940d483a30c16183c2f885e51a8e0c2415e834705bd0f1652f8c1d037e2f321a8cb0f01922e42194cc47076a2d5a192c9c902c6316a191c3a706e103de04583a701ee0dc2168c70f07661c4a07bc08b083e0c8a045c0f7059e022c1b640f791260ecc0a6808b8646022c68c832505a2298c0c680f685a3022c168836a81170ca419183511126022c7b14351881a2a042d98feb11590ca6191832911590cce1838442864b10ec259871e86470c941918113059e0daa192c333000a0c9419183550ade0dec1a887fd00b21ebc401808f04de3bc417280c5076f164c33f4351861a0164404808f079e0d4438883eb0c46328c74987b086a30f3c02c82390e663484341862b0ece0faa199c32306e10c96192832306a223ac199884c86f708bc43c4351800a1e24199c30d064a0c8c424885100b2214c1e7800510960d541c3882505123712192c49f064609241d98369059e1ff2191c3a702b2044c12480bf0299044e0ac830d112503de1cb83f30ade25c46ad83a707e60e5c2b789710646224c1d980f706ce044c06340f78ade25c409380f706d90c8e05f82cf06d903de19980f7022a111a18cc2fb18910b4e1d7878b19f509ce1e883cb06f508ee1e78f20845b115405f889303ae05e2103c2611c3106e60cf807d082a0d3c1a4814d08f2081c16789191bb60c2c18980d90e063adc11684c30c3606e42e584d6840f01f420a834f06923b24169870306e503f61a7815708aa015418c807501fa08ec1308893017e05340d4865914f217cc1e88207064508ee1fa815700aa11540ad834904760f4419282078582081a11dca6b0e1615bc00089570196048450c40fd8632055c03a805508aa0d3c1a4835507e628e41e88e1706a20b047894091860e110c0ab8091078a09cc07e823b01b609dc0ac82ef02860b945cb423b869e13fc76883731a0503f6183844302ae03f411d845481fb055c03a805501220d241a7851f0b1a03f406b83b703f109ce1aa815b0692016405f8367069e224c22a805500ea09846a385f70b1a040407e838901ae077c06c83d1082a09cc53343c5860e110c0a183f4876f3b440ef4319821e0e242a5409182ae0c6402a8455060e110c048834f026619642f983b706460c2c03a81f91da20f0e16081e0876f0d541fa4319860e110c048813306923bbc3358ca3081609d61a785010a5a0dcc23c8bbb05261052048c059029a02440ac824904ee0bbc1728c5c8477102c0ad83490632017c11d84151db609d40938075018a284a11dc45306920364453823a860f0d2409a83b7060e05321dbc059069e0edc676826f08150ede09a834886e70d3c0a6848909160564189817c860f055c67485d11cc6056a114c313071d055e1a48157033e105402c814d020a115421984430452113c04742298cd6170422980d9060d041620483b7069233a4312808f088604141e183b70cd6184c1a48229005e0dcc16089ed021d08a60ab8228876f067c0ab84150692114c20480d9076d0f0e0ab841501ae10241dbc4430a3e172c183cbb30815002e183800a86130c2400542f385e6002a17cc2f900150bde17b800a85f70bec00543018602002a027c04f00150bfe17f800a85eb0bd400543038606002a15fc2bf00150d761ae800a85cb0b9400543b388a2002a1c2c3b3070903b61d980ec805f0f0c017438f878a00ba1c1c3c7005d0c4e189802e81d303a40174315862a00ba1c0c3d9005d0396072802e86730e040174251870600ba078c25b01e103e615680f8805b00ac0164029886600a20ffc0051809029e00980a682df14342204157833e055c711847b04ba05bc0ac8059029a224c6a28d5702f1055e0cf8059029a388c0ac8e9b04a2224c7648156833f067c0a68305033e) (q (ReplayFast.packedGroup 6 0xba40b781590016062206cc4e9029a056c1a780d90cbe110a06cc4e919d219f423c834f084a0d24205827104e902460ad82330172053424180d9079203ec752893d0a7214f424482690122109422184ab07f503ee0ad8233017221ac2e683fd02a2002c13340d982b608cc05c8d4b08a60de449e8ea5090608cc2e683fd01b20c2c47b840500320e1206cccad08a5027e1a780d9012213e46818489074a027c161844281b302fc06c800b08850366183826d01b21052053c1cb1bbd025608d801e810703f4047401f85fa036400f805b0759007e0418893012a13a406c86730c56186428f85d908ea007c12f80a7026618fc06b8d2b011d029e7c8845b1cc60f5a03cc34f1daa023a00fc01f04be01e410880d905fa087444984e9014e016c13986730c3233c406b8f70814f03641d4401f80f2084417e80ff080608740f7850d0366029c00f8291150d01e607f889309d2137407d8de109360f2429d8f49049609342328079061633ca07dcf4901f6039403c40fb812a224c07d834e81ff104c04a80d9043a020c44984e90cb2110c047854d029a115406dc2051cfe12b204ac0d9011e087406d809504720de41e5840b1f0e03f60fa814c812b084404a40db843a03644498179021e115466686010c4a104c047814d141e0d6c0ac80c11e2a0d3a06cc00b01b60bf423c80d9112603ee2748ed1081609bc22140db869e01640a6800b01060844221820502c10366108825f01ca0bf406c8257012a11841c1825102823e3a06cc25f01ca04fc03c821f003e050431f40a986f20b6a04ac25f01ca0b04677825f01ca01e409f86d51eb9020e108815a80f7406c017407986720c541c1405b84be03941608383027e33bc18a886280670ca4622403181ca0e3a014cad715ba0ed454b400d814a00ba005c08300f610cc018805b001600a4211847904b600cc2e6840b082a086403c84531bc209dc38d80d902b20bc426d893d040603142c382e5196603fc006805d06c20e64054809d01d901e6211825b082a0d3c04a83730452035c03c4029810610cc06d8075010610cc02d80290062002c1a780550816000469980c5122e03f4048813304d209c471b841481e3023448f40db80b600741fa808308660d5402d8de10052041c229803101b60ff423b85411526009c7f040db82b2224c089845504c2392c31c85f500aa0c9a042c2ef018a0b94593408380b6098c1d281a306da3a2a019c05b006207340198eee80f700c41a4405b886600c403d805b081601641a7822d017e224c23a80fb02b2044c72580f10c61016e1ed8101010600c403d805b00ea02341f7808480b700c4205834f02020f2406d827100b61052080c10108a600c4449807b079200a40ad840b0a0e0de4062812b06921154130808d1a8e0e8430485ee8257031422983790a0e051429a8e3904d210544fd82df0b7904060188ec90792040413480da8203040401481251c6d04060188101069e102c1388414820300c41e48ec901b701f41a7407b834632a4018840b00f600c41e480db0692141c0628fa901b2134420a40db806201ec23c8293012b0d241a78415177606e4752407b88f2114c1e480310526102c1a78415043209c403d407d8376346a014c03100160804106807d012a036c0ad802900ea0d2402a891d0386147c0d2858d020203fc09980d702622d544ce8237082900a6095802881b7050c03e8213040d0256018821300fa036c0c9828f05360a5414c809508be1504764820702560e040148255069e0d243818414812b02540c6829b00fa083410980310876081c095802900ea01ac02a81f880fb01f4018814301b60254109800b08460a5414681d5112608246998d1f17122102104cabd158e0ecc22e83c104e212120eacf35075d036e06d8095812a11e4106821303aa082403a41d58062084c0ea83490413292c01441d581de00c41068213001605640a68055081600040628d330492286a04ac1d500621094106807500160154000840b0532082404a8d3314ba061445141d5806210941a481d504120a64149803108a60564005841501b2102c06282190406161c2ff80ff0cf20174087800d11c20b941b08b0c840710541bc86130b8233c41dd823f07920c2c0d283090a7907560ea8477042608341498f19036a1c720eac031042608040ac81811d92378c1a78f6d029900c6018822f03aa15cc1ea8819041107b672f8b8c83ab0e9c742822f0016043605d80a3958e028c55f8cb91582058c2b7896081470bd41778ac080630e9c742822f001602fc1098d8d0176178c56382d705de2afc17a8ac08017002c0188389045e0734018800b0712039c01a85811d0a1bdc11781f70ac60924051826904e208f412d8eed053a080425486490c9618cc31a810d08ee38a2086c24907f235bc52c81a117e5028e018800b07123a1437b8563049200d42c081f709fa039c117852d0d0215342548201085e05ec7e3407b818a336a039c07b19b500c60558fff028a01cc1fa8433084a0cd40188263022e002c093855b12e102360a681a908a901ce055842500e6002c1d7407388663ffc11781d507de34bc0398dd903d9002e1d3808d017e028c449810d06aa11540eb820302b2044c1728e4b0bce002a101c0fb01190436046821304060e9c04680bf1126028c22a81d700b20d3c0ac81131c96) (ReplayFast.packedGroup 6 0x4041878c068203002c00e87e5009e14243d487db0272051c471828a809f007401a804f0fc903f620f801c809f002c27f87a90f0609bc062813500e638541e985d30b9e15e42dd85931946034c115822705ca3b1c027821b03fa0a0a048cd190b460ba400b82b500a602440f040f180161ea47c487da81c700743ee80050fc102ce2ba854505ea02cc09e40db9bfe007204ac3a301b60be404a40db93b6275c1da8988817f200c3c483cf1f0d01de1208a3c801701dc00583aa816f0d746874077803a08bc05b80bf00ee358c69780da817f007431080be81b337f400e40bf803a02dc06c856f074e02fc1b840db803a02dc6fe807f825632e403f40d9803a3a1405b8077074e0e1c06c851d059e142406d808f04fe312449c8a5f049220740b487d081b7023c13f880d1272198a06cc01d070e3a1403b83a71bfe0364047892306ba312206cc6f9011e203422487fe818300642d2897e817f0074742837a81731d3c1ab81a90eed02de00e851d09b608bc74283a705de02dc109837102d606f205bc01d0a3a136c742822f02d6290204fcbd517b60bcc5eb40918b46047c0214077803a08bc03b408b843a042a021c08b011a010c0488303012b03f44c5409198d60ed45ae404382ea0bfc021408d811a05d417f89d2811b278c1818c6e81170e8c44a8301020101de00e808b00ee33ec26d8399016e37f402982ef0379022e00e8263074e022c782836a81170c8c00e4077803a098c0f5801d045e01da03fc05d137101de00e83a71bfa15bc43c807f197201dc02ec12b00ba310203bc9c1137203dc095407581ca4062036c17506a5017e3d9880d02ca1e3202ec1751879015617a8303137100ee0b181ec803f00740028368803b007474d801e803b027c221805f0076017402a801c80bf01741a4401d82b6007c1d880bf012200ec00f83b1017e01b400e82c100ba01dc04f8161020d017600f854100da007c02e82cd07fe041420b405d803a00ec02f805d01c60b240928fcd0229017e03680b500bb20b400f403b803a007c241806d059e00ea00ec01f00ba01d40ff80c100be19ac3098ca3003a007c05f82731d120364649405f803a007c05f8273053e056c22a834f00aa017c4908e131cb501d6046805d00ea007c03680b9012a391c5498055011603c205cc05d02b602e410280db00ba056c00e8075020a0bf4083834a820b11dc00f40db9e72007c244815e8173007400f83c106f202e202fc01d003e02fc139829f003e02fc0ac82ef1c8e0b944a08a7102d2017a046c05d02b6007403a809f003e036c0a68205012a023402a8e4702c2363a06dc34f07a2007c05f81ff053e251c18340d986162b8c00f40b987a213fc79e8b2f1959017605c805d02b502e6803801e80bb01d405c814d003e01b416780d91b3a017206cc06d01b2007a05cc0b90299036612481dc8173175410e871906910176102801f00da16bc2a681c5193601741aa82d880eb02e403a834e8173056c20a826d06be0d2400f83d103fe14bc048c2050299007e048801f033e056a00fc0b908aa224c1308091069e036c00f8415013e110c136827b081608c461580c51502031c58440b9912606dc06d810501220d3c27f801f082a027c22184e901720d9c06c410581220d3c06d801f082a027c221826d020a224a083c1350a3e1764731814c820b3e7433e8d21011d036e44984e9013e0cca048c0590122060417780db02b10246048810506de0072082c10713d20072048c107003a224c2748105013e099c0484075803a016404f80750829041e00e85bf003a0874036805902b2060439c80db813e0b940c140c1803a0d3a022c2c10626011418983c2813f002c1d8409188460072036c06d075901e666c88d680db002c03c814d021e01b41a4844309d601b40ab815b1e06174438c40898342030203ac0750122224a03ec313067501b60368095082901b6221840b04d63a943358d3b0b82035c64c81a500fa067c00e806d03d204cc142407d8886102c03c814d1d4a09ac263815a80f30164752844300fa0d3c0478ce90cfa01e4044890d082901e60478ea5069204e403c407d821e110c7528059069e036c20a826d00b20d3c04f83c900f9036e05f801f04f903661368bc901b6346c0998fbd011d022612f8df5003d00ee18983fd08e2107419e8dc905fa00ea00ec089003903061d984b481072a64503407580b20364221401d811e244400e821100b205640ab808d05de0b941b6893e803b0074005808e803b023c00e823300b2110c06c889308ee0ff422985411526226c7f0401d882a016403a801d020e030415082011d92020c0a684550302252a041c08308a6023a03ac415012a0ccc20a8095028a01d2041c083082a02541a4407580b2056c0a6844300aa081403a408381060514077805902b605342218055040a054403ac07500b2058610a891a82a303bc18340838016023c0058059010602a4205414588f60b5420a4143872a040c01981e0827f0bec7338ac0825704ac0b182f9137904ae18c89c082370e04017411381ca00ba02fc05f089504065b48c8d076a322207fc96715b6058c56840fd93be0ed44f140fb86ba129a06dc13b1791036605c845509d210340a6815b1f3a19c4324862d057605640c080db129e351404781d7021d02e6119840d01b2056c05c84790b9a)))) (q (q (ReplayFast.packedGroup 6 0x34bc0798c2b14ba2f2c18f874e81e700d46978147036a03ca03fc10105a601fa0b5c16b06620e0c1228186834730d42b789b8833f004c5de80ac833715fc1ab835d0e5d0626275803282b306240ac883e832f02dc077414d8796023a0a1c10f080d017e0a181a10299002e005805e8327002c168401d9f2e007202bc057003900d601a801c8317116400e41898016076a0c1c00b16dd060618d801c800b001400e417f83a600720bec00b0dfd05e6155801c82df27d400e40f581ea00720b5c401003905a600583be82cf002c38841619baa00720afc00b16b1056e005882882b3002c409415780161c3a0a9cd110039054600586508093002c024404b809600720a6c00b0ec9052e0058732828f002c3af4145801607ea0a1c00b06c504f6675801c82633a6400e411b8a360072087c50b0039041e284801c820b002c380410380161c5207fc00b0f5103ee00587a681df002c37440dd801609ea069c00b0429033600581468197002c3d840bf80161eca058c00b0f5d02b600587b68133002c3be409399f6007203dc00b0e11019e0058792805709941b7811d030e019c6df400180f6000c0c88ab1032e2aac0a58093157207c456d8d2f000200ac73a888108420bbc568402b805606fc2cd859d0b2a16d40b383b30a8d024e001819900f7259c56d80ff06063464566405d803a065c190404f803a06340c981a68083013c3824031801600740088031008e13ac27f80410efa0f3c0d6837507ca1224313860d073e0e8417082230c7a0fdc2148ceb0f6101060088031008e0f3c1ba83e50c4a180433c838b057a00c41378013008e039c5498789058e08743c040318e6a0042016cb3907d90046008808e8027002c5df8ea08023002c03d802d0efa09b43bd809304be0d14023826900220fd40e783c902e23b147c08a8f0c7e035c06e80e48023002c049807b005a1df4136877b04be0d14023826907e2004c018801107a20172008c0ad01620fc409980031656032c4f1856f03ce06447288bd917f60afc008401387e204cc12f8ec502063e0454782530026010427184e1105600bc3c483d103423942018cad902fe0f442d180308127002c03d877d01761b94073889f026a2a841f8809102fd01ee005802d04de011c0628ea104d2227c596807b07920fc46f68aed0dd2097c0e7897b0606033c2aa407b801603141fa8b2b02660f440aa86e900c3097c02ec0e500f5011e00587a904de1e0a016c04700590036093812f001900b600180bb005a0174096812302e2066469781970322014c2b7801705d201840498adb159a0bd45684093818a039a030ca89160a285c57a8afd163e02bc0a581a111b9017605d8ac901ce031458c8073024e02941e8811a808f011c02e812f07e22c645cc80cd0192271c68f8ac880bb011c62f805d18b2168c03084e307a20782030c01d00ba3164001851b07b9017663082f502c6314c2b789c6808f04c47154033809e1bba016c783018a01cc1e483f50242048c58c402384be03940928a72804300746a8841a801f0cdc1ac4003800626f400785a300b9003e00e80211722003c001843100460e9c1f8834300660e3a011c00b00422e44007800308620eac0a381250285003e0078021800626f406787231586008c0de812f0b46049c01981df1d8a0ba2007c1211721000e00182e706a2347c5614003803a000c029856f002e30dc1d3800f187a0b4c176400f85ea3122001cd2f000600840294003803a002c52f8121161e011c0918c2f024a311c08f8b57028e03bc6ea8099001e062c0c78c49179a307404983c50a8600b40f9800300c215746258c0d093e0a8c24e843508ce3f9a04cc121161e048c617811f16ae02642b78c37017e079c5e640bf844a004415282a705d230f205bc0b7020a034c09a80fb101a041c404824905ca02fc085c01d0016230a083c01d01f6041408583a7020d042e080800b016e03ec082880d011e0d7439e8f350c4a3e7440140fb801600740698135020a00d40a380fb0216043a09cc36902a62eba087c01d006a023c087836902a624cc7ca410f803a00d40478f350a2a1ffa085c00b003a00d4047810501a6051c09a835d1b16254c31282691d3233a40cd893281f70074284813505de03ec40282e50f1a238c16540fb803a00d4047850906ba362c4a98a270c5209a4102854d0a76122407d83b3094d03ee07d8249021503ee00e803501f6023a085c7591d361ff2069c01d0016041405b87b30f6e00d40a3801d006a023c09b835d1112189c311857900160074284877d11c603140e08aef02c6034a082c00b016e01643db8101011e04e407e800b003a01644048101028e001440182e5061a02fe39c8ba8816f00741d380bf011e0f3c087813d027208ec31286230c2a328c2ef8489020a042c6ca80b71f3a1ffa05bc0b71f6a1ff209ec00b079e1ecc1ae80b7035a0f943d884890c4a05f430a810a821f0074005800508fe339c79586231946177c24484b709720d541008a271f3a1eba085c30b19260c4a082c489011e0f3c293817d1a92011205fc01d074e0074005808f026e149c0838005020a0d5c39e8625079e0fa47ce84c1017d041e005808f026e051c1b481530e7a24cc67e4105934e1f3a080c3a70039013e00587a9009e1f6c080858f0f05040600e800b0f52013c3ed87e50a12) (q (ReplayFast.packedGroup 6 0x1c403dc1c900ab0e5c02a40758316004a038c059006a0dc202ac09301ee216a028c013020e0cb4437401f8552007a026cd07003d00be14f814d190631cc17b89e6805300a40268c7d02ea276a014cc8d13ce0bec6414017975a2ec417f8ba08027004c0388125033e003c06e82ef002e0f2c08f81de802f015462d8c650ade0bd462a4013805e004c029801705d200fc2b78d1f05620194697805100e20f841e58029027604dc03d8399023a137c1b88265087a015a014cba717620bd45d0401380a200bc0388013072e03dc42d800d024e009c01483a3019e0f2c5d84055864a3192009c02f00ea014403883e101ba04ec09b805500f6004c1b083cb02b901ee03d810313fe041202ac05502a101d601f8445029d015601f844500a201c41f0803f005e004c1e583610136060c2038055072a216c0b182f513a501561cc8259016a0882009c1df07860ac408483a50025014603883e1035600be03883e1005e0a7c16080510ade090a028c03f005e01c41f0829f088a04bc0e4839705820e6468c856f012500be01f807107c2037401784df09c60e4c1ca80a506fe0b041be80510796017c697806500aa3cdc0768151085602ca02fc08d10b5015606e807107c200fc01784df09c60e4c1ca82c106fa0144697806518ce3cdc6e981590856060c1ab831c80a301540328f370856017c0a68c64805f01c403e809100ea01fc1a381c9026e0e5c0a88093001a049c1e58115005e15c40284093852e00f40b8407f80fa024401f80651a7d01d6210807101ba01fc0128d2f03ce019403a856f00bd01fe03f8346812300fc222407d807e01f422682ec80fb01c406e807d073215bc1a3807f0306024482689d881230f8c01e80cf13b501fe03f83e318ca013462d407f98b231840b189c680eb308c03a8bd280fb01c41f083970486072203acbf511d229a2038c101011d017614f8bb106820172037c13b050e362a00dc07509161e34038807508421224002878908ea012c27484b900de080400d8efd17f101d603a8071891602fc00280b108ea10842938489061a012c25b84b900de009400d8bf90a520cfc06e8123025a04a442d807102020bf405d407584de108424480c505ca01cc1e8800d05de2c9c0318afa80e3023c1b583cd045101be15982f1056e11aa02ec3cb11f1000e02e8002809f013c001406380c6000a032c191000500fe08d8002804b0664001401b831a000a007c03f021e0094066817d006a04041f880bb0122050c032856f05ae006c201842308f210dc21e848902f6003c03e833b055a0e1412382170002039c01088210b010006000803d807a0be40ba8962807b01bc4b5400f85ae003c01e81d1014101be17d8ad480cb000c0878025019a05f41f880910392064469f405f80be0bfc17a8c5880bf314c17c8c5080ab015402f82ff0602272a02fc9c70606318202acc53138605d462b402582820092026c2f902c6278a017c095005e32340b18c7c8047008c0e44025826603f42d08025084611e4088807d06760c2c047814d1f4500960b08003075603f42d08403007e043c0268445086e34240c881c907262a04012404d823e097c1d582eb024a048c07e85a10806094c12a84e308be33bc09e80530045010e07a845702dd00fe0bc80028077035c1bb80e4801f003c73b401981f60d6c05f400380320364002800305ce031c060820f148100be04a82fb02ea31e464183b516c5008e2d18d1900860e3a00cc003018e024c0878153093a00640c284d900462904069897f1d5e0764236402385ce000a00ac4ff06ea0f3c71a401386560da2001c0d9000600540b980050026079c00ac5410005004e0698a4080070054001803b0a4e004c01780ff018a023c4ff83cf091e25b40338b1101de09a414f8022805f0054047803b0026000c0618ef48027026404984dd000600ec00a808f0f0604ec2478dbb0dca09a4009901900ea035c1dc40038076036401f82ef005e000c4738d1f0379000e00182ef027e0bbc04984db07320af42b7812b034500be00a80cd0a4e048c092836b06e211fc0498239023e34d426d802f00ca05a418b8097158a0f340ad403f81b200fc1778d1f0ade013402a8b8b05ea2e5202ac0d9007e0bbc68f804d0ade015458582f51625015601f8d1f01b20324051404d961a2e340648ac0807f25c4473881101b20bbc02a88408077036c01d80d905ca00fc427830d05de310201fc2e5018a0bbc586403b81b2036c404402b86ea16ac6da4015809a0bbc0808015007600ac0f28b0d185a048c0648b8c8077040400a810c8057040400a80bb006a028c010c58101ce09bc07780af01fd005600a802100fe0fcc1f7804d197204044b8806f108203e404e82c900762612010c04d002a04040a0809309b2084401089711f0200fc4bf40219e46106c20b8fcd0a463fea00ac56f009a0bbc6978101002a097c2f083f3000600ac010404d82020b4a015c2f305fe3102010c04d03460be461d4015820200d406e8015032a014c169801705da0084015800301e6060c02f8c348057014c00b810105a60bb468f818f006a03741f9802b028a01c40a58afe802b00d406e804d020200541f78053002e0ba40a38a9300be2c2c61c839d0345051e584904118610056697895b002903ce61582f3185900560f38053002a0844001803501ba) (ReplayFast.packedGroup 6 0xfb43118ca3008209240658809004e3b1a020c013011e0d741f68623194601042a780ac80830024087808f06ba140401890090a5a0da405e84891b7a10e201ec96d019236ea01cc00900721d243c6830f098e026201cc0090022084407340378f1a09bc05f402f8012011c3f2402b9fb21f5a013c4a3094201ba008c011042200242a580328047002403b40118012008c00880130f1a20343f080bf0ffe009c3cf816d06ea1be4780821d0fa500a64e8808e804f00240098023101a00443ff878d11fa002410c80bf0fc201e41ba80831e0211a40d287d307ee03aa011c0090022030c009802301fe1d4415c87e48047002400880c30026022440180b10f123efc3ab401f818a026200bc009002e08143a889cd0eb1005e004826f105e0a044a887de8023004c00880090a961f92008c01100122a4c23b85410086079c040803d007e3b1403440118012005c00f802307c200440048013152611dc1fe8043093a3fca011c009011e0d7409d8d8b0c4a18bc30085d91cc61d446d58390803f002400980ad01fe026400b80c500f2003400e80cb08ee010a00ec4210033092417282ef164d005e00480170026023c4068d1d017e04ec76f878c802f1e340048017017e004c40687e104de05b406280730df20f24798866c802f0024009880d1a3a1f8405f879f06ea09b43c680dd018a01e47d9816d043211a400683c90df20fdc54282c91055004e0048017006a023c00980990f0604ec00f86788027002401a808f002e004c00c801d01fe031433c83750bfe181c0c086090afa086466b80d100ce0f24099813701de0b24072825f1f1d007e30386010bb218946da83c91ae604c200ec0350012023c09d80c501a215dc2be857b0c0218bc2eb867901e2398c3a8803306de1f2a00cc0090fc23e2c05f40178012004c01a80ab011e006400e8563017e005c03a401d8012006401a808f0156004c00e8189006602bc077813b10f600ac11e83c9026209a426386df0012097401981af13e2001c714904719ea3b6200ec009002e007407f806706ea08640c0800902be19aa00ec00910f61e5c275802b079204c4134816102fe15c4263874a8033002401a808f061e007404c401782c202f2009c013006a005c00c808f0276143c004813b1f22189431786010bb2398c00f804106de1d8a00fce090e920dbc3724019806a023c04c800902be3e4c7bc40138026005e05f8035011e04ec287878c8027005c01a8013011d005e01a808f002e002409d8f910c4a189c31786010c1a17647bc8e630e92231c3c14017801200d4061808f003a004e04c801901510026004806b004e03f400f803702020dc41a3800902020132004c01301be0024009821d04be0bac01b811904f205dc710400980260404045805104be00dc14f8009022e18fc0298397004500260808051053e004c04580370012049c070802f049a093c0228399007201240148017011a0ef2014c101005101260808051053e05340098027020200940f381e300ca022c10e8239084200dc02580b900920bfc105404998aa30940248a6a809730646138bd90eea2fea022c027021e004c070802f09c2049c080808b006e34641cb843d00ca024a017c027021e004c12f8037001209641cb87710589009e080801f004d00a60a68050804f0bbc0228027005e0a7c014402f804e07241cb8037007e238c049402786e2004c11c8739004e00dc0938055005d009e177804500b20a7c01b802f00960d1c01380f717622eac1da8b3a8097011402c829f002608e4002816702ae0534172830d190500be009823900b200140228037005e053c0b3830d02ad011602283c300960c4c1b5404b808a0f0c15981df006e07241cb81270125011602d812f008a012c02b405b8012016c1c18059025e0c4c02b405b81d2004a02bc2ef006e1c1c03d405180b6004a01bc0090026003c00f810b04be040404582ef03920e5c01b811301ca3f6a01bc10b00260404045801f001e0bbc0928029829a00a200fc0370013004c2718101072a002406680df1e99002608083930012007c035814f009b215c0cb401f80120b04080801f053e0e541c9801304be022c433814d00bd00261ca80131a5e217c05b84db00ca3d9c00f802500a2381424e82c102020a7c27183dd06fa01346e9819d09be0e4c0f3841b1a5e0b8c0cd809f00ba2ff461480870011014626d80651ece004c0808371060a015a026cd2f072629bc11a401f89be136c026801f00ca10f41c981e7083634bc4718059072a040427180131f7605fc13c80b304a60b8c4db819b06e228aa026c4db09c60f7200fc4db11c601641ca81010726004c0e4814f009a022c0c9885a8027004c0838051088a016401a808f02a601f4038801f1b8e0aa403f8099017e019c07d80c5043224a45918dfb0cd60e6c0c0407f80b200d4047813b00fe1e343c081c70e9101fe01a808f018a24a400e4071802600d404780b701de1b9443d86e680a3004c01a808f00e20584697807f0276065c68f805080ff004c0b0810711c6016404a807f013202c404880be812b1dec3cf879d012303141d98aee80ff004c01a805900fa01c403281e71a5e058403f87890f1a0ecc2f48a3b16f205245b9407f802600d402c807d011e09ac4a9407d811e0d743c680bf00eb21ec3cf4071802601d408388e302c2))) (q (ReplayFast.packedGroup 5 0x1e004800d0002023c09d8033019a02ec0038aa300160c0c17f802c801704ec1c880d50c0201b2003c009001a0004047813b000601640028e2900422752000c0090006001400780330002008c009800b000d004e0048da500650006004800f0176004c0018059001a1c841b385e306ca122444f80250b46024c00081330b0219a4073400f8006001400a83670bc60cbc01f8025088a050400740158006104c0048003000a008c16b8059033e037462b803f002a018c5f8844518a2109c6d487de802b03f400140138006103c004800300b2003401980130f221bf409a81548027002427f8003069a00cc00280232086122402c8ccd0bfe328c2968305033d0046006808f02760f3c0b283e705121e22007c00903920fd4476812f0125003600180110132003c0478035015a140400680b1002603f4065401387f20c3400d82e5082218ec21640118012003405881a101fd003e004800d016203fc0d0800300b202b400480ff003e0052006c0050005002e1ba80a68007000c0088013001e00240478269015600840cf802f0016005c0478375001a02b41e7835d1f0d0036047813b001a143c0928060802f097c3c8809902760f3c01d83e704aa18bc0d885d91cc61d22007c0090006004c008800f004202643c1819f05fa0dd400b84770f11005e0cf821d1e0200aa007c009000600440098021033e097c1a28017101a031400780191011003e004801300060044010819f04be0bf401780ab001e047405e838d07920fd419a836c802f00240098003002200840cf825f068a00bc055803704de007c00e80cb001e225c05e400d8276059443d850f017a1e8a001c0090072004c00880ab002e03140018563101a00c4039810f07a2003405e803c8007002400980110006160400487e509d602b426382110eb9000e0048039018a009c00b8013002202ac03983c907a200fc00683f5003a00f405e80330dee02bc07780031c5206841d98b2110b62c7416e82af02d60b5a001c0090156000c4b2804f12be081436f403d81ba11145738b1d162e033c17a89730ade2c5200bc0390242003c0098031002e20241248084802f00240098039001e00c4008803d03ee006c0658211002d00f60078133007a19a4065403d8242031400e4031901a201400d82e5018a0edc6e740278026023c01e800f024612741b8800b00120d740188c6318c2009c056403d8012023c0088013008200f409d8139173a03741b8821d175e0d742b1403d801200f404740418012023c0088013008204ec01ec0ff007a02b2020c0110082002404780330ac602bc1ae854f01dd0106047803900260044055800b06ba) (q (ReplayFast.packedGroup 1 0xd5c77b40058012000c02c800f0f2200140068001011e04ec0618de50f45003e0008003000a0042005c009001a00040018059093e038c3f280470051) (ReplayFast.packedGroup 0 0x6800300b2000404780070016003c002821d0fae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21707 : (runProg 6 (evenMask 217) (s21707,get4 s21707 0) p21707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [57] 0 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h43 h46 h54 h61 h64 h76 h79 h84 h90 h91 h100 h107 h108 h110 h116 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s21707 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5406 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1182,Z6896,Z1182,Z1182⟩,⟨(R u121 Z2542 121),(R Z7630 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3708⟩,⟨⟨(R u7 Z335 7),Z5580,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7042,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2813 126),Z7826,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3884⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5823,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1831,(R Z7236 u116 116),Z1831,Z1831⟩,(R u57 Z3031 57),(R Z4953 u91 91)⟩,⟨⟨(R Z942 u20 20),Z6764,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u121 Z2126 121),(R Z7432 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3446,(R (R (R Z5316 u26 26) u90 90) u91 91)⟩⟩,⟨⟨⟨Z35,(R Z5433 u91 91),Z35,Z35⟩,⟨(R (R Z1282 u90 90) u91 91),Z6921,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2613,Z7699,Z2613,Z2613⟩,Z3756⟩,⟨⟨(R u65 Z422 65),Z5633,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1656 u128 128),Z7077,(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2884,(R (R Z4259 u26 26) u90 90)⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z6089,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7270 u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u126 Z3204 126),(R Z4997 u100 100)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z6798,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R u43 Z2212 43) u44 44),Z7465,(R (R u43 Z2212 43) u44 44),(R (R u43 Z2212 43) u44 44)⟩,Z3506,(R (R Z5338 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5472 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1473 u61 61),(R Z6957 u116 116),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2665,(R (R Z7752 u28 28) u116 116),Z2665,Z2665⟩,Z3823⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5665 u100 100),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1723,(R Z7130 u28 28),Z1723,Z1723⟩,(R u57 Z2936 57),(R Z4359 u91 91)⟩,⟨⟨(R u79 Z788 79),Z6641,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u7 Z1981 7),Z7332,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3318,Z5044⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R (R Z6846 u28 28) u116 116),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7512 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3589,(R (R (R Z5357 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨Z268,Z5516,Z268,Z268⟩,⟨(R u126 Z1541 126),(R (R Z6999 u28 28) u116 116),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u117 Z2755 117),(R Z7789 u116 116),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3860⟩,⟨⟨Z631,(R Z5693 u100 100),Z631,Z631⟩,⟨Z1765,Z7190,Z1765,Z1765⟩,(R u121 Z2962 121),Z4924⟩,⟨⟨(R u65 Z856 65),(R Z6738 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2053,Z7377,Z2053,Z2053⟩,Z3375,(R Z5209 u91 91)⟩,⟨⟨Z1121,(R Z6872 u116 116),Z1121,Z1121⟩,⟨Z2454,(R Z7588 u28 28),Z2454,Z2454⟩,Z3645,(R (R Z5379 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5411 u26 26) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1205 u20 20),Z6902,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7638,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3716⟩,⟨⟨(R u7 Z339 7),(R Z5588 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7048,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2825,(R Z7835 u116 116),Z2825,Z2825⟩,Z4067⟩,⟨⟨Z684,Z5852,Z684,Z684⟩,⟨(R Z1843 u44 44),(R Z7248 u28 28),(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u121 Z3045 121),Z4966⟩,⟨⟨(R u84 Z998 84),Z6772,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2145,(R Z7444 u28 28),Z2145,Z2145⟩,Z3454,(R (R (R Z5321 u26 26) u90 90) u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5443 u91 91) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1363 u28 28),Z6925,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2625,(R Z7725 u116 116),Z2625,Z2625⟩,Z3761⟩,⟨⟨Z436,Z5641,Z436,Z436⟩,⟨(R u1 Z1666 1),(R Z7085 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2900 u54 54) u64 64),(R (R Z4271 u26 26) u90 90)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z6213,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1951,Z7277,Z1951,Z1951⟩,Z3231,Z5005⟩,⟨⟨(R Z1046 u53 53),Z6813,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),(R Z7472 u116 116),(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,Z3522,(R (R Z5342 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5489 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1481,Z6965,Z1481,Z1481⟩,⟨Z2671,(R (R Z7761 u28 28) u116 116),Z2671,Z2671⟩,Z3827⟩,⟨⟨(R u12 Z547 12),(R Z5670 u100 100),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1735,Z7140,Z1735,Z1735⟩,(R u57 Z2945 57),Z4419⟩,⟨⟨Z811,(R Z6702 u116 116),Z811,Z811⟩,⟨(R u7 Z1990 7),Z7338,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3331,(R (R (R Z5193 u26 26) u90 90) u91 91)⟩,⟨⟨Z1104,Z6853,Z1104,Z1104⟩,⟨Z2401,(R Z7520 u116 116),Z2401,Z2401⟩,Z3595,(R (R (R Z5362 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨Z291,(R Z5524 u100 100),Z291,Z291⟩,⟨Z1553,(R Z7007 u116 116),Z1553,Z1553⟩,⟨(R u117 Z2764 117),(R Z7801 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3868⟩,⟨⟨(R u79 Z641 79),(R Z5699 u100 100),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),Z7194,(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4939 u26 26) u90 90)⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z6745,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z7390 u116 116),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z3382,Z5233⟩,⟨⟨Z1126,Z6884,Z1126,Z1126⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7592 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3663,(R (R Z5391 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5419 u91 91) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1223,(R Z6907 u28 28),Z1223,Z1223⟩,⟨(R Z2581 u54 54),Z7652,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3722⟩,⟨⟨(R u7 Z343 7),(R Z5595 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1638,Z7060,Z1638,Z1638⟩,⟨(R Z2848 u53 53),(R Z7852 u116 116),(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z4111⟩,⟨⟨Z692,Z5862,Z692,Z692⟩,⟨(R u117 Z1903 117),(R Z7254 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3071,Z4986⟩,⟨⟨(R u84 Z1004 84),(R Z6783 u28 28),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z7448 u28 28),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3470,(R (R (R Z5326 u26 26) u90 90) u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5451 u91 91) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z6931,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2652,(R Z7738 u28 28),Z2652,Z2652⟩,Z3775⟩,⟨⟨(R u12 Z455 12),(R Z5653 u100 100),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R u65 Z1695 65),Z7102,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2908,(R (R Z4287 u26 26) u90 90)⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z6286 u116 116),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1962,Z7295,Z1962,Z1962⟩,Z3254,Z5018⟩,⟨⟨(R u117 Z1058 117),(R Z6827 u116 116),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R Z7486 u116 116),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108)⟩,Z3545,(R (R Z5347 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5500 u91 91),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1495 u125 125),Z6975,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2678,Z7769,Z2678,Z2678⟩,Z3832⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R Z5682 u100 100),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨Z1756,Z7153,Z1756,Z1756⟩,(R u121 Z2949 121),Z4459⟩,⟨⟨(R u65 Z840 65),Z6717,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1996 7),Z7348,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3339,(R (R Z5198 u26 26) u90 90)⟩,⟨⟨Z1110,Z6858,Z1110,Z1110⟩,⟨(R u43 Z2413 43),Z7531,(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3615,(R (R Z5368 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5529 u100 100),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1566,Z7019,Z1566,Z1566⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7810 u116 116),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3876⟩,⟨⟨Z653,(R Z5707 u100 100),Z653,Z653⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z7203,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4944 u26 26) u90 90)⟩,⟨⟨(R u84 Z902 84),(R Z6754 u28 28),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z7408,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,Z3388,(R Z5251 u100 100)⟩,⟨⟨(R u7 Z1135 7),Z6888,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2487 108),Z7597,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3672,(R (R Z5396 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5426 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1248 57),Z6914,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2608 u116 116),Z7679,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3739⟩,⟨⟨(R u1 Z398 1),Z5609,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1646,Z7071,Z1646,Z1646⟩,Z2856,Z4223⟩,⟨⟨(R Z702 u110 110),Z6041,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1924,Z7260,Z1924,Z1924⟩,(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z4992 u100 100)⟩,⟨⟨(R u84 Z1013 84),Z6790,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z2187 u110 110),Z7456,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3498,(R (R Z5332 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5458 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6943,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2661 u116 116),(R Z7745 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3782⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5658 u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1703 65),Z7123,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2926 u116 116) u128 128),(R (R Z4307 u26 26) u90 90)⟩,⟨⟨Z774,(R Z6549 u28 28),Z774,Z774⟩,⟨(R Z1971 u110 110),Z7300,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R Z3258 u125 125) u128 128),Z5039⟩,⟨⟨Z1077,(R Z6841 u28 28),Z1077,Z1077⟩,⟨(R (R Z2318 u46 46) u61 61),Z7503,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3574,(R (R (R Z5352 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5509 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1499 u125 125),Z6983,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2692 u20 20),Z7777,(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z3841⟩,⟨⟨Z609,(R Z5687 u100 100),Z609,Z609⟩,⟨(R Z1760 u100 100),Z7164,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z2955 121),Z4663⟩,⟨⟨(R u65 Z849 65),Z6731,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2042,(R (R Z7360 u28 28) u116 116),Z2042,Z2042⟩,Z3353,(R (R Z5203 u26 26) u90 90)⟩,⟨⟨Z1115,Z6864,Z1115,Z1115⟩,⟨(R u79 Z2431 79),Z7558,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3619,(R (R Z5374 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z309 7),Z5541,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u79 Z1595 79),Z7028,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7821 u116 116),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z3880⟩,⟨⟨(R Z674 u46 46),Z5737,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1824,(R Z7217 u28 28),Z1824,Z1824⟩,(R u57 (R u43 Z3021 43) 57),(R (R Z4949 u26 26) u90 90)⟩,⟨⟨(R Z915 u90 90),Z6758,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7421 u116 116),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3434,Z5297⟩,⟨⟨(R u7 Z1143 7),Z6892,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2509 57),Z7615,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3689,(R (R Z5401 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5407 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1191,Z6898,Z1191,Z1191⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7631,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3710⟩,⟨⟨(R u7 Z336 7),Z5584,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7043 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2815 126),(R Z7830 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3885⟩,⟨⟨Z679,Z5826,Z679,Z679⟩,⟨Z1834,(R Z7238 u28 28),Z1834,Z1834⟩,(R u57 (R u43 Z3032 43) 57),(R (R Z4954 u91 91) u100 100)⟩,⟨⟨(R u84 Z947 84),Z6767,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u121 Z2128 121),Z7437,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3447,(R (R (R Z5317 u26 26) u90 90) u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5437 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1353,(R Z6922 u28 28),Z1353,Z1353⟩,⟨Z2619,(R Z7703 u116 116),Z2619,Z2619⟩,Z3758⟩,⟨⟨(R u65 Z427 65),Z5635,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1658 u128 128),(R Z7080 u116 116),(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2885,(R (R Z4263 u26 26) u90 90)⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z6173,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7273,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u126 Z3208 126),(R Z4999 u100 100)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z6804 u116 116),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R u43 Z2213 43) u44 44),(R Z7466 u116 116),(R (R u43 Z2213 43) u44 44),(R (R u43 Z2213 43) u44 44)⟩,Z3517,(R (R Z5339 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5481 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1475,Z6959,Z1475,Z1475⟩,⟨Z2667,(R Z7753 u28 28),Z2667,Z2667⟩,Z3824⟩,⟨⟨Z493,(R Z5666 u100 100),Z493,Z493⟩,⟨Z1724,(R Z7132 u28 28),Z1724,Z1724⟩,(R u57 Z2937 57),(R Z4367 u91 91)⟩,⟨⟨(R u79 Z794 79),(R Z6666 u116 116),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u7 Z1984 7),Z7334,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3325,Z5048⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z6848,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7513,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3591,(R (R (R Z5358 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨Z269,Z5519,Z269,Z269⟩,⟨(R u126 Z1542 126),Z7001,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u117 Z2757 117),Z7790,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3861⟩,⟨⟨Z632,(R Z5695 u100 100),Z632,Z632⟩,⟨(R u43 Z1770 43),Z7191,(R u43 Z1770 43),(R u43 Z1770 43)⟩,(R u121 Z2963 121),Z4930⟩,⟨⟨Z864,Z6741,Z864,Z864⟩,⟨Z2054,(R Z7381 u116 116),Z2054,Z2054⟩,Z3376,(R Z5212 u91 91)⟩,⟨⟨Z1123,Z6875,Z1123,Z1123⟩,⟨Z2463,(R Z7589 u28 28),Z2463,Z2463⟩,Z3649,(R (R Z5380 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5415 u26 26) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1207 u20 20),Z6903,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7641 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3718⟩,⟨⟨(R u7 Z340 7),(R Z5590 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1633,(R Z7051 u116 116),Z1633,Z1633⟩,⟨Z2830,(R Z7840 u116 116),Z2830,Z2830⟩,Z4071⟩,⟨⟨Z686,Z5854,Z686,Z686⟩,⟨Z1871,(R Z7249 u28 28),Z1871,Z1871⟩,(R u121 Z3046 121),Z4978⟩,⟨⟨(R u84 Z999 84),Z6774,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7445 u28 28),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3456,(R (R (R Z5322 u26 26) u90 90) u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5444 u91 91) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1364 u28 28),Z6926,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2632,(R Z7733 u28 28),Z2632,Z2632⟩,Z3762⟩,⟨⟨Z440,Z5642,Z440,Z440⟩,⟨(R u65 Z1689 65),Z7090,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2902 u54 54) u64 64),(R (R Z4275 u26 26) u90 90)⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z6225 u116 116),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1953,Z7284,Z1953,Z1953⟩,(R (R Z3232 u61 61) u64 64),Z5006⟩,⟨⟨(R Z1049 u53 53),(R Z6816 u116 116),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R Z7477 u116 116),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,Z3524,(R (R Z5344 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5494 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1484,(R Z6969 u116 116),Z1484,Z1484⟩,⟨Z2672,(R Z7762 u28 28),Z2672,Z2672⟩,Z3828⟩,⟨⟨(R u12 Z548 12),(R Z5671 u100 100),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1744,Z7145,Z1744,Z1744⟩,(R u57 Z2946 57),Z4427⟩,⟨⟨(R u1 Z814 1),Z6713,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1992 7),Z7340,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3333,(R (R Z5194 u26 26) u90 90)⟩,⟨⟨Z1106,(R Z6854 u116 116),Z1106,Z1106⟩,⟨(R u43 Z2402 43),(R Z7522 u28 28),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3596,(R (R Z5363 u26 26) u90 90)⟩⟩,⟨⟨⟨Z292,(R Z5525 u100 100),Z292,Z292⟩,⟨Z1554,Z7013,Z1554,Z1554⟩,⟨(R (R u117 Z2766 117) u125 125),Z7803,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3873⟩,⟨⟨Z644,(R Z5700 u100 100),Z644,Z644⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z7195,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4940 u26 26) u90 90) u100 100)⟩,⟨⟨(R u84 Z891 84),(R Z6746 u116 116),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z7391,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,Z3384,Z5234⟩,⟨⟨Z1127,Z6885,Z1127,Z1127⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7594 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3665,(R (R Z5392 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5420 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1226 84),Z6908,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2582 u54 54),Z7653,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3733⟩,⟨⟨(R u7 Z344 7),(R Z5596 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1640,Z7061,Z1640,Z1640⟩,Z2850,(R (R Z4191 u26 26) u90 90)⟩,⟨⟨Z695,Z5866,Z695,Z695⟩,⟨(R u117 Z1905 117),(R (R Z7255 u28 28) u116 116),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R Z3092 u44 44) u64 64),Z4988⟩,⟨⟨(R u84 Z1007 84),Z6785,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u108 Z2164 108),(R Z7450 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3471,(R (R Z5327 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5452 u91 91) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1447,(R Z6936 u28 28),Z1447,Z1447⟩,⟨Z2657,(R (R Z7739 u28 28) u116 116),Z2657,Z2657⟩,Z3776⟩,⟨⟨(R Z465 u26 26),(R Z5655 u100 100),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u65 Z1698 65),Z7107,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2914,(R (R Z4291 u26 26) u90 90)⟩,⟨⟨Z758,Z6329,Z758,Z758⟩,⟨Z1963,(R Z7297 u28 28),Z1963,Z1963⟩,Z3255,Z5034⟩,⟨⟨(R u117 Z1067 117),(R Z6837 u116 116),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2295,Z7489,Z2295,Z2295⟩,Z3546,(R (R Z5349 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R Z5502 u91 91),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R Z1496 u125 125),Z6979,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2680,Z7771,Z2680,Z2680⟩,Z3833⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),(R Z5684 u100 100),(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨Z1757,Z7155,Z1757,Z1757⟩,(R u121 Z2951 121),Z4467⟩,⟨⟨(R u65 Z843 65),Z6719,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1997 7),Z7350,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3341,(R (R Z5200 u26 26) u90 90)⟩,⟨⟨Z1112,Z6860,Z1112,Z1112⟩,⟨(R u43 Z2418 43),(R Z7537 u116 116),(R u43 Z2418 43),(R u43 Z2418 43)⟩,Z3616,(R (R Z5370 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5530 u100 100),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u79 Z1582 79),(R Z7020 u116 116),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7815 u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3877⟩,⟨⟨Z654,Z5725,Z654,Z654⟩,⟨Z1819,Z7204,Z1819,Z1819⟩,Z3018,(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R u84 Z903 84),Z6755,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2083,(R Z7409 u116 116),Z2083,Z2083⟩,Z3390,(R Z5256 u100 100)⟩,⟨⟨(R u7 Z1137 7),Z6889,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2498 108),Z7598,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3675,(R (R Z5397 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5429 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1250 57),(R Z6915 u116 116),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2610 u116 116),(R Z7688 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3741⟩,⟨⟨(R u65 Z415 65),Z5616,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1649,(R Z7072 u28 28),Z1649,Z1649⟩,(R u117 Z2862 117),Z4227⟩,⟨⟨(R Z703 u110 110),Z6057,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1928,Z7262,Z1928,Z1928⟩,(R u108 Z3107 108),(R Z4994 u100 100)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z6791 u116 116),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u43 Z2200 43),Z7458,(R u43 Z2200 43),(R u43 Z2200 43)⟩,Z3500,(R (R Z5333 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5459 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6944 u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2662 u116 116),(R (R Z7746 u28 28) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3784⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5660 u100 100),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1704 65),(R Z7126 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2928 u128 128),(R (R Z4311 u26 26) u90 90)⟩,⟨⟨(R u12 Z777 12),Z6577,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1974 u110 110),(R Z7305 u116 116),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R (R Z3259 u125 125) u128 128),Z5040⟩,⟨⟨Z1079,(R Z6842 u28 28),Z1079,Z1079⟩,⟨(R (R Z2320 u46 46) u61 61),Z7504,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3575,(R (R (R Z5353 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5510,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u126 Z1530 126),(R Z6990 u116 116),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u117 Z2746 117),Z7779,(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3854⟩,⟨⟨(R Z620 u15 15),(R Z5690 u100 100),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1761 u100 100),(R Z7165 u116 116),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u121 Z2956 121),Z4671⟩,⟨⟨(R u65 Z851 65),Z6732,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2044,Z7364,Z2044,Z2044⟩,Z3359,(R (R Z5206 u26 26) u90 90)⟩,⟨⟨Z1116,Z6866,Z1116,Z1116⟩,⟨(R u79 Z2437 79),(R Z7559 u116 116),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3620,(R (R Z5375 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z310 7),Z5550,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1601 u87 87) u91 91),(R Z7034 u116 116),(R (R Z1601 u87 87) u91 91),(R (R Z1601 u87 87) u91 91)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7822,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3881⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5750,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1825,Z7220,Z1825,Z1825⟩,(R u57 Z3022 57),(R (R Z4950 u26 26) u90 90)⟩,⟨⟨Z917,Z6759,Z917,Z917⟩,⟨(R u121 Z2115 121),Z7425,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3437,(R (R (R Z5313 u26 26) u90 90) u91 91)⟩,⟨⟨(R u7 Z1146 7),Z6893,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2535 121),Z7624,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3691,(R (R Z5402 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5409 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1197,(R Z6899 u116 116),Z1197,Z1197⟩,⟨(R u121 Z2547 121),(R Z7633 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3713⟩,⟨⟨(R u7 Z337 7),Z5586,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z7044,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u126 Z2816 126),Z7831,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3886⟩,⟨⟨Z680,Z5835,Z680,Z680⟩,⟨Z1837,Z7243,Z1837,Z1837⟩,(R u57 Z3033 57),(R Z4956 u91 91)⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R Z6769 u28 28),(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨(R Z2131 u107 107),Z7441,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3449,(R (R (R Z5319 u26 26) u90 90) u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5438 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1358,Z6923,Z1358,Z1358⟩,⟨Z2620,Z7709,Z2620,Z2620⟩,Z3759⟩,⟨⟨(R u65 Z428 65),Z5636,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1659,Z7083,Z1659,Z1659⟩,Z2888,(R (R (R Z4265 u26 26) u90 90) u100 100)⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z6181,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7275,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z5000 u100 100)⟩,⟨⟨Z1023,(R Z6808 u28 28),Z1023,Z1023⟩,⟨(R (R u43 Z2214 43) u44 44),Z7469,(R (R u43 Z2214 43) u44 44),(R (R u43 Z2214 43) u44 44)⟩,Z3519,(R (R (R Z5340 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5483 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1476,(R Z6961 u28 28),Z1476,Z1476⟩,⟨Z2668,(R Z7754 u28 28),Z2668,Z2668⟩,Z3825⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R Z5667 u100 100),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨Z1726,(R Z7134 u28 28),Z1726,Z1726⟩,(R u57 Z2939 57),Z4371⟩,⟨⟨Z800,Z6677,Z800,Z800⟩,⟨(R u7 Z1986 7),Z7336,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3326,Z5054⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z6849,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7514,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3593,(R (R (R Z5360 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨Z270,(R Z5521 u100 100),Z270,Z270⟩,⟨(R u126 Z1546 126),Z7003,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u117 Z2758 117),(R Z7794 u116 116),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3863⟩,⟨⟨Z635,(R Z5696 u100 100),Z635,Z635⟩,⟨(R u43 Z1773 43),(R Z7192 u28 28),(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R (R u121 Z2964 121) u125 125),(R (R (R Z4937 u26 26) u90 90) u91 91)⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z6742,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2055,(R Z7386 u116 116),Z2055,Z2055⟩,Z3378,(R Z5221 u91 91)⟩,⟨⟨Z1124,(R Z6876 u116 116),Z1124,Z1124⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7590 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3656,(R (R Z5381 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5416 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1219 84),Z6905,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2560,(R Z7647 u28 28),Z2560,Z2560⟩,Z3719⟩,⟨⟨(R u7 Z341 7),(R Z5591 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1634,Z7056,Z1634,Z1634⟩,⟨Z2842,(R Z7846 u116 116),Z2842,Z2842⟩,Z4079⟩,⟨⟨Z689,Z5855,Z689,Z689⟩,⟨Z1893,(R Z7250 u28 28),Z1893,Z1893⟩,(R u121 Z3055 121),(R Z4979 u100 100)⟩,⟨⟨(R u84 Z1001 84),(R Z6777 u116 116),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7446 u28 28),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3458,(R (R (R Z5324 u26 26) u90 90) u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5448 u91 91) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1366 u28 28),Z6929,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2634,(R Z7734 u28 28),Z2634,Z2634⟩,Z3763⟩,⟨⟨(R u12 Z444 12),Z5646,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u65 Z1692 65),(R Z7093 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2904 u54 54) u64 64),(R (R Z4283 u26 26) u90 90)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z6245,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1954,(R Z7285 u116 116),Z1954,Z1954⟩,(R (R Z3233 u61 61) u64 64),Z5007⟩,⟨⟨Z1054,Z6818,Z1054,Z1054⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z7480,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,Z3528,(R (R Z5345 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z5496 u91 91),Z141,Z141⟩,⟨Z1485,Z6970,Z1485,Z1485⟩,⟨Z2674,(R (R Z7766 u28 28) u116 116),Z2674,Z2674⟩,Z3829⟩,⟨⟨(R u12 Z551 12),(R Z5680 u100 100),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1746,Z7147,Z1746,Z1746⟩,(R u57 Z2947 57),Z4439⟩,⟨⟨(R u1 Z817 1),Z6715,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1993 7),(R Z7341 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3335,(R (R (R Z5196 u26 26) u90 90) u100 100)⟩,⟨⟨Z1107,Z6856,Z1107,Z1107⟩,⟨Z2404,(R Z7526 u28 28),Z2404,Z2404⟩,Z3613,(R (R Z5366 u26 26) u90 90)⟩⟩,⟨⟨⟨Z293,(R Z5526 u100 100),Z293,Z293⟩,⟨Z1557,Z7016,Z1557,Z1557⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7806 u116 116),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3874⟩,⟨⟨(R Z650 u69 69),(R Z5701 u100 100),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),Z7197,(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4941 u26 26) u90 90)⟩,⟨⟨(R u84 Z894 84),Z6748,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z7396,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,Z3385,Z5240⟩,⟨⟨Z1128,Z6886,Z1128,Z1128⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z7595 u28 28) u116 116),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3670,(R (R Z5394 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5421 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1232 u72 72) u87 87),Z6910,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R Z2585 u54 54),Z7657,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3735⟩,⟨⟨Z387,(R Z5597 u100 100),Z387,Z387⟩,⟨Z1643,Z7063,Z1643,Z1643⟩,(R u117 Z2852 117),Z4199⟩,⟨⟨(R Z700 u110 110),Z5872,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u117 Z1914 117),Z7257,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R Z3093 u28 28) u64 64),Z4990⟩,⟨⟨(R u84 Z1008 84),Z6786,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u108 Z2166 108),(R (R Z7451 u28 28) u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3489,(R (R (R Z5328 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5453 u91 91) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1459,Z6938,Z1459,Z1459⟩,⟨Z2658,(R Z7741 u28 28),Z2658,Z2658⟩,Z3778⟩,⟨⟨Z473,(R Z5656 u100 100),Z473,Z473⟩,⟨(R u65 Z1700 65),(R Z7116 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2920,(R (R Z4295 u26 26) u90 90)⟩,⟨⟨(R u12 Z770 12),(R Z6409 u28 28),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1966,Z7298,Z1966,Z1966⟩,Z3256,Z5036⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z6839 u28 28),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2310,(R Z7491 u28 28),Z2310,Z2310⟩,Z3547,(R (R Z5350 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5506 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1497 u125 125),(R Z6980 u116 116),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2683,Z7773,Z2683,Z2683⟩,Z3835⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R Z5685 u100 100),(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z1758,(R Z7156 u116 116),Z1758,Z1758⟩,(R u121 Z2952 121),(R Z4491 u100 100)⟩,⟨⟨(R u65 Z845 65),Z6720,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2030,(R Z7353 u28 28),Z2030,Z2030⟩,Z3351,(R (R Z5201 u26 26) u90 90)⟩,⟨⟨Z1113,(R Z6861 u116 116),Z1113,Z1113⟩,⟨(R Z2425 u15 15),(R Z7544 u116 116),(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3617,(R (R Z5371 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5531 u100 100),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1583,Z7021,Z1583,Z1583⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7818,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z3878⟩,⟨⟨Z657,Z5729,Z657,Z657⟩,⟨Z1821,Z7210,Z1821,Z1821⟩,(R u57 Z3019 57),(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R u84 Z906 84),Z6756,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7413 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3415,Z5291⟩,⟨⟨(R u7 Z1139 7),Z6890,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7603 u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3677,(R (R Z5398 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5431 u91 91) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1279 121),Z6919,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2611,(R Z7692 u28 28),Z2611,Z2611⟩,Z3750⟩,⟨⟨(R u65 Z418 65),Z5630,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1654 u128 128),Z7074,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R (R Z2876 u87 87) u103 103),Z4251⟩,⟨⟨(R Z704 u110 110),(R Z6061 u28 28),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1931,(R Z7263 u116 116),Z1931,Z1931⟩,(R (R Z3119 u116 116) u128 128),(R Z4995 u100 100)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z6794,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u43 Z2207 43),(R Z7459 u116 116),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3501,(R (R Z5334 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5462 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6949 u28 28),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2663 u116 116),(R Z7749 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3787⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5661 u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1712,(R Z7128 u28 28),Z1712,Z1712⟩,(R (R Z2929 u116 116) u128 128),(R Z4315 u91 91)⟩,⟨⟨(R Z782 u15 15),(R Z6622 u116 116),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R Z1975 u110 110),(R Z7322 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R (R Z3260 u125 125) u128 128),Z5041⟩,⟨⟨Z1082,(R Z6843 u28 28),Z1082,Z1082⟩,⟨Z2332,Z7507,Z2332,Z2332⟩,Z3578,(R (R (R Z5355 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨Z247,Z5511,Z247,Z247⟩,⟨(R u126 Z1535 126),(R Z6992 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u117 Z2748 117),(R Z7780 u116 116),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3858⟩,⟨⟨(R Z621 u15 15),(R Z5691 u100 100),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R Z1762 u100 100),(R Z7170 u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z2957 121),Z4727⟩,⟨⟨(R u65 Z853 65),Z6733,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2047,Z7372,Z2047,Z2047⟩,Z3372,(R (R Z5207 u26 26) u90 90)⟩,⟨⟨Z1118,(R Z6867 u116 116),Z1118,Z1118⟩,⟨(R u79 Z2443 79),(R Z7568 u28 28),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3635,(R (R Z5376 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5575,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1606,(R Z7036 u116 116),Z1606,Z1606⟩,⟨(R u126 Z2809 126),Z7824,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3882⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5776,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1828,Z7222,Z1828,Z1828⟩,(R u57 Z3029 57),(R (R Z4951 u26 26) u90 90)⟩,⟨⟨(R Z938 u20 20),Z6761,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u121 Z2117 121),Z7427,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3439,(R (R (R Z5314 u26 26) u90 90) u91 91)⟩,⟨⟨(R u7 Z1148 7),Z6894,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7625 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3696,(R (R Z5403 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5410 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1203 u20 20),Z6900,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2548 121),Z7635,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3715⟩,⟨⟨(R u7 Z338 7),(R Z5587 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z7046,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2818 126),Z7834,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4059 u26 26) u90 90)⟩,⟨⟨Z683,Z5850,Z683,Z683⟩,⟨(R Z1839 u44 44),(R Z7246 u116 116),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u57 (R u43 Z3034 43) 57),(R Z4965 u91 91)⟩,⟨⟨(R u84 Z997 84),Z6771,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2136,(R Z7442 u116 116),Z2136,Z2136⟩,Z3451,(R (R (R Z5320 u26 26) u90 90) u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5441 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1362 u28 28),Z6924,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2623,Z7724,Z2623,Z2623⟩,Z3760⟩,⟨⟨(R u65 Z431 65),Z5637,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1663 1),Z7084,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2899 u54 54) u64 64),(R (R (R Z4267 u26 26) u90 90) u100 100)⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z6205,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7276 u116 116),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3211,(R Z5001 u100 100)⟩,⟨⟨Z1044,Z6811,Z1044,Z1044⟩,⟨(R u108 Z2280 108),Z7471,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3521,(R (R Z5341 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5486 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1478,Z6964,Z1478,Z1478⟩,⟨Z2669,(R Z7760 u28 28),Z2669,Z2669⟩,Z3826⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R Z5669 u100 100),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨Z1729,(R (R Z7135 u28 28) u116 116),Z1729,Z1729⟩,(R u57 Z2941 57),Z4411⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z6701 u116 116),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u7 Z1987 7),Z7337,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3328,Z5056⟩,⟨⟨Z1103,Z6851,Z1103,Z1103⟩,⟨(R (R Z2346 u110 110) u125 125),Z7517,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3594,(R (R (R Z5361 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨Z290,(R Z5522 u100 100),Z290,Z290⟩,⟨(R Z1547 u90 90),Z7006,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u117 Z2761 117),Z7798,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3866⟩,⟨⟨(R u79 Z638 79),(R Z5697 u100 100),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1788,Z7193,Z1788,Z1788⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4938 u26 26) u90 90)⟩,⟨⟨(R Z887 u20 20),Z6743,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2070,Z7389,Z2070,Z2070⟩,Z3380,Z5222⟩,⟨⟨Z1125,(R Z6881 u116 116),Z1125,Z1125⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7591 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3658,(R (R Z5390 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5417 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1221 84),Z6906,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2576,(R (R Z7650 u28 28) u116 116),Z2576,Z2576⟩,Z3721⟩,⟨⟨(R u7 Z342 7),(R Z5592 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1637,(R Z7058 u28 28),Z1637,Z1637⟩,⟨Z2843,(R Z7848 u116 116),Z2843,Z2843⟩,Z4099⟩,⟨⟨Z690,Z5860,Z690,Z690⟩,⟨(R Z1894 u53 53),(R Z7252 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R (R Z3069 u91 91) u107 107),Z4985⟩,⟨⟨(R u84 Z1002 84),Z6782,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z2161 u46 46),(R Z7447 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3469,(R (R (R Z5325 u26 26) u90 90) u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5449 u91 91) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1438 84),(R Z6930 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2635,(R Z7736 u28 28),Z2635,Z2635⟩,Z3764⟩,⟨⟨(R u12 Z453 12),Z5652,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u65 Z1694 65),(R Z7097 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2907,(R (R Z4285 u26 26) u90 90)⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z6273,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1957,(R Z7290 u116 116),Z1957,Z1957⟩,(R (R Z3234 u61 61) u64 64),Z5009⟩,⟨⟨(R u117 Z1056 117),Z6822,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R Z7481 u116 116),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108)⟩,Z3531,(R (R Z5346 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z5498 u91 91),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1490,(R Z6972 u28 28),Z1490,Z1490⟩,⟨Z2677,(R (R Z7768 u28 28) u116 116),Z2677,Z2677⟩,Z3830⟩,⟨⟨(R u12 Z557 12),(R Z5681 u100 100),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1755,Z7152,Z1755,Z1755⟩,(R (R u57 Z2948 57) u61 61),Z4443⟩,⟨⟨(R u1 Z823 1),Z6716,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1995 7),Z7342,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3337,(R (R Z5197 u26 26) u90 90)⟩,⟨⟨Z1108,Z6857,Z1108,Z1108⟩,⟨(R u43 Z2407 43),(R (R Z7529 u28 28) u116 116),(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3614,(R (R Z5367 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5527 u100 100),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1560,Z7017,Z1560,Z1560⟩,⟨(R (R u117 Z2769 117) u125 125),Z7809,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3875⟩,⟨⟨Z652,(R Z5705 u100 100),Z652,Z652⟩,⟨(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),(R Z7200 u116 116),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4942 u26 26) u90 90)⟩,⟨⟨Z897,Z6753,Z897,Z897⟩,⟨(R (R Z2080 u72 72) u103 103),Z7399,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z3386,Z5246⟩,⟨⟨(R u7 Z1132 7),Z6887,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2485 108),(R Z7596 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3671,(R (R Z5395 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5425 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1235,Z6912,Z1235,Z1235⟩,⟨(R Z2607 u116 116),(R Z7658 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3737⟩,⟨⟨(R u1 Z392 1),Z5607,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1644,(R Z7066 u116 116),Z1644,Z1644⟩,(R u117 Z2853 117),Z4211⟩,⟨⟨(R Z701 u110 110),Z6033,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1919 u69 69) u103 103),Z7258,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4991 u100 100)⟩,⟨⟨(R u84 Z1010 84),Z6788,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u108 Z2177 108),Z7454,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3491,(R (R Z5330 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5456 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1461,Z6939,Z1461,Z1461⟩,⟨(R Z2660 u116 116),(R Z7743 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3780⟩,⟨⟨Z484,(R Z5657 u100 100),Z484,Z484⟩,⟨(R u65 Z1701 65),(R Z7118 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2925 u116 116) u128 128),(R (R Z4303 u26 26) u90 90)⟩,⟨⟨(R u12 Z771 12),(R Z6410 u28 28),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1969,Z7299,Z1969,Z1969⟩,Z3257,Z5037⟩,⟨⟨Z1076,(R Z6840 u28 28),Z1076,Z1076⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7502 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3572,(R (R Z5351 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5508 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1498 u125 125),(R Z6982 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2688 u20 20),(R Z7774 u116 116),(R Z2688 u20 20),(R Z2688 u20 20)⟩,Z3837⟩,⟨⟨Z599,(R Z5686 u100 100),Z599,Z599⟩,⟨(R Z1759 u100 100),(R Z7161 u116 116),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u121 Z2953 121),Z4651⟩,⟨⟨(R u65 Z847 65),Z6728,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2041,(R Z7357 u28 28),Z2041,Z2041⟩,Z3352,(R (R Z5202 u26 26) u90 90)⟩,⟨⟨Z1114,Z6863,Z1114,Z1114⟩,⟨Z2430,(R Z7550 u116 116),Z2430,Z2430⟩,Z3618,(R (R Z5372 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5534,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u79 Z1589 79),(R Z7025 u116 116),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7820,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z3879⟩,⟨⟨Z663,Z5736,Z663,Z663⟩,⟨Z1822,(R Z7213 u116 116),Z1822,Z1822⟩,(R u57 Z3020 57),(R (R Z4947 u26 26) u90 90)⟩,⟨⟨Z909,Z6757,Z909,Z909⟩,⟨(R u57 Z2089 57),Z7420,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3433,Z5295⟩,⟨⟨(R u7 Z1141 7),(R Z6891 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2507,Z7613,Z2507,Z2507⟩,Z3679,(R (R Z5400 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5432 u91 91),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1280 121),Z6920,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2612 u116 116),(R (R Z7695 u28 28) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3754⟩,⟨⟨(R u65 Z421 65),Z5632,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1655 u128 128),Z7075,(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z2878,(R (R (R Z4255 u26 26) u90 90) u91 91)⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z6081,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1937,Z7267,Z1937,Z1937⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z4996 u100 100)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z6795,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R u43 Z2210 43) u44 44),Z7461,(R (R u43 Z2210 43) u44 44),(R (R u43 Z2210 43) u44 44)⟩,Z3505,(R (R Z5337 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5463 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6950,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2664 u116 116),(R Z7751 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3800⟩,⟨⟨(R Z491 u90 90),(R Z5664 u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1714,(R Z7129 u28 28),Z1714,Z1714⟩,(R (R Z2930 u116 116) u128 128),(R Z4319 u91 91)⟩,⟨⟨(R u79 Z787 79),Z6633,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1976 u110 110),Z7326,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R (R Z3261 u125 125) u128 128),Z5042⟩,⟨⟨Z1088,(R Z6845 u28 28),Z1088,Z1088⟩,⟨Z2336,(R Z7510 u116 116),Z2336,Z2336⟩,Z3579,(R (R (R Z5356 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨Z267,Z5515,Z267,Z267⟩,⟨(R u126 Z1536 126),(R Z6996 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u117 Z2749 117),Z7788,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3859⟩,⟨⟨(R u79 Z628 79),(R Z5692 u100 100),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R Z1764 u100 100),Z7181,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u121 Z2961 121),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R u65 Z854 65),Z6737,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2052,(R Z7375 u116 116),Z2052,Z2052⟩,Z3373,(R Z5208 u91 91)⟩,⟨⟨Z1119,Z6869,Z1119,Z1119⟩,⟨(R (R Z2448 u103 103) u107 107),(R Z7578 u28 28),(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,Z3642,(R (R Z5377 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),Z5576,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1614,Z7038,Z1614,Z1614⟩,⟨(R u126 Z2812 126),(R Z7825 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3883⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5820,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1830,Z7227,Z1830,Z1830⟩,(R u57 (R u43 Z3030 43) 57),(R Z4952 u91 91)⟩,⟨⟨(R Z940 u20 20),(R Z6762 u116 116),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 Z2119 121),Z7431,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3443,(R (R (R (R Z5315 u26 26) u90 90) u91 91) u100 100)⟩,⟨⟨(R u7 Z1149 7),Z6895,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2541 121),Z7626,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3707,(R (R Z5405 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21707 ok21707)
