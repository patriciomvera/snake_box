import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s38149 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981883680853491723) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 8043645206227906461748) (lf 12013854883) (lf 12013854883)) (node (lf 7047094343) (lf 8191264170624869285896) (lf 7047094343) (lf 7047094343)) (node (lf 7584161893) (lf 8191264183819008819232) (lf 7584161893) (lf 7584161893))) (node (node (lf 81000834017453136398098442) (lf 864776894657298456) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1433647) (lf 9371981919621785370682) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 7969786150348663422988) (lf 6375989319) (lf 6375989319)) (node (lf 62129454063665) (lf 792726999885283370) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013723795) (lf 1080983764853276696) (lf 12013723795) (lf 12013723795)) (node (lf 3557064724) (lf 8855419056655101018196) (lf 3557064724) (lf 3557064724)) (node (lf 14967054535) (lf 7674728321559367811092) (lf 14967054535) (lf 14967054535)) (node (lf 3195139) (lf 7674755366246876266558) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 8855419025868775440412) (lf 1286173) (lf 1286173)) (node (lf 4362584112) (lf 666607518621007880) (lf 4362584112) (lf 4362584112)) (node (lf 140202699612319) (lf 909811792090529818) (lf 140202699612319) (lf 140202699612319)) (lf 3211591))) (node (node (node (lf 1597575) (lf 1035933476472012864) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 8412670159695316156468) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 50033081294923) (lf 828743704692031500) (lf 50033081294923) (lf 50033081294923)) (node (lf 130857656139978) (lf 111063023042596) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 385035) (lf 1053936877918584856) (lf 385035) (lf 385035)) (node (lf 12819226795) (lf 9150539929242110165056) (lf 12819226795) (lf 12819226795)) (node (lf 62127843434573) (lf 7969903243938975268876) (lf 62127843434573) (lf 62127843434573)) (node (lf 679987) (lf 909828291610361904) (lf 679987) (lf 679987))) (node (node (lf 83418980840616371454885892) (lf 1144050653250650136) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16711622837) (lf 9372026969911710318676) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568620961942) (lf 8781650059574266019860) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3162383) (lf 909834883848290372) (lf 3162383) (lf 3162383))) (node (node (lf 10805813389) (lf 9372062967922403770396) (lf 10805813389) (lf 10805813389)) (node (lf 3615931174303144902723) (lf 828750301493461000) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 6913024067) (lf 7674737332057157451802) (lf 6913024067) (lf 6913024067)) (lf 3285391))) (node (node (node (lf 9463472261) (lf 1026937269984591883) (lf 9463472261) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 9371972909123995729972) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053955576194228418) (lf 6272586616372495335436) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 69826438291503) (lf 1071967769371164708) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2214731789) (lf 981886979388424216) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849709) (lf 9150639008433912496192) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 7969687075554907602964) (lf 1728595) (lf 1728595)) (node (lf 17114800375) (lf 936845486496284720) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143619768341) (lf 8855247889082935050268) (lf 18143619768341) (lf 18143619768341)) (node (lf 104466155454618) (lf 9371981942711529554020) (lf 104466155454618) (lf 104466155454618)) (node (lf 52232909840411) (lf 936849887629803542) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 8781650087062056714310) (lf 3195163) (lf 3195163))) (node (node (lf 12819112095) (lf 8855301941074556616748) (lf 12819112095) (lf 12819112095)) (node (lf 6778626117) (lf 7305676339897124077576) (lf 6778626117) (lf 6778626117)) (node (lf 57181383196708) (lf 7453250305681208459296) (lf 57181383196708) (lf 57181383196708)) (lf 116553869885451))) (node (node (node (lf 1122313) (lf 1144034160575987719) (lf 1122313) (lf 1122313)) (node (lf 1053944579064422562) (lf 7822338323837052616762) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13758980293) (lf 7674566187574735667212) (lf 13758980293) (lf 13758980293)) (node (lf 131407411994831) (lf 7453376409769309945894) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 11879587985) (lf 954875276826345496) (lf 11879587985) (lf 11879587985)) (node (lf 434227) (lf 8486529206778466173004) (lf 434227) (lf 434227)) (node (lf 48933972254741) (lf 6494019607249497178132) (lf 48933972254741) (lf 48933972254741)) (node (lf 16711876792) (lf 111063023288394) (lf 16711876792) (lf 16711876792))) (node (node (lf 50031738740763) (lf 8412634117704157593628) (lf 50031738740763) (lf 50031738740763)) (node (lf 96114251527134608856825886) (lf 9372063014101892137072) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1794261) (lf 8191264178321450680342) (lf 1794261) (lf 1794261)) (lf 3260711)) (node (node (lf 4362346521) (lf 9150566939844758159404) (lf 4362346521) (lf 4362346521)) (node (lf 1026937276964839556) (lf 855758702970912776) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 135805726941351) (lf 7674701306558673305632) (lf 135805726941351) (lf 135805726941351)) (lf 837755296490422283)))) (node (node (node (node (lf 155659) (lf 1116991671687872523) (lf 155659) (lf 155659)) (node (lf 1017911383730471075) (lf 8855301945472603127860) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 7047012361) (lf 8191291192222633558024) (lf 7047012361) (lf 7047012361)) (node (lf 1925227) (lf 8191291205416773091360) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049477) (lf 1035913683047514136) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449485359) (lf 7822338327135587500096) (lf 7449485359) (lf 7449485359)) (node (lf 14027448519) (lf 936849886958714892) (lf 14027448519) (lf 14027448519)) (node (lf 62129386946608) (lf 7453340383171314171946) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 7748434236364146507923) (lf 1053967664244621336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148162708) (lf 8634103163766457532500) (lf 12148162708) (lf 12148162708)) (node (lf 14564253847) (lf 7453376399873705295892) (lf 14564253847) (lf 14564253847)) (node (lf 3293443) (lf 7969930293024530235454) (lf 3293443) (lf 3293443))) (node (node (lf 18143888187405) (lf 8634103132980131954716) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389105) (lf 7305586267904576503816) (lf 106115691389105) (lf 106115691389105)) (node (lf 6376071249) (lf 7453277323980437848090) (lf 6376071249) (lf 6376071249)) (lf 3342663))) (node (node (node (lf 873787397950718084) (lf 954875280248963148) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12416589991) (lf 9150539922645040398388) (lf 12416589991) (lf 12416589991)) (node (lf 58829979607107) (lf 7453151215494289850380) (lf 58829979607107) (lf 58829979607107)) (node (lf 1957999) (lf 1071961172301299748) (lf 1957999) (lf 1957999))) (node (node (lf 1302673) (lf 918833285130780696) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 8634058116775067467840) (lf 16040583343) (lf 16040583343)) (node (lf 7583965261) (lf 936825695286984716) (lf 7583965261) (lf 7583965261)) (node (lf 2023603) (lf 7453367408067613327408) (lf 2023603) (lf 2023603))) (node (node (lf 117110136348821) (lf 7822194192156302082076) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576115739) (lf 8855464095949909688410) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120901717) (lf 7305631311597431685142) (lf 8120901717) (lf 8120901717)) (node (lf 3293455) (lf 972885278631592004) (lf 3293455) (lf 3293455))) (node (node (lf 2214846491) (lf 8043591158634331406380) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 7453205256490795139080) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 909811794104107034) (lf 15369789603) (lf 15369789603)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 1053958870097805396) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 8855491096656953032756) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 7305604284502109274124) (lf 1679437) (lf 1679437)) (node (lf 110621361578709332299202606) (lf 7453277330577507614758) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3288473609) (lf 1080966172666970136) (lf 3288473609) (lf 3288473609)) (node (lf 12953460909) (lf 9372062987713613070400) (lf 12953460909) (lf 12953460909)) (node (lf 6107586627) (lf 7231844334202947633172) (lf 6107586627) (lf 6107586627)) (node (lf 2089207) (lf 1071961177267748926) (lf 2089207) (lf 2089207))) (node (node (lf 48930482233367) (lf 8633913981795782049820) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564735) (lf 9150666049822886068324) (lf 1564735) (lf 1564735)) (node (lf 51683154018330) (lf 7674701301061115166742) (lf 51683154018330) (lf 51683154018330)) (node (lf 3326235) (lf 8191327257303536304202) (lf 3326235) (lf 3326235))) (node (node (lf 14966579355) (lf 8043699245025388494892) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021381) (lf 7305703361494888349704) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369781444) (lf 7453277327278972731424) (lf 15369781444) (lf 15369781444)) (lf 126452897726488))) (node (node (node (lf 79174032212100) (lf 1117018060974129252) (lf 79174032212100) (lf 79174032212100)) (node (lf 24741897609229) (lf 9150539925943575281722) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 909804095509135372) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773452495) (lf 7674755353052736733222) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1204243) (lf 1080976068271767576) (lf 1204243) (lf 1204243)) (node (lf 483379) (lf 9371972922318135263308) (lf 483379) (lf 483379)) (node (lf 46734747664404) (lf 7453277320681902964756) (lf 46734747664404) (lf 46734747664404)) (node (lf 69826908110910) (lf 114361558171728) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 85232590957989897410068490) (lf 9150503880653881835548) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200686117039) (lf 7231754255613330292744) (lf 140200686117039) (lf 140200686117039)) (node (lf 1745053) (lf 8191291199919214952470) (lf 1745053) (lf 1745053)) (lf 3195179)) (node (node (lf 106113677893777) (lf 8855473077860397006892) (lf 106113677893777) (lf 106113677893777)) (node (lf 6912860231) (lf 7969876220142187741192) (lf 6912860231) (lf 6912860231)) (node (lf 1108016365720846502) (lf 7305793446681575456800) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 981870486713761803)))) (node (node (node (node (lf 548899) (lf 1116994970222804999) (lf 548899) (lf 548899)) (node (lf 55528894275589) (lf 8043699249423435006004) (lf 55528894275589) (lf 55528894275589)) (node (lf 7047159877) (lf 1071931485487693832) (lf 7047159877) (lf 7047159877)) (node (lf 60480320978986) (lf 1071944679627227168) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 918820095555379332) (lf 1144000075715018776) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4228243495) (lf 8855355995265201438784) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 7305793435686459179020) (lf 14966972619) (lf 14966972619)) (node (lf 132507124760752) (lf 7453376411968333201450) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 46732801122323) (lf 1080990361923141656) (lf 46732801122323) (lf 46732801122323)) (node (lf 3422871575) (lf 8634112170965712289876) (lf 3422871575) (lf 3422871575)) (node (lf 16577716423) (lf 7969903248337021779988) (lf 16577716423) (lf 16577716423)) (node (lf 3227913) (lf 972881980096708670) (lf 3227913) (lf 3227913))) (node (node (lf 17594132365324) (lf 8634112140179386712092) (lf 17594132365324) (lf 17594132365324)) (node (lf 106115624272048) (lf 675614717875765256) (lf 106115624272048) (lf 106115624272048)) (node (lf 6308954192) (lf 7674701303260138422298) (lf 6308954192) (lf 6308954192)) (lf 3211615))) (node (node (node (lf 2483101701) (lf 1035940071326973963) (lf 2483101701) (lf 2483101701)) (node (lf 12349472934) (lf 8634058110177997701172) (lf 12349472934) (lf 12349472934)) (node (lf 99740291233317385788735498) (lf 666609717644263436) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856897103) (lf 107759119400996) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1433735) (lf 1035926877187244056) (lf 1433735) (lf 1433735)) (node (lf 62126769446957) (lf 8486529200181396406336) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178595533) (lf 7674521155976508391444) (lf 132505178595533) (lf 132505178595533)) (node (lf 135255098540210) (lf 7453376415266868084784) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 954862087519248530) (lf 9150359765465805717532) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 34088820293658) (lf 8855491117547673960538) (lf 34088820293658) (lf 34088820293658)) (node (lf 991321) (lf 909809593067274262) (lf 991321) (lf 991321)) (node (lf 3227925) (lf 7969903275824812474438) (lf 3227925) (lf 3227925))) (node (node (lf 2080595991) (lf 9150395803058917769260) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 909801896485879816) (lf 14161633475) (lf 14161633475)) (node (lf 15772442819) (lf 891800691847495712) (lf 15772442819) (lf 15772442819)) (lf 85763786211339))) (node (node (node (lf 73735) (lf 1117009264881107028) (lf 73735) (lf 73735)) (node (lf 129204227498147) (lf 9372026952319524274228) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388872717) (lf 8191048000041778364428) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090831) (lf 7453340380972290916390) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5436219409) (lf 954868679756480536) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607917) (lf 8634031101774372962380) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794259) (lf 7969714097152671875092) (lf 1794259) (lf 1794259)) (node (lf 8121139304) (lf 972885284000301124) (lf 8121139304) (lf 8121139304))) (node (node (lf 48929945329673) (lf 8043645193033766928412) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592287) (lf 9150639029324633423974) (lf 4362592287) (lf 4362592287)) (node (lf 14698569931) (lf 7674728322658879438870) (lf 14698569931) (lf 14698569931)) (node (lf 3277089) (lf 972891875701358672) (lf 3277089) (lf 3277089))) (node (node (lf 8191210140627843104918) (lf 8043735273822407524396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289221) (lf 909828288926007304) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616103) (lf 909828290536620064) (lf 61029942616103) (lf 61029942616103)) (lf 131950455947288))) (node (node (node (lf 614411) (lf 1144040757645852683) (lf 614411) (lf 614411)) (node (lf 24741830492172) (lf 9150566947541339553850) (lf 24741830492172) (lf 24741830492172)) (node (lf 1695823) (lf 7453232280287582666764) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 8781559997477323096102) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812127763) (lf 1035944469373550616) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 9150639015030982262860) (lf 12148170915) (lf 12148170915)) (node (lf 14564368581) (lf 909828289731313684) (lf 14564368581) (lf 14564368581)) (node (lf 140204310388927) (lf 7674728344649111994430) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 120409073885339) (lf 8486457122796149047324) (lf 120409073885339) (lf 120409073885339)) (node (lf 864796144299262110) (lf 7969624018563054534664) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6376087631) (lf 828750302701420570) (lf 6376087631) (lf 6376087631)) (lf 3178801)) (node (node (lf 864779649745649808) (lf 9150666019036560490540) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15503777987) (lf 7453376393276635529224) (lf 15503777987) (lf 15503777987)) (node (lf 9076870067985174806694) (lf 8191237162221244547104) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1053928081825431563)))) (node (node (node (node (lf 1335429) (lf 954868683179196480) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 8855355988668131672116) (lf 1368103) (lf 1368103)) (node (lf 5973352457) (lf 666609713080860684) (lf 5973352457) (lf 5973352457)) (node (lf 131407411962059) (lf 93465468026916) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 139275) (lf 918828887084204056) (lf 139275) (lf 139275)) (node (lf 11879702695) (lf 8412670166292385923136) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 7453376395475658784780) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 909820590197129258) (lf 974931) (lf 974931))) (node (node (lf 46732801187861) (lf 1117021358502264856) (lf 46732801187861) (lf 46732801187861)) (node (lf 64875347197990) (lf 8855491114249139077204) (lf 64875347197990) (lf 64875347197990)) (node (lf 1108007568621060294) (lf 7969930269934786052116) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3195149) (lf 7969885260326791331908) (lf 3195149) (lf 3195149))) (node (node (lf 10537361557) (lf 9150638988642703196188) (lf 10537361557) (lf 10537361557)) (node (lf 1597507) (lf 7453178234893030866952) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 7674728324857902694426) (lf 1859683) (lf 1859683)) (lf 3342687))) (node (node (node (lf 4630618117) (lf 1144026464598868044) (lf 4630618117) (lf 4630618117)) (node (lf 12349472904) (lf 8486529193584326639668) (lf 12349472904) (lf 12349472904)) (node (lf 129206509461699) (lf 7231799293808627335180) (lf 129206509461699) (lf 129206509461699)) (node (lf 69826438324327) (lf 936859778536783908) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695919) (lf 1144013269854748696) (lf 1695919) (lf 1695919)) (node (lf 91882494649641645491191824) (lf 9371972915721065496640) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1080978823360118928) (lf 7231817312605183361044) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 991351) (lf 7969903263730184568880) (lf 991351) (lf 991351))) (node (node (lf 1237015) (lf 8043591149838238384156) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 9372063002007264231514) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711885013) (lf 7453277321781414592534) (lf 16711885013) (lf 16711885013)) (node (lf 3227927) (lf 8191291226307494019142) (lf 3227927) (lf 3227927))) (node (node (lf 6375596055) (lf 7527136367765052981292) (lf 6375596055) (lf 6375596055)) (node (lf 5167947843) (lf 7674593206973476683784) (lf 5167947843) (lf 5167947843)) (node (lf 57731139018789) (lf 7453232291282698944544) (lf 57731139018789) (lf 57731139018789)) (lf 105557411430411))) (node (node (node (lf 1122439) (lf 1035947767908483083) (lf 1122439) (lf 1122439)) (node (lf 837765199746654370) (lf 8486367067296275890234) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 43985633050636) (lf 7010483400919983849484) (lf 43985633050636) (lf 43985633050636)) (node (lf 132507192058031) (lf 7305793449980110340134) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14026940557) (lf 1053947873035026456) (lf 14026940557) (lf 14026940557)) (node (lf 16174686353) (lf 8412697194487219961932) (lf 16174686353) (lf 16174686353)) (node (lf 14698569875) (lf 909808493555646484) (lf 14698569875) (lf 14698569875)) (node (lf 16712122584) (lf 108864000032838) (lf 16712122584) (lf 16712122584))) (node (node (lf 1269787) (lf 8855301932278463594524) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 9372063008604333998182) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066907) (lf 7969885235038023893014) (lf 122610245066907) (lf 122610245066907)) (lf 3309861)) (node (node (lf 35736342732825) (lf 9150539918246993887276) (lf 35736342732825) (lf 35736342732825)) (node (lf 954875284410613892) (lf 7305766411889671651336) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407143526599) (lf 101165808025632) (lf 131407143526599) (lf 131407143526599)) (lf 139646432641031))) (node (node (node (lf 42334217805837) (lf 1144050653250650123) (lf 42334217805837) (lf 42334217805837)) (node (lf 11812577450) (lf 9150611983537613340730) (lf 11812577450) (lf 11812577450)) (node (lf 7449747535) (lf 8191120057635816423436) (lf 7449747535) (lf 7449747535)) (node (lf 1974385) (lf 999890383721447462) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 1144030862041055256) (lf 10403094675) (lf 10403094675)) (node (lf 837768498751226002) (lf 9372062994310682837068) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 972894631594852500) (lf 7969849205141493235732) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 140204243140798) (lf 7453376422963449479230) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 981871590655615122) (lf 9371900838335818137628) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1144019871287591070) (lf 7231790284410349322248) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69825364451407) (lf 7453205266386399789082) (lf 69825364451407) (lf 69825364451407)) (lf 3309873)) (node (node (lf 2617548835) (lf 8633913994989921583156) (lf 2617548835) (lf 2617548835)) (node (lf 5973270597) (lf 891787499989942280) (lf 5973270597) (lf 5973270597)) (node (lf 66528037642343) (lf 7969885240535582031904) (lf 66528037642343) (lf 66528037642343)) (lf 954857684640038923))))) (node (node (node (node (node (lf 155653) (lf 1053941277911760948) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 8412580087702768582708) (lf 15235080355) (lf 15235080355)) (node (lf 5436399625) (lf 909801898499457032) (lf 5436399625) (lf 5436399625)) (node (lf 8121032805) (lf 909815092638990368) (lf 8121032805) (lf 8121032805))) (node (node (lf 95117487743109) (lf 954848888546885656) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719403) (lf 9150639005135377612858) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 792710507210866700) (lf 7449731143) (lf 7449731143)) (node (lf 62129789796432) (lf 909828291207708714) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 14161207443) (lf 1117012562409111576) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 9150566961834990714964) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577716441) (lf 7969876226739257507860) (lf 16577716441) (lf 16577716441)) (node (lf 3227907) (lf 7969903271426765963326) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236565) (lf 9150566931048665137180) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362584096) (lf 5903633718300100444168) (lf 4362584096) (lf 4362584096)) (node (lf 17114587343) (lf 7453232287984164061210) (lf 17114587343) (lf 17114587343)) (lf 3227975))) (node (node (node (lf 1335443) (lf 1035933474257109003) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 8486457135990288580660) (lf 15503515811) (lf 15503515811)) (node (lf 58829174317131) (lf 7010429357724455305228) (lf 58829174317131) (lf 58829174317131)) (node (lf 130857656139946) (lf 12348882980) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 647199) (lf 1116987273641295896) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 9371900858127027437632) (lf 16040452267) (lf 16040452267)) (node (lf 663631) (lf 8191264172823892541452) (lf 663631) (lf 663631)) (node (lf 64877763379250) (lf 101166881767472) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 99516339626131) (lf 6641602571436743295004) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711688377) (lf 9372062998708729348180) (lf 16711688377) (lf 16711688377)) (node (lf 1108007568218308758) (lf 7453178242589612261398) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3211535) (lf 7969930296323065118788) (lf 3211535) (lf 3211535))) (node (node (lf 10537312397) (lf 7084360466799689891884) (lf 10537312397) (lf 10537312397)) (node (lf 13356277955) (lf 7010483398720960593928) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 7674755346455666966554) (lf 15504023779) (lf 15504023779)) (lf 3309935))) (node (node (node (lf 10000343173) (lf 1035944471588290644) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 8634112153373526245428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053962173398221003) (lf 828747003226963980) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 110621361578709332567834670) (lf 114356189265956) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 3288473613) (lf 1026922976333217816) (lf 3288473613) (lf 3288473613)) (node (lf 12953460911) (lf 9371999937318829768768) (lf 12953460911) (lf 12953460911)) (node (lf 6107603027) (lf 693635713455046676) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 972874283515314224) (lf 16712130791) (lf 16712130791))) (node (node (lf 13745439023113) (lf 9150395794262824747036) (lf 13745439023113) (lf 13745439023113)) (node (lf 104466155389082) (lf 8855491123045232099428) (lf 104466155389082) (lf 104466155389082)) (node (lf 50033349713947) (lf 972878684648833046) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244315) (lf 7969930299621600002122) (lf 3244315) (lf 3244315))) (node (node (lf 14966595743) (lf 9150449846254446313516) (lf 14966595743) (lf 14966595743)) (node (lf 5167947781) (lf 7453250292487068925960) (lf 5167947781) (lf 5167947781)) (node (lf 15369781444) (lf 7674611234566125731872) (lf 15369781444) (lf 15369781444)) (lf 119855827861528))) (node (node (node (lf 13745036271621) (lf 1144034160575987723) (lf 13745036271621) (lf 13745036271621)) (node (lf 1417261) (lf 9150503897146556252218) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 7969714092754625363980) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411994799) (lf 7674737338654227218470) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14027071633) (lf 981896874993221656) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 8634103159368411021388) (lf 3959857203) (lf 3959857203)) (node (lf 48384216547396) (lf 7453250299084138692628) (lf 48384216547396) (lf 48384216547396)) (node (lf 2089087) (lf 1071967774337515594) (lf 2089087) (lf 2089087))) (node (node (lf 85231410240267290920763402) (lf 8486421093999130017820) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405487) (lf 5460866824533992112136) (lf 106115691405487) (lf 106115691405487)) (node (lf 1794253) (lf 909809595080851478) (lf 1794253) (lf 1794253)) (lf 3309863)) (node (node (lf 4362346513) (lf 8486529189186280128556) (lf 4362346513) (lf 4362346513)) (node (lf 1630279) (lf 7305793433487435923464) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 7969849211738563002400) (lf 131407143297191) (lf 131407143297191)) (lf 864776894657298443)))) (node (node (node (node (lf 286731) (lf 954865381221548043) (lf 286731) (lf 286731)) (node (lf 29140078338083) (lf 9150449850652492824628) (lf 29140078338083) (lf 29140078338083)) (node (lf 5973352517) (lf 936823496263729160) (lf 5973352517) (lf 5973352517)) (node (lf 61030076801099) (lf 936836690403262496) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 112711552835717) (lf 1053928081825431576) (lf 112711552835717) (lf 112711552835717)) (node (lf 3154468903) (lf 8043699256020504772672) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 101164465848332) (lf 14966989007) (lf 14966989007)) (node (lf 132507191877809) (lf 855777394668585002) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220629) (lf 1080989262411497496) (lf 1220629) (lf 1220629)) (node (lf 12349513876) (lf 8855464092651374805076) (lf 12349513876) (lf 12349513876)) (node (lf 16577667223) (lf 7674737328758622568468) (lf 16577667223) (lf 16577667223)) (node (lf 3318163) (lf 8191291221909447508030) (lf 3318163) (lf 3318163))) (node (node (lf 17594132414484) (lf 8855464061865049227292) (lf 17594132414484) (lf 17594132414484)) (node (lf 106115691389089) (lf 7453160220494521352200) (lf 106115691389089) (lf 106115691389089)) (node (lf 6376071201) (lf 909828290133966874) (lf 6376071201) (lf 6376071201)) (lf 3162443))) (node (node (node (lf 1089541) (lf 954875276826345483) (lf 1089541) (lf 1089541)) (node (lf 12416508041) (lf 9371900851529957670964) (lf 12416508041) (lf 12416508041)) (node (lf 99739700883462732043010058) (lf 7674512144379207122956) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929895) (lf 891820483057057828) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433745) (lf 954862082686615576) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 8855419045659984740416) (lf 1450033) (lf 1450033)) (node (lf 7583965261) (lf 972854492306014220) (lf 7583965261) (lf 7583965261)) (node (lf 1859795) (lf 7674728336952530599984) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283269) (lf 8412490002516081475612) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576050203) (lf 9150612001129799385178) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385241) (lf 7453205264187376533526) (lf 5973385241) (lf 5973385241)) (node (lf 3326223) (lf 999906876395864132) (lf 3326223) (lf 3326223))) (node (node (lf 2214846487) (lf 8412526040109193527340) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 7674566185375712411656) (lf 13624729795) (lf 13624729795)) (node (lf 15772475619) (lf 8781559990880253329434) (lf 15772475619) (lf 15772475619)) (lf 3219847))) (node (node (node (lf 13221666949) (lf 1053958868151468043) (lf 13221666949) (lf 13221666949)) (node (lf 102816082665643) (lf 9150639001836842729524) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921925) (lf 7453178237092054122508) (lf 44535388921925) (lf 44535388921925)) (node (lf 110621361574202983892762670) (lf 909828290939273254) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5435957257) (lf 1116994970222805016) (lf 5435957257) (lf 5435957257)) (node (lf 11879686289) (lf 8043735291414593568844) (lf 11879686289) (lf 11879686289)) (node (lf 1745107) (lf 7305631310497920057364) (lf 1745107) (lf 1745107)) (node (lf 2023655) (lf 891820490707484740) (lf 2023655) (lf 2023655))) (node (node (lf 48929945346057) (lf 9150422815860589019164) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362592315) (lf 9372026978707803340900) (lf 4362592315) (lf 4362592315)) (node (lf 50033282596890) (lf 855766399552307222) (lf 50033282596890) (lf 50033282596890)) (node (lf 3178785) (lf 8781623067663315697738) (lf 3178785) (lf 3178785))) (node (node (lf 12819095703) (lf 8633995055385167888428) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311491) (lf 7453277314084833198088) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876164) (lf 855785095008075808) (lf 1876164) (lf 1876164)) (lf 126450682494987))) (node (node (node (lf 106507) (lf 1117018059967332363) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 9371900854828492554298) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432077) (lf 972854491231846412) (lf 14027432077) (lf 14027432077)) (node (lf 140203773452463) (lf 7969903258232626429990) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1543675923) (lf 1117004865827602456) (lf 1543675923) (lf 1543675923)) (node (lf 417827) (lf 8855473095452583051340) (lf 417827) (lf 417827)) (node (lf 48384216432660) (lf 7674638249566820237332) (lf 48384216432660) (lf 48384216432660)) (node (lf 69826907979838) (lf 1071971072872398928) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 102815008792731) (lf 9371864809538799108124) (lf 102815008792731) (lf 102815008792731)) (node (lf 140200686117023) (lf 7305541231908302716936) (lf 140200686117023) (lf 140200686117023)) (node (lf 1679517) (lf 936831192845123606) (lf 1679517) (lf 1679517)) (lf 3244331)) (node (node (lf 864779649745649808) (lf 9150620983040286703660) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 56630151012419) (lf 8191237149027105013768) (lf 56630151012419) (lf 56630151012419)) (node (lf 1071983720075411622) (lf 7453367399271520305184) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1026906483658555403)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116994970222805003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 8412634130898297126964) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5973254153) (lf 5534689831825006821388) (lf 5973254153) (lf 5973254153)) (node (lf 60480320782378) (lf 909818389160312868) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 918828891648401540) (lf 810742494416699416) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449468967) (lf 9150503900445091135552) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 7453367388276404027404) (lf 16040714443) (lf 16040714443)) (node (lf 132507124760752) (lf 7674755355251759988778) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 29139004497941) (lf 1117019159478976536) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228177943) (lf 8855473099850629562452) (lf 4228177943) (lf 4228177943)) (node (lf 14966907031) (lf 8191264177221939052564) (lf 14966907031) (lf 14966907031)) (node (lf 3260681) (lf 8781623061066245931070) (lf 3260681) (lf 3260681))) (node (node (lf 88521223397525) (lf 8855473069064303984668) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115624272032) (lf 5903651732698609958920) (lf 106115624272032) (lf 106115624272032)) (node (lf 6308954144) (lf 855768598575562778) (lf 6308954144) (lf 6308954144)) (lf 3244383))) (node (node (node (lf 4630585349) (lf 1053954470104891403) (lf 4630585349) (lf 4630585349)) (node (lf 11812520072) (lf 8855419039062914973748) (lf 11812520072) (lf 11812520072)) (node (lf 129206509478091) (lf 8781316788803793485836) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856897071) (lf 909835981346619428) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695879) (lf 1053941275965161496) (lf 1695879) (lf 1695879)) (node (lf 62126769446929) (lf 8634103152771341254720) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178579089) (lf 675621314945531924) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023543) (lf 7674737344151785357360) (lf 2023543) (lf 2023543))) (node (node (lf 954862087049461892) (lf 7084360458003596869660) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34088820228122) (lf 9150639022727563657306) (lf 34088820228122) (lf 34088820228122)) (node (lf 729113) (lf 7305658333195195957270) (lf 729113) (lf 729113)) (node (lf 3277077) (lf 8191264204709729747014) (lf 3277077) (lf 3277077))) (node (node (lf 4228112411) (lf 7084387488397454164012) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 7231871349203642138632) (lf 15235375299) (lf 15235375299)) (node (lf 15772442787) (lf 909815090625413152) (lf 15772442787) (lf 15772442787)) (lf 98965106622488))) (node (node (node (lf 188423) (lf 1117009263874179083) (lf 188423) (lf 188423)) (node (lf 129205167038635) (lf 9372062981116543303732) (lf 129205167038635) (lf 129205167038635)) (node (lf 43985633099844) (lf 693631315408535564) (lf 43985633099844) (lf 43985633099844)) (node (lf 132507192090799) (lf 7674701309857208188966) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9731940489) (lf 981890277923356696) (lf 9731940489) (lf 9731940489)) (node (lf 132503030833297) (lf 8855392030659290234956) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728707) (lf 720657311219318804) (lf 1728707) (lf 1728707)) (node (lf 8121139288) (lf 107764488405060) (lf 8121139288) (lf 8121139288))) (node (node (lf 48930482233353) (lf 8412580074508629049372) (lf 48930482233353) (lf 48930482233353)) (node (lf 8523358271) (lf 9371999958209550696550) (lf 8523358271) (lf 8523358271)) (node (lf 14698569883) (lf 882787997316579350) (lf 14698569883) (lf 14698569883)) (node (lf 3293473) (lf 999913473465630800) (lf 3293473) (lf 3293473))) (node (node (lf 1318945) (lf 8412670155297269645356) (lf 1318945) (lf 1318945)) (node (lf 125907840311429) (lf 936849886690279432) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273252903) (lf 936849888300892192) (lf 57731273252903) (lf 57731273252903)) (lf 136347495104519))) (node (node (node (lf 1155085) (lf 1117021358502264843) (lf 1155085) (lf 1155085)) (node (lf 26391299260428) (lf 8486529196882861523002) (lf 26391299260428) (lf 26391299260428)) (node (lf 5436465227) (lf 7010528436916257636364) (lf 5436465227) (lf 5436465227)) (node (lf 9372026984762365821102) (lf 8191291208715307974694) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5570224147) (lf 1053958868151468056) (lf 5570224147) (lf 5570224147)) (node (lf 12148170899) (lf 9371999943915899535436) (lf 12148170899) (lf 12148170899)) (node (lf 14564368533) (lf 936849887495585812) (lf 14564368533) (lf 14564368533)) (node (lf 140203773386943) (lf 7969876249829001691198) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 120409073901723) (lf 8634031075386093895708) (lf 120409073901723) (lf 120409073901723)) (node (lf 1144019871287689390) (lf 5682263782215928414216) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 8523604059) (lf 7010483408616565243930) (lf 8523604059) (lf 8523604059)) (lf 3211569)) (node (node (lf 105563922088080) (lf 9372062976718496792620) (lf 105563922088080) (lf 105563922088080)) (node (lf 15503843527) (lf 7674737322161552801800) (lf 15503843527) (lf 15503843527)) (node (lf 62129454243941) (lf 882793494874718240) (lf 62129454243941) (lf 62129454243941)) (lf 1080949679992307723)))) (node (node (node (node (lf 1597573) (lf 954868679756480523) (lf 1597573) (lf 1597573)) (node (lf 3154436131) (lf 9150503893848021368884) (lf 3154436131) (lf 3154436131)) (node (lf 7047094281) (lf 6124985642184786214924) (lf 7047094281) (lf 7047094281)) (node (lf 131407411962027) (lf 909823886718533668) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 253969) (lf 954857684640038936) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 8486457142587358347328) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 7674737324360576057356) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 8781559999676346351658) (lf 974899) (lf 974899))) (node (node (lf 46732801122309) (lf 1144042956669141016) (lf 46732801122309) (lf 46732801122309)) (node (lf 64875347197974) (lf 9150639019429028773972) (lf 64875347197974) (lf 64875347197974)) (node (lf 999917878626533526) (lf 8191291198819703324692) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3244301) (lf 891820485338775620) (lf 3244301) (lf 3244301))) (node (node (lf 10537361549) (lf 9371999917527620468764) (lf 10537361549) (lf 10537361549)) (node (lf 4765294659) (lf 7674539163777948139528) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 7969876230037792391194) (lf 6913040483) (lf 6913040483)) (lf 3342697))) (node (node (node (lf 2483200005) (lf 1144026463994478603) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 8634103146174271488052) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 7453160222693544607756) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826438324303) (lf 972888576092618788) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 927837191354318982) (lf 864793387331960856) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11216124835161333678096) (lf 9150620994035402981440) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1080978823360118928) (lf 7305604288900155785236) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8523800679) (lf 8191264192615101841456) (lf 8523800679) (lf 8523800679))) (node (node (lf 2080579607) (lf 8412526031313100505116) (lf 2080579607) (lf 2080579607)) (node (lf 105015911211163) (lf 8634112179761805312100) (lf 105015911211163) (lf 105015911211163)) (node (lf 16644776148) (lf 855785094336987158) (lf 16644776148) (lf 16644776148)) (node (lf 3277079) (lf 936857581124190278) (lf 3277079) (lf 3277079))) (node (node (lf 6375858207) (lf 7822284272944942678060) (lf 6375858207) (lf 6375858207)) (node (lf 46734412128323) (lf 7969741112153366380552) (lf 46734412128323) (lf 46734412128323)) (node (lf 57181383442500) (lf 747685506053357600) (lf 57181383442500) (lf 57181383442500)) (lf 112159246352408))) (node (node (node (lf 1237127) (lf 1053962166686400523) (lf 1237127) (lf 1237127)) (node (lf 1053937981860438178) (lf 8633941019886220738618) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 114912724082885) (lf 7231844329804901122060) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203907735759) (lf 7453367402570055188518) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10805715081) (lf 1080969471201902616) (lf 10805715081) (lf 10805715081)) (node (lf 132504104607889) (lf 8634058123372137234508) (lf 132504104607889) (lf 132504104607889)) (node (lf 1744981) (lf 936830091722522644) (lf 1744981) (lf 1744981)) (node (lf 16712122552) (lf 936859785516154954) (lf 16712122552) (lf 16712122552))) (node (node (lf 32437673631771) (lf 9150449837458353291292) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341791) (lf 9150666053121420951658) (lf 4228341791) (lf 4228341791)) (node (lf 122610245001371) (lf 891795196571336726) (lf 122610245001371) (lf 122610245001371)) (lf 3162407)) (node (node (lf 2214830105) (lf 9371900847131911159852) (lf 2214830105) (lf 2214830105)) (node (lf 1026932878448541828) (lf 7453340364479616499720) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143526567) (lf 7231979448788838760480) (lf 131407143526567) (lf 131407143526567)) (lf 139647037456408))) (node (node (node (lf 80999653353768227677749252) (lf 774704900767711256) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96768634470540) (lf 9371972912422530613306) (lf 96768634470540) (lf 96768634470540)) (node (lf 5302214727) (lf 765688909446594572) (lf 5302214727) (lf 5302214727)) (node (lf 62129856913489) (lf 8781650069469870669862) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013707411) (lf 1026940568519524376) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 8412697198885266473044) (lf 1482805) (lf 1482805)) (node (lf 14967054547) (lf 855765300040679444) (lf 14967054547) (lf 14967054547)) (node (lf 140203706269886) (lf 7674737351848366751806) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 981886983952629915) (lf 8412697168098940895260) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1144019321196232862) (lf 7305577260705321746440) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 12913288357382577569822) (lf 7674566195271317061658) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3211583)) (node (node (lf 2885984291) (lf 9150422829054728552500) (lf 2885984291) (lf 2885984291)) (node (lf 7047012421) (lf 8781541966586139164680) (lf 7047012421) (lf 7047012421)) (node (lf 7584161895) (lf 891800694129475616) (lf 7584161895) (lf 7584161895)) (lf 1116987273641295883))))) (node (node (node (node (node (lf 286725) (lf 1116991671687872519) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 8486367063997741006900) (lf 12013887651) (lf 12013887651)) (node (lf 7047159879) (lf 8781559980984648679432) (lf 7047159879) (lf 7047159879)) (node (lf 8121098345) (lf 8781559994178788212768) (lf 8121098345) (lf 8121098345))) (node (node (lf 95118293082253) (lf 981870486713761816) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 9150666026733141884986) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 882806691430170636) (lf 7449862223) (lf 7449862223)) (node (lf 62129789796400) (lf 101166479114282) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 12013756563) (lf 1144034160575987736) (lf 12013756563) (lf 12013756563)) (node (lf 12349513906) (lf 9371927890719907987540) (lf 12349513906) (lf 12349513906)) (node (lf 14967054487) (lf 8191237155624174780436) (lf 14967054487) (lf 14967054487)) (node (lf 3252619) (lf 8191264200311683235902) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236557) (lf 9371927859933582409756) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738289045536) (lf 828744803935240200) (lf 35738289045536) (lf 35738289045536)) (node (lf 17114587295) (lf 7453250302382673575962) (lf 17114587295) (lf 17114587295)) (lf 3260743))) (node (node (node (lf 1597587) (lf 1116998268757737483) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 8634031088580233429044) (lf 15503581351) (lf 15503581351)) (node (lf 58829979623499) (lf 7231790286609372577804) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857655943338) (lf 909831583300042788) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 81605370723245044590002182) (lf 1144008871808172056) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 8412697187890150195264) (lf 12819226791) (lf 12819226791)) (node (lf 7583965263) (lf 909804097522712588) (lf 7583965263) (lf 7583965263)) (node (lf 2023651) (lf 7453340386469849055280) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283283) (lf 7084324429206577840156) (lf 117110136283283) (lf 117110136283283)) (node (lf 136352328261812) (lf 8486529214475047567450) (lf 136352328261812) (lf 136352328261812)) (node (lf 1777753) (lf 720658406167543830) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 8191291225207982391364) (lf 3244303) (lf 3244303))) (node (node (lf 720662262378037388) (lf 7527082324569524437036) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624713411) (lf 7231844327605877866504) (lf 13624713411) (lf 13624713411)) (node (lf 15772459235) (lf 7969903251635556663322) (lf 15772459235) (lf 15772459235)) (lf 3342703))) (node (node (node (lf 13221568645) (lf 1035944469373550603) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267570048622602) (lf 8855473082258443518004) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1053962173263995074) (lf 7010456379322219577356) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 110620845065368920025317422) (lf 118754235842596) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5435957261) (lf 1035930175722176536) (lf 5435957261) (lf 5435957261)) (node (lf 16174686383) (lf 9150666030031676768320) (lf 16174686383) (lf 16174686383)) (node (lf 5704933443) (lf 828750302298767380) (lf 5704933443) (lf 5704933443)) (node (lf 2040055) (lf 909831590682116158) (lf 2040055) (lf 2040055))) (node (node (lf 48929945346069) (lf 9371756723147742019612) (lf 48929945346069) (lf 48929945346069)) (node (lf 102816283967642) (lf 9150639028225121796196) (lf 102816283967642) (lf 102816283967642)) (node (lf 51683154083914) (lf 101165136936982) (lf 51683154083914) (lf 51683154083914)) (node (lf 3277083) (lf 8191291228506517274698) (lf 3277083) (lf 3277083))) (node (node (lf 10671579287) (lf 9371810775139363586092) (lf 10671579287) (lf 10671579287)) (node (lf 6778691653) (lf 7674611221371986198536) (lf 6778691653) (lf 6778691653)) (node (lf 1876194) (lf 7969759139746015428640) (lf 1876194) (lf 1876194)) (lf 119852807421963))) (node (node (node (lf 9739988966106397196292) (lf 1053967664244621323) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131685) (lf 8043735281518988918842) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980237) (lf 8191075021639542636556) (lf 13758980237) (lf 13758980237)) (node (lf 140203773485263) (lf 8191246172719034187814) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14027202705) (lf 1026932871938015256) (lf 14027202705) (lf 14027202705)) (node (lf 3557187619) (lf 8855464088253328293964) (lf 3557187619) (lf 3557187619)) (node (lf 48384216547348) (lf 7674611227969055965204) (lf 48384216547348) (lf 48384216547348)) (node (lf 69826438225983) (lf 972891881070067792) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590831888008332066826) (lf 8633995046589074866204) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691405471) (lf 5682227753418909384712) (lf 106115691405471) (lf 106115691405471)) (node (lf 1794205) (lf 8781559988681230073878) (lf 1794205) (lf 1794205)) (lf 3326247)) (node (node (lf 87045020344130017658339344) (lf 8855464070661142249516) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5302181955) (lf 7453367386077380771848) (lf 5302181955) (lf 5302181955)) (node (lf 135805189808295) (lf 8191210140623480274976) (lf 135805189808295) (lf 135805189808295)) (lf 918820090991050763)))) (node (node (node (node (lf 548875) (lf 981886979388424203) (lf 548875) (lf 548875)) (node (lf 29140078338053) (lf 9371810779537410097204) (lf 29140078338053) (lf 29140078338053)) (node (lf 7047094341) (lf 972852293282758664) (lf 7047094341) (lf 7047094341)) (node (lf 61030076604459) (lf 972865487422292000) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552966797) (lf 1080949679992307736) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243499) (lf 8412634137495366893632) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 7453340366678639755276) (lf 16040730831) (lf 16040730831)) (node (lf 16175186128) (lf 8781505956480817807402) (lf 16175186128) (lf 16175186128))) (node (node (lf 15944596496403) (lf 1117018059967332376) (lf 15944596496403) (lf 15944596496403)) (node (lf 4228276263) (lf 9150611997831264501844) (lf 4228276263) (lf 4228276263)) (node (lf 14967005383) (lf 891794097059708948) (lf 14967005383) (lf 14967005383)) (node (lf 3178761) (lf 936853183077679166) (lf 3178761) (lf 3178761))) (node (node (lf 17594132414476) (lf 9150611967044938924060) (lf 17594132414476) (lf 17594132414476)) (node (lf 106115691323553) (lf 7674521149379438624776) (lf 106115691323553) (lf 106115691323553)) (node (lf 6376005665) (lf 936849887898239002) (lf 6376005665) (lf 6376005665)) (lf 3195211))) (node (node (node (lf 872488965) (lf 981896874993221643) (lf 872488965) (lf 872488965)) (node (lf 12416589961) (lf 8412697181293080428596) (lf 12416589961) (lf 12416589961)) (node (lf 99740291179273090748661770) (lf 7969660049559096819724) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574827) (lf 909834881834975268) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695889) (lf 981883680853491736) (lf 1695889) (lf 1695889)) (node (lf 35737416622125) (lf 9150566950839874437184) (lf 35737416622125) (lf 35737416622125)) (node (lf 925777) (lf 828744804740546580) (lf 925777) (lf 925777)) (node (lf 1859763) (lf 7969876242132420296752) (lf 1859763) (lf 1859763))) (node (node (lf 810733704834072708) (lf 8486276978811053899804) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 32439015923739) (lf 9371972930014716657754) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901717) (lf 7674566193072293806102) (lf 8120901717) (lf 8120901717)) (node (lf 3178773) (lf 1071964470836527172) (lf 3178773) (lf 3178773))) (node (node (lf 4228128799) (lf 8486313016404165951532) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 7969714090555602108424) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 8191291202118238208026) (lf 15504007363) (lf 15504007363)) (lf 9059893259))) (node (node (node (lf 882786900221427845) (lf 1080980466318344203) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 129204361732267) (lf 9371999930721760002100) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921869) (lf 7674539165976971395084) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090855) (lf 101166210678822) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3288604689) (lf 1144016568389681176) (lf 3288604689) (lf 3288604689)) (node (lf 16174686381) (lf 8412670172889455689804) (lf 16174686381) (lf 16174686381)) (node (lf 14295916739) (lf 7453205263087864905748) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 909834889216999492) (lf 2039929) (lf 2039929))) (node (node (lf 18143619751945) (lf 9371783744745506291740) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823350956091) (lf 9372063007504822370404) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967070923) (lf 7305793441184017317910) (lf 14967070923) (lf 14967070923)) (node (lf 3211553) (lf 8781650089261079969866) (lf 3211553) (lf 3211553))) (node (node (lf 14966579351) (lf 9150503889449974857772) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182403) (lf 882806691161735176) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 882806692772347936) (lf 1892455) (lf 1892455)) (lf 128651921014808))) (node (node (node (lf 221195) (lf 1053968763756265483) (lf 221195) (lf 221195)) (node (lf 26391299309604) (lf 8634058113476532584506) (lf 26391299309604) (lf 26391299309604)) (node (lf 13758931085) (lf 76972793561100) (lf 13758931085) (lf 13758931085)) (node (lf 9372026984762366017742) (lf 8191264187117543702566) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1812111379) (lf 981901273039798296) (lf 1812111379) (lf 1812111379)) (node (lf 417811) (lf 9150621000632472748108) (lf 417811) (lf 417811)) (node (lf 14295916741) (lf 7969786154746709934100) (lf 14295916741) (lf 14295916741)) (node (lf 69826371108926) (lf 7305793463174249873470) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 102814874558611) (lf 8043735265026314502172) (lf 102814874558611) (lf 102814874558611)) (node (lf 140200551866543) (lf 7453115184498247565320) (lf 140200551866543) (lf 140200551866543)) (node (lf 119860996178076) (lf 972859989864153110) (lf 119860996178076) (lf 119860996178076)) (lf 3260715)) (node (node (lf 88521290514576) (lf 9150638997438796218412) (lf 88521290514576) (lf 88521290514576)) (node (lf 12027736546106338197510) (lf 882780300735184904) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1108012517094375590) (lf 7674728328156437577760) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1035913685262712860)))) (node (node (node (node (lf 1106053) (lf 1144016568389681163) (lf 1106053) (lf 1106053)) (node (lf 10773348923200854310916) (lf 8486421107193269551156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7046995977) (lf 5682263784414951669772) (lf 7046995977) (lf 7046995977)) (node (lf 58830449360938) (lf 909820588183601188) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 918828892453732493) (lf 837764092583575576) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7449600047) (lf 9371864829330008408128) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 7674728317161321299980) (lf 14966972615) (lf 14966972615)) (node (lf 16174940336) (lf 7969903260431649685546) (lf 16174940336) (lf 16174940336))) (node (node (lf 46731190542357) (lf 1144040757645852696) (lf 46731190542357) (lf 46731190542357)) (node (lf 7986470951) (lf 9150621005030519259220) (lf 7986470951) (lf 7986470951)) (node (lf 16577716375) (lf 909808495569223700) (lf 16577716375) (lf 16577716375)) (node (lf 3293449) (lf 1071961172301643838) (lf 3293449) (lf 3293449))) (node (node (lf 10805813403) (lf 9150620974244193681436) (lf 10805813403) (lf 10805813403)) (node (lf 106115624206496) (lf 7231817306008113594376) (lf 106115624206496) (lf 106115624206496)) (node (lf 6308888608) (lf 7305793443383040573466) (lf 6308888608) (lf 6308888608)) (lf 3277151))) (node (node (node (lf 1409392645) (lf 1117004865827602439) (lf 1409392645) (lf 1409392645)) (node (lf 12349390984) (lf 9150566944242804670516) (lf 12349390984) (lf 12349390984)) (node (lf 129206375243971) (lf 5682272791614206427148) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826572574799) (lf 936857579513495588) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1433759) (lf 1080962874132037656) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681342992) (lf 8855464081656258527296) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 131955422773452) (lf 828747003763834900) (lf 131955422773452) (lf 131955422773452)) (node (lf 8523817079) (lf 891809490222497840) (lf 8523817079) (lf 8523817079))) (node (node (lf 7822230220957683957892) (lf 7527082315773431414812) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 32438948806682) (lf 9371999951612480929882) (lf 32438948806682) (lf 32438948806682)) (node (lf 8120901657) (lf 7453232285785140805654) (lf 8120901657) (lf 8120901657)) (node (lf 3162391) (lf 8781560015069509140550) (lf 3162391) (lf 3162391))) (node (node (lf 6375596059) (lf 9150422824656682041388) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 7305658325498614562824) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8634112179769926238370) (lf 972865486348124192) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 105557411430407))) (node (node (node (lf 319495) (lf 1144030862041055243) (lf 319495) (lf 319495)) (node (lf 129205167055019) (lf 7822284280641524072506) (lf 129205167055019) (lf 129205167055019)) (node (lf 43985633099788) (lf 8781343810401557757964) (lf 43985633099788) (lf 43985633099788)) (node (lf 140203907735783) (lf 855775195645329446) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10805715085) (lf 1026926274868150296) (lf 10805715085) (lf 10805715085)) (node (lf 12953460881) (lf 9150539935839179931724) (lf 12953460881) (lf 12953460881)) (node (lf 1728659) (lf 765693303332306964) (lf 1728659) (lf 1728659)) (node (lf 8121024600) (lf 909835988728627270) (lf 8121024600) (lf 8121024600))) (node (node (lf 396334361072549908) (lf 8486367050803601473564) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 69823350956079) (lf 9150666050922397696102) (lf 69823350956079) (lf 69823350956079)) (node (lf 14698504347) (lf 7453376400973216923670) (lf 14698504347) (lf 14698504347)) (node (lf 3195173) (lf 8781650092559614853200) (lf 3195173) (lf 3195173))) (node (node (lf 4362346527) (lf 8486457131592242069548) (lf 4362346527) (lf 4362346527)) (node (lf 125908377182341) (lf 972878683709308936) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 972878685319921696) (lf 61029808136231) (lf 61029808136231)) (lf 136348502523928))) (node (node (node (lf 42334217707533) (lf 1117024658043895920) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390292621) (lf 8634103149472806371386) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 7453250294686092181516) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762097385646) (lf 936839988938145830) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5570256915) (lf 1080980466318344216) (lf 5570256915) (lf 5570256915)) (node (lf 12550824099) (lf 9150666036628746534988) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 7453340371076686266388) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204243271902) (lf 882809987549134910) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 120409073868947) (lf 8855392004271011168284) (lf 120409073868947) (lf 120409073868947)) (node (lf 1144019871287689374) (lf 5903624711100845686792) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 8523604047) (lf 7231844337501482516506) (lf 8523604047) (lf 8523604047)) (lf 3244337)) (node (node (lf 105563922071696) (lf 7084387492795500675124) (lf 105563922071696) (lf 105563922071696)) (node (lf 1035941177349128326) (lf 7969885227341442498568) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500755045) (lf 7453376406470775062560) (lf 66527500755045) (lf 66527500755045)) (lf 1116978477548142603)))) (node (node (node (node (lf 1204359) (lf 981890277923356683) (lf 1204359) (lf 1204359)) (node (lf 6912532515) (lf 9371864822732938641460) (lf 6912532515) (lf 6912532515)) (node (lf 7047159817) (lf 6272559594774731063308) (lf 7047159817) (lf 7047159817)) (node (lf 131407411765419) (lf 972874282441244708) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385041) (lf 981879282806915096) (lf 385041) (lf 385041)) (node (lf 16040468655) (lf 8634031095177303195712) (lf 16040468655) (lf 16040468655)) (node (lf 5436465229) (lf 891789699013197836) (lf 5436465229) (lf 5436465229)) (node (lf 811091) (lf 8191291210914331230250) (lf 811091) (lf 811091))) (node (node (lf 83417800140907063963435012) (lf 1117024657037197336) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953526453) (lf 9371999948313946046548) (lf 12953526453) (lf 12953526453)) (node (lf 1108007568621060246) (lf 936830093333495828) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3260685) (lf 7674755369545411149892) (lf 3260685) (lf 3260685))) (node (node (lf 88521223348365) (lf 9150666010240467468316) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 693629116385280008) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 882790196339834906) (lf 7181475939) (lf 7181475939)) (lf 3162479))) (node (node (node (lf 4630683653) (lf 981901273039798283) (lf 4630683653) (lf 4630683653)) (node (lf 32438747504683) (lf 8855464075059188760628) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314768067) (lf 7674521151578461880332) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826438324271) (lf 999910174259494948) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1187857) (lf 918836583665713176) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 9371981922920320254016) (lf 11879702701) (lf 11879702701)) (node (lf 131955422773392) (lf 7453178241490100633620) (lf 131955422773392) (lf 131955422773392)) (node (lf 1040503) (lf 909823888732012592) (lf 1040503) (lf 1040503))) (node (node (lf 10256524826167014998022) (lf 8486313007608072929308) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 102816351084699) (lf 8855473108646722584676) (lf 102816351084699) (lf 102816351084699)) (node (lf 1794139) (lf 882806692101259286) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 972886378143219782) (lf 3293463) (lf 3293463))) (node (node (lf 10805829787) (lf 8043645201829859950636) (lf 10805829787) (lf 10805829787)) (node (lf 55531042021443) (lf 747672311913824264) (lf 55531042021443) (lf 55531042021443)) (node (lf 57181383442468) (lf 7010528447911373914144) (lf 57181383442468) (lf 57181383442468)) (lf 112155286503435))) (node (node (node (lf 1368199) (lf 1117012562409111559) (lf 1368199) (lf 1368199)) (node (lf 1053944579064430763) (lf 8855301948771138011194) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14027432139) (lf 7305631306099873546252) (lf 14027432139) (lf 14027432139)) (node (lf 140203907735727) (lf 7674728331454972461094) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11879456905) (lf 1116998268757737496) (lf 11879456905) (lf 11879456905)) (node (lf 8855301943827497320592) (lf 9150566957436944203852) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48933972369429) (lf 7453232284685629177876) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905708208312) (lf 972888582535184458) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 50031738724379) (lf 9371810766343270563868) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341883) (lf 9372026982006338224234) (lf 8523341883) (lf 8523341883)) (node (lf 120410684874907) (lf 7674755344256643710998) (lf 120410684874907) (lf 120410684874907)) (lf 3211559)) (node (node (lf 4362346525) (lf 8486484153190006341676) (lf 4362346525) (lf 4362346525)) (node (lf 1026937276495052932) (lf 7674701293364533772296) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 127008828350631) (lf 7305766425083811184672) (lf 127008828350631) (lf 127008828350631)) (lf 774704900767711243))) (node (node (node (lf 81000833945388945089052676) (lf 810733698323546136) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611226252) (lf 8855473085556978401338) (lf 11611226252) (lf 11611226252)) (node (lf 6375989323) (lf 8781415867995595816972) (lf 6375989323) (lf 6375989323)) (node (lf 62129856913457) (lf 7453277332776530870314) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161191059) (lf 1035947767908483096) (lf 14161191059) (lf 14161191059)) (node (lf 3557179428) (lf 8486484175180238897236) (lf 3557179428) (lf 3557179428)) (node (lf 14564352199) (lf 7305793440084505690132) (lf 14564352199) (lf 14564352199)) (node (lf 1148553160883421374) (lf 891817186803892286) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 981886983818403986) (lf 8486484144393913319452) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1581121) (lf 7453151213295266594824) (lf 1581121) (lf 1581121)) (node (lf 14967070927) (lf 7969714100451206758426) (lf 14967070927) (lf 14967070927)) (lf 3277119)) (node (node (lf 2886000675) (lf 7527136372163099492404) (lf 2886000675) (lf 2886000675)) (node (lf 4765294601) (lf 7674755336560062316552) (lf 4765294601) (lf 4765294601)) (node (lf 8121032807) (lf 7674755349754201849888) (lf 8121032807) (lf 8121032807)) (lf 864790088797028363))))) (node (node (node (node (node (lf 548869) (lf 1116991672695062580) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 8633941016587685855284) (lf 15235113123) (lf 15235113123)) (node (lf 5973270537) (lf 7969930263337716285448) (lf 5973270537) (lf 5973270537)) (node (lf 13282196226605860044900) (lf 7969930276531855818784) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 112711552868493) (lf 1026906483658555416) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228259887) (lf 9372062984415078187066) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 909828289194442764) (lf 14027448523) (lf 14027448523)) (node (lf 62129789599792) (lf 7231979454286396899370) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 14161240211) (lf 1035953265466703896) (lf 14161240211) (lf 14161240211)) (node (lf 101167217918100) (lf 8486529211176512684116) (lf 101167217918100) (lf 101167217918100)) (node (lf 16577667271) (lf 882786897804951572) (lf 16577667271) (lf 16577667271)) (node (lf 3260675) (lf 909831585313407038) (lf 3260675) (lf 3260675))) (node (node (lf 15944730714125) (lf 8486529180390187106332) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362469408) (lf 7231799291609604079624) (lf 4362469408) (lf 4362469408)) (node (lf 1144036915530023070) (lf 7674611231267590848538) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3293511))) (node (node (node (lf 1597603) (lf 1144019866924613643) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 8855392017465150701620) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979639883) (lf 7305577262904345001996) (lf 58829979639883) (lf 58829979639883)) (node (lf 129207784521898) (lf 936853181466918948) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1187975) (lf 864790088797028376) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 8486484164185122619456) (lf 16040452263) (lf 16040452263)) (node (lf 663629) (lf 8781559983183671934988) (lf 663629) (lf 663629)) (node (lf 2023635) (lf 7305793455477668479024) (lf 2023635) (lf 2023635))) (node (node (lf 99516339626117) (lf 7527046286976412385308) (lf 99516339626117) (lf 99516339626117)) (node (lf 1531963) (lf 8634103167064992415834) (lf 1531963) (lf 1531963)) (node (lf 729173) (lf 828750302432985110) (lf 729173) (lf 729173)) (node (lf 3260687) (lf 936856481612562500) (lf 3260687) (lf 3260687))) (node (node (lf 1302559) (lf 7822230229749414133804) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 7305631303900850290696) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 8191264180520473935898) (lf 15369789635) (lf 15369789635)) (lf 3252619))) (node (node (node (lf 10000375941) (lf 1053958868151468039) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532266470469812234) (lf 9150620987438333214772) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1053962173398212802) (lf 7231817308207136849932) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 110621361578709332567638062) (lf 7453250308979743342630) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 2214731785) (lf 1053944574500093976) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607919) (lf 9372026958916594040896) (lf 132504104607919) (lf 132504104607919)) (node (lf 5704933395) (lf 7010483405318030360596) (lf 5704933395) (lf 5704933395)) (node (lf 17114783975) (lf 972881985465417790) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143619768329) (lf 7084387479601361141788) (lf 18143619768329) (lf 18143619768329)) (node (lf 855786745484361882) (lf 9371999957110039068772) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 51683154083866) (lf 7453340372176197894166) (lf 51683154083866) (lf 51683154083866)) (node (lf 3293467) (lf 936859780147445834) (lf 3293467) (lf 3293467))) (node (node (lf 12819095707) (lf 7822338316140471222316) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 7231916385199915925512) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369781444) (lf 828759099197227040) (lf 15369781444) (lf 15369781444)) (lf 125353386082328))) (node (node (node (lf 9731907717) (lf 1117018059967332359) (lf 9731907717) (lf 9731907717)) (node (lf 26941055131661) (lf 8634031091878768312378) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027432133) (lf 720652913172807692) (lf 14027432133) (lf 14027432133)) (node (lf 140203773485231) (lf 891803992664358950) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7674638256168252833928) (lf 1053954470104891416) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3557187603) (lf 9150611993433217990732) (lf 3557187603) (lf 3557187603)) (node (lf 396363501956268052) (lf 7969759133148945661972) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 69826908110942) (lf 999913478834339920) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 85232590957989897477251082) (lf 8855355975473992138780) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140200686117051) (lf 5903588682303826657288) (lf 140200686117051) (lf 140200686117051)) (node (lf 1745101) (lf 7969930271034297679894) (lf 1745101) (lf 1745101)) (lf 3162411)) (node (node (lf 106113677910173) (lf 9150611975841031946284) (lf 106113677910173) (lf 106113677910173)) (node (lf 6912794691) (lf 7674728314962298044424) (lf 6912794691) (lf 6912794691)) (node (lf 1108016365720846534) (lf 855771897110446112) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 954848888546885643)))) (node (node (node (node (lf 286739) (lf 1035930175722176523) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 7822338320538517733428) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436383241) (lf 999873891047030792) (lf 5436383241) (lf 5436383241)) (node (lf 60480320979018) (lf 8781650066171335786528) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 774704907479523460) (lf 1116978477548142616) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7449468971) (lf 8633995066380284166208) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 855760901994168332) (lf 13893198023) (lf 13893198023)) (node (lf 16175186096) (lf 7453367404769078444074) (lf 16175186096) (lf 16175186096))) (node (node (lf 29139004465171) (lf 1144039658134208536) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228276247) (lf 9371972926716181774420) (lf 4228276247) (lf 4228276247)) (node (lf 14967005335) (lf 7674755343157132083220) (lf 14967005335) (lf 14967005335)) (node (lf 3211529) (lf 8191327250706466537534) (lf 3211529) (lf 3211529))) (node (node (lf 15944663597068) (lf 9371972895929856196636) (lf 15944663597068) (lf 15944663597068)) (node (lf 106115288670369) (lf 7969669054559328321544) (lf 106115288670369) (lf 106115288670369)) (node (lf 5973352481) (lf 7453340374375221149722) (lf 5973352481) (lf 5973352481)) (lf 3342667))) (node (node (node (lf 1409359877) (lf 1026932871938015243) (lf 1409359877) (lf 1409359877)) (node (lf 101166882275464) (lf 8486484157588052852788) (lf 101166882275464) (lf 101166882275464)) (node (lf 99740291233317385855918090) (lf 8191020978444014092300) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826572574823) (lf 936856480001851428) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1302663) (lf 1026919677798285336) (lf 1302663) (lf 1302663)) (node (lf 62126769446959) (lf 9371927879724791709760) (lf 62126769446959) (lf 62126769446959)) (node (lf 7583965201) (lf 7453160227091591118868) (lf 7583965201) (lf 7583965201)) (node (lf 1728691) (lf 882802290967740464) (lf 1728691) (lf 1728691))) (node (node (lf 954848892909928580) (lf 8633850931400998748188) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34088820293674) (lf 9150621008329054142554) (lf 34088820293674) (lf 34088820293674)) (node (lf 5973385241) (lf 720658410730946582) (lf 5973385241) (lf 5973385241)) (node (lf 3195157) (lf 7674755370644922777670) (lf 3195157) (lf 3195157))) (node (node (lf 6375612447) (lf 8633886968994110799916) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 720650714149552136) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 936833391868379162) (lf 15504007331) (lf 15504007331)) (lf 85770966892568))) (node (node (node (lf 1105927) (lf 1117009263874179079) (lf 1105927) (lf 1105927)) (node (lf 102815948431523) (lf 9150666023434607001652) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 7969687071156861091852) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735787) (lf 7305766428382346068006) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5436088337) (lf 918839882200645656) (lf 5436088337) (lf 5436088337)) (node (lf 106114751766673) (lf 8486457149184428113996) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 7674566191972782178324) (lf 14295916691) (lf 14295916691)) (node (lf 66528373178456) (lf 936856486981271620) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 48930482233365) (lf 7822284264148849655836) (lf 48930482233365) (lf 48930482233365)) (node (lf 4362592303) (lf 8855491124144743727206) (lf 4362592303) (lf 4362592303)) (node (lf 14967070875) (lf 7453367393773962166294) (lf 14967070875) (lf 14967070875)) (node (lf 3244321) (lf 8191327260602071187536) (lf 3244321) (lf 3244321))) (node (node (lf 14966841503) (lf 9371864818334892130348) (lf 14966841503) (lf 14966841503)) (node (lf 125908377247941) (lf 891813890416492552) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616135) (lf 891813892027105312) (lf 61029942616135) (lf 61029942616135)) (lf 128649974185995))) (node (node (node (lf 352267) (lf 1080990361923141643) (lf 352267) (lf 352267)) (node (lf 26391299309580) (lf 8855419042361449857082) (lf 26391299309580) (lf 26391299309580)) (node (lf 936861435992506508) (lf 7305658327697637818380) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9372026984762366017710) (lf 909818391173873702) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5570207763) (lf 1026937269984591896) (lf 5570207763) (lf 5570207763)) (node (lf 12550840499) (lf 9371981929517390020684) (lf 12550840499) (lf 12550840499)) (node (lf 117112149942421) (lf 855785094202769428) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310388959) (lf 7453367415764194721854) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 120407060603027) (lf 8412670146501176623132) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200551866527) (lf 7674476113383164837896) (lf 140200551866527) (lf 140200551866527)) (node (lf 1826911) (lf 1071939182069088278) (lf 1826911) (lf 1826911)) (lf 3309867)) (node (node (lf 105563922088092) (lf 9371999926323713490988) (lf 105563922088092) (lf 105563922088092)) (node (lf 13893165251) (lf 8781532959386884407304) (lf 13893165251) (lf 13893165251)) (node (lf 1108016365720617126) (lf 7969876233336327274528) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1035913683047514123)))) (node (node (node (node (lf 1204357) (lf 918839882200645643) (lf 1204357) (lf 1204357)) (node (lf 10773348927598900822020) (lf 8633995059783214399540) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7047159889) (lf 5903624713299868942348) (lf 7047159889) (lf 7047159889)) (node (lf 495454789460115498) (lf 972870983906312228) (lf 495454789460115498) (lf 495454789460115498))) (node (node (lf 918828892453707908) (lf 864785690750451736) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879702699) (lf 8043735284817523802176) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 882782499758440460) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 8191264189316566958122) (lf 974947) (lf 974947))) (node (node (lf 46732801155093) (lf 1080992560946429976) (lf 46732801155093) (lf 46732801155093)) (node (lf 7986470935) (lf 9371981933915436531796) (lf 7986470935) (lf 7986470935)) (node (lf 16577519767) (lf 8781559987581718446100) (lf 16577519767) (lf 16577519767)) (node (lf 3178765) (lf 7674737355146901635140) (lf 3178765) (lf 3178765))) (node (node (lf 86322065875085) (lf 8855491083462813499420) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115221553312) (lf 7305604282303086018568) (lf 106115221553312) (lf 106115221553312)) (node (lf 5906235424) (lf 7453367395972985421850) (lf 5906235424) (lf 5906235424)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 1117004866834595916) (lf 2483134469) (lf 2483134469)) (node (lf 101166882275464) (lf 9371927873127721943092) (lf 101166882275464) (lf 101166882275464)) (node (lf 129207314784459) (lf 5903633720499123699724) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826572574767) (lf 108858631045156) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1695903) (lf 1116991671687872536) (lf 1695903) (lf 1695903)) (node (lf 11216124826914795126800) (lf 9150611986836148224064) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 114912791199888) (lf 7010456383720266088468) (lf 114912791199888) (lf 114912791199888)) (node (lf 8121147495) (lf 7674755358550294872112) (lf 8121147495) (lf 8121147495))) (node (node (lf 954862087519248516) (lf 7822230220953321111580) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015911276715) (lf 9150666044325327929434) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901657) (lf 7453250300183650320406) (lf 8120901657) (lf 8120901657)) (node (lf 3211543) (lf 7969930297422576746566) (lf 3211543) (lf 3211543))) (node (node (lf 4228112407) (lf 9371783753541599313964) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 7453232278088559411208) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 7305658338692754096160) (lf 1876069) (lf 1876069)) (lf 105562176487448))) (node (node (node (lf 581639) (lf 1026940568519524363) (lf 581639) (lf 581639)) (node (lf 129205167022243) (lf 8412580091001303466042) (lf 129205167022243) (lf 129205167022243)) (node (lf 42336164282380) (lf 828750301761896460) (lf 42336164282380) (lf 42336164282380)) (node (lf 132507192058063) (lf 8781505954281794551846) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879456909) (lf 1035933474257109016) (lf 11879456909) (lf 11879456909)) (node (lf 16174817457) (lf 9371900864724097204300) (lf 16174817457) (lf 16174817457)) (node (lf 14698569923) (lf 792714901499183124) (lf 14698569923) (lf 14698569923)) (node (lf 136905775325369) (lf 936857586492899398) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 396334361072533512) (lf 8633941003393546321948) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 69823350956063) (lf 9372026979807314968678) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610245066955) (lf 7674737329858134196246) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227941) (lf 1071978764487688286) (lf 3227941) (lf 3227941))) (node (node (lf 18143888220177) (lf 8634031084182186917932) (lf 18143888220177) (lf 18143888220177)) (node (lf 1026937276964839618) (lf 101164197412872) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 4353927054535982596134) (lf 999900283084193824) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 136347495104523))) (node (node (node (lf 42333143932933) (lf 1144046255204073483) (lf 42333143932933) (lf 42333143932933)) (node (lf 96768634470540) (lf 8855464078357723643962) (lf 96768634470540) (lf 96768634470540)) (node (lf 6376005711) (lf 7969759128750899150860) (lf 6376005711) (lf 6376005711)) (node (lf 9372022478413690945710) (lf 972868785957175334) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10134659219) (lf 1117009263874179096) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 9372026965513663807564) (lf 12550824083) (lf 12550824083)) (node (lf 14295802005) (lf 7674701299961603538964) (lf 14295802005) (lf 14295802005)) (node (lf 140204243271870) (lf 8781532989073698357310) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 837756402579759250) (lf 9150539909450900865052) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9371810785588751483038) (lf 828743704423596040) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 8523603999) (lf 7305631313796454940698) (lf 8523603999) (lf 8523603999)) (lf 3260721)) (node (node (lf 1335331) (lf 8412553066105004310580) (lf 1335331) (lf 1335331)) (node (lf 5436399685) (lf 8191246156226359771144) (lf 5436399685) (lf 5436399685)) (node (lf 7047274597) (lf 7674737335355692335136) (lf 7047274597) (lf 7047274597)) (lf 1144000075715018763)))) (node (node (node (node (lf 1335431) (lf 1026926274868150283) (lf 1335431) (lf 1335431)) (node (lf 6912598055) (lf 8043735278220454035508) (lf 6912598055) (lf 6912598055)) (node (lf 1663051) (lf 6493920523659648335884) (lf 1663051) (lf 1663051)) (node (lf 129207851638955) (lf 96764002959396) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647185) (lf 1026915279751708696) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 8855392024062220468288) (lf 11745452199) (lf 11745452199)) (node (lf 5436465229) (lf 7674755338759085572108) (lf 5436465229) (lf 5436465229)) (node (lf 811059) (lf 936842187961401386) (lf 811059) (lf 811059))) (node (node (lf 83418980732527781374738436) (lf 1144046255204073496) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136902151184565) (lf 9150666041026793046100) (lf 136902151184565) (lf 136902151184565)) (node (lf 1108004269683425430) (lf 8781587009179482718228) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3293453) (lf 8191264203610218119236) (lf 3293453) (lf 3293453))) (node (node (lf 10805813397) (lf 9372026939125384740892) (lf 10805813397) (lf 10805813397)) (node (lf 5033746499) (lf 6125039683181291503624) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 7453376403172240179226) (lf 7181492323) (lf 7181492323)) (lf 3244399))) (node (node (node (lf 4630814725) (lf 1026937269984591879) (lf 4630814725) (lf 4630814725)) (node (lf 58827831877675) (lf 9150611980239078457396) (lf 58827831877675) (lf 58827831877675)) (node (lf 981897982156300482) (lf 6125012663782550487052) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 69826438291535) (lf 111057654333476) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1140957193) (lf 954865381221548056) (lf 1140957193) (lf 1140957193)) (node (lf 106114751783085) (lf 8855491103254022799424) (lf 106114751783085) (lf 106114751783085)) (node (lf 131955422757008) (lf 7674539170375017906196) (lf 131955422757008) (lf 131955422757008)) (node (lf 974951) (lf 8191291214212866113584) (lf 974951) (lf 974951))) (node (node (lf 86871553228934) (lf 8633886960198017777692) (lf 86871553228934) (lf 86871553228934)) (node (lf 104466155454634) (lf 9150621013826612281444) (lf 104466155454634) (lf 104466155454634)) (node (lf 52232909905947) (lf 909828289865531414) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162395) (lf 999907975907491910) (lf 3162395) (lf 3162395))) (node (node (lf 10805829783) (lf 8633941012189639344172) (lf 10805829783) (lf 10805829783)) (node (lf 5704884293) (lf 8781397851398063046664) (lf 5704884293) (lf 5704884293)) (node (lf 55531914428452) (lf 7305676353091263610912) (lf 55531914428452) (lf 55531914428452)) (lf 116557292929048))) (node (node (node (lf 1630343) (lf 1117012562409111563) (lf 1630343) (lf 1630343)) (node (lf 1053944578930204834) (lf 9150449853951027707962) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912724082829) (lf 7453205258689818394636) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773485287) (lf 882796793409601574) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14026940553) (lf 1144019866924613656) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 9371927886321861476428) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 7674593213570546450452) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905708208312) (lf 999910180299456586) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 32437673615379) (lf 7822338307344378200092) (lf 32437673615379) (lf 32437673615379)) (node (lf 8523341871) (lf 9372063010803357253738) (lf 8523341871) (lf 8523341871)) (node (lf 999919527894007962) (lf 7969903249436533407766) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227943)) (node (node (lf 2214797329) (lf 8634058105779951190060) (lf 2214797329) (lf 2214797329)) (node (lf 8412670172895966150788) (lf 7969849198544423469064) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726941383) (lf 7453340377673756033056) (lf 135805726941383) (lf 135805726941383)) (lf 810733698323546123))) (node (node (node (lf 81000834017446539126980612) (lf 837755296490422296) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11812577420) (lf 9150620990736868098106) (lf 11812577420) (lf 11812577420)) (node (lf 7449731147) (lf 7453277316283856453644) (lf 7449731147) (lf 7449731147)) (node (lf 62129856716849) (lf 7969786166841337839658) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403111059) (lf 1053962166686400536) (lf 10403111059) (lf 10403111059)) (node (lf 3557179412) (lf 8634058127770183745620) (lf 3557179412) (lf 3557179412)) (node (lf 14564352151) (lf 7453367392674450538516) (lf 14564352151) (lf 14564352151)) (node (lf 3162371) (lf 8781541996272953114686) (lf 3162371) (lf 3162371))) (node (node (lf 981886983952621714) (lf 8634058096983858167836) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738356162593) (lf 7674512142180183867400) (lf 35738356162593) (lf 35738356162593)) (node (lf 17114587355) (lf 720660609754202138) (lf 17114587355) (lf 17114587355)) (lf 3350935)) (node (node (lf 11476983971) (lf 7822284277342989189172) (lf 11476983971) (lf 11476983971)) (node (lf 5973352519) (lf 7969903241739952013320) (lf 5973352519) (lf 5973352519)) (node (lf 66528037642341) (lf 7969903254934091546656) (lf 66528037642341) (lf 66528037642341)) (lf 954862082686615563))))))
set_option maxRecDepth 524288 in
private def p38149 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd84885c37d03dd43f618990fd1a450f967288ea51b1e3a245ed8d47191a0154142806d03fa03240d880f1005a099c12190410ed61da43b785cd0f4e1eac3cb87030e461dcc38f8013014a0adc03f83b907ca44262528eef1df23e147805107a1120922882c4d10abd440e0cf81eea203193c37d50ffa1fe360c1898d22a1ff01b40d990fd1c92391c69a8c71050e0cac078826702d20914844d0890e8943f60d9806d00aa0a441898d39171634dc61d80c9065607f4016826704921dac3b4876f0f4e1eac3cb87110e461dcc38f8065014a0adc15a807b00fe07642388679094a11246958d5d21f7038c25c50f99c9643de1898d3e8f1f1dfc3c750f58f521cfa879c06b018609ac01b807aa1e31e9c3d587570ebe1dcc10a822121df17cc15b50ed8392435a875c1bf0175416e82d8248a1d301147bd50e78d7a1a8a872c2a30ced3fce052867f1fe5438e2a186a2a1c309ac0618ff6a1bf015411050dd81a211dc05247278e4e029286dc0e521b3122405d50d781ca435624580baa07340e403f494786a6251a869c4970175434616280baa19f037405d47338f421cca866c14300c91e068098780a19706040f550c984c60ad2863c56f0a45431607290c28f1b1e043d5878ca1870a5c05d42d385a602ea860c049012142fe02e8299017542f6124800f02c542ee30586a2a17300b403f50b7862a1a8a85ad0510ed542ce25980baa163036413f50af85460982395c72b01491ce63b587a70e7242a2856c6e50af542ae024808ea15301440a3813ca14302a4850431786960792187c317061e1a8a4e2c721014926ce4d9835d13893fce7f982baa14f0b5c1ca4ffd9ffa0882852c469074613d41ec509f80a2427a382c7050ed5428e8288774a14311a4048509f8062019284ec0511fe1426e1bf82ba8efb1e843be50998ef21d0a806c013014a403438050978f2e1dba84ac29d0ced424e07b90608f131dfc3c45039a0720292848c7230149403e19580a5201e058a847c29d0d191d3e3a781e4a11b414438d424180de0902845c34d070142263d0876ca10f090c842c07b21071dbc3cb871ea10307fc14f8260a0ff41f44598a25022a24fa83ed07d0226045c4b9507d91e6046444547298e52029283dc14105fd41e617182fe9f5b1d9c7d682b4a0ef0b8c19a507586a60e02839c5f50da141c6174835d066141be06a901ea0db11a4049506b85c60cc2834c4c30d45419e24680baa0cb12642c3506381a640c27f7c0a91fdd418602d81cb027d417e1c580db03d54176121905b814a40343b450598f521d9a82bc14700c941561be82baa0a71e9c3af474f8e9e41463d38710a08b0154822504f828e0792826c2e305f9412e07181f2a0931da481182b6a08f010c7c65045805e0192821c7ab0e313fd67fa82b6a08301bc02a81fd205e090c3ae903f8f561da281ec055205d40ee0d48185014a01f481cc7210f521c5a81bc0d908d240d60248092a067030c13582b6a0630104047492d925a24f410789868e4b1c9405247838f4e1e0a817c1fd044140b611f8a7ca0570e7c1f6502985420982813c07b056a409638c90238f561dca810c48701751de63d387388e171c2c3bc501f833a3fba80ec7a90e69401e0299006a037014c01880c7028e3fc603280a51fe21c3280cc7a10e89405e152837aa02b1ea43ad50138f561d02808c0a5201f1d04806c7ab0e45402e066900983ca02947f8874aa00f03c4802c0a50e4a1c1638287390279400e07b813ea0031eac39747638e161d8a7ffc59d0c1d3ff63b180a50e161ca27fdc2a104b93fe607f817e9fef0ad47fac0a51fe71dc47f8c7a90e413fbe023808e9fdb1aec37443758d6a1b421b9c375016a0dca7f5c6550ded080e30286ce8403080410186b09fd312b42c84fe78d42151a7f2c6b70bfa1b3a7f1c15d03153f8635a86ea9fbf0aac1c04fdd8986151a7edc6bd0dd53f660f083829faf07741c14fd589361a327e9c6c10ded3f4608381050d613f3e1a0834305ea096a7e6cfc70d613f2e1ca8fc985b60b1c05d4fc7804600942da4fc5840e0a8c12d4fc38542096225fc29f04b512d625a80ad097d3f0635e835306313efe00b802507b13ef6150825a9f770d9c1a04fb98a2614340844521875614827dbc48f0756111a7dac31d06092b965728fb50be617fc5764fb595ea17d45754ae595ce2b942fc8ae09f673ecc603840117e93ece7d48c0b080a2fca7d8c2b71f5f1d6c7d6c7a90ee13eae05680b703d93ea620b83ff17f13e9e02f86cb07e93e9606d80688e771e8439d4fa385de0c127d0c1c30d92161a7cfc0b300513e7624884469f371b1436c4f9980b2038c0344f9781b63e560df81ea9f271a3434a829d1f23126405d4f8f8d4a1aac28e46df8d861b7a7c6c0db03eb016403441ef83ea02a40f746dd8d821b727c5c0e105b93e2614e86748a43123c21f451b8a421a9c28d4f87838607b27bcc3a51ef13e162448f8380be0e8c1fa4f81891212f27bfc1c30916161a7bec05909120fd27bdc05901be01a27bcc45b1eef121c21f4f758d5e0c127b9c6b91ee314d43694f6f884a15127b6c2a304b93dae0ff82589ed310943094f67884a152a7b2c5e31eb13d8e08381789ec31ae436944cf899a133c0144f5f8da61a6c17e4f5d85621a227adc2e906960cba7acc1ff053e089a136c2b104d9) (ReplayFast.packedGroup 6 0x8846e0837f0c620ca467150c98b6200a2194c0f7008e016c09f81cd1d2e02a41bf82870b160ca474a50b788d212e2318c0c9029a060c3a79044844306fc723805b027e03a407b912319c6060411086310ef7054474a87418a121cbe74884091d3118c606481b300da411438687a90e7e0d2c0b14221837e016c09f80f719c60604074801701aa01540d9806d050e0ca474a815104410ca606485090a0a3a4474b84811fee098c049840307fa3a4c2348e8e844300bc06481b300da0a1c822870d0e1e1ea43d586ff0e7e1d6c397816302ca047c08e8329098608840fc904c8443015400982210b4242da2bcc069057244b402d87410af22e646bc8631197a03dc09f81a30ecf09e47f74631819207f40378287029a411438687a90ece090c1328d808af307f402a806f050e016c0d9832b04921dac3b4876f0f4e1eac3cb875f0e461dcc3bd8747219218c407b813f039a44bc06480a5205e17342bc837f1c0243742408dfd1bea14247c28dff082637aa2bcc5cd016e02d40d9828706c20ad415d86e30c7e098c33c8fef0cea06047a6857902cd44be0e680a901ee011c0d9828717523004066837f014a0d842bc8167030204bc2b38090a1930a1c03781fd065609243b487ab0e461dac3d3875f0e0606cc02a80ed210a060c5d480c9005e0294817801308e217341cc83e707ea37d2318c28700de07f419582490ed21eac3bd87730e461dac3d3875f0366015402d8b7d199a03241bf80a5205e426c1b084710b9a19e431886e31a2e19d405580b5219204fa3a0c06f050e016c5db8d831b7203240d9832b06fe1d0466e80f7027e0734736912f0f561da482b512f80a21c8c3bd80a50aea0d823a0c14d03061d040f2512da2520ae2895c0c9208944a60df81a12245449e0fe805500de1dac3b487a70f561c0c3af8723002640bc05283e70b9a11c41fa8d9ea24b0354842818103d9448e06a81eca19303a400b832b00de0a1c12490850ed206043d5808f0ee64322034c2b900d236247248e7d00da06cc195829103fa09243b787970e8e441c63f874d1f4a3724060910f830a44441348e1a9f4b016c0df813e8e9b01b407480f702c6061c674406985720a1c3a6910f1b0a01b47d28dc1019a0dfc8838c75030a01a4015912080d3016c89180f7027e02a4034512398ea338c01a8dc11b0a0614066806d2243409c1358e14a23f162c74a511d84c640c6818911b8ad6024a878c0550ed643c43b4510f850e01bc0fe8fa5220e443c6258d7904ce446612187690f561dcc88551178186099c0c29110a22b03a407b90852227444c0c281831851444e62f81871999443e0fe90bd050e01bc19582490ed21eac3b9876b0f4e1d5c8858c5f018644440c3910f00863332888c06f065609243b787970e3e4214001807aa2170a1c885510f8302317c0c38ccd01ee04b417d8db3006e084a886cdd1030633c2885c0cd06fe0ad2883c04101a6016c03450ff84861da43b787ab0f2e1dcc38f82b500f60df486550bd84ce0994634508580de06cc195910702c51d367238d831f4a36e41bf80cd06560a1c842474180de1d443a687a10f561db43a090bca10b01bc70981fb04ca3eb41245023a0461da27d2c05b037e04fc00b8fa4a03f42141224fa580b63e9215cc2b9203e39447528d8f1d120a1403681fd21fe377c06683e522133234133818504861dbc3cb871f00f600dc71250fda1fa3c1a87fd0cd191a3894142806d03fa099c12187690f561dcc3b587a70eae030c01b9041056e08542f98f06a1fb174c77c50cd80823e3280fd01f1c920c4c69c501f87ca433480f828700de07f41898d2318760cac124876b0ed21e9c3d587570ebe1dcc13380c303fa01546988037205e0adc10a85f31ac543361438e471b0634d4638806f03660cac0788267048a1dbc3cb874702c606140c38db9208e337280fc3131a6d18d6029870487cb010402c80d300d10ae615c83e51ca23a946c78e8917b6351c142806d03fa032480f81470286377c67a80d50c69407e0d880c903fa01b41428055203d1cd607881b10e1a1ea439a90a8a03f1ce482082430b9a1dac3b487a70f561c44391877300ca029415b803307d2442239cc2651c4918d60ce901f04c6090c3b487ab0ee6442c15a43e585720f947248e47176e360c69a806f065606cc078863502d2058c8668db90e720a1c82b50cd830201bc14380d520ae43347c38e6ca19b1da43d5877b0e46443282bc06f04921d160fd8e128c6b0324028832b00de0a1c3a187450f4e1e84388876d0492091400282630c6a415c6dc463580a241bc8668cdc87cb0ae402a82910626348c69c8b8b1a6e01b40d980c9065607f4124876b0ed21dbc3d387ab0f2e1d5c3af87230ee61dec3a38221014a173423883e50a7a43f46b090ff1a560dfc84d83610cf218d43718d650cea02d42c350ff836603540e190ff06fa07ac0368181033a058c0768caea1ff070c14883610dc6161a87ec0c9014a43742408d5d1aaa3e146a784151ac50f96036816902ce03a400180ed030232bc023812d05f634c4132821285730f9487f853d21fa39247238bb71b0631c4143806f0656014406481b3005a099c12287690ede1eac3cb87230ee61dec38f80a5217201ec0c081851b724434736910b050e0d8415c86e309423dfc734510d8192014414380a50af2)) (q (ReplayFast.packedGroup 6 0x414489550cda0da01a4866913d01a2030c5b68c9f21d2324c0fe8283217a31a4121803f0ed61d5c10a85b9194944f61a4913ca2ab327c8838e38a19b43341f28ba8a19b01a48669138a2a70aa437a51519dc2174c76a514f855202ec23884990e5206d4600514d8c8e30128a5c1c1071607ca8a4c6c90de9451e05e81f4a28b317c856c2672159450e0d8914181e204f289fc2a921a544f60fe838300de42e438c826718d141261419049048544ee8788e02a27342845e851378e7604f289ac1b1027944ce37982a906f144c602081f4a25f0aa405d511186920e0a884c0f103521c5c38e90f50ea2058c0f290a9864e0df41b8506da15236e4066806922122edc8368c7104ce0614016807b0e364144888806519ba051c8498d34a25b414403250db8352060c0178710a0db444466e909320da34d285bc3a307b541b60a38047019a42dc131873500ca00cc72d90db1cd20364836512987460f7285bc051019a06a4141806f2252001401982431cb640fc3b99091056e11c425286791cd2036485b5129819a449e0a380f122470194890c70d203a1e8288cc1fb0062445e12190b5a16a0192888c051019a06a4141806f03060534076802f00ca1c3438790f50f2a40040b2811f0986443e2b88544a21342a46dc80cd05060f946388267030a384c883c03703f6420e03d9083048518d631a8242a1c31de409e50b980de09940fd8718a15301a4854834918e242e470950dd9cd2436e20d8e6ea173030c13381d300de07ec856c3830e310ea61d483a70d6142a6725806921430e2c06a909b838207ca843c065210b1c3482fd01d0279411610990418eae1daa81dc187203540e61428fad818600dc1358faca05f038c25b502b8b4e00a2813c4c3203f0efc271501b81da1eaa382c1b90e093ff60da90068e330a0c38c4fad80d6409a7d4c06b21c13e0603590389ecb01547fe4f59818240ea752c04303e927160d5901a8f570a3484247a9850e426a3d3c48521591e9623e902a8f47017c86d47a1835642a23cec06b21711e6e14590408f3310647d4406580a201920b1c06d02c501fe035807e848f01bc123424380de090a0b2c06d02c905a6036816880f701ac03d442d80e210b21f6c05707d9059e0368166827b014c09e442b80e210aa217c071085d01f6035807c810301ac04047978956114a124c06f049110c60388430848b01bc12247038f4e1c0a3abc7a70ead1cc63d387308f2b1ea44e246ff8f521bfa3c5c7a90f391dfe3d4878a8edf1dfc3d247698efe1e6a3b3c77f0f311d6e3cb87a28eb31e5c3ac47558f421e523a8c7a10ea11c063d587008e131eac3aa40138e12004a383c70700251c0e38180128e031c0400946ff8dfe004a388c0c700a21c423a7c051035203240a6802f03061c423a6c2a10c9e0d9c1304579835215e23a3c04921411cfe0e0905e8e73037c7c0472380ba3d92113c05d044d0fd602f83f4827f016c09f47218d861b6224ec0451f190ae602e8f58814b0aa48334069857201a47288ea51b1e3a24142806d03fa12746ef80cd22123a9424e8ddf1b1e06a4744806d220e2f6c11080a519e91c667d68242814b03dc066805b027e0734782873903fa0a1402a824320821da42e687ab0e46029486e84811e023be47c285091dde104c7814221819a06a40fe806d050a0154076814d030600bc822870d0f521bfc39f875b002608842bc449d9d1207f46c7806d1d4a0a143188cf5225232340618267006a061c843422182ca40bc2d084c9065a043635f86a280d30ae40348221021a36245e58e491cfa31fc03681b305220cac0fe80bf04921dbc3cb87470e9a3e948878dc8821b0a1c086849d1b06312c6c28d7900d6099c0fe9118893b0a1c0368719093a2f0c63a8dc1019200b41bf818522411c463a78064893b01540d9806d050e016c19581fd222a092409f876b0ed21dbc05480b7039a1e9c3d587970e221c8c3b9871f0ece0324052849d210a000c032872122211276064806d203e4444133818521720adc224849d0cf212e46fe511198be328c0a98481194243ee2848c98a03f015484f80650ef700b46344767850e2ea488b8b6c8e43099c888471980da0a1c7238bb71b7231c419580c9030a00b4133901e821b04346c28c75178618c4671877b030e391c5e180c900aa06cc036802f01da0a1c822870d0e1e1c443d487ab0f4e1c8439f87190eea02940b1807d0ece0d2c15d4767889211c433c84a121f63a4a3afc481014a3ff439187ab0e020f9c009410d8c6206fc143805b00de1d7c65e8d831732312c01781fd0192099c121876b0ed21dbc3d387ab0f2e1c443b9871f22560ad403d810d06a204fc01291268ebf18c40df828700b606cc1958767027e0a1c037832b03fa09243b487ab0e461dac3d3875f0e0601540d9802501d2421480180c9014a40bc23885cd2246061c017801307d60fd464c51238b9a11c4614802d00260fac1fa8d08a0072df40c38b6c8ecf01bc6388cdd04ce03b40c382452112058a318c1bf0653016c801422180d20ae41108d891796392473e806d03660cac028829103fa09243b4876f0f561e5c39187470652372406380a50af233a407b806d00b604fc0e687671d7606042b881668af301b4076818302c50ca602d81bf027e03a4892422180d20ae42bc8d851c8e2f0c03681b300aa) (q (ReplayFast.packedGroup 6 0x129275bc265220e00ec6144eb183fa0334142879d18d207f41428265048643c4652479d819a061413390828ebf3aa4142875300d23ac46c28c4b1af207f413380c30382090c84b871f1d6e2e643ce904909521d7c0718da29d6f1cfc6c08181220d3ac6754875300d21c6463a8dc11d622f0c1c581c1209645ac7494eb181860a1439f8e15030207e4135803700f61c6c38f875720a61c2c10a90df056e17cc74c4ea99b0641b4723475380d20f943a98e491b1239f45e590a11b923af475b916d018e06a4036828b03fa0d2475480650e1a405482c903d04920ba435f831b01e2421a754c0d9051607f402a802b00663aa4234809304c6090c3cd903f0b9a42447c283e91d6145b60a6814719d2424c69c4ebd88363af289dc13d0e761c1a852c489096d1d4e1f280690ea6391c5e1913b19c645ac7498e99008e105420e84091d1e3a548528e90a10b421484f516b88363a6289dcd85069203b401790a11b82060c0a6912b0e1a1c3c87a9001023b15e408e90fb85c60cba720c0d9034611ac04847539c8203648b581fd05060f94034834922ea03343a98b9922fa32f402390931a46051c0d583110972098c04984691b2e00cc032870d20b20cc412447539c8203648ba916b00d21d4c89d90fa8973033406c81fd00aa0a0c037824320921dac81f867920a21de4848806508e2000c01984b908d21e846a7513ba126011c06c916d227544f60198064a27707f4141824322761dac8c18d62a1f706a406680d903fa0a0c037913d029a054c0a38d11195e016c0e585050a12344c68484811eca17540528d169c830f947208b991b46106c6d44e41a1f603548c2916b00d239043a95171a2c21c32720c1a9017a07f402a9177212639040a38d5d22f234c2720d17722b239048c350cd87460f62720d093008e06a405e80a9015607f402a828300de16346988e3d01e245c437186f3219a39028c3d1591c7145fe01383daa2ef45fc20d9176a30b1c646bc51838ef2460607887a0a2ff088468750fba2d60f94034834922ea43ec5cc917d197a424c691814722b236028bec1fd05060534895870d20b209248bdc2e9066143ee8ba916b00d21d4c87d8017008e418489e814d028e32ba8bcc28300de0994252c243209240fc2529090a27b456489e818319b143ee8bc909321f6358c0a391591c7d45e687d91778442345287dd0fb227545d60348719229635e27d8c2850ba219f47d890dea2e7174c3cd516ba0da360a3a9c71920da01a43a9916b015602a406980d917fa011c06681a903fa0154141806f22e61ca484b824304ca2ec28b9d093171603c40d481fd050611dc23c8c01180a1bcc8b8c37b064e0d1484482ef05ee0604096516f83fa0a0c31a512f80de44bc8b7516b80d241b438c875322d608ca8b7c729212e090c8b6c2630346023a897c47108ee11d423c8c0117e230140e7805f225d45ae02381f4a2a715c48a7c13d2132059288bc1a90ed61db481f877920321d44848816503ca15c41be8c0106e61bcc6028483027a2fc487fc513171543ee13190faa19b11e433f87290eb6191a82ac4711a1e11dc23c8d131a2e073c8974753835207f414190cd01a603645be8bfd030603b484483270ea605040a78b8b17fe14142c68c008ea702a405580cd03520154141806f06e20dec1be81e50e961d4c3ca867f08ee30143798c008ea702a405582830ea61d2c385905522c143360fe8283219a445c87f5145a2a60dc288bc0cd03520154141806f207e425c848913116fa05040a78b8b17fe016c0e58505229e30042428c04865b0cb418d50cd83fa0a0c86690ff8486099487f47338e661c1a87fc26320622ec287dd11b011d40c60209030a19b03340d48055050601bc3b5876d207e414c80c8751212240f48988b7d030603b42bc816503ca0c9c2b8837d06e630043798c050ba2300a856c19d03d51c6683681fd00de01a41a490cd01921c648a28719219a41b403490ff0156038c06481fd0506445c8568edb190e099c1219049212e1c7c254879ca15b43ec06481fd050601bc1a4838b212642b40e081fd187606c4078915d04921db480c816322cf06040f750fb83fa0a0c87d8c8704ce459c82c8242a1f707040fe8283071645848b38c29193e050c0a88c3b1942100c87d51678e2e0324133802d0f3a01ec82481870952343a88bc0c903fa0a0c8b39116a2d301940168c86a2cf07040648283071645843868065005a327c20d8ca4a2c307f482c915f849245761938370a22f321c133802d222d44ee06481fd0f3617ec82450ffa0da07f4866806903821d7c38c914b190d1d7e064828300de099c01690fe8e334334064906d03fa0a0c037806922ba45843af8ccd227602ac05480d91bfa424c69581b10e3209946d9471983fa0154141806f04861c64824903f06fa19fc848915f06f144ee8ae806f050641b40fe90cd019245843af8ccd0346011c06481fd0506023c1318db3048600c489d475f80aa03b4017814302a234ac6ff85090a0a37d470081b50ebd45961cd8df4a2c737f420d8e02a113058c8448248a2c3457486691591b65457e23b8e050de638028aed0cd00d242840308236a2b7125c7c1515981920a0c1329118a27b07f4141913d04ca3364076912b005e1c343879059200209248abd04d023944f606481fd050644641218cd90ed6) (ReplayFast.packedGroup 6 0x11c45c5805b01760734600847708d62ff285ed0bd21d708b464350bd9e96060414581fd00de01548318263048640fc84890bd21bb08b476250bd80b211c405d818120c6098c0208091217a11a4145822d1c423b8476685b9007e34e285ed0bd039a08b476f84771db542f611690f6a10f0b2483150839ce20604122828b03fa01bc02a905717b60cac0d98249207e42441898471171641b602d90eaa0af091414581fd00de0154034805920ae323419581b3049240fc848831308e243ac61d5057a0c60b247cb822d208343dc7624fa1836606c46a34e71830201a414e82471ce22f6c19583430c4a231a738ce711d4a444a738c1811ce13d2e0d981a91bbd3b760c09063011e2ea4023818316f9091e0348247016a07aa738c2bd20c5091e15f838f190e418c5e8424580d2360c723811d176e091c638824505363b747d08db920823d2c73880e521b939c61478e71035202fc01680650e1a1c3c87a904300f6098c11e82dd02c6059c34580f51cd216342a250418712392a7d0c0691b06391c08e8bb7048e31c41228edd053602fc01680e1071a3d2c1478e7100ca1c3c821807b04c60b7434590dc9e9701a4723811d048e31c41228d831e962eda7c8c59b0b7d3dee01680649e973b7405f8e1399d2384a76ec181030a36e40708ebb871a3aa60e081ea848b04745db824718e202fc7238d831ca209147544e6f817212da122cd831c8e04745db824718e202fc0168069048a019272dc53d02d109160c28db901c2061c66e81811ca206cc195828d017e0144036870d21ea41643ca8249048a003c13181690a7a396c73e82dd1cde106c734868b1ce2121473681c303e139f61c7863121f1396e238829d1ce211e42428e691cda3dfc7d086f6848f01a406b811d176e360c7238e5b1b72031c1238ea91ca20a6c73e80311c2539f606381a900a201b4032870d20a2407473e91811a693ae60e783709cfb016c0e580bb08e21c941478e71014a128473e4eb780a2443c3ca4ea99d421c340328003000a1eaa750c32b051a43d482c8ea9001e0922123c0c701ae06040c18cdd1c26011c0fd8031011e024403282630e1a446482c8281051a0a3c1238e511ce20c9c1648eb7039e3a8275bc3770de63a862358e7d9cda16347344e5b9c963a8408e8bb71c8e360c0348e5b033a3374076802f1cfa1c3403280cb1cd21d143d58e51053607043d18e61081239ba73ecd8301da391c87a8e7d1d530cac0d981629d4306047258e5b80d2360c723811d1cb639f68508e509cb72edc7098031051a0cac82b876b20a201940658e691c96035c1c78e6f082a396c3a381ea823b04747254e4986ca02ea70dc29b039e435a6e4c1cf094134e60fd8243208208523cec12f026e03ec18247538cea19cc2d58626823b08b4034c11d00d23a8239ac4811ec902960e5805b014901a608e80691d051c7e1d483dc8e3300b40c2871089730a142e8867d0c8912861548f90877b16943134221877a085a040c5ab0bd901a608e8d8b1d5207f4142806904ce090c84b871f018601bc02a811d0e3206a40c2879d0e5241b4040803917a23b348748edb09424122034c11d1b16047464387191d52047403483e517a208840a681470ea633c2110c221097234fc02387351c823b6a39ac58d1dbe10642828edc897312e406c8edb08363b8225cc1390442011c0d480cd1a723b746e484b904c6024c2348735227a3b326e4cedb0b1a3b7c20185011da934e60788221008e06a4066916f04c6024c39a80650066106476684691db508861108cf097973d2c2428f488ea7424c69f411d80d21d4c08e8e491cfa2f2c63f8e49051636246e481850182386c674c269220d2f2e73e8d8918fe0e2c75b8bcb1a72440c6744d39871607040fe828b01da061c7bd815102863ae469c85051d7606d4844832706e202ac0f9506d805a02fc8414f7b830e03b401680bf03fa0a2c032870d0e1e41648008243049209a48ab4eb787161d7e0e084a581b607ca08ec75300d23aa43af811d019a36140fe82851896099c1218d81006e43c46d4411d894a3adc63a811d029a051c67190931a6d04760168185035203341a4871100ca1c3438790f52002047467190931a6e03c47ad8162823b03b408e4eb7850a07f475b802d0f393ade1108c29212630ec0a3915918d1129606684a518ea061475b80371c293ade1428e991c2a07e4135807b0e361c7c3ab90530e16085487790de894b3adc2524ebda12630a275bcebd019a0a1475b8b6d04ce06148838bb09d6f000c01581fd035201b4066828500aa3adc13381850072090c81f9091019a099c0fe82850486425c38f8081209212842294ebd83fa06a403680cd050a01543ce8b6d1d7a30ec8498c29029e32842828509194632642408729212e42f41214ebd850a07f43ce81411852010c0788eb798d207f40d480cd050a42e41be81d9211207d41938eb1815602a41b844a583fa0a1402a8eb71d6200ac75e8f7b09493af65b68b8b006a424c5be44a5819a12948498c3b04ce06148838d30894b03340e984a49d6f07f414280551d6200ac75e8f7b1d6d3af607881a900da03345b68267030a090c8448327222d3ade0fe80cd050a42f48248eb7030a441c8aa86811c7d3ade64f8c6904ca41243408ca4894b444c75b84a5006a31a2252c1a900da03346148d0f04ce)))) (q (q (ReplayFast.packedGroup 6 0xc41348c3b224e317a3bdd09f0ef60192264c389053607041b8435b86b60a2c66c870d03fa4164121826304920c9c38987511a2a374471984c919e138ce14d80d7008e023c0c081e506fa38cc1b84e3980b6072c05d4d1599b21c3480a828b207a07f482c824304c60924193805500de1e5480e80d705360e2477182dd06e202bc7198d1501da132409e8d2a9c67068c7f74e2d81e2454a68acd1520aa17443458d1699b3427c032802b006600bc18bc3171c5a336471f83a3083a106c71d8e3909ea11a41ec435b85360a2c1c681c122e2427c0e0838d01ae0a6c82b84710176017c18bce33081238fa0afc0f5048a01a40af8d8f062e446c7bd835b0e193dee7bd8c4aa23703d40af8069048a0c5c625828b03fa324c6cbc24304d2360218bcd8f062e0d6c386914086b70a2c0fe905906b6092218bcd8f223635e414581fd1b2e4504386871320b21d4418b8248a283427c6c04d9781ae0a2c0c08d812232098c04780491b2e10546d4511b9b160e3c06b8d8f06263e866918f83837e07ca75bcce91c4931a663481851b651bfe88d8c86874306fc1d045a1987640ec657449f839a04fa1d0c38f03d5057e07a8245051607f403780551f4204e48a081b31e96127c646802d00ca1c34387901520b2410c800903d0492056c0af863100fa1bfc67a85a1023e13141dd83a10ba63c1a24fc1b31e960a2c0fe849f20de33d40178eb700c90fae87a83ea99270a2c03780550ed640fc82890532122019481e8471006600b41f485cd19263e0c64c5141848a03d47d091410272389414581fd213e3ade386901520b20cb681e82490d7e0cb2264c28b03fa01bc02a80ed005e060c032870d21ea1bfc0b284c91d6d450614581fd00de015419582490ed640fc82890532122427c032903d08e200cc1f485cd1c5a3e0c71943eb81da061c37f816500fa047c2d083eb09920eec1d0513d83fa321c318911ba07633c27d0c28b03fa3e846a3832b04921dac828909f1a613e867d0831301e24214712449f84c6446471240f5848a01a407a849f2179445e33286f48c6b121423b8dab0d16368a24fc28b03fa127c05480dd01ae03845b68ba9030a06a431a911597162f448498ee316fa0c9c07690888c6b06a414d828b03fa03c484483271dbe2f4224fc28b03fa127c31a90cb97162f44804c1cb0712424c7718b7d064e09243b690190af207cc5d4463597a20a2c31a8b6d0e0a2ea47fec1851d5333a45d8470587121c12602d0cb21dd18d61c480f103620a6c14581fd00de01543828ba90c6a422419391170486098c16e8371039e30047fe848508ee30143458bfc8c6b0e2438280f103620a2c0fe8edd04c618d2382d0ef03023aa224fc49f0e0a0a2c11690090e7d43ae2d285c2a01306146e8470585160e3411687051f2e060439fcce91c411c160e0838d0516432c67490ef1a61127e39f849f0e093b8e0e5829b1dbf0e241b8449f8e7e127c87544a18c9e189224fc05903960a6c05d84710516127c0d481b51c02128470d84951c0a37f46fa85d5207a1d943b786450cf6380a24fc05903960a6c05d847100820a2c0fe806f00aa127c39490970486098c88d4705a1d608b4887805905360a2c0fe806f00aa44543828d2b2012073c6b08edf0e521c9c84b875b0ea2092412181e5064e098c1be858d06e60b7476d86e30cf21a2c3238d649dbf073c6b08485090211dc6b28d551db61a2c39c4705845a443c02c829b051607f403780551ba2402405b81cf1dbe3ff4382848508ee090c7718edb04c61a2c16e836b0ea54026145806f00aa02ec238905706fa402288ac22d0082443c14d828b03fa01bc02a81811dba024424f8263039e090c3b5903f0ef242448a08d6108ee11ac76d470581e21c12887c1a9036234aa39fc73f220f0e3414d910383820dc47d290f182020d1282bc28b03fa01bc02a8729212e457a39fc73f0302415c877c1c1071a0a6c14590dd83fa06c40788ea1a2ba422239fc1c105361cfc69f828b03fa01540d88c87093f016403790630176098c238905c81eb091414581fd00de015403480f501ba035c07080e517322f6c5d48b6d1e962ff41958185211209247508003207e1c5c848849f00f903d603480f5217b059c5cc4247871e362a0b3c22d1b1503d6122828b03fa01bc02a8069048e42f47a590dd21de2f6c19587ab049203d43b6903f203242448878166a1df0a2c674822d1c414376039828b03fa06040c291131752377c021832b04921dac3ab83131a5644540968db305f600dc1348212a17b07f47ca90bd17b640ec1898b7d0c622e2a85ec28b19d238940fe87ab01d23e942b84f9580e606040c38e7117b6400c1898e7d1f2a2e2a738d0dd0ae23e5c1c78e7d19e115c611690f8848f091414581fd00de01540348e71048e3d2c85e8bdb06560c4c1248b8b0eda40fc02d90192122059c23885711802073428980bb17e20a742418c04a17b01a489890eaa0af08b469f42479ce209140fe8069048e2f6c5b687ab062603b45c58b7d037e067473e81ea848f39c412281fd048e32343d5831301d23e9461d42479ce20914034822d048e42f482b424780d208b47388245048e42f60ce90839d8a07f43d580ed19e139c60348245051607f40378055030239c48418f4b217a2f6c5b68ba90656060c1248b7d207e011c84880910626) (ReplayFast.packedGroup 6 0x54c0a38cdd1cd634d484985051ca239b43a284810a123982638c3af075a1ac23a2cdb903521d1418843a1823a2edc07a80691b52032c05f8e6918e20e847198cdc9b53392c03480f5023a2edc1d08cdd01c20e3c69c8c71099206046d4909b1ca136a61468e129a730e3c397c19d03dd0e8607081431c96168469a439980de0a34807431180de0a34195905a848b037475240f580d2091407a80bd06220e645e180c7019602fc6e08e9318ea0e8414d81c10f461cba1d0ce89062634dc74181a107410e66034815f062303d405e824500d20c4406380cb073235e46d18d39053607043d18d9f081236a269ccd8f062630166918d8b0b4306fc1c781f2873303d418880bf018e02f412280690732317c2d08d39191a07041c69093180a30ea69cc313176318c461d45a1985203b42d08d1719191cb61c681f28b4307f43d58181062616841d086fe873303d418880cb018e02f403483990e5a38547198dfc8e5b0e6402380f50622032c06380690e5a39046fe472d833a18c426490f91d8913261c781ee873303d4188824500d20e6406580c7013602742648ccd1bfa374401780ed03fa380c5d8818121120c9c7718d2b20be1cb408f84150812136c6f58df5009211a48664bb18536380c3a3c415081237ac6fa87470f4513268508cf10536070404e838d01da07f404d84c90f3f060475044c983820e3405e81f087cf0ea41ec439981ea0c4406580c7048a07f404c809d00aa13246ef8ccd1bfa0cac076802f04921dac8298703073240f41f385cd0e2237d2264c0f50622032c04c809d017a091403484c90f3e33c4076802f1d8a07f402a832b04921dac8298703207a0e641f385cd0e223b523cfc0bd071e3e0c05e809d0196132404c870501da00bc3cf8e251e0e2ec402484151ddd2ec60d0809d017a023c048826308d234e42dc8eee8f3f07f402a832b04921dac8298703062640f41cc83e70b9a3554388c48907e91c1667a8313195d13260fe8f011a1e03b43d58181062635741d08eda862301a418890bc87d716e469c431181ea02f4122806907d61324188871116da03045d48bd121261c145c54711845a38b4116829b017a0e340e081eb030243bc881809d190e38846b180c5006e09a476d8d3921d216e46a74311899238ec5e88047021602f41c49093171638f45d480cf17fa03c414d8389176207f404d809d017a0c443889089064e1e7a388c1811dba0244131846904862f943b5803f0eae1c4271ec1c1215938ee05e8e15045a37440678edb1c67011c7204e15833a3aea264c1fd013a02f42648e1520062db40608ba921de432a70ac22d1c2a38b664380c11ba1385605e8d17871a426a264c4c916fa44e46348bd1017a027404d91391752033c5fe80ed03fa4224193829b071240245c5879f86e61b8c870809f013a02f43b5879f0486098c16e86790d1645322b8cdd1019e3b6a264c0bd013a1324116829b03fa15c40e58dd1019e3b6c05287a32062098c121879b0eda40641648371064e15e468b85d51a1115c604c809d017a37440678edb1c4234fc02081fd01e233c401d85710ed64474121457183fa01548298703207a0e642e68f7d22a1132675d818121de0e3414d822d220634fa1f5c0f509920fac2b88d1516da03045d44d158086451a2b8c3eb0992091407a809d0ae22ea40fe8bdb065609243b59053062e03dc81e813f039a300460185d317e214242c58bfe8ae3011c8a343eb899201a412280f5017a0fac68a8bd1013a15c46468e251e0e031401b82691a723c042dc90e91ddd15c631885709a2b08b4318831687d7042c0ce8e7107d62f42264c24500d203d405e84c91a2a420a6cbcec503fa1bfa68ac24503fa01a407a80bd099233661168c9397b6406c5be44c9899244342648bd103023e548208f97210e44f464644c9899208b4634cb7d03062ea2264c18107d70e84116831797b60c4c5c540f580d203d418b83eb09923a0a3bdc65b0de91c662618544899336142648ce3212634dc07881b1210a3852388c181011e098c17f82128993361401780650e1a43d438884c91a6d1c461c481cb1dc60c9c2bc8dc10c6b03840f944c9805e0194386901d01da44d21f5c0f5048a0c5c0348d851d12132463a802d00ca1c3c80090430366015403682910e1a1e5480a83131a6e385474c81f921be174c1f58e9119c603dc318813f1b820734284911f1d2d13267448d8501ae0a440d983131a6e016c03680551c2a3a640fc8031213e1c3438790150f2a1c2486f84710b9a17442e98e9b1d220a7405d81bf039a370474b84771d261a2c7c28e8f0b72085413182dd06fa1c4486d81811fde338a1adc6a50db50c5e07a80691786057e1168e8281eb091403480f502be0c5c1ad8c4b005a0a2c0fe80650e1a41646cb435b862e362c06b829b05160e246c0909f06b61c340d3916086b70a6c145806f00aa446484f82630e1a0b743ca91610c6a073c6d34317862e0d6c71081a9034e0a6c145909f0e1a45841c68dd0862f0d6c0d881a705360a2c1c491610e1a427c032802b006600b401783171d7a30ea1adc35b0ef613241a482ab190e37441c087188ef70d6c264829b05160e340e091610e1a45a2264c1fd0516324c124832705360e2477184c903fa0a2c649824319b201bc02a877b0e1a1e548b081cf18d234c47168e3c99b3)) (q (ReplayFast.packedGroup 6 0x411c5e84361817a08b41c78b8b17fa03145b68e3d065b0c4c5ed4247845a2e2a0d6c22d16f906761168ba882cf02f40fe838f03d604e60c08cd88103047414581fd00aa01bc07a806902ce06740408d79029a054c0a38cbd1b4a348c84985051b1e369c0d681391b460ca42848d9f09021ca43b190970eb609241ae850b0ea636ac2ea864a8273051c69181531b4a14142c68da6810306740b3811d01ea01a4123813901020cb4849828b03fa01bc8878361016e140c0a38d611ac618d47b285d1099118d624284c989923592281c361016e443c14581fd00de380470184c91c0a12142e88f64899303941f5c68b09790d86887829b06c2051c69f8d610712415c24087a31aa90d8614d828b03fa01bc3d184c8865b424c0e7829b221e0d840a981471abe34fc1c49057065a1bcc6b2848307d50d860e7829b01ca34ac6348dd102960e246ff8e030a0237d424185d31c0a1e6c3458634810301a407a811d02ce067409c8247051601540378f4b01020d840e8874702a61cfc7818f050a061ca43b1903d0a1243f239fc139048e0d8405a80b703a21d1c0a98f4b051607f402a832b062209243b590530e7e142428587530eda12142408f348edb3ccc2418f4c8ea71a2c37c80b71f12173486f473f9e922f2c240868b1e62145c39f47479e9607f402a8ddf1c020c442408df50a1237fc20e8e028e7f1be43a9436186520d82281c50909023be21b0cf4b03fa015460283111926051c6b08485090235946aa829d0f4502060ce8f4b00d203d408e81670272091c0fe805509160d8405a81cd180a0c446498153028e357c2c285030a0235542418d650d1619d404086728e0b16cc864436186523d2c072828b03fa0154602832b062209243b6877d1926054c0a38d5f065a1b8c1b0837d0a0235542418d65053a1a2c16e8d6304c645ca196c48b01ca161c28085631aaa12ec241868b1ac904e609c832d0396458c0a38d5d0836358a196c139048e0cb4194829b221e1d1c0a38d3f0e7e1c123a3c29b18021d1a196c139048e424c09c829b221e0cb463481470e0a34fa634c29b0e8f3744382c38920ad0cb66788c688273091c14581fd00aa01bc7a587470e0a04e40e68cf51e023c1423b87290ec6425c1964cf583fa01541888c0102a633d42848d0908ee12047974d099e8a11d47994cf59e8611dc7a44705848e1d1c7a581fd00aa301438281d099e3054c0a38d5f1aba11d41f54ce98bb2177c3584c93862634aa3a3c3291e9607f402a8c050622360c6028f4b0e8d31a66fe8d2b08ea052c6fa85011bfd30166ef81471a8d1d1e0fe80550e0b0c441898d2b1aba054c23a8d5f07d714046aa424784861c141f58745048607f402a8247180a02d40e68c6901da053481d87ab1c06317c0c0874698d307f402a8243199a34240a985091a2130167a58247062211c4072824300b630140a681511bfe141470080bb090a0a747024c05848633340a98d110a0a142468443eb80aa07f4382824307d61d1683090f11dc50fae1218f4b048e0c443a281cd07d60534600cdfd08ee38023a2c4710486016c3a2814d207637f462f847901ae381414e80ba8e8b090c66683eb02a61414688470599e205346e843eb9802343a123ccf5029a377a121c2431a56053465742438286051c666419d82ce047414580f500d2090c1f58cbd048e1c146c781c103391c16123828b033a0c4c0df8d22833b03840f58181033a312c6748d8087d703840a18c04848701a40708167023a03d43828c69213601a407a811d02ce1c1463483eb048518d613182dc87d703841458635016a069c0df81c307d607bc0c0819d0e890fae14581fd00aa0cac18882490ed6414c1898d611ac612142408d651aaa40f434585cd05ba3e141318d4f1a6200cc1f54c69871a31a2121c06901ea04740b3870504861c140e0838d05360a2c07081eb0302067484990dd1925090e634828b03fa01540378d13034e06fc0e18da91e023c1423b8729212e090c131906f191a09a47124da983fa01541888d8386261cfa689c0e1051607ac0c0819d0e8a0a2c0fe87ab01e218c4649cc3b19d234c2634c38f1cfa3b12396c38f01c2067402380910ace1e72382c0e10e0a1bfe63481bf0e5a1c1476281fd19261bfa382c0e1071e426c1c7863503fa06fc38280ed0286351c8b387aa9a1333d46898d09036612041884c6998d234fa649c1fd051643dc67881bf01da4492634c14319e1300623b8d128e7f357423b8d60862f03c40a187ab19e9059e08e828b03fa03d4034831702ce2e645d4873517321cfc1458c691c82300239fcbfd0e7e2f6c1458c9301ae3002649c28b18d206a4600828b03fa01548974c69808e30067fe8b6c8e7f06a40fe8055062211dc23a8c0117e20c4c87f4735975206a45be8c690282445464944c99c0637d470085d3036a1cd20b3c069023a09140b380dd051608b489891130e7d0c5e08e828b00d2038426490471b060c5c6d44cdd85360b7218bc1c1037e0c5a264c0e103fa33745cc84c90302345c64944c989922f4266ec16701c233740c0822d1a2e420a66ec0e1045a33726d4c1eb030206747548b6c9b070e3473e8bda8e7f1cfc6434d35a106047266eccdd1d76365a66ec0e122612ede1168b988e8b3adc64643a197fa08b476d411d81ea360c08e8bb700a20e846dc80c7029a) (q (ReplayFast.packedGroup 6 0x3fbe0e08d469fd73d2c34e860e9f431ad436744df8d3a137c2df4f9986461b6a7cbc5a30b853e562fb8f7b8b3616ea7a6c2f3024a0c227a5c5730a893d263158f458b3e183a7a1c08d04f53cd61a983829e67012404b4f318ade1652782c6bf0b3e1a8a781c6c71fd53c061a486f69df30ba41ae8e3a9ddf1b1436d4ee389521a0a61ec59b0d4530e67718c3d089630e2771c44d089e354276ec6c30db53b561cf900c9da312ac2c84ec5878e16ea75ec2d70d293aee31486e89d6f19343474ea9876e171a65accc5196a06146104ea1822e0bfa74dc11905fd3a0e0858e829d331a1474bc6290ded3a5635c86d09d230b84747c11305fd30fe17082fe986b30d461f831318893a262ce85bc9d0714a43cd4e7d884a183a738c52b1b5539b6261852b022e139271fc23f066935ce1748e3a998f0ba47364cb789a215fc2af4c59996e38fc663818718b132de65b8d729cdb05741984e6b8ae6151a734c34b070539862948f609ca306240c18c4c9c970aac3434e478bfe1b3a720c64f0d2532de65b8189188938fe0c181851845318e0c38c628a87150c2cc86a29c7b18e47f64e3b847e0cba102c205040e1ac2719c6b1040e0d12716c06f05061ca23c6c47b073e0fb43c684309c4b039425d4e2188fe0e7c2ea83ec9c2b11042b184469c2701c423e87949c0b0a440dd87249c03071c19d81769bfb03846984df581c2070c05d4deb9da2103c7724ddf8d6e1b426e0c5f90da1363e02d8d8e9b73148c26084e29b6716742df4dab898613926d4c44d089630926d3c2b10701369635d86ea9b2f30b40a58c129b1f017c28d4d8b892e1bd26c1c0e301aa30aa6bcc501075e1bd42ec83f49acb09941204d638a02179a6b0c5e3044d357e2618f6e9aab423403d4d47854202ea69fc6231f6d34e6082833902fe15fc1b94d3781d603c460a4d35820a05fa698c1c1017534ae029900482c703ac0c381b121c21d0c0b14d2383f609a41204d17815a02ac37986729a2b0a0c15a9023048132be2478cae9a27071c19d82a106e1344619d8fc29a1301e422c4cf58c2233c61a4823b067d338e34b86e699b3166c2de485985920e5a3f7c3230dc104de07c8176826304dc00b81308f9718b4374463580d618d43f7806d031a076c3e546358aca18d442c4ccd876e13aa65ec2a106f132be1d583f487c31a7c2df43d787ae006c1f04c938db21a942e24c6985c20bf2602c5730b253006038806b17b70f1c22b4333869a0cca5e8c5310da52f2e16b868e9787132c27c4bb785c20d4c18d4bb18d5617125d4c25306892e2e316861296fb169431048718a521eaa437c2df05fd21b62d480288c6b18d4438884580da01c4418c5730a91208e0368071048d203e35083348f571ad4369479f85420dda3cdc4e50d321b4a3bec1e10b2d1db62d4902a85a70b0416947538cba02ea3a3c12906111d16158826e8e8304640c747358d921be2397c2530c4518d631a886d0d9201b4038806f0c261854314869d0dee152c39788591046159439a473f8b4a171239ac3610fdd1cc62bf86f88e5f01b4037834906660d9c407472d84a60cfa31ac06d00e218d439687ee8dff3f5422a46358c6a0d8441146358d921bfc40783670df21bdc2b7864f10de18d403680710a911cb62b48565108a091c42c46ff8d9201b4038806f06660d2437c86f70ade193c2a4886f0c6b21642d0856310611686038806b074115c618e8fa28a0701c4037831689930b241c843a1895611521b0c06d00d60cb60ee818c862f167430a42478986152a121c6c90df9088602a87870f061d8c392800b21bd06b606a80ba833b070c07190d482cf16ac310415f98be11446f5413980820242090c1c501fe05da08ec5591ec503d636486f68137071409f406984ca07ec824406380d203d40318e4702be2f0c04d8dc102a6051c74a87411a6d026e741809b023a18c469b411d81360e3c07083131d1207040cf81ea8137057c5e18ce3028634dc07085a081031cc43ab870304420482031c0f500d2047404080bd0136031c0658063017e04e46fe8c5f1ba20a2c0fe80551c6635e41218ccd02a237fc0b387451bbd059e076806f06561eac124818102261dac3ab87031b66084c131808f009214248b28dea827304e46c5813902ce321c396872e82cf1bfc09cc38f0272312c69c8cbd02863e8209cc38f03fa04e469c8bb101e207cc0f781c103021eac646413983fa3e0c0f981ef0382060418b8caf2036351a04dc069217a026c040811d01ea01a409c8167033a2f4468a8080833b08b45d480c11c662db20b3c28b03fa1cd411680bd03ea01047164139813602040348571033a08b40678bfc813704e404d84c88273026c6c5809b010202f408e80690272345c5e88f990082365a09cc069035a441c040809b0a0601a404d8bd1035a04e40c08d348273421c7cb409b80d22edc04d863100d2020405e811d051607f404d81bf02ce08b4804409b8102026c05e811d051607f4034838f0272411c5c580f1065a0a6c0e0879f03d504e61c781f303de070409c41ad810201a40d680cf074106b60348635035a020408e836100d106b603486350102047403481ad17a202f48988502835b091c0d681c1045a0cb20d6c1ad01da0e3c04d80bd051607f40b381eb05361e7a31ac19d1ba10d861b084c88a073b6c0628c868993) (ReplayFast.packedGroup 6 0x23c131805d00be01645da827517920a1406682b6970f06245c34bb380de07f43804b87818201f25bcc56b096d214689c805900be016c5c4838b17b201741898bb4904300d40c3811e833f02cc053805f00b221448be90f71a0e465425b819f1cf22dea0cfc0b3014e12f402e805b00b212048cd8b7917662e1c5f6819f03722e948ce8bc70d1620845f7519d8ba60a14066822107da003400890cca33702cc05384b700b20fec73c8b80a327017c02c9192a32b43dc6839194a333017c02c8ba517560fdc5d3519580be01648cb919517c5465e7a08bed07ee302a8cacbf3081a2fe28c9d161179d464602f805d0d9617b28bcc05b00b22e1c1fb8b8c9e8310047a0516587ee2fb28aacb8707f62e42683d15522f21054683917d00be45946865155a2f210542078d0722a9463e3868064a31b09ac03f51799a0e43dc02f917923173c5c20d8f1aa2f3017c87b8d0722fa33f48b2c0b3014e12dc73cc4f31cf1341e8b2840907fa43dc02d8d0722f2051c6a95179833e37ca8b2c85121ee0ff42018409231606e4240918d1e4e1eb402f805d009e397c8bc8eaf0d1617ac8b28f2ca31b43dc1fe8403081202cc05384bd1e4d462e02d8d52a1ef45f405980a7004200548c6918b07b213d487b8403081212dc68e50f780b2008400a83d909ea02cc05390f7096e2dfa8c5d17d2316463c8c691910812119c68e519180b2119c5bf518fa31a016420184011701463602f8059230646348a8cd0b22a22dea8c6d17d231721442b78021002a13d41ee91870b89462611f8f5aa30f017c02d86ab0d4a148a8c2c62f06a63fb28c1c0b3014e17ba8c0c6af0d52148a8bec8511b1f15bc6c7517981920a148bbc7951a561c340018064a2eb10142088be2a2cf017c02c916d22cd455e8ab8f19083a3c6a8abc41322ad45ce1fe8409080e3ca28b8c1fd1ec945be1078300a2db101c20484031ea145ae2e890c8a07b0a2c81e51698626399a8b3cfb3181a017c02c8fb307fe302a8b2c5d50f91457e5fc83f917d92fd68af8bf496df2ff42278b6ea2c7374c2018dcea2c32f5c1fd8bcca2bf2fa41fd8c0ca2b3102436a5157882a3cf28aac05f1e75454e8a9841908363cf28a9cf37083a3cea8a8c41b1a19453e890909e90a320dc42885909727159c29d48518f6602cc057805f00b61494298852710a2146c5c985610b0d2086314805f00ba173c2f587c903c22f2c4104bef98220fec5f750e18faa1b4c7f286d50d661f2430190e0a29b168c2e2514783c63d928a0c6ab0d4a147a73cc01d002a39e27acc06d1eb1445636591148bdf119c25b45eb8bde1a942f55139815e029c0f95131a26210541fe8ed8a2633b2c2048ed29aef0ff4767483780be01648988837179e106c76c4d599ab235dc0c38c5c9ab306240c18c48906f20dc207841922621ecc02f805b227245040cf8d59224e35340a38de8833f02bc053819f03d9450689c8837083644c402f805b2282050c6ad5141a26220dc20d805f1a1944f602f805b1a52050c66550d58d96435289cc837083610643d986d50fa920de25387b3227214c429388370ace214289cc05f2262016402e8bb500b62e2405780a722722e9c0f9838b06262f6289cc7b300be44c402c8bf50a76016c5c484a717f210345f1912716f605043ea87bb0c060f3c3e3513583f24332898c40308020ffc3d98059181a14ec02c840107fe100c60683f709e22fb2897c5690a75449e27a853aa00f06c48035125815e00742b58178a1ff130c2714b938d9244525b9cb6716ea2d8c0c28b7296cf43fc5b38187172543fe0c4818316c91f3688f8bce8f6744647cd90ff0f6614e405780a703e6007400a87cd0f6e1f440a090f702660c8488ec05f00b22f3c2008bd6a1ef017c02c8b8108022dea3e8c05f00b601645c8840117111f3602f805b0836100c6ad81471bf51ede02f8059175e10045d347b38f6e3e6c77790ff223a1b1424d87d121ee1a3432787cd0f9214e42bf87bf0f86130c19087b30fb70b8478247b78d8a1edc3ed511f8806103c765511d80be016488d8f3f08362fda88dc4030802303a88cc6c51f3137e608b84ea9ab3017c02d84031ab2051c6fc47d1895a1f4210fd09f0e1a087c3ca50ff8d8a43fc36c511580be016c265851ea2271aec887c62f0dcd44365ea81491709441e0a08b84995b441c0a3814d1959441e66281431a4d1fb62b587ec9eaf2e340a08b7e9e830fec5f34e7b8286350273cc56b025d39967a08e791cca173c73d4f419eae3cfc2e88f409eaf174c2ea8f568f6f3e643db910386a63f6a87fc5250b2143f61898de6a1f3051c0a68cb0a1ef017c02e86550bdd43d62048d6aa1e315a4877c56b07b1438686a87c6a1bb0d9c1ca48198f7e078440c50db8d821b6a86ac05f00ba168c2f650cd850a3d92865c6ab0d5e0822864c1f9217b0a4c86f50ad9f3e0fd2850c49707e9423633085ab0bcd421e05680ab0de619da842c46321070e9421f45598ab205fa837c54102d1417e02981b90e51416e26983b30d6141560d880f1030605048a750498d624106249861920770ecc220502ba05640c4443811712dd40c6089811911dd40ae457893b022a2882811c0790321406e36086d8a01f1954804c6c70de91b3e35b86ce86eb17fc1ba44e7878a139c34e85bea00b0f14801c59d0b753ff61e086030b75))))) (q (q (q (ReplayFast.packedGroup 6 0x2f0630d8fc497770a7c7b54bb3845a1a425d6c69d0a952e7e036806f20ed2e3e15180ba970f167c30a4b85804e089a5c1c6a9067d2de66b186d896e30c8c86d4b6b8d863e625b3c3670ded210e35685ec906f0bbc1a047ed84ca442a3eac4930546187433847d18932073c37985868f931b24268857f0a311f1e1e38db287d30fa46318d7c8f7f18042fd8605167d1eee20184da8f6f1edc7d947998f6e302c3cc8c0c8f6f45b48a940bf962a0f1c576402d805a02fa2acc1070ab104e606981388f5f249c49583c712511eb62d780288e030d141bd46d78c3a385225fc1ff097d02fe05f8d5500c91576083855d02fd19be248855b0b0d19b62d884350c41086e36585e6833f072c1bc411f8cda02e433740b184a609e2040d09902d100f601e8080809f0b84351401f8baa42f200ac05b023e007c00a804f080e10246b6404f80b601645c784051721005602d8059003e047c00a804f17061c040cf404f8812016c05887011a5d005600f811f002a0ff42018409009e016c10d84671aa5086e02d8d6a809f1024201805b0166029c25b8d6a802b007c08f80b3014e008400a821b096e2dac027421b803e016c02c811f106e2e342339154833f1f445c640b180b6100c87a404f80b645e41fe84031aa1007e08f80b107fa100c204801f1e4e1c040cf80b102861eb408f840907fa007c02780eb0166029c02e84bd096e159c29d87b31be6397c0dc8481018e2f046958eaf05261a2c79640b1803e013c0cf811f0162050405980af014e086c29d85690ace07b425b9198843702cc05380590a721ecc8cb856f093612dc8c39191043502c600f804f033e1b5c29d87b3016215bc8c346d7815e029c02c801d002a15a42b3856103da1ebc0bc809116cd02c602c853923221efc3e485c30f8e0f142fb8bec803f1edc027811f033e02c400f814309e2008400a83dd07b2435410dc05d00b2086c36b85d317721c045cf46d7908604543f6421b80b2302c3808bae803f013c10d8539003e013c10d86d7076e149402f805b0f7e1ecc2b78db88e2f0e2434a421b809e149487040b1809e14940cf814121c2067c0a081d3009e007c02f805b0042005436b87b30ade14e429183d909a24494058871704351ede41b804f023e13c42018021002a0f6405780a70ad607b43db477f8ab605e239bc1ab17651c5e0cf80eb17910fa60c48183189d013e6c783e9009e067c0a187b30fa90fa608f804f080e4562027c19f009e051402f805b0a3615bc3d985310fa9086e085805916ce06943d7404f833e03ac08f80590e2e2e145d681ab009e11d41f4847b180e1f2409e8bff222a1cdc5bc87bf20862fa41df803d0f762e1c22f8b70809f01640cf8b85175a01745dd811f0166029c0278bc7181a0fec5f48b790efe2ffc5b8839f0436112425b4bc780b22eb441b8c06976703346954b85823e1c048b3471780b2047c0cf8141175a1c5c5f483f70e02301a38bc059033e05045d680af014e008400a90f103d9007e0cf801f00b2047c02d8717170a0ff42018d3d230639ea38bc19f003e050c8c98059003e067c0a191831765007e02c801f0e2e2ece88e8bd28e2f016400f811f2306458210dc03500d603ac0d58b8701821c6c38b870304361e523bfc0b3014e1dfa00fc11f0166029c02f84030812007c05f91311dd2322c3bfc469096d1d663ac82148163008400a846d16d5007e0cf802f00ca047c2048403033e00bc05980b1014e017c02e805b009e007c386870f0efe410c8988e4d1a8a3ba407584b70892116c2348ee1191611ec1cf842d00fe2ecc304826304b63a1239ec0eb027917be0dc813c823f017c39e811f22621cf402f811f0166029c76c841b0bde3b5a5bcc021002a116c7bc856107b1047e39e811f0e022de41c5913896f32de402f805d178e399c1898efc978f017c02e841b1cc60c4c77d4b7980be016c5e7485185620e1a380c0b3015e029c5bc81ec89b7462c20784151e75047e39e819f00be214408f84db1bf6017c05980a7083612dc6fb44db80be2fbc6fd411f80be016c69480eb00ba36dc085913d005e013c010801518ba01ac05f8c6f178e1c6c03e84491b62427c0fc870f0e0240041dc811f1bd2136c1ec4bc780be317405f810b227a2f1a637c05f18ba016c694805d1b6e042c89e802f0302356463783131bb931be00e80af02ee0c9c02f8e011b7e31bc1348db098df017402f8db703fa0a2c05f90b504812fbe20d84151bee11a46f44bcf9aae106c6ad4bc181d62f02428c83710a21cf40cf805b00be355c075814d1793031c0179122978344848954b6b89e20f62428c73d033e0534063802f016602bc053805f003a12dc224885116d615ac2b1846702f235645e0841517921c6c5c38c9c979305340638bc7805e44b25e0c0b1015e017c02d8c911a9a36545c3910906263bb25b5c0b3014e11ac25b48518166029c25b873d00be067c02e885118de11a472c84151ccd214602d805f00ba34cc07580b3014e12dc224802f170e1c6c3bc87a08e7b016402f805b1712067c5e78851174e06ac0758141027a1cf4385873716d62fcc41bc58d106d2dae02c805f174e02cc05384b7097a19e42b58bc1006a00f45b5846917c52f06224904300b2017c02d8b8901d601745da804f170e2dac2348be308be2f1c5f88bc1073a2eca5e3c0a7002a) (ReplayFast.packedGroup 6 0x158c01c823b083e29b4101833512921adc1ba497f8d9614621bac31706ea26145c58b5302ba29ea4a4c335175a42047db823b083e1adc18b837516a6184c30a862b0b3227e488e815d130d0dd6585898b06ea29da19ac23b083e0cd435b831716522e2c5964335975a42047db823b083e1adc18b8b290c261854315859913f22c92101c56300720cd411d897f0406299c4cd894906ba4382533c23b0d6e36fc53390f714e9080e5d68203047643841a482428407080c11d8dbf14ce2a0c26181190a5213924bfc563007225fc19a4dbf82ba41da536cbad0d1e1a3414b8487026925fe536897f15fe354e08c9078975b124c151813496a72eb430a43358ac600e435b833493f31b1c2f846b78d6e098405c844713ef0ecc5ae499f852e377235bc2070b890cd611d841f1af21adc18b833513ee28b40ae893a8d6f27e4518893f06eb057412342038d8236dc37a82a1092604d61308027088d00e61258deb0ac600e409a8dbf0476107c10183750d6e2d4c30a8697133d2d4e58e86b5133f181436846b796362e2c591437586ea3edc11d841f16322c8430b8e7b1625080e101824b1bd6158c01c81351b7e0dd411d841f1aa6267c35b86150b321a742968ee08d6f21c47db86b71cf62d4a35bc6b71b81267e43890bd133d354e11d841f1aa63e845c586151342166434e81191c1d3e8685e89989cf7168c10d4d53966e2674261811909ca14bc48e42038ac637ac09a8dbf0476107c1018a2514562e2c5134203883e08ec6f580390ac604d46df8d531cf63e8430a86970a5a080a7d0c87114a13b8675484e29cf7107c11d8dbf1aa639e64388a4c9c8f071407f81789c1f3aa42744dbf8d9236fa6f8ce61133136fe37a84930faa111c2d183b122652d761d285c2966339845124b2786ce36fa09ac0391bd6158c20f8b31047604d24c2c3171716263a1bac4930ce504d670781351cf60dd4593898518ba0c5c4c7498597162612593c1191dc243521bac31723162d2a09ac13516322c7458d8375161104d609a8b27133626646f88988964f04645ae85291b562cd47d08b2696bb2d7c8958b32826b04d45ae4e0fa13229345258a3b149228946f8c6b51c8d31967eb896e966336fc8a484930de2111c1d883b32265265e0ac8340908f04644c8463789aa03dc29144af8b46460a1abc1dd032107c62cd85f30b7504d68958b30807304d4249848708e202dc0568563227237ac7db841f0892119423090f10b9608ec01c8e7b062e39e48c68b4b22a6263a01cc1f1049608ec131919122aa265c58c8aff12e62a74423857303ba38247078df118ca12bc31b867f00723e041ab8384932f092c11d919122aa07c44cb50f7878a046426184e8932f265c87b912b1552454e0ee85271bf9265e4cb8abf1686454c5985155966a266c58e84c3023213942929154a32335e48c88a4ca1e304d405b80ad21e146468958a30a31b2e2c18b918ba2562ca28bec4c322c3166c086c2e1021943de4bf89890ae612b41e28f24a1e30b2419181ed072d34868c58b189a0b0ae411841358ac6111c012801b026a0e941d991391bd635547db823b083e119422e91190b86460c69091611dde43dc0f7907d21e234148be84ad1a39460e36185e6a1ef08b413f4d21a13243dc18b8e7b17162ca459e898b0ae618e408c8d209a0b2d0c58c8b31230634128c5c62f1621460e4cb8119163143c68788ac313360774667517d98de136c5bd51798c5a18e458951738232045c448516d876200943629167827e148a8b0ca49149a290c518862f0ae612b47aa51398d821bd4249844707620ecc89c515980520bdc8abc4d50d61455636285190d5e3d8c8aa47b78d821dea3ccc7b70f3145561bc8340a2a715cc0ee83c51be144f608c8117110144e636091338d620cdc37c51318ae62cca896c573220544ae2618f4aa24b149428c4deb859a448a5eacdeb17a934162b983c51a0939ae2618e6aa247117434a512189261a4a88ec3170c2629dc3158a72a22b0b3c13f51098c562c5a87bc31716962d043158612a1330c5c84c50f5859209fa878c4ad16b9438687d8948a1ab0c5c5a68b8b169142f608c8c3ea16b046427250998c2629043168a3c9f4317fc7d0506f8d3e0bfa800c99d02322c7a7f5c62f1fd93f16314868e9f67166430a4f6b82320c0230bc6390b3e185a7a0c1dd1e5b0d341c14ee18a52397e72f84e49cf70c5c5878b8b161539e618b8ab917162ad2723c5291c8d399e1e28db29cbf1a7430a4e5983b62352726c11909d5381630090049bfb12b42cb4ddf83c221f26eec2a30d1d36fe37d86f90d8e1f526dcc11903ba33426dbc6c10df136c60ee8ac49b2b0b3434a4d8f890a3e026bec2cb04fd35e65108317144935b61a483949ac713946b0c6a105fd35561518672866b185434f859d066a27da6a9ca53149e2e2c5254d518a5214ac45b4d4d83ba165a6a2c5071af10e660d98398862306cc18846d789261b5a69ec5f51bbd34e61e08f949a6701547024d29839e34e2683c0df1d491eee24d87ba904303b44104cd9806e4632637c4091e81318e8b9915698bb18b47f54c4f836a41ba5ffc29b1bf91ea606687a88f4f06ec3d347a580ae1e92337c1c90cdd1dfe0e4877e97df17cc66c4bcf854e35825e4c1cf2265026e07f809a978f0bbc19f45598392156208ec1c90239)) (q (ReplayFast.packedGroup 6 0x1c5e3608e0f0de9137e26f911d142a34f450944df935634f44d640778aca01dc26f8979126e25cc20f8a4112e21c5c8a6896e8e2f107c4b98a4112e22e2c7ff86290bd608645e5896b129d137e824846500ee137c4eb8ad100f2107c58484578782115a26fd04900ee4664232841f1716137c4bf892b1482263c3d7871723423ffa38bc41f161a2b3458380790d86155422a86db0686126c38b47af883e29044c78963041e3ffc31489d500f211543d7827293ab2e2c5678ad52306407c81d496397162c345838a99203e258a4c7cb8b083e274c4ec89d51ffe1b0c314868d234a179a4bfc9a7141e288437fc0791ffe18a437f44df89be24ac35a897f131e01e47fecffd08ad138631484e09ffb1b4c20886d0931f3d7c566497f9482274c4ea8fff0c5217ac4bf8bcb137525fe10c896b85c23f02495cad713b62c3c03c820f1ffe115413986290f5f126c270c2ab0d21137e5078a210b3a3ff203bc5651716119403b91a709be259449784e120922622270c20f078e13844cc85bf0d3a166c27189910a4a1c82270c5c10bea16fc4c8869d12fe138a26fd04908ca159403b91a71716107c27091a7083e1ebc49584df10de263c4c68a4116d6261a26fc96112d643c42ce820f09be3f5617090e692572e2c20f892b10de263c4a9898d1482407c4c3896388821b0c1d985e70c520cd2495cb8b083e25a44b0896b203e3ffc52084410c52258c1d991828f5f107c493892b0f5e3f52270c56509c246a28d5c9611ebf083c63444e189c221bc4c78a411ebe25fc4c344e192c2083c8b78f5f09c236ca8d4c565124e3aec49551a7883e2514491893f234e4534520893ca34f107c49f8935127621be1e3831708ae09a43e3407788ca01dc85e886ea23b01e41df845690df107c82491968aa30b5c2a8407780ee466408c855510de0d12878c41f223a29048b78ae721e22b828d2c3b31cbd44768b78ae880ef01dc824c9f7209129062cf86390c1d01de8cc8b8b083e01dc2aa8343068a0d2435486ad1482447475dc3c71fa929065208a3f1c7a1af451c8ebb23053f567ff86291faa114a8d1c6db208b08a43474077a3322e2c193841f0aaa0d0c1a283490d521ab4822911d00ee0c5a822ca410d6a38f451c90450dd146863148bcaa23b287488e8fff208b18a42f34077878e3ffc14784570f8e01e403b81fb208a348a8cfc757042546762c484eaa3371304272519988ca407c2208027133f267c12d5197935e28ec50b83c7232b01e422b519385561a3a8c8c1dd1e693f962948fe4a31b18a48a4518b87024556155827888cb119489c515385a209e289cc2cd04f144ce31c8334a24b0f1c83e512181b202427afc6d30d321ad436a8f5f09c616e44c7511d9426285487bc6391ffd43c639085251ac511962b18465059a154430950498882407e2438d7989261a32547c3490701211e09c827e8c2727dc2204551890e4482232c46505a23f146bc841f0ac62a3c2a884651f8a184c168901f163a2c6c56886b5108e0b8436885b905f9407e11d841f062d35e65b58d78951f1544232861305a208ec2b18565083e0c5c54790bd12c9154630985650aa22c2485e89888aa3119411d855092ff14944bf455185a2107c2a84fc586ce1be42aa8fa18d523eea309c4650476158c20f86129cbf121c220497f89a225fa6bcc6950d1e121c872461385a235e43098317142e2a3e1e3884788a61f2624d86948c270b4451d85519f8a184a232c23b0ac62e2c2b2841f151e154480784651cbe0c5c3e48b1b1a7a2c423e4c3171f42403c3e483170f3634f442347c98a4a1f2272fd00f08ca397c58484d10d92449480f4e5f9cbe2e1c5834e5f970e42f44c3446588ca397c18b8e799a7a290a2a8c6c11b6e1bd419b85512091397e51d8b8714712a3e11d85631716107c2688a8f1cbe0c5c56883c121c1397e5848b87160e185430986cb0b321a5c3148519230614943698b0c951f134473c824b0476158c5c58565083e397c8788a8ea0fb04646b0cd6109d12a3e18b83d7026207bc83e8a8f078e13aa547c965151e0f1487b4e5f89a2092c11d85631716159420f8e5f21e3149428c851b0d52067c2aa83409cbf0f5c09881ef205643c472f8ab313120efc87bc1dd199143c60f78961151a077484cccc919960fec669501fa1e2407c5a290991311407e30a869d203d43c65738961213304643cd4e798476158c5c58565083e39e42a886c50a32149484c50e1894e114a84ccd79213224fc5038a1721ab07742538596a1330c5c509902b1fc30efc2754e79883e158c11d84651af22e2c73c86130c2a0c5c31485990b3e086c51c4ee186a629325c5c3ab091e1102232ca3f062e292a01cc03908ca2e2a5c1cb830df139ee0ac85489cb315cc1a98fe09c1f18a47ff4deb868a377619f81c702f137061bc833e97170b3413d4b2d973e202a42dc06d00d61d02425c85b048e212a594cb2910a912be035806d18aa312425786350b9e314a594c82310c5299e0548a66964b1b243584b0b83b6165a53ace5912a529b605b8378911707744454a6782f202b4012844693f314c47b0499b816e04fa01cc56b00712616011802504c202e42234135816a02dc09a40b3804a006c0994021804202ca4a4c4d300511ade28c86ab04350dd6166827e866b1af4101c3530dd102ce05984468073) (q (ReplayFast.packedGroup 6 0x396435e857305c2438c30586e6a3fb10342c851fba3f62c144c78b02a3f727e458d8ad523622c8a8fccd3d141d477e8ef8df10032009c8fbc3d90b8d47d6735824715f210945af51f389863d9a8f8c019004e0f628f7cad7160a47ac58e51ed808a08ca8f5c42516a547a61df8a8aa3cf477c2e251e5884a114a8f1c5a90b4e470a8f0c3bf15b5461e35e86e89f3f05b40b581710b52169c7cf91872385477e35685a91be1477629885271451476e29388f6a3b3470419f51d780e611628eac44323a7124424986fea3a3167c3158610a39f18142fd8a46a39b18b48e5c6bd0dcd461e2c39186a39314e480d51c7a3820d028e2c4cb1649470e8e0802902da37c26f2d1c31e16163c6f251c38b1616246f04f0f9bc63c242c68f0ea3830bd417b802893373edc221899b0a4546fe7d091b4a37b0d9c8ddcfcf068646e615186f6a36f0cfc5e086b0a36b0d9c37c51b3874a11028d8c4251cb146be17a85a90d6131762128c5ca35b14cc3be4cf58b3e18e467a8feca1e308ec87851ab83d20e524cbc9970a8d46a62128a409dd7047c77551a78b52168c85651a5a3260bf272cc57310623d2c0ac869d0d321854375823b1cb145f634f82fc8d2f18b430786970dd1448e1a083450542067a88ed0ff166543de03c8356a0e70ac44b2504985621a1a547ca8f04852c464eb8a9d15a22c4415884ab0bf21a22818c4ab1a99407e13583009d770e942224b27964e3aea7fec5730dd527be7af89ee9fcb14e43904fc5955a0d4c59c4fbd9ebe27827a2c5af0d61023e02380d7011d39e65958b4d225a2ada707c1e10b2537c61a28fbd068134f6253859094cf1a847a5402194ce3ff42b3802098cb105c20884051e2d2f46356833e94cf158401049d5894e11524c4c6031d2925fe30186d08f3716a42e2418b8226062a2a8c079065901de36586b08073012c1ed402180ee3f14824879b0042289458480391ebe275a010c0771f8a2f4488e89d517a215442b5879b00ee3edc20f901f088e0ecc01091830c523ffc4c4896e8043407c010841f206218a45338db70cba0dbc4bf4a679ffe2c3c54c9133160d27563cd855100ee28847db841f203e111c1d989d51c1e460a4eac79b0aa22f4403b8039203e2884366841f144631944ea8a6698cb107c87b8a2a97a301dc22185510d6f02dc35ac4451f6e45b22a8c6b5223a1ad403b85508d6b1e6c03b86b50d6e2a847e2879b201e2a6c35c907315311ade03b8fc50d6a1e6c03b91a70072469c20f86b70c52124c32e8447004e096c2b58b831ffe0d2463246b7a03e299a35ac0771f8a1e6c03b841f1cf216745e88aa315421ad45208a9b0c1e18a403b8fb70d6d2f466f8841f1f6e2f4469e8ffe9cb30d241a14d3d8c521ae435bc6cb0da6149435b4bd197a234f472c8b169cf301dc3cd8afb161e2c3472c8a989be32c0c8968b2297a32c1487b8afc90e30f042dd479b80ee3f14438807700421e6c6db87b706da0dbc221897fa24602ea3cdc07710e2403c4bf8bd11cf21e6c5a8917d16651e6e03b887112fe46a48078bd11f6e469422383b10ad61b2428c85250f3604646f84e79a01e2d147f28b3a97a328ec73c8a4a92ff25fc03b8fc492ff21c4807841f23523d14360856b0dea18a45e8897ea2470b64891497f8d821bd431486cd201e107c4bf4f459e8a01dc43891a900724694807841f14ce18a42b58bd19ffe42f45e84a67888e009c01086fb0dea0db41b786a904b602ec2b58a6706893d16438841f1e8a398451f51a990e201dc8d3c443234b1b243bd5199833609f28cbc3c721fd2bbe3ed8aee87c30f8417e487190e201dc7fe845d1f6e1a3434a8963092619dc22386c307661b6c11485ec90e301dc7e28870a31b0efc847c52721fd249e2b58adc90e3463403b841f124e465c895841f10e227847af908ea32f44ac4388a34924f249c7308b4d1ebe27ca8c9c2df067d463603b80391ff9447616b9122a1e305641a150e78046096a868c25b067d42566d58b2aa11f44ac5954e67841e399a744c20f1d11412603b8ffca077045445c503188ba1a327fed01f088515462a884429fbf1aa435685e69f8b27dc80f84469f23126c31486909e8b46347ff4ebb86ce2e0a03bc56300ed2f467a28986942b149480d49d58c5225fa4d6c2d90d2925fe7ff897e935717dc523486d8b9617141e9886c93230d247ef498f8d6a2f424c4d031187d1c5e24d871692cb07741c34963a11e1a5249dd0950d29249e7308a528f5f0b6405d4717870e0aac34a44df841e3daa232c2d921a101de23285652092137c03b892912de3d7c49b46ff8d821bd203bc46500ee412426f87170dfe275c7af8b088dff3f1420f87af153226ec37f8a888f5f107c3d789271ffe18a437a86c1125f3d7c4ec4927a01e107c583896316191ebe80787af1ffe18a437d834923260e023d7cacd13a62c1c03c86bf1ff91c5e03b904909be403c20f8a251442288c69e87171451137e23280770aca403c26f87af124e2594497899113120f1c1078f90924f107c2b2900f1276403c4c78ebb1ebe249a4c7c98712c6263249dc93b1d7646ac493493b930e167c35f82e1009e1b4c26ec4dd05fd1ebe2b2841f126a24fc75d893a89bf119403b90bd083e465c807841f09be403c3d78ebb12ff28e451f89638b3e24ae36086f50c52183a3d7ca1b1426) (ReplayFast.packedGroup 6 0x28c429388ff13be045c10784e690eb238c25391ad115a21d444e48e391c6284250cca0111a6275e08b8c3e935f130c4d783c70a4e138a4d7c4c30e2e269629583c509c521d610787c68e2f23944548f5f113115de19090da898f147428f84950b0d01d62b2856b00e90eb629486d480eb01d41d6887524161b042bb91e706ce46d47e98499002a131a2bbc875241601d41d685770ad21c5c4d249a9816e12da4d2ca0f13fe129c8d688aa8e2f406c29289a5140222b43be81e10e2d269680d8525240521d617791e703320c2229fc349178d0eb62b480750aee0eb490591190a7d2176455853323f114fe29f8a17135e292450384ab209218a480d86ff10331494902453f9032287c5138a0f095610944ff89a705621e5c42e8689082224ac29f859090331b0440c8a11135228cc50084ab209218a431586ff145e168c5bc4819903246344fe89a505620e1c0f088a890bb41247b788498c5215bc37f4819a31a28621d6c2ef1f6a21d41778adf0ad201d440c885d1d06275c4248ad1153a478c2559049162218a436385e90bce1ac411183ac90bb15a47308b18903321d4366856910323a0c8994819a38621d42b48f671032271c54482b110b920661778adf0ad210948f788191ee6226a8f7cf7311a120662b482b10f2e0edc1c385c71032478a8e1c8750ad23d9c7b988f49ecf21d4741c2ef1d060c2243ac2ef1f6a21d42b491ef15ba2c0c59b8aad09563d9c48143ad875a470a7b3c52b0ef921d61778fb505de15a490988751ece276243ad2130ad221d48f788f690eb484c43a82ef0ad23d9c55082b10f25484e90991ef242b4634475521385de4806184810b1ce121d6177856910ea3d9c58f4ea989a62c9243ac2ef15be47bc43a891d23c614ac75451fb8a56383a8fbc525240147be1778f66a3bf12442214f6786420c12577c0a9197920e641c8e6a80eb15ac03a483982b20d2441b40758ad22bbc03a82ef15be20e47cf91331ece15cc5688b1b094e14c42c8513393f22c0a7cfc9f916453d9e1778f67131e2b527b3c573084a129c52085910a623d9c58a483995de01d441c85271f3e3d845994f9f89860bbc56f84e3076e170c00a91e290732bbc41c8f9f218f27e459c4f9f95de01d42b488390a4e0bbc56f8f6700ea0bbc67a8f61165d20e62b48aef00ea0bbc56f91df02b239ac293918d1072478c754cea921fd3d9e2d186cb0d62134c8fb4aef8ad62bba59ac57302b23f72577cb350aee3d9c5778a109ecf2cd488c857715de287489689fc966b44642bb856908921f0c577c2ef15be15a48ef8f9f23ee134c3628f9f0d612b7e093830893bb0c8436d47c38f8620a6224918d237a28923e1ca01094e46b4456457785f6482c88c8565241615dc2b5856920361f0c414852515be44cc25385970b2207842b78db706920e0448082b1113920a62b588290ad6406c8f3815912563d9c29289dd09863f74272856f022e36dc1a4838111320ac447449dd95a612b48d688e09053406c29289dd166a149441490ff077e2772414cad1094e46b447947c395de482c2bb85690ad6479c0b5816d1052406c29287c315bf2a5c8f484eb022e234a3e1cbb12266406c29286c1027e47841df84eb022e1f0c2538adf0b9645342c88f85218d47864769147894e46b2899cacb11c70b8417f811711c520a68f381590ad624ac4148f6795120b8475088ce925710947b385490d3a15bc4954829a3ce05ac80d85250ad6480c41488e115be126c8d64aefa41615dc2b5901b0a4a2bbc5548adb094e165c0f088fe95df15dc90585690ad6406c8f3816b13ba406c2928aef166b409c54e4aef802a406c2928adf0936165c0f0902711e52b7e346869512c6196c3d749dd8a4a2b4426184e5022e239a2bbc5650aed18f631683348aef45342b58b350ad2479c0ac85770c7a2b7c55784a7235a241231ec63d098647cc577463d95ae276c8f7842518d2129c13484548aef47842e286ad23f615dc89989dc8aef33d431a82e118d20cd48818fc11e6a082c31e863b0aee451a8f0ce591cd615cc212910315112cd62b4856b23ce05648f08b1d15e6463459a51e1a42239ac56d8aa913be4784253835318d211641358380a4232bfc8968a9c997b0d1465e8340a41f0ac4342520d852e0cfa905c56500e948262488440a40f08ec308484f909e3f72902c56f0b21480e2e59201876e43fa8ffc6290de946f650791b114553e867d091bc89bb137478251fb99ea2a9a8fac54715db15bc37c485d91c21e4e0f0838680eb15ac03a856923ba1e4c50d8a29204e28d2427c56f10431b248da479380ea15a48ee8f6080eb15ac03a44c782d606547e5407580ea20843718e61109e2ccc42e885f13c22b7429383bf094e138c27585970b22114c26284c7023606bc211857b15da1e4a427d18d109d2bb6381820b18d1213e2618af10a4e0b8487f8f05076e3e5c57648218ad227e45818b1b109e27644298ad505c2129c212845308aa0f0c1dc91f50a661cce17f82fd041609a45a980ed0e6620828facb0315aa2c6c212845500e60b842cb81d318d20bfc134810b16a605640d250e3876e172a03ac56923f639848718b3310ba217c4f08add1672149c1df84a705c2138c27584590b22114c34e84c5098e046c03a847d0aee0bf410582690e06184431e8724a1c747d48c68af115f2)))) (q (q (ReplayFast.packedGroup 6 0x17fc522486f815602a41bc48698bee2d52433c29b06f1213e4f8820f149d20e61b7816b068120d61b6865d0ded201e1b691b9067d1eb62cf86108dab477c4cd460b87e2179a2b8c6cb0d620eb62d687ac86a30d244cb431f82b23f9a138c56f23fd08367ec892080eb15a44fc80748417180c36a407580ea0c7c1068b0d168a082c5a685651656130c1d68a3f1cb224ac3058fd4841b0d4418f820d041609c44f989b113da16742b289a513c109c61068351041609c416f831f0ae21c5c18f8a4b0b3a1af42b29069146915c616f871714a509c61068351063e082c2b28571100e09c45994807863e15c4733831f146a09c659a857304e20d022b8cf5f14a50eb62b988391fb50d462b8831f041608342b283ad106e0564403883506a60d4241ace6b1559201e1778b390612042c7388920875b15941a4835185de0c2408583510d7a0eb41c186eb03c2109e2b98902875b23747388aac86a324847ec8ac8841b0c7c4ec820d10e90c3e35e8ffc84e30d247ed420d85de3ed418f820b164608344978a28841b2a84106912d160508360b888370692272a105c9f904e20c7c03a8b0d04163e840ac8171109e2caa105c075063e0c3c51f89e7168a159459584c3075a2adc435886705c231a478282ff041a082c59f81110d8e3c0c5a482b11b4e0e1c1a7835103c646ec0ac8427048d0eb655b88690692369c1708b491e0a27bc59f430f80ea0c7c177830f1f4205c4486920116550c3e03a831f168a2adc2b28b2b061e20dc0ac91f30ad62b9a187c349070607844864271861e398418782710aca0c7c1d68807136227b44f0859d0986013c35f89eb1e0638144f84807863e0c3c1388835063e15941388926875b0c7c2b2830f075a238c4f043ad863e0c3c138886f0aca0d241b383ad142216748028807041e0f142df4807900e27bc4d54a119ebe293a4f7c655201e1a3c70d868c924f3ef451a43ad875a20d641a886f9ebe292a41ac86f0ad63d7c50d43ad9b4e2ab2138c2ef1f6a09c430183ac879318a4273427184e22f1c11d883702b20c7c2b286c913de2ccc26191f484e3159418f827113c215ac4e689c711450ab62c186f484e30c7c1a482ad04e24012156cac10706078448c427186921594364859d0c0228441c08383159a0aac15681e10c2a139c314847f123a15ac34886f5093615bc13885b904d6116447542718f8e36cc1388927106a0f247ac8fdc959b0e041c1826503c21f1c2b588ea94232ab42b5886f15250c3e4fc830e93df1b2474b84e6939f18a437e430f863e276418788759ebe28a2187cb1b0d920c3c1b386f7178e18a443a430f85de0c3c26089cb069246dc37b49cb93962a82187c9d915420bbc58d859d0612272c1a488f7106e0784187809b032e064c1c38c3704d634924e5c3831393078447b49bf847626be3148610863f446418f49a589863f5244cc20f17dd20a62b786ea8f87149c7f4431f863e01d42b2856b0f8620a44d7912d11312276671861091332ba48c68569161d20a65598ab9151a46c455247c38ad60c7c2b28a190f862274414889923621b144718a112421226644c89cb142d22662b989a5137e22624d2c5730d8a28bc4d2820f1d1236cc36c852523f9269647191bc90530c7c50c882913de2932414c31f0ad628643e189a5105228bc8c689da90531f0c18f856b143226945178829137b083c1e08db2934b287457989cf041e36cc51783c515ad227618f856b0f8622744d291b111c615a454e49a5945e238c544489d945e238c55147c3943215ac2b289bd13921f0c8a3889c8f87159450c89a50aca0c7c2b58a19137a27243e18a2f8d8a284629c86d88f8747843e3820f0f8527264e48f5f142126f65008a8b155226f410787c7145d21be212886e946304a41834a2183c23cd250cc6c513b9151e34c854693a712ac2cb49c78a56465a4dfc1e10a66164a495c57319c624aa4dcc1171ac526967af8a30925715cc3768e6b0c2223ce1a490f091cf15cc8e648a1822e0c0243ac23b09cd217631684e6885338cc6f8431f8ad60c7a213c4270852403241fc4ad0c021a0a399c4ad2359139e2ce86108773017c869431f8d8201d41dc8fa1236a05640b8856f063e15a42738733107e2174479483f8e66149c69e473395c62b6c4738ad109862692273c4e70e6620fc4778acd10bb14cc69e483f8a4e34f443a8ad88e672884509918d1459139e273885d138e24ac7af89d089cf149c7ee84e71a7a3d7c4e44717841e0bf2273c5271a7a28421e1c11722dd0c7e177831f06090ee603a88a107722b8c55984a7235a24221dcc8a109ce15dc03a89b9137e1c5c1dc85690aca2bea1dcc4a7235a1094495845308aa01b41e183b90ad2274c41f82e10e6526fe2b48a98937315a451048a189ce15dc4dc89bf1432272c25391ad1ebe22824e5cf5f139528662b48a24937f281c7af89be9373139c2bb8075143226e438b84a707822c648d68db3041e159444e4b19894e46b44efc565115926e64ef89b9145f0f046d9820f0ad226ea50cca2f14321c5e58c8716938f3d7c4e34b198a660784588c5930ade44446db4a2f945e28644dccf5f137128be4fe8a19894e0f048f244e78aee139a4efc5651401238e29383c521fd139e03a856509ce238c50c89af91f6451c56c48e3a31a284c43ace6d11c9139e4d78a1910ea) (q (ReplayFast.packedGroup 6 0xef41a2849302ea10fa966c25301624b2e13e80d701214b263008ee285cf15fc8a4410f85ce043c17f4a3d895623aa51cd2c9145121d643a8a390bf228f2964c3c7143543060fc828521bd11a623490c0a58f160c3bd52c58c521b9a961c6bd06ba1baa960c5f912154afe45b820f12194af64bb811712854aee32e868ea57337d434652b787e6146a7f9c0d11fe54ad68508522a5671af41ae86e8a56316ac31152af8c9e024e34680930d1d46fe0e181bd237d132619184c8a55b16ac32f8622a5570d2c7ad8381255308ec8aa52a7810a09fa952c34b07014a8e20f8166a5430aac916529f86ce0e4294ec20504b53c063148f008bcf197c2f3517f803245fa94dc047012d4a66107904ca52f00544f752959f2e4a4e1db8458a523036c0f64df5893237d2947c6c90b0a1be263bc1c918ed4a36363865f0bd14a2e17282fe9f5b0dfc1438fac856b0ad484f40938dfe386c7e940418082024a886c35d05d20cba73fc62d0c211dfe1298343067e1ab4082877f0c4d310e2d58e7e957b2af48868c42a51319340b34abd8312310a52ccabd06ba2962943c61d04b535d608f867109321be2668c5730a8e1b9a665d1a70df1316e66581870306316a665cc47031235d265dccbb184d33066168cc1030a334265cccb9030a332265dcccb030a32ea621cc570306310a886c1871ae1330e6698c31030a330a6bfc189030e35fa6a1d10d02a6051c6a15285942204b2941c0f102c94a0610282589a1b34742018d0ca4ff1244841527d8a7a05e2851c2051f850ad685182b4a367121c8d9527b80f2228a93bc01724ed49e6037806d18813fce1448ff29a2b07ec1328d14a4ef00941ed5275804e009417c83a8a4e705046105271911207844aa49938c02264a787c0db1f0537966f28f0ea4df010c099400d801a49b60088f64a4d749ac46f81db12b949ae0f081dd112149a624284790b21499e3bc873ca4cb089405d5263822a13aa930c5ad07e217b292fc6c90dea15fc92ec491087d496e35786a90a39496629a85291135495e2d585e8a4ab08ec87d5253859202c2928c1bb06be3fda927c2d7229a1a5434785c50b9612342d286771a4a0a9c119924d808a07d2925c343072a06f4908524996d60c8c6824ff781a211dc7fb51c785a20e52588d01b0a4a2c4202dc05b238e03fc014425584aa092c03a4707873a00fc383524781da06a40b2524584ba09641038620a487037c61b445f81b2121c22f8091003610fa920c5a50c4548fe327868ea47b12ac2ca523b8c9e188a576c34915d948e62d5872ea46f03441c35235883e1882272c0f301d61392919c3fd1e4d48c6268857f0a4548be0a18141175d48b6273922b847609e2914c64f16f9489e168868ea44b1cbc1298bd0975b18745d64cd98186336210fc055043d488e3b0871300ca001486f522180da401a80fd01f070d487e1668238857f0b3c15f80baa43b0f945bb521b80963efc09752198d821bd41548db6a42f1b1c33586f693df27bc78143d980960f62909c2f3060d381e2258e06a423038c833520b8dee0a8c4038343020a05e21c2c2b107091d4e32d8752a407130c08a84e49beb0a746fa51a786d60da405d493b92761a3288ac0852229449e024804b034919ce05580ad0ce5034e06985cb0b8a1aac35686a50b4e2b7c18491270246469c47140d38ad6034a5facc6317e948061168798a3ff0fcc32b821aa2671a9c354810881a744cc16685cb0b8a09fc35686a5009215a41f3409381a6024a8fec5a7079a170a8f1d1e30b9547e61ea85caa26715a4899470fa0261c3a899d1330b95479e2f086b0a3c3121c25b5133a3c21cfc8a69132a3c347848f1c3d90b4e17128f0c2c523b6478400c8045229a089c1928234a3c30b5c67180ab015207a41bd8394a3b71cfc03a4b7987aa2de28e1c04b02653ef67de8ac8a37b07040d251bb896e1a428dcc4d30769441e4d48586995b09f413f82c104c12dde6568ba1220e2dda8abc265070139fe32686229c3b1b2c8ab4e179776249a640c5870cde31de0e7834098d731ac73f8c8104d23872635cc6b04ca09ac63b4c6b98d6099c70b4331869a0cc28d8c297053a188a8b1c29704b126a605489a8a267338c878cd250d1d434e0e3817ea0d308fc83b4ead874a00a26cdc2d104fd1d3e6f78be91d5a340c3a78d9a9ce339c44d843b1876210fa7f3c2a90ced3f5624a83f49ccf399c4f94bb78d7a2eda7dec34b150d3d9e8b18ba09eb31c4485086909e7f13540844ce38d2a338c3474b3986a62ce274bc3a31c093a0e1a682e31c7539c64fd823f1495399e5af823f150d398679f911b1ea53966313865304b139262e286ad0b4e16a41848e33824600a2702c2f105e600a25bcc3cd16f1358e29389d89a7b02dc1fa44ff8a1613fc3584d25815602b433b4ce3891a12da61bc48b096d2de60948b1896730d7452f4b358a66476a58ccf4d06120bc40144af7950618e453f4adb8a622b6a579c5310a4e2a8256dc52716452b661a588cc95af0d7452a4ad1869a0cba566c573155929162538af6942303ec07e86b0939702b405b81f2862307f418849ab89521a224cdc4a7133526961ae89f493370efc2938f22932f021413d492f8aca15ac12985a50c4e188c2498b5d087d0d8e1b18e4892570214167827a924f1b2c2f448e38a3e127c28c48758bea) (ReplayFast.packedGroup 6 0xad65b18c2306fe0a1c0638c19056a099460e872326371024613505196c6031c61192e7183e19f43d4877520a24c6684f8c18a5cf08a4610518f8452307c1bf909d8cfa0aea69fd2d521390a3e0e081cb038e305c6098c15018e051c91040af816e02a40578b63013a0a3c14a8c1d18463fbc0e581c7182e304c69b8147229e3062002c051052617447b28795000a463a25cc05f0176351c14082a50536307460d8c1f03fa34fc86f80c90eca1dbc25c860d25ce30a296ac031183144fe070906c9f1b3e34864c22b18413e366188c1b2192127498c8c27227e3e3460e801b005630643d281fd25a94c6624e8c2507f630c296ad0a10b9a40f43ae87091842085411692d4a19312746188c2521924c5e2088c2ca19330cc98b8c251862306c2e880db18321e9486483fb081a1d946138c2b0ed2122430384b70d9a2e4a98bcc310cfa4bf298ac41507ea0e8c612513f892e036c02c8fef0546308c83692589a7f174c2e88c27227e30ca2a6c32b02d10346619867f08f203442e6828122ca304c02981b70626306c14f85dd183a38b43ad86450c9218343728c29185e153469f4faf8cfe034414082a50542306c60e8c19207a3ebc97950cd80de07f4866531398364c461898c229f6f30cc241848508fe309c6178c290a0230b4958850117163edc2b3857f0e422b6c31d85310a4e2c6a976c06f0bc6309c02b8c31017a02b405480ab26222d8c06f80db219e30ac60b8c1f08ea1a0414182651fea06bc61792ed07fe30b2988c5e326194c3e0a390a9827e304a120c28304ca0ad48548240a61b309c985c40918613b7e76f8c20a613163c982c50118591e1e304826084270a4c06f8787184e12241099305260f1744618421380b21d743b0903f0e121cec09e8313000603c469b8c23038e351c60c80bb183a0a6c1098c1ea60b432460c478781be0a4c2ea87871c420e6c6148c25090e116c25b47878f0a1e1c39d8763027a003e00790dea19f016486750c5850a0a2c60f90c518394bb60d592eca607141461653018ba630c297fd2f51b054bf660f92fb845a308297cc5d321bd4bde2008c30a5eb100c1fb8b63093a3092979c265056d4bc61fd8c24a2e301bc8b852ef983a344c60a52ed8a0a304a8d9c45b23654bae02c80df1b914ba633e85d1050a07dc037806d0016307460a8fb121be0cec15082630eca09743b786090c8907de14280551eca1ca47fa81f703fa1d6c1318c1d0c8a34447e18609066e37c2973c48f00be351c60e81fd1f62099460c52e598264ad62898c2ea4b30c4c6095257a2e63082202c505185a1014618520185521bcc5c68fe6a2e745cc60b8fa5020203fc60a81b5036630bc6118fb90a0a452c6138c2d07fe360a8b9c1a9013630528b4c01f184d45962898509185e1624616467b8cf619f46158c1f05361e8a1cdc5d50736120c1f6421383f60994109906b04811dee05d87530ef6122c3494b358a622cd25c2c5e3054e125c5c283f4996b132c95a4abd957a32d252cca5906962a0253dcab9069629ea52bc35306ba295a87ec35314b126de28384fd0d6126ce4d98353069626da288c50d0a22080256ccad911bd052e6ea8ba10296349a827c019044d3ef659c8fbca077031c8274f939542256c08c8a0a9ac749646b149a7928a23e2491c5170d61224e44989a71252045c49149a7822604544d34893913621ec08c88929b5336a46804d0f9f26343c2278c2a9f2711442258c289427045c50940bf817e2cfa765c1b1226d39d6361864d24ad24f61a281c7067d22264448971022e24f24a2d173207625126adc0df0465355e06c846b186d2ee669790fd1b752e36356861b0e0129ae26d86c50db2149424d920482ef04140bb496394d60d2c55147afa362194c347465183c23cb226dc6951d96136c06e924c89b71a344b186950c9a355c26d8d5b1d962e347c98409080219440e78bdd0a724b941898bb88ca31a3434a865112c600543d74b8da2ca355c26d8e75081210045c64e75a2ca355c26d8e7508062e428b2c6951aae14146ad4f93802a1a3434a8d5709b639d42018f9317c20b646e44f939aae136c73a840317ae1a546ab84db1cea100c1148313177939d600a868d1dd226b47c98dc9039a3c346b58695062608a473a4ecb9aae136c7658c6f1e6e3c9c1fe8c0a9e6f100c8b24ecb8d2a355c26d822d1d963ba41fb8ed29d970fec2008ece9ab748043704d578a02144436c44db802a1a3432889630d2a1ebc26d8695039a073c6ad8efd1db208a48b444db8d2a355c26d4e63881a3cda6abc0dd03ea08b40228ecb081a3b5a26dc79909b62fcc2068be30f661a344b186510c9a13c49728bb525ce161c3e881cd17b20c4c5c444db8d1a19444b1864d0f66136c20d84f125ca398c97385870fa2073477d83131aad4b9e2b1873f07ad49fe230854d24fd4b9639f822725c7006401383dca55f30242048f388f67193c95786ff0ade1eca970c59f1cf94b7e2658076a5bb45341138232a5b71ab41a24cc180f208fc3a243e987d2330296cc23f09cd335e134826719ad4b5e166868e9dab102426d4d5988f63b525fdc5d317f532ee6ac8cba90871aa442152d584ca307a3d2cc190b7230923c0c7a50f02313a2f3c6c70b56179a969c027004a0be27a2c6c71e894b4613a829b068a071c05d52cf8b4a009412982f70e5e))) (q (ReplayFast.packedGroup 6 0xc46932861b00ed0c3600e800501761d8480c81530f0603fc60a81b30692345c60d8103020203a401280232082145c1868c2925d649947ce8c1d0a7a1532186c02502a6145c3c180ff182a06cc68b8c1b0202040c00e8005017641043b09019069203a4011831124ca19dc60e86ef06561ac40b48315061a150a188c0550c121454358861b0621145e0a9878301fe3054036809d0366345c60d8055004a0404081801d000a02ec820872b0f1e1d8480c834901d2008c61792ed18521504627832b183a499430d86090d6210c41cf8517184d4bb660a8e1525d70154304861d06230c4460e5041a08230bc240847d184e30a43d2c7a5124541062898c2708ea30ac820847b1851410697d84b320821454358476182a61e0c07f8c150366345c60d805500da040c080809d004a1c9c9768c2f0ec211d43bbc513184d1d8601281010206054c07f8c15036601b404e8d17183601543c18727003a001423880bb25da30bc3bb87610692008c6158d8321ae305c60f837f057619e49758c2708f630a497d85cd207a307430e9264a5f719c433a86190dde1ac2976c481184e4bae67490a08f07007400280bd019602ec2468c2a82a703fc60a8d17183600740028c330f0602f406580bb185612242458487184e30bc614854102a51e9e30492651839054e71081530f4d1e0e61980ff182a06cc68b8c1b00aa01b404e92eb250e1c943c192ed184e1754936d26d07d94bb601285130a1230bc61685890e2230aa975c6cb0b9a30cc07f8c1503660d2468b8c1b0206040404e80230d6216ac9328c1d22e24a1e08080ff090a120c6178fb9184d49961a082609a2f040c0808023044e345c61391e78bba179435850c588621e1e19387869a2f43249858b62813b0a0400e80051a2e43146198023013a089c33080bb1862479c61384011856037c910c40916c5479e04e91e7218a30ca8f3c023179d4316862809ca31f007406f90d89a2f027468b8c33218b0a2498f5067989e30a268bcd17092e417e6138fc3891a018268bc09d0502007401180050176345c1308c1d0506307c7e192ed18313f0e16c86709a2f0a0400e809d004a005c01191c109aa089c149c5db23cd027604e828101d2009400b801d0046001460d829305220a141458c331846307c60e90511856417c5ff80bb219e305c5b18fc3064e470419d8c1520ce096c1698c191a2e19c461790c5020613646098447028e30a484f870f189d43166748606a0cf306c1458c1d0522308c7e1833b004a007400b91c1052630cc011861b20ce30bc26a91590a2a0422833cc1b0522308c1428c1f20be00745ff8c1720a216346154fc398360a1460f80050502417c1488c23003a02ec1458c1d00463f0c1678370a0bf306c1498c33092e309c00e806120a30a4c6198005091a43127bec6f10c361ac272dc6f50d4a18823d2c4930ed3186470a46078806309a22dcf8d182e0a56280858d185d085e14e90668427307403782651fe9069e61881a7074630942809316834f125402c80051faa140461681a7183630c420b8c2b01be49920d3c1a718563e349848c16834f144c60981a718664bac98841a79f1a305c60981ab042500160d38b63000a30ac05481f5008a30942068c30834f001461580cf883630c2065c0cb019e0a52030d2f7185500160308c1f000a4bec5b14061816e02a425e8679000a2d8c8748c310f4a018460d8c1903f20aac118800516c63e3460b80cd050a30c40548c25007e0fec61381f500363df42e690df0eba1d9482987090ed21dd410b860705760bec366837d064902be39d87a0800b30c40308c1b000a031c60b81bf0382396a002d31b00c2306c00280af034e308c18985091825069e0e081cb182e051c609400588b630a4038806118364144617905f034e0014619931900c2306c02a81a7016e02a43868e13050a0fac60f510b882a309284ec20504c1417e8288c2f08fa30a422dc415184a116c4d4505180c2306c0e681cf1cb74c44609428f84c2111c1938e5a80c30a3c8288c171f1a2d8c0308c331862106c61584150812309461385e31f09414682f828f028e02bc609922118610a3e98f828f0bdf03340648295982e3e345b1428fa13a069c05a8c2104562d8c6188c1900a20a541478715185e1c2c8c78c23050e384c61485ef182606fc60b837f0fda442c3c28c1d04c630cc0ff92868bdf3084115918f18620a3c617909d203a414460b81bd1a6e17ba8c7d09d203a069c0e581c7182634dc09e509d8e1a0a5482f47858512427214ad31f01924c62147c1cf0386414460b41538eaa1e12057cc2d1b2e054c0df8c1680c302bc0308c30815f121498e8c2f039a365a030c061183602bc6098147182e070498840af837e305c0a99221185901860288061034e0a54057828f1826308c0e281bf182a305c03680c70f2a30843b8918ea63b120c2428c270a0230ba910c4090a12309a14ac2950382305c910814720bf43245b14295a1922d8c14a806d182a06f460b814726390a565b18c23052a4c840a38c21182e08a40e18c1f186230bc064867d090a1b9482f875b0812105420d8649184e309461585cd1f094c865b18c23263a305c96a81c3185e121414a8053034e3fc4064931fa5ce307a98ed0511861488686481cf185e12140e38c1516c6031c0579220a0a34b9c8288c33183e) (q (ReplayFast.packedGroup 6 0x308c1898169a192306a0a9c09f16c611c4081801d000a054c05d8d4705523eda0a9c0df034e30ac23b8c2e8293027c5b18f8d182e007c6098017029207d461680df052a30aa04fc103003e304c0128017003a008c002809f1b2e051c98e8c21182e30cc5e785df0bb2306c1898c2305520e2c09ed15906e1027e04f80a30206173400f8c13013a03a409e873b2446306c2f18c3318624c740eb4103804a0fd400f8c13013a03a400b8023017202b42388495091e12241138c2f185230ac60d81b900e2032c1898c23184234ac0fa914b16c6051c60b40ff985a107461840a5985e140420c8c2c80c34b9c60d401f813a03a401280ff0202040c60a806d00c2054c00f8c33053a0aa415182a7183e308c60e8c1b0bde0cac02a80a5184e144c61787a51852313c23e9010814b018400f8c33054e306c1518c1d03fa0274052930121bd0296030801f18660a9c60d805501fe30541548c230546307419581fd053a307c2f78153017201b404e80e9004a1d74829903f20261c94124816908f61824052401f80c2007c60f82970532307460d828f0eba090c2e6903c84870a3c3ae8061003e307c14c8c1b052e30740fe916900c2007c60f8299183603fc60a829b18460a5c60e832b02020d1c3148fb9048630bc61886e50ba22a02147c0ff182a018400f8c1f0536308c14b8c1d06560a6460d81fd02a602e404e80e9004a40fc809824902d2182430680a58a7a111c614401f814a309c00f8c1b00c202e4012822507e9029600f8c1b014a2d8c02880ff182a01841528c23053e30742f78153015601b404e80e9000a120c39483990e160604147837d06fe07ac60b428f8bde1e1461840a581fe3054030801f18360a94611829f183a0cac6118f8d182e0dfc2f78d151831007e0a980ff182a01b40528c2f090a4c1c2f7913518310046008801e83ef30c428481d7883a30b2052d28700aa17bc0a9806101fe3054036809d0e521c2c3b181d7184602945b18f8d182e1ea433e8c3083af0a8460e81fd003e1dda0a9c0ff182a06d40d48c2f182e3e345b180a58a26309c203930280c303fc60a830d184e01840da92b480c3007400280610176075c60b8d83014a30cc89f8c1f0cfe11e405e81531846345c60d80ff182a01b418a81f683af0294619928701fe30540d4831503ae30a40528c33003a001403080bb017a345c60d805500da0274074802500461c9c39490190eb60c448b8864b183a18241474315814a30cc68b930718350c4607f8c150352345c60d80a518661b8c9838d171836015407f8c1500da027400e800500c202ec05e872720320c3461381d71852054c6118103020203a40129171183a0dec19381690a7a111c30f8922861b0294619801d000a018405d80bd1a2e306c07f8c1500da02742ea848325fe305c0d4822124d9004600883ec83af0294619801d000a018405d80bd1a2e306c02a80ff182a01b404e80e9004611fc18686e303ae309c2ea92ff182e06a43938729080a45c480c875b185e307462787870c95075e18686e3014a30cc23f801d000a018405d80bd1a2e306c02a80ff182a01b4080809d1f7230bc0da81d6861b0294619847f003a001403080bb017a054c6118d171836015407f8c1500da040404e80e90622309c7dc837b185e0c9c0da9011189d02960028153184603fc0818101061a0c540528b8d0d6102961868061073e19d433c800501fe0404081815318460c540528c29003a02ec05e8c15013a03a41bd8379064e0df47e48c1f05761dcc8098c4f0a2a30ba1cfc00501fe0404081815318460c540528c29061a33a41888c26814b186430e80a50d610c56186806102a6308c0818101004a3f9c6748c27062238546144311803a001403080bb017a054c6118d17183603fc60a809d01d211ec1888405185d0c4602a806d036a1c9c80c837b064e313a186c01d000a018405d80bd02a6308c68b8c1b00aa03fc60a806d0206040404e80250dc61bc437986b1185e06d43b48c2908fa075e2a081b38e4e1d542bd40a58de21c02030cd171836075c0d98c1d03fa11c407f8c1500da02740308c27092a125c6178c33036a4c1c7b2406180c2075c0d98c1d08e202b40a98c231a2e306c07f8c15013a1224052848b184e30cc61785d5036a45c20ebc1531846345c07f8103000a032c3c18c2b0916121c2af81d716c603240638c1f182e0e3482541d7982a032c61584871852122c6178541091230cc7c681a50bd63e3460b8c1b019630ac2448c270baa25f40eb88fc8367495c00b81b3091e121c6138c2b015a100c0fa8b62836703fc60a806d013a11c468b8c1b00aa1c9c80c872b0f1e06cc074802318520c341308327189e30bc24a8405184d0c366148c3308e201b404e80550e561e3c394875b0c122df41868541185e12542458c27185617541cf8645095210b2186c471004a005c218842f073a11241ed8c24836711c40748023092e12642498c27185e30a42a08c4f073e43120a9cd171836015407f8c1500da040404e80e900460d240d981530f061d8480c830d08e2125c24c84930e56309c6178c290f1e1504627839f06561e9c218430d8ec240640a9878301fe30541a48d171836040c0808023061a17346748c27062a0c4460e431583660274074802503fa0cac8b8903d02d211ec3ae853d185240fc22386090491) (ReplayFast.packedGroup 6 0x3ec482982650eea30743d482a1184503fe02c80a31856037c00280cb091202ec00682a70552306c61183132151032e61380a3185630c487492f0814730c40518401184d028e618845b082e30b204fc501184d02767008c14803f007c5b14081801a001409f401f818e305c2f78c1f019630ac0028c21071e412a00ec0e5042d004600a800500220a7486b4011982e2d8c60f801d183600445b18147056a30c2008cc1716c6007460d80110de6007c3378c2908f6309c2f18511044d007e00286f3002234dc60a801f064e0dea00ec011000a0c4c61186f306f60c9c00e8d37182a007e05187d10a7a02043d0401d8a9e1f42008c2a705524c4a006c025013e309c0088c15020a041c00684710906120423d8c33185e30a42ad84470c321ac4377866e801b004460a801f18260274074801d000a03fc6178149001a30cc0d384990176040c6158d8321da037c60b8c1f16c6051c39b4103829203fc61782210206306c04f8c27003e304c04e8153182e06ac0eb4153813e4bd4613400d813e309c0818c1b0baa03fc61781490442007c609809d003a00340d58c171f1a06745b18403185505260818c1b013e309c00f8c130292054c61985d50626308c14d82a1183e30747d7903d18561d943c48e21073630a47bc8c2482a7040c0a941498206306c00f8c1302de0524619416f8022305407f8c2f0ab630a429e81031836027c613801f18261754189878d184618341508c1c8207040c14f8c1d00de027414c8c1f0bde007c6098053054a308c0db87250ef203a40b78c171a561e84939822b16c505be7c68b6302060a9415380ab01fe30bc0088c15013e309c7c3840302de30ac07a8f7e8207040c07f8c2f0442007c609801d000a30ac0ce848b182e02ec0d580df16c6051c07f8c2f0022305404f8c27003e304c04e80e91a5601c41fe8c29184a156c7bc4221803a001405e80cb0176122c61540ff844203fc60d4221852a305c1108c1f013e309c1478c330baa007c609809d18420a5c0638242852f06e400642958442307c14b801f1826001414a83131dbe308a14bc01f052e304a14ac011182a05b414a429785364c4214ac221183e038400f8c13000a0c4c6118c21071207aa147c221183e007c6098011182a001414e81a7051e0c4c60b8c23071a03841b8816d03d5069e0088c15004a008c0378071183a069c614428f8442307c14e8783003e304c0dc809d01d234ac0a39273048708b45b142218bde007c60981b9013e309c04e81d7a60200320d3c4930c3a09840ba8446801b088400683ec8023027c613801f1826014c04e806d036203fc60d828f183e090c2f785cd002230bc240872b0f1249b2008c0111866075c61186f3034e0074002801f02b2009400b837b23823cfa147c0111866007c609806d013e309c04e801d000a0a743c1828f0176433c07080e516c6305c615814708ea401a147c0111866027c82f4243802230cc04f8c271f86307c2f7801f182606c404e806d00a60a3c3958767212240fc07f8c1b18420c4c61181a7002230cc0ac9133004a005c00e8005052a30bc14b8c1d048603fc60d81fd003e304c0d8809d004a0014371857b0a7a15046148447087e1824124832706e20e2c60b858d08ba30aa14bc01f182600140ac9133002230cc60f81a701fe306c1898c23052a30bc00e80bb0bde06c404e806d00a60a3c39587672122404c0748025052e1b8c2bd853d0a8230a430e8446852f0014692837b0c3a0c9c8334295803a009400b80230de648048ac837a851f007c60980ff18360c4c61181a7002230cc0ac809f184e009400b801d000a11c4240847b017630bc61486f3210e1874121c37b23821c020ebc0ff1836007c92c41a7802230cc07f81539836007c609814985524c42008c0ff1836007c60981b1013e309c04e85d50906004418981531845004604f8c2701fe306c2ea801f182603a400e8005002202f406585ef017630ac60f83130916121c6118c21185e30a41c4915d0f01004604f8c27090603fc60d85d5003e304c0d8806d00a60274394872b0ec61e24008413d8532089a081c09f25ee309a07fcc31013e309c610822b2441027e00f8c1300a6027408185cd013e03fc60d85e3186630c409e8c1500da06c40d387290e161d6c0a48c2325ce307c33e878506a619220a4c01f1826014c04f810301fe306c09e8c15036202740368c310bc630cc11285e50bba17340128017003a008c002867b22b205220d3c10301fe306c112801d000a02f406580bb091230aa0a4c37b0dc61bd432484950ede02ec05e872a827b041408391e681ff05245b1801f182604f40dc8c2f0a0203fa09ec025003a005c00f8c130626308c04e81030b9a027c0a98005184204f460f838906e247043d18c2b019645c460e8d131e7d04f600f8c1318420c4c611814916c6040c2e6809d01d217bc09e838b182e051c89b9222827b040c0d385d90bbe027404f85cd003e304c1898c2302a6009400b801d0046001409e41a78bde027c00f8c130626308c61992e91861054e14d82a1183e30742f791708293007c60981a702d20014081809f003e304c7c68c17035605248c78c2b01961734610822d183e3064618913525d201b46198c150bbe17647e841498b9a0a6c11282a1183e306c60e85ef2199027e04f8b63003e304c0a48153034f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x334065401195b20d4c1ae88ba800f11dc062844d0a8205943a490190f1e1c74215800700f9003e0078e8104d2387a007c26b04ce3862006c1c72379002614e868b05b9001608f86750926189a001c00318364b9c0518b63183e0014986400380060074053905100d100160018283183a0a2461982850e46306a001c01d0012000c0198d8280070024051809d003a039c0068c29182e0044613808118262d8c0028c1b00061c3480e9015195e173400787a0801b020460980a308fe11f40064003982e001460d80811826028c5b18147013a007407380090022309c05e8065003e000c6128f850b9a02bc91140059832020460980a316c6051c04e8c1f003a02f40558005213e1c3438a90590e16029460e87ed00ba308a052c7150e161c343c5809d183e00240088c27003a02f415c87230b9a30cc618867d0f0a0adc3d4837d04c6308c43784bf0dc61824321409d801200740728c2b0067004461380a316c611dc05240118102304c00e80a308ea120c2408c2b1b0600366198011185d002600480811826007405580a316c6001400681471842305c1c5837100c200cc97f8c2680c30bbc184403380c200240198c1b001a04ec00e80811826028c5b18147182e038460f8c21071621bc60c8d83017a014419286ff18621c8c340821280c3003400e80811826028c5b18147182e360c0688d96801b0184006405d83f60902006c009001a007405e80a31a7e2d8a006c00d000a01bc038806d183a30a460a833b0aaa05fa019c0090102304c00e80bd0156028c5b1800d000a30640fc80cf0e1a1c4c82c87511842040c0198c1f0482307402e837d0716305c0d5903b138a0604036809c80bb028c5b18005183207e400e80bd01560024067870d202a040c82c8033183e090460e90df0102304c02e8d13043e06c460a41038102304c067870d1842002400e80bd01462d8c02881470276305c3ca838b00b9033e60c80a316c600c40408c13003a02f40328147182e033c6c140d18a02181a04fc06d031d018600e8081182606ac60b8d83037230bc0518b6325ea10649828c2680670024610838900660176037806d25dd00ce0408c13003a038460b81ab017a028c5b1805122ed00260518b6325aa02046098c23036e028c5b18051003a02f4004800d000a3fc4987805c803f028c5b18033003d00260048c18803f007405e80a316c60034002840f00ca360c00f4009803a002402ecc170206360a004c0a316c600240408c13003a02f40a3914e803b0524613801d00ba12540308c2e80bb0174611801d013e0524613805f01462d8c00280d1182606e46178dc902a630ca068c169185605248b28c2680bb00740a4816f184d00760b48c2b01462d8c00e840f184900760a48c270746069c60e816918560524613805f003a001402e83f51a8e02ec61182a301a101760518b6300a200742f7805d18360a140a48c27091e30a424a8c2f1c261dc40b48c2b092e30cc33f82bb06fa02e400281d7184607dc371837883ef007402e8c1b050a17bc0518b6300a2027c0a48c27091e30a4038872b0ede05a46158497186619fc7fa8263092a30bc05c81a7183a16243238c2d0c1213f4283929c83af007402e8c1b050a17bc0518b6300a20524613848f185212546178e130ee205a46158497186619fc15d837d0f52272c60b41a782d230ac04f8149184e007402e8c1b050a028c5b185ef00a2001403781fd22e238b42e690970eb6103c61283a3195e42841fa8c29186602e4306867f1fe60924323837d069a415c6114169813e0524613805f003a017460d828501462d8c2f78005091205a461880bb054630740d391710b9a10547c28c24834f05a40a48c2700be122400280bb0552308c0b7c1b703764b920b4c05d0292309c61981691846306c0518b63062607dc60941698292309c244809f01462d8c0028153897230c204fc149184e017c00e805d1836028c5b185ef000a11c4040809f24b2365c6118d47183a054c615816902de30cc7c28c25006601943868c31202a174481e415382a630bc02e8c1b010249646118149184e017c23c8dc9186505be0028149184e017c0b4847100ba306c04092591846351c7db416982a630bc02e8c1b010249646118149184e017c6e4415380ba306c040925918460524613805f000a11dc242847d185630cc61482a92041027e2388149184e017c002931d1866027c617847708fa30ac6149021195e196425e409f8292027a09dc00d000a04ec854405d80ba01a60818c2a80bb017414f8c1d054e30cc00e85ef01462d8c618867d183201a4304860d185246cc885405d80ba0524613405d820630ac02e800521b1052661880a3244101860308c20820730c4051841b16c503fe14192f280c345cc0dc8c12803b307c00e8c30803f4c3c60b401d80c2007400285d10ba630cc613829d077100760518b63003a017c98d401d803a30cc05180050206052460d85eb01fe430c05d8c1d003e0a6c037903d1846414c0518b63083a30b4280931d1a6630ba0a4c10301462d8c00290bf07e64c6a081c0a316c603fc98d80a3262a2d8a07fc0a316c6001405c8409184e1e8c07f401d81462d8c002801d01ff106c61540cb85121c92051d2fd01fe30cc02c80a31856037c00280cb091202ec60c8169186219f414085ef1f1a305c2e881f921be) (ReplayFast.packedGroup 6 0x1842570c015024e38ca1cfc39f16d12b6629e843e8ba73c5472b85d31dfd2b4e1a591571eb52b3e08b8d60956b18ac2ec4a81811a09fa53dc62b0d05297612b834494af1ac419e928087d70fac60592331e75293628b8f148547188431382a325011eee150871287d71eec1f58bf8949712c48594a498c5625743414a439e2a3c1c3068e8a947746bc8ac43ed8d921efc28f418787da469c07a41859476061c0c28cce9477000c0c18c60944f420413c4a25a29a0f72511c3fb1cc5285e7948f3d07ee3d42503c06b00e2312a2abc55709220ec24f7c3c708b113661ae8a5c89af1ac426c84d700512716562834b15090e6e61c839b187611446ae470f9c2237ec2ea8dba8c8f12ac343862920361bfc29286468d0301f4249872e805f1a04387802e934f16cc128862292fb094c13d49799f1e249a0bbc1c7067205da4b6cacf078a2b824a6c0a9016e12f23c0c7810eee25324aec44b0c1d1e0e3c18f8e92af134428e42678006339c1338cec9293030c85c49478196223408c88b4928b335c00149419d3e32a41338ec0927f2d645b085f31699248e37b8df50df100be01780c7029a01922a1c0e50979145e2a185169167094c920488b8a4a36aa444c52b240521a629985271155200e1e28f7a8fdb07240bd47cd822e36aa3dfc6c907461c2c1fa47ab80e609da3d4ccd9204a40ca3d3c41f0a211e960e0928e8f4735fc633818318a51e860f08fd915da164a239c0c508e51e3e249843e8f1b0574838478b859a172c34a846904fd1e261a58cc68f0f04e413b4785928a269c4bc811314551e0e7ea91408f03251c3bbc34b06ba2572016c185005902be05788ed023222b2239c44d08e63e020c5c15d03151dc645b86e30ee11dce7f18b028ee31eac45c476f8ede4af408a811314511dbe47b888f023222da052c0a512391da61a5917a8ecf0efc253852709d6165c0c484588ecb0b8c750476399a648bc69747618a562c7a3adc3c51c991d56090851c8ca32ad453b865116951d466778dcb028234ea3a4c61f0d611cee50d811312d11cae46d81dd11191ca66d8899c8e4b0ae411382a724811c8e0c18f2c8e3f295c53d471d8c9e0b9a38ac34d20d51c4e35486af21391c2e2c18d8a8e031ab435486af040a420485785e88de304140be403381c600ca1f5c4011e6d07ce0e181f2853303941f5405980b20a62068c6cb01a1002607280088ddf16ac94646cf8d964982340c183248d087e0c9821e8cff1b24963467b80d649e20e2c1c51ff111a606c84688cef0db4905467589223202325c3ab22d919263108627092e2e3a305c28525f1178e3e68ed68bbf177c0ed81e112ad177e44588d88bb3178c32485df149217643058a4a8c93176474a8a4a8bbf17645258b310bbe281c2b4893f03ba176452586458a6237f230cc5fb0bc9176630c8a17094e3e6c2ef85d9140d18662b5864514761b1436c88b3127e186429c8a25022a438c2754645927e186445986c50db214e451283c524c5186650a85e28c0f12b434182710b21177e30c8645127e15ac2ef8a49142e3d8452586070bc6192437f86291dc5192650b85df1492191e25592048bc7178c52646458bbe2924459864383b637f22f1c6bd0bc5181e2ef86071491177e30c88b30bbe24fc0ed82d70f92165a2efc6430c32177c1058a3a8bbf1b3440180d313de182c2ef4643a232292a30cc5331165182e40185fd13de290a2f1c8b30bc644647b88a4a8bc7281c0f085e28c0f17ec5b58a428bdf467c38d45e58c5e1a0a2f1cee1070500ce24680328bbf1b3c52145d98a4a165c0f088b28ab70edc6844555879e3e5a2a7c2c904f1153623a82b9067d136e26d893a8a87150c5aa863916b5150e316862f16a1145e5ac8b610c562d7a1f5c48d07d5145603c82728a23197c0b344b98b5616bc13044878c4e1884151867489074ae434a40b389ea02ca240c06f20b911ee9698c7088f3147c07b88e288ef095c104422f845e11d6152822688c7071c1bc445b83b23f8a21bc59b1d890e4e1b38393236910c61a4917a885f18a433f8f310df910b68be85bc88570f142754407878a0f0456944058226045c4a7412d819e16d47e3801902590fb68d3928f0ea50ee633486f487270e4c1c88df50ded017e02f8e96873f2f9c2268be4873730e46a740b3809602cc1ee43898032008c0974315854a3ae2188c023004e47c443683dc861b049c09183ac8577012c38f42b591120ad408a811911610ad6478811314450a7e06a80948533036c7f742978d8e1be214ad1450df10a3e0388d5884d308fc8e840fd81fa2522124c253259e24bc6f54243a1ca3f9c19f424181f205e2110c0472241087e07c81bd02f10206040813a842f49ac0f78dd48427193c07a41f78c4e09f4249908483af1efc0db86030bfa2cf20dbc7bf169216dc3df8868834f009c12c825f054619b20b7c25304f905a6093806082cb193c37b4153858a4aea0a5c64d2471052616886948277171c081c6ad061103462d6860a819f009400d812c8197032c08a81171281032e4ba8113144d02be057896d0226287a057c115022e24e2053c9f109562732007c00f190631b41328c7a814b26740898a4e81473504679814317a502766a1814a81030f341ea84f7163101f6129862680d310dc313405d82560c22019c2a91a61007e2318eba803b)) (q (ReplayFast.packedGroup 6 0x40462078dcc9d9f3ba45e984151d9d20fe808830a84e320fc13887c2a0e30f1434ec4e30d3a16ea4eec6c313b91c8e38a872320f10a9e15386f6a0cf0d747f54b3189a21b24598505fa03215e2805c4ab1dc6274c768868924d20a240d7900aa0bb0b4c95380baa0b31aa485787bb0ded415e17a824f20a30d1449e82409beb0b346fa50418476443281fc5a325bd40f61f8903b8a76238a812c3cd18cd3e767ce8020a04344f420288d09a0b45346828278968f2d0c59d9185168d3f1e7e38b24a027386c09749479512109454b40cb928e032c47a4ecb93762a7c54d826914a92dbe2c28b6e9bbf07746ef495983c2256202ec6ad00b92c668fe879b0b960f5458c4a75a026077453a4d458e16351270fc5a31c3d177635285dc8e171b2438541f381c607ca1e5c5a70795281e0368a068f770cdc3dd41f783ee188a147c057051d03c60788eca8cef02d433b4311877e43820dac0190621001e0da80068e0f01c4383501392a607844434ed99da63b641fb8ee8a023012c3ce4d7d810e35f2804c53b1f1d401e0958d4e9b8324f46e04ff986160c141788c210f3a022c7f9c27f1fe609f2610cc2115023fce15e826087bf0ea402583de9fe30f141e088e09fdf42047e5c22904f138063638e009f931ac41d484ef07b129861e283c114c138061d68e009f8716b47544fb989a215c27dbc04b06153ebe6f5830a9f1b0fc47834f8786de0db405d429786de31dc14b4cd781ea160c66b44cf8446133a7c0d19b0d613dfe5a585f516ad133e1278208861b0c342674d3d8c5a2d02186c24f1a7907461b981ef03a101de18680769ee3072c37c4f658b0a4522017c541005d3cfe04483749e7b0b3489c82b91d15289e513823294b343f452c4f378d9202ec71c85850a393cae63d81789e434a3c3a980f498f70dbc9474adf95be31ea09bc177038e04dc1834f078d5e0bcc4714eff860a0c2c0938c669b7b08fc6de4d2585e23492019c68f072200cc34a4ee185d21a8a76fc9a919053b5663d85c50d5a2b7a750d139059a31be15c8c6f04fd1b3635c86cd1d413b361e785ca9d8b2a0413f808923c53aee0a982269a2f3ab46714b798392345a09dcb790275156e253855a9d5b036413d4c6f87ca08ca5f1ced518de2f8c2068bf29d432cd43694e9f8262000a53bcef914ed3a5e32b83f30bd53a2e42382329caf119472b4e81a4820ef4731c665087d396e508812e9caf005434a45298a5214d447a413b8b8e04ec2d385a91bd52c666f58b189c9310242008b7e9c6707749384e2da4120082710c4690d210f2e1e585c290db172c1e5886c9c3f169c3c14e1b9f8e284270cc58720ca122c3464e1388ca08ca019c033072d381e26585229c0b49143124e01899e1ac2090c565024244126ffc64d0d1937d61278278987330e43464deb825637aa2eec6ab0bba148a6f7c69121d208ca6f5c125005119ae335866901752b964e98ae49b930ac4845407781fa01da6ddc4d30ae136c607c812e9b3b18b47714d9783b23cd26c5c5ab25bd360e1ae830e8cc3198433180ba891f1984846848f02cd35fe102825e8763193c1d8816489671b040a984b30d2935d606a8394896712cc3bd47318d921cc2250c6c90f410ec61d884a09abb0bdc471439386460e4a6accd750ded353e265857099130af416580ba990f1b1c32f86fc83d702b405b81ea990b05ac15f4b6f8b0602ea5b6c2c921b9248e246846e871b0e3449144519bde381c6ff444b99121144226844b190911467668451190d0e7e1cf8b6f089611445b64c8999123b6c2278ece87731b242c183b89a8f434c947817e9a870bbc3a34d3fa4ea0f6a69ec223219534ee7b68ffb0df934de69e83289a67072c2914d2f846a34bc1184d318ce21bf2697c0dd03e934961c48308830f19fc0c34d17823a05e417b91b69a2b035c04a4a4b859a2a0200ac0151495135e00a84d69477005451d4923802a248a324c0150c9100ce00a8032872700541c94483802a120a232c01508c92c6600a8b188623005418840fd802a03f21d6c015075915c600a8570861b00541864081802a0202677c0151f95061e00a818699db0054810477b802a1dea674c01525a11db600a876c99cf00548ac4ccb802a332a049c0150125336600a91d8857f005415f4cd7802a469a641c01524211d4e00a8752990300549254c7b802a3922636c0151d590d8e00a836298cf00547024b79802a2de2630c015238121b600a886c989700546a34bff802a2ffa169c01505a506b600a81ac833b00540ce4c39802a386a619c01521d902ee00a80ba8053005401444cf802a133a618c64f04a6128437a4c2f893627ba616c5b11d5130ae382872e98530a840b24c1d9716157a424c1dd16211a4e76888491dc512c600a82d10c9e1a4c25984b108ba469c60e8620984f098485782a10ded309611d86229847083c2164c21811a09f25b4d2a10d090ec615092450762428a250c4a116d248ea60fc0150c9e1a3491f8e5b0c42386c60ec6a502c91a9e2558eda8aaf179c290851087631a9c1d88557222d306e0e582949833149487f4c17878e07c260acf2b1e4215046ce4c138d5a2f243114bd184a62f4403e4705802a1c125c7c65f24712e361b686670ded2da62d8925c96c7193c5e54b3d8cbe4022598c57f0a392bb636382970dea0d24314832f0d3e) (q (ReplayFast.packedGroup 6 0x14b44b1c96306a62b5a11acb0302ba25da09ec239027a08d241fc71f14b2385c41f4ef393f2145c5ac8335157524fe53c8b4505d224fa763c3bf078a2b9a72fc3c1078a2b526bcc6051d29307677c8b44927f29e471d89e6890f140460e43ef87de121a2fcc5f9127d32ce2af8e5f1af238525fdc5f312392f560ee88dc977f0fdc77a4b3988020fec77846df8dbe2fea530cef317be1054788483f8b3616ec69c83c514c20d2c54446df8c0a180c48545ff8896177636f896881f70ff46e7409d813a177418282ef207a487c07d8ff9107e42022eec09d060a40f4178830b025637ac7db82f10bfe085e3548f8c813b3e8c04e85dd006627e43708b3506e63b1c59c82168bbb3ed404ecfa3061604947db86e101f600cc0f785dd1a0e159c5df89a9027e02722eecfb701f60c142ee82450152049409f86a90d5e15842634bbf93f2232c174879c8bbb0494085803306e627e40f7830505be1aa436d85670f3a177404e849f1bc9238e06f82448f3b27e400888a3119638ec48c46df94c62b7422d8a928bbb26cc59c85dc849b02ac11340fb806603ec182830b0d5e1aa417982ef207a487c814879d107e006c023827d04fe09341658fb517aa07bc04e801106e61aa435786df11c63f5492d46df8dbe2efc59a8cb297ab0ca423c80b7129a0fd436f8b3517a932ce6598bdea0530c1435782f1061604ac18386a90d5a3edc814503d848a0f9406ec0dd04fd40a623c83ab07de0fc42434fb789e60c2a7daceef0a753eae36284789c2f29642fb871e9c0b0fd48508caf01723812621cc430b56193470b4f7f81be1a527bac53112193b3e7678ba09cb339643104f07815235de2b08d3d82f232f2687c09b21260d02606ce3311ad03ee18583051f4603ec35786a905e2303468786db0f3a010c81d90cd0472458c6214d0f981a20fc185879d0086006c0198fa3060a0bc435686a90d5e03ec68780ab015202b412c813f1aee158c69e83f5096a178a69ec0331f460dcc0f78f070022277469e4f07813a277429d4d778b0e188c2918bcf046934f625a853b166a23a47844d0f9a7a35dc05c8d0e9aef02ec8d882389a7b02d4687c2dd04713036182830b1f460bc46f585610d5a1aa435782a3087210d418286af0d5a1aa47d182a30a420c2c07d8d0f01523032687c13f0b0e381a606c30505e21abc35686a91f460a8c85c8d77096e178a2ffcc0d1a5d0ab63648665055917e67bf85f90bfe2d02663c99d166e331c5424b4b8d521abc0e78d32968710d431342c385862bc2584c62b1a792b8e2ee89f294ef244c2958b148ec31d8448e463195ea2d245aa8437163d17764d0909120462be22a1c3c7163d147e2ee8d0e872f150c5a6431d933a2c7c59b888912390b0e58d8b51182e2d12122c1f500860c2a019c31d006508be638851e806700cc1859047072e00cc122830a80672864019831d1dfe009c7ba856915c629dc1178033063a15a429d81e70c6207a41618fb501761aa492d84951e0d2b8e18e839700660c7477f8f7500660c742b48fab14ef0094365903c93cb2cd429d856b1b510aee15d89e487b32c241df8ae285772d2c53b8b4280670c74777831d05760f640194543931a2cac3c68a7887b30b5c15dd0d7063a0c2c81490e107e6150c36583d9229a3edc15d90ce9f6f43841ec831d1f6e433a870c3d91f6a0bcc35486af20753eae1618faa87b3159c18e8eef07b1433629d879d00363f541fa909fa19a14721ecc3d92053435c161831d1f553ebe1c890290f313eae182823505e2089a1eccfab096a0c7487083f11f5e0c7418583d9219d3ebe84f92df05e23eba870cfab096a43848a683d70721438618e909f25be1b2c7838fab096a0c2c27a85e2a1bf14ec59a8da8a1b31f448308e06a1af0c7411c4fab85ae3eaa7dbcfb700bd3eae18e83971f5640bc34a46318c62484c09f50cf8a76104236ac6d5004a1112814c4f52435001e07680069a6f17148a68d3699673c242078ef298c70e8c7d34c038a82300a5face0b080637ea3b1c763029a051c6594413936e0e42208c41317d21074208841717cd2f5e5fa8c6322ea2f5a70fc363205136a625a83d717d1343e70e8dbb005133fe6878da919fd2fb627c8419a16e1e62209cbe90832104c2058c0a88332fb420c8f269a6f1aac35686a50b4e387c1848d3708f1433605b8328a19300941ee4c0d827a08e25e3c07504ae2f1a5f4cbe9219210342078c0ca193301c20a8f50a18b15a4861c56b07ad2e469178b90899b1abc26690bf9bd60c2285ccfb7074a0c1a840c4b5179940465af899915061e345994bfb923a1804486430798ce0c1a474c4a7095a23a25dfc94d053233b40b34bb597f62ed42e78bbe933712b457a899b163d3e063568622800b00143114f298e0a188a5f4cf291e46106c5f44ed380960f7222ec45d23c12fee2e88bfa9d9f40446e94e5f88ba397a097c025003604ba5f1c10b06063e02539c0ab016a07b21f5c4890a850e465f183ea845f08bc1c849e38bf618044f18b411df229ca5ebcc6322bd2f367678bd7083610345e64bd797ae103c7694d7783ea04ac18545e38bc642046bb8bd2a16714cc48e50a9879e12d2851c6ad0769427e35685ad0b5e0c1e6f58306a05b40b44f4509d92ee190c47b50919242076c4d05087847e2762842c4a715e9420688f83f71799) (ReplayFast.packedGroup 6 0x13b4657915b17da0174310411d860604ac092811d0ace13d425a83910a0e26dc63885b32159047e02f8033013a0c84016806105de075c0958d0f024a047427a89f9023e159c38284b50825047e0f7811f0a2e38446088d6f028e07465ea888e823b04ac2b384b508320faa02fc033013a0c841d982ef14320182016c09d064200cc016822d0456017c2b4811d06e60f9459a853b03a20c2442187390ad60f5c4cd83e90a5a39147618cab04fe09ac4d941d18a762cd40c0837307ca411c683856b07ae266c1f4852d1c8a38347618fad1955017e019809d064200b4116822b023a0f640f7837307ca3d342d683090d5a0bc4421805f0a0214243678b9313f23ef401480670ac21bc4290839718b2074413f899d0c9218044f4405f8d5e13e4022805e8b5b04741ec8f4d00860c0c6a743d983de0dcc59a853b07b2378c7888a7507d216b208ec2ef00c2010c68381f5015232f408e856b02520f5c59a853b13f2266a08ec0f901523ee40bc402d823a15a401646038ec62e445c043e98dbe18143018650809b3c345f08cfb1a96050c474402d823a1584019809d064204744a6802d146201343ce84b507d21c0437884f100660e44280850907e609e40e88c888f3b0dcc4fc8fbd03de24fc2b089e909e226b42d6c6010e510fa696f85af0b5a42fa026c4b50d96362c18184f11b1616ac265856107221bc429085010a120fc415181d118ce1924041804c805b00cc04e81ef0642253408e802d146212d41f5879922fe49dc1d180291bd6158402483090de20b7c1f48ff30a661e72518c567023900b60f785ab0ace12d41f5917f24ee1e641d180290d96132c96f8deb0092158437885210546098c1f4853306e6004436f802c87d30dcc1f487811e122f7c20d8f10929b0bbc08e92df0b5e16b4208cdeb00c10fae25a8410823b02741908033166a14ec6d4811d0ad60ece59a853b07660dcc0f783d914c22f7c6f189e3029a33e208ec09d064200cc59a853b1b5215ac1778061025e278c6878bd717d20fac4a68489046632f47d391e701f205e408e895694332cd429d8da90ad6278c2b18be9129a090465e499b93362b5c79149e993f240443399003078209324f1c12f1da526b66ed84151745238e02290e9135a07d241fc9f913e627e45af8a8723122b22203c11f13f20dcc203442b87aa40921ecc78112c60f6421546e18e3e0f144b1467395ce2d244f38ab7056226aa2e8ca79047e279a296c53b166a3c42203cfbd0a590fbe3008b3520e242721ecc11500210f2e6578e05075e0fba12cc4ad2165093612c8a6281f72e8407d8dcc848b244c3178920827b0bc409e8d2f049a09121d9c37300221b7c78843a7817229b20d3caa1066a2c8a04ecfa3013a069c77f4259952627348c48af0834f069c3398259074e0c1489c87011d410e9e019809d034e0f2c069867304b227e47de837307660edc06888e3080e0e9c7ca83d8880f3c542fb83d914fd0f2e36d84070d5228c21d9c02704be00cc4fc83730ad2172c2038fbd11c60ecc06883a707960f141ec85f71de9101e7da86e084b316c412c8621060a397c75043d993d62d4477c8b5887972c6c58a863916450ece77b8e8d078a20fa1d3caf7150d0aee8018b5084b3006c01280270cda2c74794843904b2458c05591ba834f009c339803306e602741d9866d13f20f6461083cb034e0edc2b383a3074e101c2968ab30576278c30085f7169e27a453e8ef916ad101e52c8a190e3d0aee2e882ba834f19cc1d9809d14860f6401983730796009c3368c21034e0aec2e88ec8834f15a4013866d1842069c0198373159a101c1e28ef51d0e17dc300902d169d2b360198ab386e63b22521c09d0ad20ecc1e583d90066288e38f896314b20f1450cce171ef5278e20390710a4a307241fcb1b210e29a22e8cb09168e2aca203ca2322f234821ecc67301a10ece2e883b3075e0e8c2e3809d0ad200cc56680270ce6286441f8a4106e6097c1ec8407057617ec4f18b3a880f12d430085f715d6101c2538ef087b33bd478a8a4307b20f146908a22907f00cc41f4a1987660ebc04e8acd0ce618822e8c3f107650fe62e885cf1c9d0ece0198373013a0fe44fc86731c520ecc09d8a191f7a145c63243b3813a43141d94e299fbe0c121d9c3b3060a1abc8514c658a762cd47894bbf8be62da21d9ca190765290681e813c876702741d285690766107c01983f913f219cc1b98fbd0b8e2efc28b8ef71e2a02fc2fc8e29148216e45a24bbf8766086a1fcc6730b62188433985b107f2460c04e83a50ad212d4875803306e620fc59ccbbf16723bb42068efa977f3bf45df8f0c983b3eac18543f9874a02742b484b50a760fe2339c09d1dfe19cc0138bcf003634ba566c3ab1dfd19ce04e856b0ce5238e53c8b4d183a279a339ceef013a2b344718672963b16c472c48e38ad2034c1eb8bd711c60fe2339c09d159a15a425a83f90f320f5c122873f0ce52b36897809c94472c848848b1c942f4abc20d911b17ed102e373833515990fe62058c6507f23c9c1ff8f1a8817285c5118f2308023c621fcc40b07f23cea6f3cb1f09562b526c9cbe11e1a100c77e4c8f963e18b4591402d9b26379c5f0802d191d397e1d58fde949b4b2c13c452d83ae2932215c71f12c614b42154ad79cbe3b1c586493f93f23ef449f452d9f7a)))) (q (q (ReplayFast.packedGroup 6 0x132c181812500ed082e32786c90e3a082a106c64f04170ec437a408f8c9e19fc7b28465247d01de0958705164900b603b808f005a080e8a68ea080ef023c2e286ad15be02741908033011e1e6c03b873f04be27e47de837304063f640f789c31582297c1108dbc840727e44658921041a2372047c09d064201dc04789f9005a080c1058225047644e4733420b840600b41058293227208ec7ad4293840600cc04e832100ee27e47de8fd9013a0c8404789f90416246477c88a28417080c019809d064201dc4fc8fbd0525080e019809d064201dc04789f9005a2b045648a5f0406270c820913884073ef46b98a5e811f0274190803300ee023c7de80110e3e14d4105408f813a0c8403b89f9005a023c89c823b0066080c7ad8292844b3d6c543420d9e82223a101cac9221a297a047c09d064200cc03b808f01e300447b98fbc811f023c04e83210406027419089f9006601dc04782250526083417486bd07061ba41c081e103c6075493482890fae1f4c393831b01e245ea149cfd91195089656486bd1ffa159455642038ad22cd2047c09d064200cc03b802d011e310c1498fbd044a0fac69c820285271ae44bf830d0da5023e2b1808e834f158429d411f83c20882047c09d0642023c2b38b34811f047c0478567034d080e48984cf16b1069e019809d064239e403b8fbd03de0dcc29d8de3044238cc2fb803300ee02741908373144614b208fc09d0642159c149408f805a310c03bc08f005a01dc750408f85de023c56f808f00ea023c2b4811e828f34345c0411f813a0c8459a811e827736ac27583c715b9047e7b0809d064200cc03b853b023e18a40d3813b078a13ac085806082772cfc5a681471fd9047e04780330aca01dc177841900c205a4091870502761882047c0770066080c08f873f011d047e1778243016e047c0118d771a49023e4fc808e861b14dc7ba408f805a023c101803305de194c6e0861b04ae18a404e8321061a0bbc03084cd02161ac457186b30ac2102a186c567011f018404e8321166a00cc10182ef005a194c6e0861d00ee0ae4314810b13c6023c14981a707d62b8c1e283b285272cd47b0408f852608cc14c808f08dd0a4e8318d0708dd08964b48fd71525080e04e8033040600b4149807705de01841128d2509e6009c0118561083234f405b8c7707ea146a112c54d023e08947094203813a00b410182939766341c0304203805a01dc03082031e9a04ac79487050572095c31082331bd60eac21c82d90cda12dc7d7420380c20274190803300ee0bbc1014207a0a2081c12dcdf1044a0902110c8dd03b6256a101c419025e14ec3c18621195e146c63b866f197904ee33a8caf0a3501de177802d040604ec79f873900ee018209dc203027601d2101c02d05de080c11082cd04fe01841f280470466178414985db061a396a110c03305de00b410186591b8204ec12d8bc125be3492101c033005a0bbc20c8203059a44e439c806104fe1a4412583e5008e0884119801518ee147a112c0b504b624f2101c20300660bbc09d82250d9e249c2d78410840700cc04e8321005a0bbc09d8225083214ec17786cb1d2e1b3c49389790d5616bc63b842908ca161c0ba802900c2010c119413b813a00b432685ab208a249a016c649013a0c84019860513f200b45628b610a2e0cd2016c033013a0c8430289f9005a192409d84f9006600b404e83210c0a27e47de86490de104ee4fc8fbd0de220fa016c2030da218144fc809d064200b428b813b16b22d7c27789f30b5a194611d91d089df17ec907413b8066027419086050da2080c01691851de500b60168061024604ec0b482ef0ca23e5a101c6d1013a0c8430289f9040624844d081d916be192428b8b590b3e21444f992070b59080e368802d00c20bbc019860513f2027419086490a2e1b7c0258701079a13bc20891af0d66080a39cc24f0b591c066d8834106921bc67f58ef28a0f244c4f5850713291b7e2e5802c8da300cc30289f9013a0c8456086491576167c56486bd0c5a0bbc3748349067e08ec73f46519b762892324d14d0059181639f802c8bdf4aac53445ad85de00cc6e082bd04f1141e0ec885089f32a1c9558ac889db279c9078ab6899f2aec6cb89948833026c8914413845a1e1a203c5af099d0fae53a8b4d1e6a2ada1f4cb1b13b229a48c48aa087b31ca41c143cb83b224c21cfc07904dd089611284bf1b810e6e67f839f02860e6a08ecae10b5604721d9c4eb12ee2a846cb88f6872f13d44f14259995e456c310422381ca337490682dc828f2adc1a98b4c823f02e41d390d0823b088c23b405f9692369c55b405d921a2c3459592031319013648e8da711b900b604e8321006600b40eb804d07ca08b4115805d225e060417d8569166a39146558ec31cee00dc879826b03f217ba02ec11d00be0174292840706e60f942b384b509e23d847de827f07962ce202fc11d080e01741f2805f06123d3435786a90d5a0bc427c804518da09fc151405f823a0dcc0eb8d0700be3ef478882591e19017e35c805e823b017417780611e9a010c78381f480bf075c368405d87b20bbc030804303ea36c4577404d813a0c84026856913c9013604e8321005a075c019805f023e0dcc203811d00ba14942b384b5009a3d847de404d9b261424026405d880e159c25a83eb0f32) (q (ReplayFast.packedGroup 6 0xb0c05f825f164a08ec07e8fef21950b0e4758913182e23da153caf5163e1d848cb8b36817f096c16180bf0a4a29dc7c785f30ade1e7212fc25b058602fc53b85f30ec502fe05f81e115c9096e3cc890c841327e4190803304120c24085825b0556048c35c425b812a01dc4238a26841327e403b8321012a3cf401686c900661abc35682f1054e1b542e281ef144e0aac0918ac5156e2aec5498aad158208842f984251c0501de04a807705de018427c843880ef0c840168077040f00cc09dc5610d65048e3c986f080ef0254016813b060630b403b8303024e048c570870504a23f2c104407793f2025439f8321005a04ec03b810b00660a8c073c6d101ce069e03982ab04fd04ee04a802d064227e401983090d5e1ab41798713034e04ec2668c6f04f104ee356813a834f00b404a83090e261ab419089f9006615a409dc73f08560ae474582ab01ce2b1455b8abb152612ac2f9868881cf1b3c37881db070d025601686c90642025417780e70afe134409d84290136069c4ab413b812a0bbc073802d064215fc36480611a1e01dc29d895681cf0254177802d0276039c03a8193840e47141c4825a81cf0254177802d185a039c33f843f183d039e01989f9064200b404a82ef027601dc616873f04be20e4093812315c21c145e3825708ee0db41a282290456065c0c982ad081602ec31180e70c52126c1f687612092358a1f6c77d124d097e01989f9064200b404a82ef027601dc39f81d709d904ee0308095812a159412f83ed064227e4019813b05472adc46e8a931542271c556413b805a116c10582a307da097c085832113f22cd44a6813b2129116e04a832113f20a8c091812704be0fb4019802d0d92102c22d84cf090e078438286d2899f1d846b186531b4d121e5f189c8854702542b282a2890714ec11742a3805a0a8c10583ed0a1e025419089f904be00cc36483090d5e0bc4179821f1a8e120c020823305560b1416c8b6f1e4214741a4852507022adc5498aa1232e2ab2241c1a50dbe07cc24142a3864227e412f83ed0066102c22d82a303c21b4a151c32104be00b4151830888b70e0c32489c4881716bc56242a38d921abc35682f3099e0a8a1f6c09502060c0c56f425f8ad20256016803313ca02541f6820b0a1e15b4364857f09a2097c14a86f90a46071c24343ed8642279404a89f9006626b4493417d8a0e0c7204ac9e5012a00cc19089f9005a1b24265856102fa08346bf850f07da042c18185f109962c942b086fb0d921e0c2b0867f0d9214946a287391c0e1614232800f0bee29fc55d899508b62cba1f6c02d02fa27942b0820d0a1e1b24019832113f20c2417882f3043e158437d86c90a5a02541f68bc30a4a102c55d85f71085102e250873887db158433f86c90a5a132c04a87bf07da381c292856f0b0a1ce42328def21b2383c205417d864227e42b0803302fa042c2f085070c0909360eb824c82fb0c8401689e513f200cc2b0830905e23d340be81ef012a1b2429a821f107e2f0c29281d70e72210c0f09111177120fe19089f913ca00b42b080330df6025436483b703ae210c7bd883f16a927962e589e52436040e08185c493cb171435686ab0b9600b436487bf061213d423c49ad935a278e283899d138a3f5a4d6c95b15420454302497f8a0a0a524bccc5b1972000a15dc2cd0575253658d89d9231229a2389c2cd227248fc0a98712911343e47ab44138606171458c85cb0d4a012c1f342a7a0b2104a10fc22708ea0a9a02cd05103d6087c1a08bff00b208ca112c88911b9083660f820d044a24fe352923a924f2474475891311ee305c4864889914623ac87b888e8df71bec55b40959a2a418c04a8097046602ac82748439386256c5498aad14be057403c8c52907f0f2c324834906fe3a623cec62b0d0647ec6f347998f0e1e6215dc1a304fd02fe161859d057602fc09d8a4915a91e6684a8b0c8f0f14ac5864783845e1e0a3b1c2bb09ce18ac05f42bb83e20aea126c24d10e234e42ce8b5086530ca484980f7093e02d405b8d308a1f1b24287853505e63f1a29ac49f0a691ce646e888f21aa23aa38fd17f075216d2380cf6d1ff61bda37dcb2b131a1e2453c46f1911e147c7eb46df852a070437c46d39196228c46e91891231102e20589c28da30d5c367d2ab12951ae64ad8a5f155a08847f146b38a76097a33ac51f11b918c64ad88dd155a222455046058c0a270a283c675079513b631884ed156e2aec5498437154113b61e58349068203e40bc8c770df618a428384ed241e3dec4e683c713b10f2e6d383cb070519d632986488bc32674542891d0bc22b12329c1e10a3d16be2d78ab68c930e0c428861d869626d2302c95b1526088481145f1938626d4451893108b627822f0c45b166d176e4e28cc68b5f2aec5498c17154116b615085378c4618942d8843e8a1f13542878535a0c21be2296c17b038e072437c451f8696232a1e5c3cb1145102e549895b14be2ab403c840a89f32ea40cb816e899b1b2426682750c4e133e290903a899b0ab4644800d251d10e6966804702dd10ae52686270c46006c73144199d721bd2205c15d18690fae1e68dea876710ac8e243b1928a3352186c02d0d8e197c2d582931dfe17c41d5851085272eec956425f8afe1b245988f7105290896327923f0d1a458c0138f7680ef) (ReplayFast.packedGroup 6 0xa4e0128178842f006c10b425f8e5a2644058425b86923ff2126c59b0499093e1e091d721e9093610785bc848b23941df88ee848716c45a14241866e304a057c181015d08be06b8ce8841b307c91f864f05a20b1c16d868d19da0dac37b91010d5230cc2c08fbb04190896129877f17050886058816f222a022410483630d021ab4382816d1751086e12992cd002e006c2b082170d5a37745d4421780fa1a0421f420984a62f441a1922509263212103d2d320b5064e2c18c8882fb3b8c3cb8629246904ee2bf8820826f193c920412f86ce084a095c5cb229a493c16b81530f36089c0be412984a607da093d2cd009205ba092c24305a61a42091c25103ed04763b684d68207240c21288ea81fb32bc850862481cf094c49f8c30817f199c33280ba80ef08fc71d8f010c2101861028c2680bf0da490b405d85820a8413c404381ca12da016c02d0aee00b402e82ef00863f0c02f8077017e101c5708060817f010c02e82ef005a3f0c02f807700c2047403a405f80860174177802d1f8615fc02f8345220a1b5c2b1925e80bf00b402e82ef09a22c942bf8043013605d402f9007201101de021805d05de00b47e189f900be343c8288077080e092c6f580bf20122dbc6be856c817f414412584071f861b1c673804706ea453429d809d1afa2dbc95b8297017501de02e82ef00861b1c0c985ab0cbe1ac410d850d1679017e030805d8086277401680330276017401680430d9600cc02f8305229a1abc35682f1017e039c07e8eff00ee0fc461086d507ae0ed207ec05d060a039c0198043005a1ab405f80fc81cf00cc02f8103021627e409480e680bf040c08589f900ba00b4021803300be048c1868eff1f86085c29283e91b5629c455689e123122cca091c9f900be00cc021802d252e04da081c05d0615017e016804313f200cc94b812280bb017401680330d66158402ec02d008627e494b805f0606040c8a6805d0ad6027202ed14d252e0172081c02d0086132c092812b1e8a380202fc043005a4a5c4fc812700be453418482f1020604bc610809c825f00b4021856b0aad040e021802d252e049c07ed14d13f2017618e83ef00b9017e01989f9008600b494b812706120b7c081805f025e0fa407e8b35032f1804838412f8086012c01641278ad227e40218127229a04bc019802d0df6176c300830905e2010c36584ad0d120aac0b4cc2704f104be01680430ace155a093c9f90066048e2b4816880ef010c4fc873f0cbe19b404e405f93ce01dc02f40bf8d8e403c7818655062a17a2025c2930ddd010e0168577017e010c016804b0d9231ec33f88351cad012e021856b005a1b2409180bf05de010c0938d7d00c2343c09781972026022c025827f04fa0af45b78d590dea0dbc05d87d51245065e09786c909961584592905720a216d41258c7116de381a097c56304a64142093c9f90066010c0cb85630c6200b44fc8043017e00cc03081270ac620dc07c928f02f1049e1a483cb07b1048e02185670a7634da07eca8513e2271471d8b5a817f010c2b580bf005901de03b8ab680bb24343c3805c817f010c2b18033017e27e40cb80e7024e1bc436781150bdd039e07386b8817f010c2b18033032e27e4318803313f2065c10380bf0a761b2407e86f103c22cd40f781231b6a09946e240fd8e0230a407e4123824604ba05fcd63017d081e0cb804313f200cc2b18136832f159c021417d91c608ca0b4c9e312b62374562813d8a66190a09bcb3502fa04be4ad88dd1542480c556412792b6237408a8aa0817f24c44ec88a32406278202cd2190ce1010e02c8043060a0c2c0938043027902761eb84b5166a14ec4cd4081848a247202cc0431f46010c04e804300b20c141788a4080b31b2402180330102082c02c857f09a21be409b91051716306c2914059806627e40b480810aee082c0858225017e01642ee91471a722aea05fc6c900860c2c2e585c500961e6c35683eb07cd020602190db010200cc3598169006627e405f8081032e12d408581ef0a762cd4097921b044a11140f084510bb9065e4ad8a930ece2a820b4c0430615020625a856113f202fc01980430102093402c408193f2132c0198081024a04ac3b683b32536042c36486d50bfe089205fc04302d21cfc4fc803321b61acc05f4169808627e4019856102d202fc29c86dc817f075c33980bf157634e454940bf817e34e457a873311d505a62d283b321d503f6327841902c902fe53f89950f122cba04ac54315e901de1a58a7880b32b9c5a28a79131a2cac02c815d23d501662e88b4480870c8401686c9012a02fc17780611a1e010c0b48d4300b22b8407e848280b3093c1a2819704f9010e05f82ef00c2343c03b802d0d92010c2bf84d10826148c592856118e234942da4043812a3cf405f806100ee00b4364832100b2081c809804321bd081e90d85ca80b30c844fc8033012a02fc03082ef20ae153402c9051049601dc79e8d0f005a1b2458c84cb082208bc63885251c0e075c2c185850ce209041a08349040e2aec110870e840f0e0c39481e1095a353444740bf817e00b41908206817f01dc04a802d0d9202fc1788209045a309c1f2827684130c8404a8209005a02fc2b487131daa437a05fc03304120c844fc802d012a01dc76a83090e8e049c15d82a302161b24194825b054e))) (q (ReplayFast.packedGroup 6 0xb8439085251d3621fc1e28799a1fe1e62192c02d064922d64fc88ca8f33159446045df8ae61bb2159c35320ea0e0c15985de899b13343cc48a98c9a22a2389c7131c5906c60d89282916327e452744ed838e13b23f6cb790fd922be135835690e31e6c2e59139059a3fcc8578e208e9b04648718d608e5b17fc396446b88d609fa2efc2e1066a440c6348fc1090a06bc89a437ba29a1e6c2ef92270292123422d89a9205e20dc8e3874d0bfe0dea0bec871078216640be48ad859249242a748ab828635aa454c6c3234639d2453c4eb04e710546694189841e0ac413983010312214243ec6c9196a21d69698c2c90874b647808e3a8e531ca41c38ac48f7f0fd43df8662907f4944342483785a2345c0a447c3972a0fec5cb47ab8f56264c4c347ab8bee17ec4c5461d8c3a270a3ced02112651e666fd8df307fa2eba3c3c4c305ce28d23b8cab5149d1c5605f8c2a8e27158c7ce4711805a1bba37dcc690ddf1b7c25486ef07d212a46bc87148ddf2dc445b46df8e260fa22fec6df09510fa637d83e9116a28bc2fe43e99af222dc51786ef1af222dc4548b6b114e22ac254918d115a15941f446ef8dde22a2254c771145e22e438888b50f0e12a4454478791561c4445a88b90f8615cc3ce47118bfa22e44c78a2f116d17f645585fd0e221e622fec5cb115e17f43c34711915620dc1db85630e211dc645c88370ee117f64c488b70bfa1eac45c47878f0e22ba41bc5250a623e6c45b47ab8d8a3e644538353061e1e762b188ac8f0f22a42db8787115e262445b87991fca22aa3ccc8a90f321d9c43e47998aca463445646df931222dc5b88989116e1b0436c8989116e14e436f47879a7222c2196c7ab06591bbe37786fb93f222da377c8b10dde1cfc69c88ae8ddf176437d862b0c1e109445685650f0e21f2254c4a90bf6180437744a989521794458914d115e0f0480185d90b5605f23c3ca2f0ece22aa306c60d0bb11e0e87485ca8eff05045c4476d881233f23b1c999130610944b44103820624623b0c8eb24f6223a330c66124711d1e3b78e9e8e730f9475281a4890f364c2438efb08122f72395c1e3246e165a38ac8b50bfb1c5445b9297116217f474a47158d823e64389c5670dbf1b7c4534711a1fe22b2382c46509651bee2ce859f0ddf22bc8a688b08dbf22ac43486ef0dbe22a2377c8ab0dde1bea36fc7670dbe21f2377c8690dde158c4568c05162222e2377c8ab0df61bbc7cd46fb9aa23d8445b46ef83c222ac6ef85250dbe15ac45446df877e43fc4ef437590ea0dd236bc08904f51b4e4d4905c8da3335c8a444478a7a111a2fac5f5258224322fac5f517f513d62b584b481ef03dc27a45298a521d82367c53d21051ae60ee88828d671b0437f8eb90ded1a467588c4a8cdb158421f45df8b9619b41e98ecd0e7e15ac3c5914d1afa119c236827d03ea00b409881ef0d66177c06586910b5f16bc39546b3826207bc15a86910b6316c46064691999e2dd420d8cd28bbf08ec8e8813103de41fc2ef85fb19a519b6164866c8aaf0d342ab4673a002293a336c46d04fd198e2d385c2834f07741c381a706ad194e8d88278885310a46b0464984760d248d24643884a1a5a318c3490df21bdc2b786290b2a0dfc343460587024aa487d45ff86ce0b440a49227091a0d8c7f380d912f917ce129922517a21dfc59384930be33e2413c45ef8bde00b452389951d22244a2f7c569162a00b452389d7122517a63148c252219178683786108bbb00b42ec44f589ea470a1bac375147d16f650281e111610fa66ef8b1087630fa41d844278b7a109c20484011755109e6fb841b174d04a667781e90175049e213892080d31694497825321d604a403481268ba317446ac45db8a561e822e8c92f044916f65fa8bae8b63076c93845af83b6256227cc6c10a0a13e46db425d80ea09722c0d0a10e221a32266c4cd07f610545d3420986ce0824112457797521ab403e45578c5a1a5c37685410e29150e2b986e68a1f18ac5df450d89960f341ea8a3a8a0f228c11f88ca89f3072c4bf44ed867234d226bcae906a62a32267c1c1038636da266cde908122e92243c41b08022f62241c5f7001d120600b90c888ef416c21f445b815639ba228c29b1fa510e66678bab028634b20c2cb73030a100c65d4435a57e228a145c05503fa0a2c240442b947a247202cc0590dfd06160c28d7b030a394465f4429876e43aa20cc6390dcd104e5af8e670f5a2d62002c5a50009099e3b7813104cd104650b8e60881712b430c44078ae616421f8ca0303c222ba1f7c99902322c6a1f6c9d9023224c21f5c5330a4e23421f4c003128a09ac67043d982da1c14044816e879724c408988a2876b057451a43b39146076c498438980ce02ea1baca4f0be6291a1b5c5f720e10ca657c83c716450c862db83c112d90c762569084840b08145264315847e27d2186c4990d210c261e283c1151105963278e4102ca1bd40e78014860b01141ee41238b66048a181c16d06890bce21a8028841308244be42f192560d8a163c09b027e0bdc1a042c382ba39aa160cefd0baa3952121c25302de022c043824318c2336449e8f87017e10cc31242bb84a602c40b782430116318466c83a7045d097e16f825e80bb193c1098f6500ba0dc2153c36704490a8e12992390cc6370214bc64d244d) (q (ReplayFast.packedGroup 6 0x45fc6368f79008a3d9a003c56903de017413185090a02001c2b08520800f349c6eb81b9198a03ac62b806b1ba211f400390a5017a039443780df1b8e372c5bb82871a55001e6e88d271bae06e4662805318ae00d40038dd3018a11cc226828100fe1c6c3bc873d0272118c3a8413986be0d3c54a41238ad201742658bc30ac2048c0a2851b02c604e20a2cbc324ee15a42b084cb01fa048c0a2813e82c70e9c0f583b707e6148424489f90bde37947de8bd10f1e22e20a2c0b71352420c09c809b03ea06fc1928007957a33146e98dd718ae35c40038dd08273146c631851c824703f42b4805d024607340e181c9039e0c9455e81f5198a375462b8d711b96349c0a2877702c5048e02e856109962f0c93f917f24ee03f42b481790b0e419424a8123098e45043548621197a3fca091cbc324ee127a07ec3250ad204e40f780fd03ea3b3c07d80d9214903f60f7813924ee45fc234804900520e8c7b380f993f2047a06ec889087101762b4820500ba197c2b085e702ce159c290405d81fa081406e802700ba47241928d050481037607e8205004e01748e4802d049203742b081230326471407c82f88327169412040f9840a471412c81010326460206ec0f9004e081407e81ad23921b2432f92ad1b1616ac4d3823b04ea00a4465810514220c940f780dd16ee2af44248f5b1101092607c80fd040a009c02e81ad23921b2412491c50526197c95689a704ea00a406e88cb020a284419281ef16ee2af44fc888e852708148e480fd035a009c02e80f9064a159c25a82ad01ba0fd42f142498b4a16ac120c1d7064a07bc6ec81f5823e262453a40f98ace472410280fd005a006400b82f91b16009c02e84cb164a16940eb80f9055627e418e81f481f303f4102802700ba12d442391c904fe01241928bcc804f081447282cf004e020c13f4027840a03f40d6887f0ac2159c21f851107ea00b447282cf0d92009c07c827b1d0204e469f8390835b00b443a4027835a081447285670ac2009c43f80fd0d9210fc014851107ea090401684cb0fa23df4080887c84830b3c0168b7d1a7e09fc06e80d9072106b6102887f01ea4a3c33382bf072a06b413f40fd840a03f42b482a681fb159c2b4820504a62e3c8e483250ac2039c25a8241052630b449e824901fa05e40eb92771db10a4e10281770449090610285610526094c3648ba90aee0d0c29082411c0d0a4e1298e4717520d0c17b836f027d08168e4804793f215a402341938b0a064a07cc4b505a23ab40c3404789961b2402380f900c2153a07cc0f9008e1b24410857f0b0a160c33b80bb010643d207cc047059203e486e91bf03da035487a412d99b20a4c1a140f98ace1b242658061149900be74e8dc319ca361c5e2802f1d25011e36484cb064a07bc08f80470136159c4a2867f025a158407c852d0daa31ec41a889505a61dec7bf8b76825b15847958d46808f047c0f783250d9200b426585611ae204b40238cc50ace081436a88951ba21d8c08983b4808f00640238567128a32b463d867f05a609fa102c12d0ac2047c0f783250d92132c2b386d5128a374433f8c7b106a1d8c169877b01062af2096c561023e07bc19286c9005a132c09686ad250a081417b85670daa22546e88c7b0ec604fc90e8abc840b00b4192812d0ac2047c0f78d71198a08141f2871f076a044c33a88c8876b0ed44fd471f864a223c4ad894b16ee0d2c08090611b95081655e895b1cd2252a096c4cb164a1584364802d129a159c08f81ef064a1b544a28dd10ec61e2c38f812d040a2af4638893e929b4a5c19281ef023e159c4a2c4b5063a374a44ac32503de27e4081811f1ba109460168e91147d07d63448728804f009c2d9825103e91e3e2fb8894840b16d400c820483eb188c3c7862681bb0f9406e81f48317062c4b4493f87ca03ea0e8c76f1989047e08f81d0824315fc0909230924f01d43b78c3e92471abc6ae491385aa46aa472c87f0d92332c368866716dd079e0f3839487970f2c4d848cd86c60d0223cc8cd08f1238e2688f62919b033c09883f51faa132c84f447988f204c2465c1011c39062e4758a1b15ba062c53148c987062372463cb991b46100c6cf48c5805a22c2461c073252517d62fa89110c02241a228c29d08a123067c3833e917f133c8254479899611e245ec4cf094916b67e985ad0d651ae635c887b03ba225a35cc1e103b62492329c6b911a100162d28653000922ee255863107010086010856523bd22e67bd889595ce2cac5a291a9169921fe05686650da11e6614181fb1ac9150e45a86c510fe230c2a18799116a00b437788b9119222ec44a88a91d12231a45dc87f1186150c45c88c9059a4b5c75b8629245a231a45cc8b90a4a22d429c8197117d21fe8a68543916a238c45e85431f3221fc42488cd1172149445d81dd180a23922a1c8c51196212446686bb0aca150c46048cb91c622f448988b90a4a164424d88c511962324314868c92272124466857311cb158c46048e3917222d429c88bf231a23042b2876710fd232e424840b119922e67cd88b4909322e443f88b51196212445d48cb96e222d245cc565118222d451788bf231a15ac45e48b7a3a611023ccc799145e22d23ccc711116a22dc46188bf05c23e6c2928e9b10fe172c1db8798916f22fc45b85f7118922de01686ef116a) (ReplayFast.packedGroup 6 0x361c581ee801727dc389400584a60012000c9f9001603f43dc802d0ffa01ac0008113013d002e1b08001800200b43ef800b0fba31a4038806f041e1fac39f85c51f661fc2005c00b00464724016800d000201b4035808d01321fa440087411079023600080fd00da01ac3f1808d0ff90266016800100da01ac04c818d031e07643e0409990461f9a011c00d000201b403880230fee20c43f4402381fa008c1b0882680470d8400680fd00da01c4418881c801b003400080fd005a1f7c1b087fc801b03f4036806b001a008c2b0808d8e82206a011c361001b158407e80010fc600343fb800b0d821f9c2ed87b0801b03f4011800d0ac2158c40d881718021cfc40f402386c20004038806b0046158c3f2808d07421fca046c001001a158c3f280690fd6052c69c86348047000407e806d00de1f8419987e2801b00342b1800100460d843f8402380e201bc28186170c6a15848a6882f06222102006c56301fa01c403589d5102d002e00087f501fa0d8441240018002048c000800b0ff60004036807100de00340a28872801b00045cf881305c224bc2b2886b10be211443c8b8f0c6a1afc61e84c30ad2214a005c00100da01bc07d826300ea00047af873f10d5000607e800b0aca003436080010ad220f42ed87c480030004005856b0ad201c4035806f10461fe4415826f0e8a115415587c9109900360058565001a01b40388569108a0902006c86314421f12005c00b0aca2072005c5691046206a000c07100d601bc0008565001600340468c75140e02646db86ff2432434c2768023020e3df413040998aca002c0fa408d801a002c2b2808d017202dc8e9849306ee028404c813508660712046c00d00161594000808d0ad6071433d40a1801a002c37f83730002003437f800b0aca04e40f58862811b1b14006800b0aca2eb437f808d0f3e026469a855d0e9204d204cc00d0dfe002c000806d00d6314462a8c450dca209c1a58814811b002c2b28bad0ad6003400585650a42420c23b81c5001a1bfc005800100da01ac2578c4700da01ac2b48b4b0dc23112006c565000201b4035800d015207240e18a070ad606942908c491d4a11745b28403189900362b2800b000215ac006849123be49740d68586801b1b14038806b00de31d4503817f1a6a156401186b1001a161c613861b0b590036035807100de31d405c8499092a12e46538c990c6a173c652400b8ad615940008099001a1b048e991d508ee094c00583390cf5003604c808d0aca0004050800d074e110c433897c814300042b280990142002c0f3413980d601bc63e8c790dca31ca005c97d04a6489433d849300150286036806b00de477c337825318810266000806b011a000c2b2806d00e201bc63a8a070676094c64681390132272c62f85691652066465180a10f8a3f743e0419980e201ac3728ca7091a163464f4099800201ac0388a0700de31d419d8c8d02d6094c2b285870132328c2b482d31652065463f8c5f06fe15cc40e4139940e01c4035806f1b6e3f4c314819518be02843e287bd1ed21f3a050c07100d605040a78c3b0a0a3282046c001011a0664503409980d601c40378c751aaa161c6538ca30dca081443b408d8aca000404680b709221ad4129868107b219ea046c44312fa094c33d800b82d63222000c565000200b42b4806d00de002c411880d20ee2002005c06d00de04e44054001848e066c0428089011a098c04c800b00020284036807100de09642b291d51b0a09d41248d81229a36242db8635042a1d5c3ba82b723a2168441942498336091c2b28089010a0964036807100de092442b8b5310c90926044808504b215a412442599752094c17b834306de1c52124c06d00e201bc18b884a848f023403680710ad215945948259048e20c441642478492091a12cc569011202348f1424980e201ac4228bdb1079091e03688571cd62102120c24710a908162d0883a83eb01b403781eb103a218c199880c83d701b4038806f1062152c407881483cf1adc22141c5838a148436291810a4611dc05b855c826b04d44c2817e831f01b40358741031e064e08a86ee82c7094c17841458aca2d4c42f40fd81fa05143eb80fd028a217c4118853005a03f40a288090ad23a443fa4145805a058c411814500e201b42a488310ade1fbc29c86c510aa46d459641638fde149440087c50a7220f408b8fe11d2220b42b587e881fb446407e41458fde14e43ff4139a0ee1ffa07ec0fd0aca1fd207ec0fd024700b440440fd90b6158442940fba0ee204a073c64f0cfe1c741098f650a6e039c348407f8ee625da01cc1e70251001e003856903dd001e19280070ad207d201ac96903ba2a4a003c0070ad200d46e980391b9e0ffc1fb8dd5072e373201ccdd3007237342068dd880730e8c01c403581fa00d46e790a501ca09fa01ac0071a0e0f8c27b80fa800f158402e856902460c940f781f5198a03f462b80071b9e00d46e8807f027213c46e6413998ae113c1fb8dd31352116c1bc81791b962af426b898912d101fe0fa832503de008c00b802524ee0c1c6e6844f07ee374c4d4845b06f2372c26b89890e7623aa01ac569024607d40f7832501fa001c6e78561006a009493b8f771b9a0fdc6e940358ad2048c2b081f503de0c9407e80071b9e00d46e683f71ba6117406f80fa806b))))) (q (q (q (ReplayFast.packedGroup 6 0x1b244108fa106ce04ec03a86770b0a05e4873806a83cf2c6c364802d145229a4171884304d2023458641d9805a28a47af873f1619074630389f08003000415941c5800244ea0e0c00120150076000801c83670004806419980023fda0c7c001226906360008736807b000401e417b80021c9a0afc0010f29004e000801282ab0004381414b80023fd20a2d2b10bdd047e26c8ac680fb1b0408f86d90a721b8c03e4139838e07246db412d85a612ca08fc6e3025901f607e86c10db2149403e88ed0f422a5a03ec0fd0d8201f436c811f0272051480786551dba140482285ea828b1b042ed8aa6827303f436086d90a4a0daa08fc0fd0d8201f409c87b3023d04e607e90050bee4a5c47e413581fa2404360812d1556406c2ed8539160104b65b880fc80fb01f40168a33025a2c041e28acf120101f603e812d02721ccc476407d80fa2aac0168a330fde14940968b01078a37e4480407d825a04d403e8a97078a180407e88d30a5e39344a8856b0d262a2a03ec12d0b6e03f4360813900fa0e4c532413981fa1b04138413581fa1b040168271143d04b629c901b01f9049e4b28aac80ef0b8c03b411f95522bfc2ed88fe820716540e9868705564372038c36700e22e3c2f940fda18e241400086c5005a28dc07e88611f322abc0f08f9b0a722c1408b81550f263f64395877d23f606e414384a3036503f6299890481f7418408084fe813f04047d240878a123b5a040cbbd17f21754608407d95f60c9c4c48b0306462dac57e889913a20b2426488590382436c80b823080f3406c192406b82f605e400b812c809b01bc2b08079123a03f421588eb00d62464037804d11ba240c0818c5d12420e847a485ef00be011c1dc8761088601d412e8507096a3a4a03cc0fd11d601ac48c8079121a167403e89210102240c08181270c2a3dbc11d869910623ff40ac834906560d0c45a40818ac201ba03ec06f0ac201ac07e810300d601e448680fd11d601bc023845701fa01bc2b4876080f301ac037856900f2011c0378561120601ac48c80fd11d624848d4808c80f3223c45180fd11d601ac48c80790b3e17bc2ad8f9680f303f40358919009a2374037856102064684307406f80f200b4037876f11ee2cd46d58563120501e601686ef00de1dbc47b8d6111d623dc1db83c70b962432037c8f70aca15ac90a890280d701f402688dd005a1bbc2db806b124201e403788b506ce089421a8c6880df01ac490806f0d8e197c37b8349005a1bbc92a92ac80df17bc03785b70bea00b4377806b1242247402688dd1132228c87a805d11ca23dc043843711d501e60358921009a237403c88a3222a2392038c3670412094c5c19225010a0d0c0e480be80d70004037891d0dc616dc026802d0dde1f4c03585ab0bde17d404091131fd61794126883e80d701ac2a185e9256501ae01685b7009a23740359253086901be01686ef00de228c39f813480df01bc02688dd005a1bbc03886ad0b56413439688b480e3013446e829705a201bc01686ef02921ebc913904d116a094c2ff8c8080df1cfc02688dd005a1bbc486843505a202c46cd91530a8601cc11d806f11ee15a42b0888f1b7e240a037c04d11ba01bc4758c2f029101be02688dd005a01ac39f843505a2158c25880b11502159c48189210a86223c16188f680d700b437d404d805a1bbc1be804d00e201bc2b5806a80df00b4377804d00e20df4035856700dd025e04b830080df0df401686ef009a01c4447806f023e0e1c143806b0892027c47b876f1ed6025e3d4835680e300b4377837d00e223ac2b5888f03de3b3447b81310a762cd46dc407180e2240c04f891d009a246401686ef084a025c2b488f709861c6409392970fb617ba04bc097013e1e2c48e4097813e2474026891900e200b41be88a301f623ac0818139028a223c3b0919508aa0edc24d814b0016047c0f7815f06ae025c8fc876e8297228c016890d086a3ffc2708514828b04e402680748273013403880fb020624642838139170e023448640fb809a2464451802d0dde03ec03a854305c6147c71d40fb805a1bbc0a2890d111e1d3407d4145809a228c01686ef027201d444784df01f504e6451802d0dde041e94c8542813f03f404f804d005a1bbc1be806a81fb03f4016810681fb00b461f86ee813f00b404f80fd0ad6223c08381a6824739fc67887ca820f15ac2b3876e81fb013448c807102063d24046409f9146013448c914d0bde18ac277404d813e013439f81070bdd0136026807d8e7e2432026c5ab005a1bbc038809f0246247407e88b506fa16dc09c852100fa228c21a804d0c9209b209cc0010b9a00b437785e705662482091c0fd116a00b437781230296228c8a681359ebe2432091c5ef013e1cfc083c8eb1a72243207ec02d0dde1cfc82692ab0869027e04f856b0de1027e2b5809f01f7159c47b409f911e00b4377809f121a137c45180a184be3a6a04fc02d0dde04642144071805a0df42b083250aca01c204cc34913a63b441bf856f139e1a1a046d14d0bdd01e60168f5f0ddd01c609881ef023e0742037c8dd023e0e0a035c8eb121a246403788f7224a0f1c035888f123a1e5c2b2810280df243448c88eb05f61674003843500db0f042df406b921a0bec3e38435059a09fc13c8073047627bc7c884e68047286c4a180791361) (ReplayFast.packedGroup 6 0x132c940853318d6274c4f84185805a062c364852509f6047402e81ad25020c7474081b71282074208ec76f13a62a144ce8fe3166d03de53c820f13f5010607b80410f361c9408e823680830104164823901ef036c47240418c120df407b811d253e3a8c11c82311c4601045dd8c8b12923a1208ec2d511c903de10690db03ad03a64558c0a817f244c05f408187d224d408a8a0e80af22bc18040438c82063200fc11d0102015c8a6801f0afa158c0214081803e02dc8a684db0936206464940579c32007a021c01f09b629ac25b804321e100ee5da8080805f01bc2e9401f844a080c016879b05ae0b641628c930a721b1412385c5229a1cfc2e586ab0b321ab42d3899f0b02148c07b809b1966092c0cf8347049a092400f81a50ada1184436846701d21a3449d862908e20614017401f8492089416b82d9058a324c36285390b8a1aac8a685a70b02148c125819f049a1ab4101879b0e7e267c04d8347196600b42e580f70b32091c81b81eb003e42ac346893b10da0604314847101d200be2088057090e00444b189b30376109c0f0858d03be09040178399046a07ec14688c7197e00ec1474249844a0b5c16c82c519261b142e286ab229a169c2c085230496067c12686ad04061e6c39f899f01360d1c01685cb01ee091c12490370822121c0089151084e16340a68bf2849b272c8364249844a324c29c85c50d5a080c3cd873f133e1b14355914d0b4e1604291809b05ae0b1416c824b196600b42e580f7048e32ec0d2824884971edc71c8db68493067c1a38781090e119c2b64247845a0d6c2e242258d2a1e0c11285ca84832b0c1ae8a5a846b18444508314827f04fc8c042258d2a1e6c112845b25b9089623386948413016c092c2cd10e215a4762405b8416082402d8c77229a172c89c82cd049609fc112830d02490896245905d08d1082e35685c480b708243cd837b229a172c16685c50d561a942d3827904fe3d6412580490a46067c02d42098b8a1ab435292c704121be41b78f8705a642c434a420998ee0b4c34a8d5704fd07de34786f718721bd20c7c5310a4e2c0a096c149135204ba049c5690f1501e619a9103090a0d4c1708381070631a47e080cd035e063a037c3f90581019e8f78aa100422a7c0338a9b0bf601bc360901b0a4a181a037c021153e019c54d840b1545019e0108a9f00ce35e4550406780422a7c8a6807900422a7c8a68a990d862a8c0338a9d0b56123c0378021153e180401689ff1546308c4dd8067153a12b4049896306e613d4786409384a602c415d856503ee3894049406780422a7c300900311ce0c242b18a96804304b40108a9b13f2019c550412d80422a6c55186bb041204b496292d6825b0824016812d13fe008454d8aa30d7626ec107841915321cfc54e4209805a27fc1708aa30ae62a5c46882ff0aca10120fac2cd1b2a42c4671412d98d227fa010c02d252e008454e88a915422624096402183ea04b401089bb0c1201d44ff820f20420c02010c02113f22a82010d14d1532182455187210a4a365496b88d109361234585894f0ad615940108a8907ae2a5c4a39107078215cc78f41f593fe29540fa89bb15464b5c4b18629230d07d6826820f025b453454c40998cfe04b2033c7b3153a026454c820303ea019a04cc7b3153a00b44ff85f71d1226ec96b82cd0c5248b203cc0791531024e1848f2680f318041f586c10c0d01be468813d129d019e30489f9005a019c03c806f145207844938e6914d101e601680790dde226c7af88ef023a024a03cc6c10f42149403c86dc81271b0480d85250f4223d4470889b09560ac404c838080cf182401689f9154227fc4dd8a8900ce2a7c2558c3f204231a47af864700ea2a6413592951d95019e01689ff151226ec03389bd1531019e4fc8aa10d8200b436c852513fe234494b80930c521b04963860900cd081603a8542823b4534049865d0f36089c36092c717621efc0ec8465023a356c34a41f58d824b1c360929710da1efc26a870503b31614699928e80cf184c03381d915362a249708a9683b3045c73691e909d5002e4fc85ef03b2438c00541d982ca05de4fc812913b1002e0bb86c9258e393427589f9001615940ec90ff13c1076609b89f902ee1b242758e4d258e002c03a856502ea4472005c165005a04dc4fc83ef07da167c03b90ff1296002c4c14177805a04dc4fc85d91362282c87f84e3146a1e1c8c4865b13f6002e005806682eb0b842cf8f0500ee130c538411da58e02ec3a9868f05361bda033c6c909a21cc42b282e7196e19740e3817706e246bc0ba811d0176119403381d882cb0594364929702a647f451781f505b21a5406f8325047107d633f8f2116de02ec0e58cb50de907ae06b90350b95079e06e8603084e106c200877f16f5061e20483fb17d505960b2818705b61a5406f81d98f364b7209bc5a50b862d8c91489f70c9e04dc2d286c904263d9492f82a106e20f4c12b8ce682cb0da432e80f4825f05246419226825304bc0948aa1005a28a413181d900ea29a409dcad3209904be4bb812915420774364907307062c7c1a483870df20aac2b787c90b2904a636482630276061c05582db025204bc0b2820a825304ec1318b1b00d629a40168a2905c6061c05480ab0cfe38ec83483490e6204a411a413b84c62c7c0ec81e700d7)) (q (ReplayFast.packedGroup 6 0x27e402689f9005a176417182611d1e2662013c9f904c2061411a8027158108d64fc802d0bb209844cc8235217a2c6a11ac04713f200b42ec89ed04da27e411a89ec84db27e41708717040508d64fc82611332077401685d9046a41cc1f7816516b509864fc8569163627e401685d9009a39b4112410386ce46d437b856f0c52040a12fc527032d03f64fc8a5301fa22c212ec57f00ad096616782bf06c605cc1a14251a20a015a126c56100ad092e70d926e8493151485d86e6848f14cc25042418c62181211ad01f06ad080e1018234808301045b64239847624aa11ac239046a263211cc251009908d657385690aca2c348c6805684633ff4112c56500ad08362b985471ff9082615888ba840700b451f856b131a159c85e8b0c831f080c0c790bd1645080e0168a52831f15ac4d0417d840605f420683f7193a38dc1358eb482fb05f40c78401192e09ac7184203840608241fd8eab1c5e09ac64a42099d82390c1358ca88407326c759826b1c6907ee0fd8df71c160fec6f641fb83f637cc2008de883f710341fb8dfa83d7169435841878c0613340c38415029a1db20c3c1eb030e15043e14187830e2fda0f5cbe507f62fc20c7ce2b04d632420c6cb950a822f920beceaf08023a9a0bad02b01960ad444c8892828b006400d85b4815f158c02b407d8c9e1bd2036c79b0e49015e0a2805700fa234c03681750a6602bc29c8067005a280408b8ccd21d5051603e805700da02bc00f8aab028a2a9c2fd84ad14f62aa20bacf9b00d905168a680af80fa015c55280af00fa015c03383c511a600b45678a00826b292c0fa407d80da1b147cc806c80af00b402b837d0dbe015c036853300fa28b400f8a33095a1df207ec62d0bb101f6036807d01fa0d4c02b8fd9005a17f202bc13500ae15a40ba4135826a03f40be806d0d82015c2b58569028905f68a3813580ae15a4036817501fa01f436088fb003e406c09a8525229a181c2fd88fc82eb0b841a98a2111da2edc7e083810706440c14285750b1613940c641458bb62b2a04bc3bf159d0236497805a80db27e4036808d16562cdc300809715ba0f04801817d166501b604b8add011a2cac1e0806d059a09fc03987c908b101b60168a35012e2b740468b2b13c2083c17e869f00d904f610783e0811b023402b8145125e016c59b813d16650516106808d0c1204f40928b36827b02348a685ef0c5604de3d6823b04f20aac2fd8684811b278409b8a71011a2cdc0eb820c826f476c02b408d80ae023403a813701a50236046805701a6015c2b48b0313c200b409b86c902ea28d2093c6290c5e0512057c56900ad025e2b58057805a04f402b801f012e02bc49c8a2d03ba01f479a80fc815f04f402b801f015e01f44bd8e9111f502be04b80fd0472015c0168c3f145e02ba027c04f00f1025e0f588d303d625440168e911401015e0f58225027a025c02b813713f2260c0f58fc51fad015e09e809713f2260c0ee818f14e200b451a81eb00b627841c1812700ae046458181651f89025e4fc802d146a260c0f5813d0cf22cac0938fd7050e07ec5818119224a025a0fdc9f9165604f44c181eb1fae0d247e28f030ace17bc69c8adc83d3159c003418f805a07a482689f9130607ec595820f13c21c8c07e805d1606063c3ad41fb930604f48a685ef0e4603f409b8b330b3e1b2403b820913c104f60fd813d046229bc0f58aab130207747968134827b080c0f58951027a234a101c235040508e65108884846b07748c880fd095a191411a8a150b2d08d625681dd20e6165c4f0805d031d083639f8b3283f708340fd81eb005a08e411a8a00847307ac11a8c3f0226234a11ac1dd1fae0d241a980fd026a36dc2568f3084270d0c0ac832c83f7084c0f5802d041a27e45568a35166e07ec17081dd13c23cd474d80fd008e2c0a109c20d042608c64fc8b36842707ac109822593f22ab2109c21313f22cac30084ad0d120aac15880b113c1084e4fc81dd00d221444f0420d930207ac4a88203895a46b444241fba0e62ab20bac175166507ae0f589f92232062c4c141eb805a44640f4c9f91469055e08b815683bf323c58d4167869a15cc2a28ffd0bbe107c34d8629065e059c30640ef869a1812027c6bb0b36013c19a8c3f06a62edc1c1907501de190431f8141031901fe0fd807e8003461400041d784d202320e8d14d0a9e19442f7416382c616ac34041b780d208220a3c1471c9245420d6c8ef0a661b3458686c90f423e64033419d9332062e748804c830b00b42ec907f187d05b640385d0823b0bd452e40e384a609f4042808904b205b40b5871481ab265c3bd407f8eb2004a02fd0dd0083010402f805d00d5017e5b881d3104215bc59a8592808301045b589f9009a0104363865f0dee0d9c1c68b3d00be0674720856f03a627e401688e503d2061401681d300fe0b9c0c5407f9c8206b40e9923c8083010419189f9071e0e2c0e9802d0d92239410987310df202ac06d81e901aa038c2b7807f00e2047461f8184835b3a444ce4185916248f450d411d93f200b41c587310d921be407a804d0bde042c052876f0796132c3f691b706861ab404f87d5023a286c011839b09564a4a08ec10b022622644b4898d0a1a0e6a03fc02d03a6062c0268185035a1dbc08e852b00fe29a20d6c02d03a6062c364804d00ba) (q (ReplayFast.packedGroup 6 0xe2c1058cf481330bf4149809904de0514458914d20ce0e2a0a2c12d1e820c1a04cc56500ae051445880990525051617e8293025a034c1838f4104dd04ce0b381258d760e2a090cf4105f903fe2b980ae8097012c45891cf0ace1b24090404b81fe098c0254121a3ba181a082c2fd0ac6360c02b40ff91620bf401380ff0c5218ac07e838b0d8e1bdc1a48d7281ff098c1bb802711620bf407380ff0f5a0e2c576856f23ba3fa207fc4e7040612b43418555239d039e14980271df20bf2072c4ab0645035600480d28133239c047c73f004d01f6896829280c3094c05886810442096410b8a4c8073046417d835b03ba3f5c1c383490556084c11d8253004e47441c5914d040621742738f9f0d9210ba010c9ef0033172c1014015805a0a4a005c0ef0519002600486c900161a5441a82d916de1bd437c836f0ea5002e010800b252e0ae416880750d92087c01c82f503fe00641a2855300290086005929700421aa46fa854c8043002c94b81f70d160ae413c400b98f6002a00cc36f016a3f3c0e48b828017002c3648834802b05e47b181051f99002e00c800b01ca08ca005c0150015006600a80df00171d4c61b91488013049407f802100161b0400f9297005a19fc36c84f900c2006426a84d309f6351c03e86f50e6a0a5475884cf013234ec06a8009011e039c1f2924d0e7204840998893213104ce1d8800f056a17dc815412194ea16c424186b881cf4a5c005801f0d8200b436c80ff09f219fc030801909f61bd439a8eb1052a133c04c812500fa135426980211a8e385406a8009011e26a402b80e7030e13342a186ef0ad629d494c86b881cf06d410f823281ab1b0436d802d003e04841eb80b3060a15ac0f38147084e29d42a186ef2532224a04cc00b0d8203fc01686d9252e19fc030801909f60a546ca82cd08d626a2030c47b07e9006633f800b024a03fc01086c103b2006416980990ada039c030815301a9006600586c103b203fc36c84f90a46006494b80390db604cc228822d0722002435941338d2a08cc25992428033002c09286c1003e4a5c016927509020f7400c82f9164a1ecc0a24125945e002a090cd95072207ec11683e50e7205f435c40ff96e2002a047c02d049604cc04782328073080410f4021a52e002c36080210ac603fc01682e70072048207fc6c1005a081c45b408f8032087a01cc47b214100863d9800b8016023c013400b805a4a5c1c586090b3e008400582fd06ee00e436482f10346097494b838b0d7e167c2618ee080730084016800b04ea0bf4174860906ee4a5c1c5859f02ca080c36481a30afe00e403bcd39064500e601682fd0ad609bc1cd8e3e8017008401c800b02ca080c94b838b0ace34e4199403980160594136400b8042002c30486c90e0201dc13686c9258e054c75e8bcb05ae4a5c0168b350a761efc07f803917621bcc28c40ff84ce11a42e5407780420b544eb804c8017002c092802d00424a5c1c5867900ee0e6416286bf05c6068482692a51cd2078c0f081d506363d6c07f92670ee90496016802104e101de364859f00ed002e010802d252e0e2c17e82a705c23d7c10181650016137414d40218c120494101812d252e0e2c2fb805d200a0a6c955802085a34a5c15c923b0d4a16cc10f427185fa09d48c4830683ff4a5c3cd8eba834726bc37a41a1987e09d20cdc323041e0cca02dc05b2271062e1c0831682930bdc181405b859a094c013823b00b60524101418580ce3f5c1304035806a0e0c18b414987921a3a097c34713ae0c8a096c0d905a20dec1be853b166a04b42b5836307ae366c0d081a303360f943a7412d8066036459a853b06f60d84098812d1a060f5c2368d9a825b00cc1b08203078a30fc17840d9825a04bc6cd83e51b3615a42b082d10292489c119848d08be036415c81ff2512387a097c567106d04b62b491c7025a29cc097412da38e02d42b3812c804f062c0c282db004e09c41ab9102874745341c541df93f2077a101c9f90405063e4fc818e824f27e409340f793f203da094c9f90251075e4fc81d683a327e40e8402393f2008a1d0c9f9079501364fc804c806b27e401a439b93f20ed21ccc9f90c390e5e4fc8770872727e4394438f93f21d1a1c6c9f90ce50e2e4fc85ee86ff27e4209437793f239c2194c9f906510dc64fc83b286d727e4427409d93f20272133c9f904cd0da64fc8a38863b27e418e409593f202521b1c9f915ad0d864fc876e814b27e4052435f93f2145a053c9f9014d0d6e4fc8f9286af27e4898435193f220121a7c9f914bd0d2e4fc8ac4868f27e456a433393f22732191c9f914350c5e4fc8a92862b27e457a431193f225a2186c9f913390c264fc8930860f27e450542fd93f227ea178c9f914510b6e4fc8ac085ab27e44ec42cf93f227c2162c9f913850b0e4fc89f2858327e456442bf93f22d8215dc9f915f10ade4fc8a86856727e453142a793f226d2150c9f915090a6e4fc8a68852f27e4408429393f2294a147c9f912b50a364fc894a850f27e44d0427593f226c2138c9f916bd09be4fc894284c327e44bb419d93f22c7a0c2c9f90316015c0ce818515e246342b48b1a833b27e4016819d0bb108d61a88fda831717744fc85650339061601985d9187e27e42b5856707dd01ae4fc818a804f27e411a8ac1030a2a0c013806a830b) (ReplayFast.packedGroup 6 0x8405580270b3a009c2b986bd05c24734056c6a3098615a40ce40ab800e056405592250c523342055c00702b20d2410640858ad23f741a3400780b608942b582bf000e009c15d84250112080c15d87970ad20ca2003c085000e094c1a1834902c6462c1604085800e05ac05582530b5619843408085191209ea055c16702b215ac0138569057647cc7cf4007844a001c013805b011215ac15d82bf015617e4046c25302921a0c4d5862905561b5c6154007800e15ac15d40078112080c2248425011a04b4003838b0b363e7c261802d021a0082046c60904060e2c2cd835f0c1d0226497856b011a009c04482250ad202b415f82bb084a1e5c1db8f491f2e0e2a056c027229a0e2c1af859f2352481c15d86bb068e02b4261834923261a8a056cfed057502ae25582be8113022411286c9026e46d2044c3250b9602341128137125e00b40138021015602b436482790ad602241d483a5067a12d409f4089811a0894497802d004e008405580ad0ad209fc04490ee815b02b405c856b055645341c581ff05c23c142618569068d02ae0468225026e24bc013856b030e02ac05d827f055638940c5914d19120d243388207107102ee1128137015624bc2b58187011a021425d80bb02d604fe18e813f1db5062e0c58381084a1a9c1a540ab815609541b6827911820a74103c6a90df904de2b483a3011a15bc4978027026e10947a482019abe067209bc92f004e02342b583150c5604da0ffcb6f25c218a43158a8f069504de2b5808d062a453409b838a83f7109401340c5987e22c2061c0c5018633aa0fbcff10489079e1498119050d044e19181130621076618a862d0575068e6078c03173904fe77385411b1900be0178567096900be016813f07aa080c1e8801b002e00bc24d83b71352076406c81a30499036606c800683b31b2c265848b0912459a09fc567027e00bc365802d1a7e4534017413f805e1b2c265813f079a168c51d413f899600240179277216e0eb42b891ff135209340cc813e83472b6494480270b3a16fc8f2819a828f342413740939b66009a017ca2f005e42a40ad402f8ad200bc517815b00120a1c24d83b7079e024c15d8d09058500be517802f02b60f3c854809302b6035401683b70346051c0e8c275074230fa0d1c15b01aa00b4191806b0621051e06a838b0d76126c684828f17960b5c31481471ada1ba20bcc2ab059a0b241c9402f86a60df43718a2f07163e140ad83cf08b626a41bc879b044e00bc2468299096e037c192823682b70e2c2fb820280fb0c8c611833280bb017403e815b118a002414980af1cd6159c178415b84de011c839827480fb09bc02382750aa20c8a02ec05d015e011c13a826f03ba01f442888b080bb011c13a815900ba0bf4191802302f2056c11d8745118a01f6004807c82f3059402b841f13a9056e0238023064605644ea841f084a176496d862680bb09bc0ee804704ea0174796829280bb0c9c0ee8009009622c4191838505620e7c1958550808f09bc0108005001222c40d6832300ba0c1c0ad81d1206214940d1816503b2056402b81790d921be40238eb11e6d076602e830700421da417e41d1800a002445881ad064609bc02e8307028b15bc0a2415b84de001402e830702b6076412e81d083b300843c482fc83a30014363802104de0024458805d060e06b41919031229a080c0b281d1083e1e5c126836883a314943aa805682b717640028009116206b4191838b23a20e5c11d84ab22aa1a1a02ec1ad00ba09341918005001222c4255837d00420bf4137835105e21b2412e86f50df218a41a48ee30d0e0ba48bd832f050605640ad81c50bb2072433481d1040627bc3e38fff08463ea20e8c61304a1072600280091162054c1ba41c5800a2cf4002800911621bd40ddc6291dc61cfc1ba41b58e7e080a02ec005035a01740d041ad80420bf4002826f0ace02bc17886c902ba3f742b784310df1068e183802105fa1e2413741a18a7a15b20ccc53d0b0d061e29e844282ff14f4222417d8a7a05fa02bc55f00ad05e621d805682e705cc02b4171887a015a0b3c17100ad0596268805682a722b40e8414788b63b7a081cb8f054502d636481d880e3002403840598012016204cc1ad161d01de02981c4808f02d414a402181324774002800911620084256826f000a1b2400488b11a9a040c18340218ad601dc00280090042080c0a380470646009c02b88b109560da48f24147800a0c8c02e856505e21d9c137414583ba48f2010c3a30646001400488b100ee009c315809905e212ac970805723a208ec2b28a4d04fa01240398020813300140238077800a026403b8629171e01a4099c323001222c41ba8ee28133090c0024077800a2e3c1c588b30406090c03b4005800a22c402d8293000a22c4096830705fa026402b834d0aca3f5c1374099869a3ff434c8132800b001410186790132009c07e860116d102660a28293028e026417e8165028e051404c8152828f158c0a34165a082049a0a9c2fd25660a4a0a3c0570526239c2b9802722260e2c0a386292395051e14992391b060bf20a2c293000a080c13183510716180435d859b0c5e17942eb8feb22261a1414881bb066a066204cc3230cf2001410192c90c5248e407e4005813222c48a68004813306dc04c400581320a4c33c8005004e)))) (q (q (ReplayFast.packedGroup 6 0x1e6c03680a50a663d4460385fb028600a41c58d67020240fa036cb7f1a32107468e4017945e04342b3802f063a013425a8017111214942cb4017945e04342b3802f063a12d4265850b0a0a142400b803b96fe34742048d0a802f026c026801718163cec1fe84f11e4d005e126801707f610245f38b9b079a041456c817f211a124c036803b0715005e5f98f391b4210540a685411e2e37dc7978fa5013e07ac00b4087945e01340868567005e0c7425a8ee919e603e40518bd302a210240438ee481f328bc2b3802f063a12d407c80db0e7e49347cb81250ad21e9494840f987ca28bc026810d0ace00bc18e84b5061633cc7748dd30282053c6a08ee5013614142848d8d034a09347738ed7014a044c2a083fb0f2d035639f81fb0f2d00be2e584f1145e0354095832503de03e46ec8dd5005e105c19281ef01f2374a092c35f1dd5047611d8094821b15a427b84f30b92198c35285a90b4637ac23c40b985260c1c05c882900b904165fe8541181103960268b0b061101ae072806b061903960da806305424a6416740d78dea19a466540d38ad20674112804d0a521f3204ac0950715012e0258327020a0a4a025c275064e012a062d10d256608ec09340bf860e09bc0a2805c811300b4012838d005a0312042c28d02320a6a012c0d30ad200b401280090d92039404282f100ce067406b863104820222042c025044a00b405f8719083e034c6af80270a220e2c21080e51fba0584261856b0d9204341838027001204344588085041222ec91e863105d23d6c35f80cd05160c62086c73f02190396112856900c602fc01680d3004a1b24004834f05fa0a5c14d82a11fba1c6445d923d055e108406681a902f6417c61f402581a6089405f806301ca009415b40e5844a00b405f80d301ca357c0138063023a0b04149873f01e2080c3028f5f0585047611280bf01a6018c012c0f1004903960698569017e018c112829b00ce3e7c1a6802481af12ac0ce40d380c615ac1598317255615ac016832300c60acc18b80d30576002418a86c9017e0ccc6d388510c62163c7f440d3a09a0b8c568908b01de099419940258dd604943758699004902fe11280d30ae602fa069c56f00c615ac01680090d921be41a480d306460acc18b83151b4e181419940d38ade1b2437c8349005a15a411280d3231a018c2b4829b05e2181403340d380be409c0bb40bf8ad208942b582bb1f3e2b6c81340259ede151437686292546009a00bc025002e0f9c0bf824c8177149c203406381761cfc03140bb800e01d204ac02706be1eb2042c0e51161018e2b4804d012a080c04283c300c502e61a98306815b180421640ab89262b62053c02d060d025600380950ad60ccc2b482d500b6034c10183c7044a130c6b184e2812b0254003856b014d0256003805b058608942038569000e358a042c00705aa00b4178808504d902266d382d4810b0e8c042819d00b63e7c35d8088810b001c16a802d05e2016c7cf822501a6080c2b98085063e1c5a044c22500b63e7c2b9910e810b001c112805b05aa3e7c38b82df0d36096c1a04063844a15ac016805b052615cc03188b106463b4401691dc80c7016c0698203005a0bc411284c30ad60da46a884e280b7089400385690112021403a8063083e016c35686210c5202ec105805a80bf149c0948d6280b70254056805b0ad6017a02dc00700ea018c20f85690112021405f83410692016c314856b0e7e02aa02dc38b001200b45be86210406166406b80b922c2016c13a40d7858a0d2c44c8306817f15a40038075023a0256031841f000e15a40448085071600b403a83bd0c4a080c314856b012902b6031841f000e15a40448085005a1b2403a800904aa02b411182dd1f16035c2b58133034a02fc5be83df009a0c94225812e817f18a430d80be8267001c2b48075023b095c04486c902b234448fa40bf81563f2487540ad90721b24003807506ce02fc5b34063815a001c2b48089010a00b403a86090a96056408e8343068a11d435680630c4618a4332856b15b204dc39f8132826f0e2c5ae810da2c2080a05dc56b015502b62b580ac8173080c1c580bb0172043413a40bb91620dac63440b98c020e142c68f5c815b15a400380890a8a15bc3648075010a1bd4314861b0b8a02ae1c5802d040602568b08132810b15a4364800700ea4ab4288841f044a02242a2856f010a321c19b905a810b001c11280750a221b242b580848113130c0bb4085891e2b6202dc38b0d7e002401688b105620d441018375187a07c45f78545070e483c17682eb073a00fc23f81e303aa18cc0d940078ad6001c04283670692016c00480890ad208941018095068e0d8c8474095884a02541a58067078e1e5a04ac4250156080404a819d0706162c87f40ab87821e5a042c007010a15ac0204085800e03d4044820300b616744df80890406016c2ce800706860cfc0ac81670d5202ac7a186f90dee15bc3148e7d010902ae003800905560cfc354834302ce05ac044820300b60af41658b6f0dfa19ac1c5856b03fe143c18a405b800e038c0134007844a001c055805b04a62ea41a186ad06921cbc31485de80b7016c013856b0172001c18a84250112080c2ce86bd14ce02b205cc0070172239c01340b9800e02ac1298343024e0d242ef40ab8112080c003805b005a) (q (ReplayFast.packedGroup 6 0x149c02f826105c24aac14d803905fd016e0578006808300b40108361187d00862b58007805a002401088b101a6002400b8021033a00b445880071aa60c32010c05b002e0084004809c8043005c003807b0042010400b800700f6020c31480f522920d2412e90fb034208ec49586d0810712ac00386c9064e1a1c155879b0e7e05a203dc02d002e0bc4191807b0ade3544768407b805a001c02383230d9201048a481c50df218a401383491dc60ba40e4832f0472035a02dc02d002e002402d88b106460bc413a807b004e020c8a48b3d0375020e020802d001222c4191801705e2001c03d802711ca02f41a8837d0ade09747ee8ed1247a1c640b0815d0a560794210874b02be0ba411e8359065d01ee0038269047e0e2c576856f1abe0972010c021068d01c6010819c80b7001c00b805b00420b52020c017008101a68f28425076e0f1c7a4809480c30d6c83c404180c200940204061800e1b8c0308009063a01a4013807100f6019c04192ab00bd020e0339031004a098203dd18d0a4e0efc4e98ed109d639343cb845909c606bc060856f0236107c211857b09821e4402b904302b241a403d4071868e149c03880830bf60e8a041ca7b074501c610183630c021a72034c73f00120c7425a806104060f5c1b186011e4d0186004834b0012018416792ab000d0186003802d001204ec458405b800e005c09480218eca0132003c00700fa0082020c009005a22c405f832280430acc010918d01050086112802d05fa30fc1268084800f016c00382b30012009c15084ab00420e2c8e8862b14f608ec34386010556080c2e588c304ed008600482a1004e453410183c10c02400a003c041002e001c0168021004e01a40308071083e30fc003802d004200241c680390f2e3d2413083b7078e02561c58f97040501c6003802d0d920024038838d06b609740b2805711761be4155833b04f101c60168c3f004101a600381a080c3024c61f405b812a005c02d8069040601c4300806080e3016c016802100e20024186834b0142067204ac0170536002415982a1036a0f1c60b87970f4e0e2a048c28d217a0a6a041c0170535018601680210162086c1558179187e26ac049401b814a001c03080a9016e0d940b988cd06861abc12982c9015e02441ca801b0386110402b4061814a025405c82c90d5a0294057806118c2001c13c827f0f76020c0f68394817302e400d8095014a001c048c0b1015e09fc52680910f7635d205cc2c9014902560168095000e02940968017071a021a04ac0a5012a494c01380b9229a080c2ce86bd024502e6052812d071617ec013862d0d0a0aac08e8278812b029492980a5012a02e48a682028173029409682bf004e167430084ad0b761a0c1e080af03b1025609680950476153a059c35b187d029601680b90406001c0108017187e0d6c0278044814702cc00380d101aa0d2405186bf0716040c17780a50309028e05980b101b203541d38349000e02cc0688253005a08bc01086ad0c4618a405186e9217a3e7a06cc16f0165035600380b302de022e129833f05ea0bdc9128bd109260d0c06a80d902e6036c04582f281b7024400d8ad881b3094c9128bd1092619842f840d584a60cfc17b834317a202a4041927d02e23182068c567043502ce00b8027005a02ca067c02d000902e60db80b88167029405940b9805a02940348027002e02ce0ce80670c7a3e7a052c007008e42f4051c0a3061901f6031802f002e01f461f40a3850e0004147409f841e06d2049c34702320c4203ec2fb06c101160f38f9e805f00b4022802f2342011400482930d7a1b9c3748349008a00bc853804500120a4c00b80ff00460a7c1c74045808a09bc035c1db009901164588dfd002e4772017c26f04ea0c1c022800920e622c200bc567145e013400b8203005e180404f802d062a0f04035856900f901ae458820306d601ac049409f945e005c101802f01b202942b4802d013e024c0cd84a70145029610183c10b7200b46348322813f005c517802f02b616ac326928923fe0344336407d945e005c101802f0c020364186831d013d00ce25682ce805f00cc0178a2f0ace0c72019ca2f002e080c0168033014a0f042b3807c814b00bc24d802d0066029451780170b82080a019ca2f0066005c0f440a5945e005c101856703360f048018f7b004e37fc1c54033805e126c75e402f805a159c5178017005e12d406c82030ad201f41e08032808b0a4c35e80b8806700cc022402f8ace00ba051c04d03a2083c137809f8a662c2a043cc3f00090116026853301ca45bc0a383228067013408983a107823d7c0a3402f805e15a45178017040601141e08f271dd20c9401980cf1a3a021c79983a119523d7c0114087945e005c1278202808b28bc0268ee9064a00cc2b48113019e3472017ca2f002e080c0178525009a3ba41928033008a3c9c1e0856916160c42022c0b324ee0f6c68e8045181603a40a68fa51c1500be5178f510a660132014cdaf1ea615047a34017945e04342b3802f063a12d4043832506fa005c1f2822d045643d42e5924d01b600a40018cdb19d6337c667826b207206041b840298b9613c45178087064a00cc026810d0ace00bc5e18569076e029408980d50499005e5178087064a00cc026810d0ace00bc18e84b5002e2f0c2b483d5079a) (ReplayFast.packedGroup 6 0x192c1a28f811c2901863718573033236b47048d1b1d7e39cc74e8f55035203340c1857901da01540fe9089203218ec0bd400d804600b4030804300be002c377800d00c7018c49981db022a333a031c02d00861bbc2958ddf0b2d018602f802d0dc61bbc03182250dc615cc03d806080c7008c1d340618046346c6b48141028638243af8c0880bf1c44299802d0262042c112805d9b56011c187405b804603847c1404d8046426a025c02306a62692023c02306a6019a022cf0d07f61024778849d17b9010e0198936807f12b45224033806600fc020c02d14561e1461f403f8046019c0ee803996220012019c0232322019a014c40f02ad009e4bc8cbb07f61e8c66140218346009c2008020804f2fdc5f88541172d00962fb84368047446400240198ae6089200ace311c860fdc71b40138026005400c801b082a00860828b9a80373c742a08d988033106c206818c802b005420d840d17d5005660484151e49004e0d18c15081e00a2005ceef0009001e03381e10ca5001600b8013000a002c33c802d002a001c025807d05f90056009807d002600b400282fd04ea002c07380c50525004e00280cf000a00b4003856b03590016010801900360a9c0028015051a021487a80730025006e00a807d05f6002c33c80410036094c0118045024e1af437386e901fe0d24049808b0956392c4be4023808201f417d80868037008c03e80410035008e01380410066009c0058679004618b401281de8067005417d800b0ae601147cf818f1b560aec2c480688047008c7cf8025831e357c15d40238bbe3344479889c8043098c03e8019002a024200cc01505f60d8483c4015804215ac00a800b0cf20274002800b02a6023a00ac0190046009c00a80251f3e3be416a40158046009c00c800b0cf200540eb8032804b00540318023004a168c29385c3076e00be87f8224804b002c33c838b06be18641bf40238e7e005200cc00b00c60a6c15b84ad0176089200ac015001602b410140158406083c005825f05a9002e002800b025a0054031801900460b5414d904d041e04ac10140238032008c08b804c80330054031802d05fa002c00480190525008e005802d002a018c0048c3f05260bf400ccd83044900560168361002a00b4002800b025a002403e8c3f05fa0a4c041826e802b00b41b0800b000a04b40168c3f04de008c009c06b0321002e00582bf005a0104458400b833a002c03e86bd002615cc261912b1cd608d420f815905be15dc124802680271b8c005801b00f9002e4628071054100160028089002a0bec01280b3001600e400c8015004a004c7b582868027000400a400b8072006401280150026002c03e82fb005e354c83e82a7076e43ac07b402f850e0a346e48308801700e400a8025014a00bc0058286807300940178015002600e4184809f18d100e60038013048600bc01292ab051900be00a90bd0033004c00c802f000e090c03e402f8032005401282610026001405182d5031206d200cc01505f60094130829b00c23e7c4b282ab05620b5402d922b1b7d005601680250029004e012802d00260056023802e8027009c009859d0406167c1d14013804a004c01380150d9200641308c3f030a07748398349070e0b54155842f0072184414d823b06560cb200cc0130032130c02d4019804e0b84782838b229a097c1014015805a0094183828f00ce00543508e9a802b00b40128307051e019c02f90b480270094009802d060e0d6c0539079069d004e0028025008602540538013002a00b407e4015802a0064012834d0dda15bc016805c8027009c050803f0c5a004a01fcd53056d004e08c830101620d341aa82971d3641f4087928b0bc21a7c01f860f073a1c1c0099019212e348c34d8741189e1b9a058c6e90d363a6a050c027050e0a341888557015d02567cf80050129010e00280431f3e025604a829b005a0186033802504c21c8c1784043800a009c01280430c5a01840538297051a00b417e8e9b010a3dac83e810f0d420b9405085e1007e0eec0aa86870ed61e62053c0050129028627482ff0d3e257204ac0a300f901860028025008601841478d53014d0186013862d069a1f2c34b86430dda1a6c20f856f066205641284043804e0b041438043056e33041618d53019d010e16080a305860ac41cf823b217a369c29f8292806b43fc0574019805a0bf2002c009005a00d400c8025000a0a4c137807d0241006600c904d00320c9c00480f1008600d483590fb20f20e0c1c082650586360c82a8bb680330094021807d0032028414d4043806a006400480a500c22b3c04a8042814341f41464043856e03c48818335187e2edc03c9075070615d40888042812b00d400480a501e21812030c009014a00d4050829a806b00b40338009058201841a7801906ba360c8bd92c302ca05642b78057083e02bc112803506b6467422940618012029403e4019805a0254183800901620b14052834f00c20254033856b00320c5a058c025005a0254183826300ce0a3c6a9807d069d02560128094814300240778f9e80330edc1e38018812b02541db83c50031025604a802d00123e7c13082f10e4601f414d4095801202940168047012a02140d3828c812b00b40239079001200b402380ef0089020e3c680ae80f7073c0cc405f801214a4579802d23ba))) (q (ReplayFast.packedGroup 6 0x6e00a80a700260f9405880c50122056404d801b0d563514291825d0ade3f74012c01700ce008c2b580070071008e00b8067014e15bc292824711d2164200dc0cd01221ac403b8ea91fa213ec0b288e301ba05f439a9149067602ac13d862700450056053801300160f9405880910d5e1ab42e3801b0bda09fc03b8025083e01bc2b7825d002a03d43ea8e7b001f005c1f280b1018a024401381a50f56003c054887b0bb601ea00ac017014e1abc356801b00de004c03b80b107ca00b400580910bda09fc2e380c50a4a02840518027034a1eac00a892d0e1e001c05c8197017501be048873501f6148a012c6af004a09740298056804b029c00983e508de1494037801307ca11bc356801b237201dc058800b012217b413f86af016a00940014077802e00b40488a1124dd009600b810b0d5a171c1f280c5005a024403b82ad004a05d40d28fd102fa31845c68388804b005c01686ef014e14942cb8247017e03040338025011101de00b810b005a008c0ba82b5019640ac0408c170085008e04881a500ea3f440be401b802e029c00986ad0b8e1abc1f285250a02014c02a805708de01bc00d8023048e07da037c09111d21e840434055814e1c2c02a4013814e0e4438584fd0a0235144db8053002601561d58caf01ca3852009c01300ad014e39a80910672033405b40498bf617dc05c801f017500c60198972803b00b4018801d0c5e018431c85d90b9a1b8c31480b30d1a1a3c07380ad1cca1b9403780c301fe26a2018c01d005a1b8c51084a8803b007407480550c7218bc371862900a600c400b806701920122029c01d00a6015417086bb0636458410e82e118d2084403b82fe8193005c1e2806680ef369407981b9002e019c08b84c500ed014e1708fc101d2015417086390c5e1aec3718629002e019c1e2804900620c62024c09505f6027496b8525009213aa018c34900a600c491280c881d33d7c02a40e7891232bc1fa83af0c41015602a801d00da005c4eb806680ab00743178639003e1cfc029401d86a60e0431f896b00aa2edc1708c3f06a60e0c0d5907b24ce0072005c22b001502c6116800a815b08a400540a9806624a2024c049022e00ea01fc073229a431404f803f0162070c28080ad072100fe00580e7013e02a429281d30ad608948178195030e004c062822d0d2a00fa073c56b013e03940028525044a074c01fc597007e164a072c5e70a022cf2070c06106a6294201fc573007d01668a4848d00b10376066856b24f9036e2c1848d229103660fb83c5077e284a043c4ad094e021a06bc91f002e065c47c40d5878a2b3a067c78506a602f4067819300cd034e2fb880281a3129c2568966810b00cc4b8402380ce0f141df80848037006c79240078046001a067c0230f3900164548004803f007c00240cd82720012064c023023d031e01188bf0009031601188bd0009030e01188668183008c2de405980b2001205fc02307e102f601190208177008c53a40b9804616ba05bc023052902ce53580048023008c00840b1804607ca056c023094902a601189ca814f406c00240a58046344a051c023179102860118d28813f1c84002409d8db2001204ac6c50009024e361800481231b04002408f80462552045c0230f69019e01180668113008c4fe408780462a42042c0231519020e011893280fb008c4a9407b80462492039c02303dd01c601188ce80db008c46a406b80462202034c02311b5019601188d880c7008c46f40618046282202fc0231405016e0118a0c80a7008c55f40518046235a025c0231561012601189a28077008c44b403180462702015c0231571000e005803119d63474015822b19be336c14281f907ca000c061826b006e3ec430590c11a3e342c2e685fb195e456c67f87a8805700c46758b7f01920144025803b1a3a005c03684150a1214046808cb11a3644a41eb92e3037200ac02491ed08922f3c66d80031a3e09ac1448d8e806f00dc135875d20a61c243ba82150c0240ca018c023000a002c68e822919be336c116802d00621c3480e901522d6347c362803b092e014c658831319ee2ffc06e86ef228632fc83581c70a86219c36c8339009b35144db40318062002c1148cdf045a2dfc05e80c7199e016c026805f196100c6005822919be336c1168b7f00620194036803b0a1232c406e80e1009a017e1898cf68097012c029c03b0a1201b2025c06d007632c46758d1d16fe032402885011a3606e40258cdf170a336c39f8d1f051219f4242814b04c6099425f8ce4809708641194045806625d201ec03312dd00860198882801b00b400680470042165c2c881d30ae6089403040218a561bba006c021001a017c0168cf71a921bbc011805301d6002c0a1814117ba378424e822b03de12947788e271ca606040e181bd03f200f47858d910e8615cc0d840218046003402f802d00423c3c0df86ef058e012c67b8bdd02a23c2428480451df50086031800d00be00b400c8069008e012c11284c30dde14ac04d82c700ba3d2c05481cd083e38247a7814d0a121ce4010406999ee378478585051e12053c3774063804607bc030c023005a010c02f80630ddd003602f800d01360014011800b0dc621bc8a58373064e067c15482a505020e9c0e58c4b10ce018436280690a0a144c4918023197901a6002816500ae) (q (ReplayFast.packedGroup 6 0x243c484889f1d06150a009c001000e004c00a400b802a0004003800b00274b5c6ca856b0cae1964369400b801e002c00a8001013e1494003800500ea000c0048011078a13ac08b81071149000e00980090005004e00380110002005c00982e10e2e04d400c4017801e002e008800b00f1005600f801700160054010801c802f002c00f800f0012006c25691ad002d007e007800b003e024401185db120d008e004800b00220f14567825f1221007e008800b003e275c483401f803e0086007804f0021007e008800b1682035448a4017802e23c200ec017160d006e00b8b128033005c4ed4015802e2c5a009c0170131001e00b80190022001c01983c520f9001e00080170032004c008800b000e02141908014800f002400c8013001e004400280070036013c448401b878a2b3c0084007802e0024003895f00620f0419a8db30c52083c96b80a88033005c0098011007a00644b08097110d006600b80188027005c00d80130016261c01f8011007a149c8158887026202ec45381568037005c0098019807a42f400840138002005c0058013010a0f1400b800b010a004400ac2b51ac1004e0048011001e004c027800680270f1404f85250069003e00b800f00ce002c00880130032023c08c8095002900660088017017a024c00ac09d0a4a0052009c56b0025005600b8067019213aa009c00103ea005c0078067078a005c0338011159e009a007c06d002e002c02580670126003c009400b802e002c000800900220064033801b002a23e200dc01700ce3d7c0008009002a276c04a8d95001e126c3be401981a6002e00c8533001500660008009001a243c00a806c8017005c006800b00ce005404c400b80220004004800d022e0064015800b09d5006600b800d0022005400e81170d7e1b9c00c813100fa01cc05d84eb00462c2a00ac01d0669004e4dc8011802e004400080090dde21a400980150ad62874253877c802b004c00c8015002247ec3774015802e00443778001001228ac0238fd88027005c00886ef03c221a402180730262004c66984eb081a165a009c01700221bbc0f080010012033c1c14011801a017c06480170022019c377852b094e00d40444011802e019c377852b161600bc041400d803e0002003c0170081000600680110006247c0038001005a1bbc39f8353122e38f403c4011802e000c006802d0002001c008801304c61f6447c86ef0b6e172c8a6873f05c20edc48a891b1ac24744782811b0222131403f8c6880271bbc00b88a511f204ec85e854323b62242008c007001a004a003c0170002000c006802d0dde019c0318069000e0044170914d00a23a6c035856b00e217ec010401180c600448a686bd00360142003c00d005a000c03180010dde005c01d8067217a01ac39f80651df20812000c0070ad6005c0068003000223e4487852701ad0006016800d0dde001c00a8001030201b403886010049009e09e803a804b005c033808b0a4e0702010c4ab1b3a023403240158006003401686ef123e242c0278068800f00340168015000e42f43774015801a2234001889100d6004e01680010ddd0036016800d002a005c009811700ce078404a80031642003c6fe4015802e00540068013022e3f640334015802e00340098117008d0036001800d01c20054001800d004214ac6fe4015802e000c00680210a56004c06781e1044a016c2b98fe900c1003600b8003004a0784030805b095a1af40068ffd002900960098025002e14cc6fe80ca804b14cc0018dfd14a21af41184021802e011c515401b803a1ba2009c02d00261ccc00b8c3f0006004c033805b0a5e12b4006805d002b02bc25a4013805a000c61f8a5114420182007c5250139002e0f080290ef9001e00b80208007005c0488003001e002c7df8535000e09740b2805700aa148a003c017000e029c29280910026019c01987a11105004e05391f70005003e00380a70a4a056406688e3001e15bc12e8fdd0029003e04d809100a60134291400b814e02bc0038003076e149487f8014800f005c0018007044a002c89390c30ad6478a005c00303a60edc053852521fe005c01c8066800f001c066809104ba059c05b4007802e03340018091000e0ab400580dd02fa0f5c3678b8d01c60ef42d28bb114ad002e00b8091090216947e840078ad6005c066800301220f5c7df817d00ea45342e291990d5a02940b64003800612d42b58017014e000c25a80af01b612f406f80c7005a1494098800b000e00541e2800f205602ec1398b74801f43ac7cb8058800f005c0538501099a009c003400b802e029c001849b0a4a002c0038596801730640534003814e1494001801307ca031400d800f034a005400580b1004a165c0138e5d1e4e3aac64a8e2f03f201248608285006d009e1e285cb0175009600b80a700260f94062801b0006003c0d2802d095a02e40658cc9004710346694015802e001c6fe8044801f005c016809124de01dc6a286368007006c00983e5018a097400181a5021615ac011888b014d000e00b8015014e13ec592850104ba160c00d801307ca02c40628525005a0244098802700de0094001846f20b6111c072861f04fe003a001c0170262034400180d921fd01be00b80a709f6006c00a8505005a04c4084801307ca031428080270ade149443680d10b21) (ReplayFast.packedGroup 0 0xb40068011001e001c00a80030002002404f80050a4a002c00980751372)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38149 : (runProg 6 (evenMask 217) (s38149,get4 s38149 0) p38149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h48 h54 h58 h61 h64 h69 h76 h82 h84 h91 h94 h100 h107 h110 h112 h116
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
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
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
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
  have good : Claims4 f s38149 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4283,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z5344,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1824 36),Z6871,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2678 36),Z7476,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨Z271,(R Z4738 u76 76),Z271,Z271⟩,⟨Z1129,Z5580,Z1129,Z1129⟩,⟨(R u7 Z1995 7),Z6988,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2897,(R Z7641 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z427 65),(R Z4880 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5765,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2220 107),Z7147,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3319,Z7782,Z3319,Z3319⟩⟩,⟨⟨Z652,Z5033,Z652,Z652⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6746 u116 116),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2443,(R Z7314 u82 82),Z2443,Z2443⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4450,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z940 u20 20),Z5376,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1873,(R Z6891 u28 28),Z1873,Z1873⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7525 u28 28) u82 82),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4780 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),Z5615,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2033,Z7023,Z2033,Z2033⟩,⟨(R u57 Z2947 57),(R Z7691 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z465,(R Z4903 u76 76),Z465,Z465⟩,⟨(R u84 Z1435 84),Z5787,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2240 107),Z7171,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3382,(R Z7806 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u110 Z693 110),Z5056,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R Z1680 u161 161),(R Z6783 u28 28),(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R u57 Z2521 57),Z7378,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4567,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1044,Z5407,Z1044,Z1044⟩,⟨(R Z1920 u69 69),Z6920,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2843,(R Z7556 u82 82),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z336 7),(R Z4818 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1212,Z5648,Z1212,Z1212⟩,⟨Z2083,Z7064,Z2083,Z2083⟩,⟨(R u121 Z3045 121),(R Z7725 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z547,Z4949,Z547,Z547⟩,⟨(R (R Z1496 u94 94) u125 125),Z5856,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2310,(R Z7252 u28 28),Z2310,Z2310⟩,⟨Z3443,Z7831,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z739 71),Z5244,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1724 36),Z6822,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7428,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4011 u76 76)⟩⟩,⟨⟨⟨Z141,Z4645,Z141,Z141⟩,⟨(R Z1075 u69 69),Z5532,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u110 Z1955 110),Z6941,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2863,Z7612,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z368 71),(R Z4849 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5738,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2151,Z7107,Z2151,Z2151⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R Z7757 u28 28) u116 116),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z615,Z5006,Z615,Z615⟩,⟨Z1577,Z5872,Z1577,Z1577⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7280,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3503⟩,⟨⟨(R u48 Z777 48),Z5290,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R Z1764 u100 100),(R Z6854 u116 116),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2657,Z7456,Z2657,Z2657⟩,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4307,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z859 u82 82),Z5349,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u36 Z1828 36),Z6875,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2719,Z7480,Z2719,Z2719⟩⟩,⟨⟨Z290,(R Z4746 u76 76),Z290,Z290⟩,⟨(R u7 Z1139 7),Z5598,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),(R Z6996 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7654,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z436,(R Z4890 u76 76),Z436,Z436⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),Z5775,(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨(R u107 Z2224 107),Z7152,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3325,Z7787,Z3325,Z3325⟩⟩,⟨⟨Z663,Z5043,Z663,Z663⟩,⟨Z1637,Z6757,Z1637,Z1637⟩,⟨(R u48 Z2459 48),Z7347,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3651⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4514,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z1001 84),Z5380,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1888,Z6895,Z1888,Z1888⟩,⟨Z2825,(R Z7538 u82 82),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z320 71),(R Z4788 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z5628,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2042 36),(R Z7029 u116 116),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2957 121),Z7706,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z485,Z4927,Z485,Z485⟩,⟨Z1459,Z5825,Z1459,Z1459⟩,⟨(R u48 Z2254 48),Z7195,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3388,(R Z7813 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z707 7),Z5200,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),Z6787,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),(R Z7386 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4574,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1049,Z5412,Z1049,Z1049⟩,⟨Z1924,Z6925,Z1924,Z1924⟩,⟨Z2850,Z7582,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z340 7),(R Z4823 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1219 84),Z5652,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2100 57),Z7074,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7740 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z553,Z4975,Z553,Z553⟩,⟨Z1553,Z5860,Z1553,Z1553⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7260,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3449,Z7837,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z746 71),Z5260,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1732,Z6832,Z1732,Z1732⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),Z7438,(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4686,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1082,Z5549,Z1082,Z1082⟩,⟨Z1963,(R Z6953 u82 82),Z1963,Z1963⟩,⟨Z2868,Z7618,Z2868,Z2868⟩⟩,⟨⟨Z387,(R Z4856 u76 76),Z387,Z387⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5742,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7122,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R Z7761 u28 28) u116 116),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z625,Z5010,Z625,Z625⟩,⟨Z1588,Z6723,Z1588,Z1588⟩,⟨(R u126 (R u110 Z2393 110) 126),Z7284,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3519⟩,⟨⟨Z798,Z5304,Z798,Z798⟩,⟨(R u36 Z1771 36),Z6859,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2661 u116 116),Z7461,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4413,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z884,Z5365,Z884,Z884⟩,⟨(R u36 Z1832 36),(R Z6883 u116 116),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7488 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4750 u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1146 7),Z5605,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),Z7009,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7667,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z450,(R Z4895 u76 76),Z450,Z450⟩,⟨(R u27 Z1355 27),Z5779,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R u107 Z2232 107),Z7159,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3353,(R Z7792 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5047,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6762 u116 116),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),Z7365,(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4535,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),Z5393,(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,⟨Z1897,(R Z6899 u116 116),Z1897,Z1897⟩,⟨Z2831,(R (R Z7544 u82 82) u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z328 71),(R Z4794 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1197,Z5638,Z1197,Z1197⟩,⟨Z2059,Z7048,Z2059,Z2059⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7712,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z489 u76 76),Z4935,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5832,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u48 (R u36 Z2259 36) 48),(R Z7209 u82 82),(R u48 (R u36 Z2259 36) 48),(R u48 (R u36 Z2259 36) 48)⟩,⟨Z3415,Z7819,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z716 7),Z5206,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R Z6800 u82 82),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2550 121),(R Z7404 u82 82),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z3975 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4582,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1056,Z5416,Z1056,Z1056⟩,⟨Z1937,Z6929,Z1937,Z1937⟩,⟨Z2854,Z7599,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z344 7),(R Z4828 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1223,Z5713,Z1223,Z1223⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7078,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7744 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z561,Z4983,Z561,Z561⟩,⟨(R u27 Z1559 27),Z5864,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u110 Z2326 110),Z7267,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3472,(R Z7844 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z754,Z5269,Z754,Z754⟩,⟨Z1756,(R Z6842 u28 28),Z1756,Z1756⟩,⟨Z2620,(R Z7447 u28 28),Z2620,Z2620⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4707,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5564,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1977,Z6965,Z1977,Z1977⟩,⟨Z2874,Z7622,Z2874,Z2874⟩⟩,⟨⟨(R u1 Z398 1),(R Z4863 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z5748,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u110 Z2173 110),(R Z7131 u28 28),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3255,Z7771,Z3255,Z3255⟩⟩,⟨⟨Z635,Z5016,Z635,Z635⟩,⟨(R Z1600 u91 91),Z6727,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u48 Z2403 48),(R Z7297 u28 28),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3545⟩,⟨⟨(R Z808 u112 112),Z5310,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u107 Z1805 107),Z6863,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2665,Z7465,Z2665,Z2665⟩,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4430,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,Z5370,Z917,Z917⟩,⟨(R u36 Z1836 36),(R Z6887 u82 82),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2757,(R (R Z7510 u82 82) u116 116),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z302 7),(R Z4773 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1161 71),Z5611,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),Z7016,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),(R Z7676 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z459,(R Z4899 u76 76),Z459,Z459⟩,⟨(R (R (R u27 Z1363 27) u28 28) u155 155),Z5783,(R (R (R u27 Z1363 27) u28 28) u155 155),(R (R (R u27 Z1363 27) u28 28) u155 155)⟩,⟨(R u107 Z2236 107),Z7163,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3373,Z7799,Z3373,Z3373⟩⟩,⟨⟨(R u110 Z685 110),Z5052,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1659,Z6773,Z1659,Z1659⟩,⟨Z2507,Z7372,Z2507,Z2507⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4550,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),Z5403,(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨Z1909,Z6909,Z1909,Z1909⟩,⟨Z2836,(R Z7552 u82 82),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z332 71),(R Z4798 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1206,Z5642,Z1206,Z1206⟩,⟨(R Z2079 u100 100),Z7060,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 (R u27 Z3022 27) 57),Z7719,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨Z493,Z4944,Z493,Z493⟩,⟨Z1485,Z5837,Z1485,Z1485⟩,⟨(R u107 Z2271 107),Z7242,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3425,Z7824,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z723 7),Z5236,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1713 36),Z6813,(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨Z2576,Z7417,Z2576,Z2576⟩,(R Z3999 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4631,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1070 u69 69),Z5516,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6937,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2858,Z7605,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z364 71),(R Z4834 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1227 84),Z5726,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2128 121),(R Z7089 u82 82),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z7752 u28 28) u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z599,Z4988,Z599,Z599⟩,⟨(R u27 Z1564 27),Z5868,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2334,Z7274,Z2334,Z2334⟩,Z3495⟩,⟨⟨Z770,Z5275,Z770,Z770⟩,⟨(R Z1760 u100 100),Z6849,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2651,(R (R Z7451 u28 28) u116 116),Z2651,Z2651⟩,(R Z4045 u76 76)⟩⟩,⟨⟨⟨Z267,Z4731,Z267,Z267⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z5575,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R u7 Z1987 7),Z6979,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2878,(R Z7630 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),(R Z4867 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1282 u91 91),Z5752,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2186 u122 122),Z7141,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7776,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z647 u69 69),Z5020,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1604 u91 91),Z6740,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2415,Z7301,Z2415,Z2415⟩,Z3550⟩,⟨⟨(R u1 Z814 1),Z5336,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1820 36),(R Z6867 u116 116),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2671,Z7470,Z2671,Z2671⟩,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4298,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z5346,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1825 36),(R Z6872 u116 116),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u36 Z2680 36),(R Z7477 u116 116),(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨Z285,(R Z4741 u76 76),Z285,Z285⟩,⟨(R u7 Z1132 7),Z5582,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),(R Z6990 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7646 u28 28),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4881 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1317,Z5766,Z1317,Z1317⟩,⟨(R u107 Z2221 107),Z7148,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3321,Z7783,Z3321,Z3321⟩⟩,⟨⟨Z653,Z5034,Z653,Z653⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6749,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2444 107),Z7326,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4451,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z947 84),Z5377,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1874,Z6892,Z1874,Z1874⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R (R Z7529 u28 28) u82 82) u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4782 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),Z5616,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u48 (R u36 Z2035 36) 48),Z7024,(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7695 u28 28) u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z472,Z4921,Z472,Z472⟩,⟨(R u84 Z1438 84),Z5788,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2241 107),Z7182,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3384,Z7808,Z3384,Z3384⟩⟩,⟨⟨(R u110 Z696 110),Z5195,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R u65 Z1689 65),Z6784,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z7383,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4570,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1046,Z5408,Z1046,Z1046⟩,⟨(R Z1921 u69 69),(R Z6922 u28 28),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2847,(R (R Z7559 u82 82) u116 116),Z2847,Z2847⟩⟩,⟨⟨(R u7 Z337 7),(R Z4820 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1213 84),Z5649,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2089 57),(R Z7066 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),(R Z7728 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z548,Z4950,Z548,Z548⟩,⟨(R (R Z1497 u94 94) u125 125),Z5857,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2313,(R Z7253 u28 28),Z2313,Z2313⟩,⟨Z3445,Z7833,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z740 71),Z5245,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1725 36),Z6823,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7429,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨Z152,Z4647,Z152,Z152⟩,⟨Z1076,Z5540,Z1076,Z1076⟩,⟨Z1957,Z6942,Z1957,Z1957⟩,⟨Z2864,Z7613,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z369 71),(R Z4851 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1242 57),Z5739,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7112,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3211,(R Z7758 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z620,Z5007,Z620,Z620⟩,⟨Z1581,Z6713,Z1581,Z1581⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z7281 u116 116),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3505⟩,⟨⟨(R u48 Z778 48),Z5298,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1765,Z6856,Z1765,Z1765⟩,⟨Z2658,Z7457,Z2658,Z2658⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4383,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z869,Z5350,Z869,Z869⟩,⟨(R u36 Z1829 36),(R Z6876 u116 116),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2731,(R Z7481 u116 116),Z2731,Z2731⟩⟩,⟨⟨Z292,(R Z4747 u76 76),Z292,Z292⟩,⟨(R u7 Z1141 7),Z5600,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),(R (R Z6999 u28 28) u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2914,(R Z7658 u116 116),Z2914,Z2914⟩⟩,⟨⟨Z440,(R Z4891 u76 76),Z440,Z440⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),Z5776,(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨(R u107 Z2225 107),Z7153,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3326,Z7788,Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5044,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1638,Z6758,Z1638,Z1638⟩,⟨(R u48 Z2461 48),(R Z7356 u28 28),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3661⟩⟩,⟨⟨⟨Z35,Z4515,Z35,Z35⟩,⟨(R u84 Z1004 84),Z5381,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1893,Z6896,Z1893,Z1893⟩,⟨Z2826,(R Z7539 u82 82),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z321 71),(R Z4789 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,Z5629,Z1182,Z1182⟩,⟨(R u48 Z2044 48),(R Z7032 u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2961 121),Z7707,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z486,Z4931,Z486,Z486⟩,⟨Z1461,Z5826,Z1461,Z1461⟩,⟨(R u48 Z2255 48),Z7196,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3390,(R Z7815 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z710 7),Z5202,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),Z6788,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2544 121),Z7387,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4575,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1051,Z5413,Z1051,Z1051⟩,⟨Z1925,Z6926,Z1925,Z1925⟩,⟨Z2851,(R Z7591 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z341 7),(R Z4824 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1220 84),Z5709,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7075,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7741 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z555,Z4977,Z555,Z555⟩,⟨(R u27 Z1554 27),Z5861,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7263 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3469,Z7839,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z748 71),Z5264,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1744,Z6833,Z1744,Z1744⟩,⟨(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),(R Z7444 u28 28),(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122)⟩,(R Z4031 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4687,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,Z5550,Z1088,Z1088⟩,⟨(R u110 Z1965 110),(R Z6955 u82 82),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2869,Z7619,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z389 1),(R Z4857 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5744,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7123,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7762 u28 28),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z628,Z5011,Z628,Z628⟩,⟨Z1589,Z6724,Z1589,Z1589⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z7285 u116 116),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3521⟩,⟨⟨(R Z805 u76 76),Z5305,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1777,Z6860,Z1777,Z1777⟩,⟨(R Z2662 u116 116),Z7462,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4415,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z885 u20 20),Z5367,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1833 36),Z6884,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7495 u82 82),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4768 u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1148 7),Z5606,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z7010,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7673,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z452,(R Z4896 u76 76),Z452,Z452⟩,⟨(R u27 Z1358 27),Z5780,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u107 Z2233 107),Z7160,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3355,Z7793,Z3355,Z3355⟩⟩,⟨⟨Z679,Z5048,Z679,Z679⟩,⟨(R (R Z1655 u94 94) u128 128),Z6764,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R Z7368 u116 116),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4539,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),Z5394,(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,⟨Z1900,Z6900,Z1900,Z1900⟩,⟨Z2832,(R Z7546 u82 82),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z329 71),(R Z4795 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1202,Z5639,Z1202,Z1202⟩,⟨Z2072,(R Z7051 u116 116),Z2072,Z2072⟩,⟨Z3018,Z7713,Z3018,Z3018⟩⟩,⟨⟨(R Z490 u76 76),Z4939,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5833,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u48 (R u36 Z2260 36) 48),Z7220,(R u48 (R u36 Z2260 36) 48),(R u48 (R u36 Z2260 36) 48)⟩,⟨Z3417,Z7820,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z719 7),Z5222,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),Z6810,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2551 121),(R Z7405 u82 82),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z3986 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4583,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1058,Z5417,Z1058,Z1058⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6930 u116 116),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2855,Z7600,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z361 71),(R Z4830 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1224,Z5714,Z1224,Z1224⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7080 u116 116),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z7746 u28 28) u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z564,Z4985,Z564,Z564⟩,⟨(R u27 Z1560 27),Z5865,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u110 Z2328 110),(R Z7270 u116 116),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3473,(R Z7846 u116 116),Z3473,Z3473⟩⟩,⟨⟨Z758,Z5271,Z758,Z758⟩,⟨Z1757,(R Z6843 u28 28),Z1757,Z1757⟩,⟨Z2623,(R Z7448 u28 28),Z2623,Z2623⟩,(R Z4041 u76 76)⟩⟩,⟨⟨⟨Z247,Z4715,Z247,Z247⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5572,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1981 7),Z6973,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2875,Z7624,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z402 1),(R Z4864 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1271 121),Z5749,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u110 Z2175 110),(R Z7132 u28 28),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3257,Z7772,Z3257,Z3257⟩⟩,⟨⟨Z641,Z5017,Z641,Z641⟩,⟨(R Z1601 u91 91),Z6732,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u48 Z2404 48),Z7298,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3546⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z5312,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R u107 Z1808 107),Z6864,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2667,(R Z7466 u116 116),Z2667,Z2667⟩,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4431,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z928 27),Z5371,(R u27 Z928 27),(R u27 Z928 27)⟩,⟨(R u36 Z1837 36),Z6888,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2758,(R Z7516 u82 82),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z304 7),(R Z4774 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),Z5612,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,Z7017,Z2030,Z2030⟩,⟨(R u57 Z2941 57),Z7677,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z460,(R Z4900 u76 76),Z460,Z460⟩,⟨(R (R (R u27 Z1364 27) u28 28) u155 155),Z5784,(R (R (R u27 Z1364 27) u28 28) u155 155),(R (R (R u27 Z1364 27) u28 28) u155 155)⟩,⟨(R u107 Z2237 107),Z7164,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3375,(R Z7801 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u110 Z687 110),Z5053,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R u1 Z1663 1),Z6774,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z7373,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4551,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,Z5404,Z1023,Z1023⟩,⟨Z1911,Z6911,Z1911,Z1911⟩,⟨Z2839,(R Z7553 u82 82),Z2839,Z2839⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4813 u76 76),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1207 u20 20),Z5645,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2080 u112 112),Z7061,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 Z3029 57),Z7720,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u27 Z499 27),Z4946,(R u27 Z499 27),(R u27 Z499 27)⟩,⟨Z1487,Z5853,Z1487,Z1487⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z7248 u28 28),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3427,(R Z7825 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z725 7),Z5237,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1717,Z6814,Z1717,Z1717⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7421 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4635,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1072 u69 69),Z5517,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1951,Z6938,Z1951,Z1951⟩,⟨Z2859,Z7606,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z365 71),(R Z4835 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1228,Z5728,Z1228,Z1228⟩,⟨Z2136,(R Z7090 u82 82),Z2136,Z2136⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7754 u28 28),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z602,Z4989,Z602,Z602⟩,⟨(R u27 Z1565 27),Z5869,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2336,(R Z7276 u116 116),Z2336,Z2336⟩,Z3498⟩,⟨⟨(R u48 Z771 48),Z5276,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R Z1761 u100 100),Z6850,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2652,Z7453,Z2652,Z2652⟩,(R Z4046 u76 76)⟩⟩,⟨⟨⟨Z268,(R Z4734 u76 76),Z268,Z268⟩,⟨(R (R Z1126 u94 94) u118 118),Z5576,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1990 7),(R Z6980 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2884,Z7631,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z421 65),(R Z4877 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,Z5762,Z1288,Z1288⟩,⟨(R u107 Z2216 107),(R Z7143 u116 116),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7777,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z649 u69 69),Z5030,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1605 u91 91),Z6741,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2427 u43 43),Z7302,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3608⟩,⟨⟨(R u1 Z817 1),Z5338,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1821 36),Z6868,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u36 Z2672 36),(R Z7472 u116 116),(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4305,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z5347,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1826 36),Z6873,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u36 Z2683 36),Z7478,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨Z287,(R Z4743 u76 76),Z287,Z287⟩,⟨(R u7 Z1135 7),Z5584,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),(R Z6993 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z7650 u28 28) u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4882 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),Z5767,(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨(R u107 Z2222 107),Z7149,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3322,Z7784,Z3322,Z3322⟩⟩,⟨⟨Z654,Z5035,Z654,Z654⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6754 u28 28),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2446 107),Z7337,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4463,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z950 84),Z5378,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1879,Z6893,Z1879,Z1879⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7533 u82 82),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4783 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z5626,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 Z2036 36),(R Z7025 u116 116),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z2955 121),Z7699,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z476,Z4924,Z476,Z476⟩,⟨(R (R Z1443 u76 76) u91 91),Z5823,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2242,(R Z7188 u82 82),Z2242,Z2242⟩,⟨Z3385,Z7809,Z3385,Z3385⟩⟩,⟨⟨(R Z699 u94 94),Z5197,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1692 65),Z6785,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2538 121),Z7384,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4571,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1047,Z5409,Z1047,Z1047⟩,⟨(R Z1922 u69 69),Z6923,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2848,(R (R Z7562 u82 82) u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z338 7),(R Z4821 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1215 84),Z5650,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2091 57),(R Z7072 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7735 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z550,Z4951,Z550,Z550⟩,⟨(R (R Z1498 u94 94) u125 125),Z5858,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z7255 u28 28) u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3446,Z7834,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z742 71),Z5246,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1726 36),Z6824,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),Z7430,(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122)⟩,(R Z4019 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4679,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1077,Z5543,Z1077,Z1077⟩,⟨(R u110 Z1959 110),Z6943,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2865,Z7615,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z370 71),(R Z4853 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1244 57),Z5740,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7113,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3231,(R Z7759 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z621,Z5008,Z621,Z621⟩,⟨Z1582,Z6715,Z1582,Z1582⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7282,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3506⟩,⟨⟨Z779,Z5300,Z779,Z779⟩,⟨(R u36 Z1766 36),Z6857,(R u36 Z1766 36),(R u36 Z1766 36)⟩,⟨Z2659,Z7458,Z2659,Z2659⟩,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4391,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z881,Z5351,Z881,Z881⟩,⟨(R u36 Z1830 36),(R Z6879 u116 116),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2735,(R Z7484 u116 116),Z2735,Z2735⟩⟩,⟨⟨Z293,(R Z4748 u76 76),Z293,Z293⟩,⟨(R u7 Z1143 7),Z5602,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),Z7003,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7659,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z441,(R Z4892 u76 76),Z441,Z441⟩,⟨(R u27 Z1352 27),Z5777,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R u107 Z2226 107),(R Z7156 u116 116),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3351,(R Z7789 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5045,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1640,Z6759,Z1640,Z1640⟩,⟨(R u48 Z2463 48),(R Z7357 u28 28),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4523,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1013 84),Z5391,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1894,Z6897,Z1894,Z1894⟩,⟨Z2827,(R Z7540 u82 82),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z322 71),(R Z4791 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1184,Z5630,Z1184,Z1184⟩,⟨(R u48 (R u36 Z2047 36) 48),(R Z7043 u28 28),(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,⟨(R u121 Z2962 121),Z7708,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z487 u76 76),Z4932,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1464,Z5827,Z1464,Z1464⟩,⟨(R u36 Z2256 36),Z7197,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3412,(R Z7817 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z713 7),Z5203,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),Z6789,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z7389,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4579,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1053,Z5414,Z1053,Z1053⟩,⟨Z1928,Z6927,Z1928,Z1928⟩,⟨Z2852,(R (R Z7595 u28 28) u116 116),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z342 7),(R Z4825 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1221 84),Z5711,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2117 121),Z7076,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,(R Z7742 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z557,Z4978,Z557,Z557⟩,⟨Z1557,Z5862,Z1557,Z1557⟩,⟨(R u110 Z2323 110),Z7265,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3470,Z7841,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z749 71),Z5266,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1746,(R Z6840 u28 28),Z1746,Z1746⟩,⟨Z2613,(R Z7445 u28 28),Z2613,Z2613⟩,(R Z4034 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4695,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5562,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u110 Z1968 110),(R (R Z6957 u82 82) u116 116),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2872,Z7620,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z392 1),(R Z4860 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z5745,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u110 Z2167 110),Z7124,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z7769,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z631,Z5013,Z631,Z631⟩,⟨Z1594,Z6725,Z1594,Z1594⟩,⟨(R (R u110 Z2396 110) u112 112),(R Z7288 u116 116),(R (R u110 Z2396 110) u112 112),(R (R u110 Z2396 110) u112 112)⟩,Z3522⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z5308,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R Z1791 u43 43),(R Z6861 u116 116),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2663 u116 116),Z7463,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4419,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z887 u20 20),Z5368,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z1834 36),Z6885,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7506 u82 82),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4770 u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u7 Z1149 7),Z5607,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),Z7011,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7674,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z453,(R Z4897 u76 76),Z453,Z453⟩,⟨(R u27 Z1359 27),Z5781,(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨(R u107 Z2234 107),(R Z7161 u116 116),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3357,(R Z7796 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u110 Z682 110),Z5049,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6771,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),Z7370,(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4545,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),Z5395,(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨Z1903,Z6901,Z1903,Z1903⟩,⟨Z2833,(R Z7547 u82 82),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z330 71),(R Z4796 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1203 u20 20),Z5640,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2077 u100 100) u112 112),(R Z7058 u28 28),(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨(R u57 Z3019 57),(R Z7716 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z491,Z4941,Z491,Z491⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5834,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u48 Z2261 48),Z7221,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3422,Z7822,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z720 7),Z5233,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,Z6811,Z1706,Z1706⟩,⟨Z2556,(R Z7407 u82 82),Z2556,Z2556⟩,(R Z3997 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4587,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1064,Z5511,Z1064,Z1064⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6931,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2856,(R Z7603 u116 116),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z362 71),(R Z4832 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1225 84),Z5715,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7083 u82 82),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7748 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4986,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1562,Z5866,Z1562,Z1562⟩,⟨(R u110 Z2330 110),Z7272,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3489,Z7847,Z3489,Z3489⟩⟩,⟨⟨(R u48 Z768 48),Z5272,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1758,(R Z6844 u28 28),Z1758,Z1758⟩,⟨Z2632,(R Z7449 u28 28),Z2632,Z2632⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨Z263,Z4722,Z263,Z263⟩,⟨Z1105,Z5573,Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z6976,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2876,(R Z7625 u116 116),Z2876,Z2876⟩⟩,⟨⟨(R u1 Z405 1),(R Z4865 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1279 121),Z5750,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,Z7139,Z2177,Z2177⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7774 u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z644,Z5018,Z644,Z644⟩,⟨(R Z1602 u91 91),Z6733,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u48 Z2409 48),Z7299,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3547⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5327,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1814 u100 100),Z6865,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2668,Z7468,Z2668,Z2668⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4439,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z932 27),Z5372,(R u27 Z932 27),(R u27 Z932 27)⟩,⟨(R u36 Z1838 36),Z6889,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2761,(R Z7518 u82 82),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z305 7),(R Z4776 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),Z5613,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2031 36),(R Z7020 u116 116),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u57 Z2945 57),Z7679,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z461,(R Z4901 u76 76),Z461,Z461⟩,⟨(R u84 Z1431 84),Z5785,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u107 Z2238 107),(R Z7165 u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3376,Z7803,Z3376,Z3376⟩⟩,⟨⟨Z689,Z5054,Z689,Z689⟩,⟨(R u1 Z1666 1),(R Z6777 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),(R Z7375 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4559,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1025,Z5405,Z1025,Z1025⟩,⟨Z1914,Z6912,Z1914,Z1914⟩,⟨Z2840,(R Z7554 u82 82),Z2840,Z2840⟩⟩,⟨⟨Z334,(R Z4815 u76 76),Z334,Z334⟩,⟨(R u84 Z1209 84),Z5646,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2081 u100 100) u112 112),Z7062,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u57 (R u27 Z3031 27) 57),(R Z7721 u116 116),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R Z515 u43 43),Z4947,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1490,Z5854,Z1490,Z1490⟩,⟨Z2295,(R Z7249 u28 28),Z2295,Z2295⟩,⟨Z3428,(R Z7828 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z733 71),Z5239,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1720,(R Z6816 u116 116),Z1720,Z1720⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7425,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4007 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4641,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1073 u69 69),Z5518,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u110 Z1952 110),Z6939,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2860,Z7607,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z366 71),(R Z4836 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1232,Z5730,Z1232,Z1232⟩,⟨Z2140,Z7101,Z2140,Z2140⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7755 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z609,Z4990,Z609,Z609⟩,⟨(R u27 Z1566 27),Z5870,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2339,Z7278,Z2339,Z2339⟩,Z3500⟩,⟨⟨(R u48 Z774 48),Z5287,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R Z1762 u100 100),Z6851,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2655,Z7454,Z2655,Z2655⟩,Z4055⟩⟩,⟨⟨⟨Z269,(R Z4735 u76 76),Z269,Z269⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z5578,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R u7 Z1992 7),Z6981,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2885,Z7637,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z422 65),(R Z4878 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5763,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2217 107),Z7145,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R Z3263 u125 125),(R Z7780 u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z650 u69 69),Z5031,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1606,Z6742,Z1606,Z1606⟩,⟨(R u107 Z2438 107),Z7303,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3610⟩,⟨⟨(R u1 Z823 1),Z5341,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1822 36),Z6869,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2674 36),Z7474,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z4263⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4306,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),Z5348,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1827 36),Z6874,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2688 u20 20),Z7479,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨Z289,(R Z4745 u76 76),Z289,Z289⟩,⟨(R u7 Z1137 7),Z5586,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),(R Z6995 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7652,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4889 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5774,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u107 Z2223 107),(R Z7150 u116 116),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3323,(R Z7785 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z657,Z5042,Z657,Z657⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6756,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2451 u112 112),Z7338,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4467,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z969 u91 91),Z5379,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1885,Z6894,Z1885,Z1885⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7534 u82 82),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4786 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),Z5627,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u48 (R u36 Z2041 36) 48),Z7026,(R u48 (R u36 Z2041 36) 48),(R u48 (R u36 Z2041 36) 48)⟩,⟨(R u121 Z2956 121),Z7705,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z483,Z4926,Z483,Z483⟩,⟨Z1447,Z5824,Z1447,Z1447⟩,⟨(R u48 (R u36 Z2253 36) 48),(R Z7192 u28 28),(R u48 (R u36 Z2253 36) 48),(R u48 (R u36 Z2253 36) 48)⟩,⟨Z3386,(R Z7810 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z705,Z5198,Z705,Z705⟩,⟨(R u65 Z1694 65),Z6786,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z7385,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4573,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1048,Z5410,Z1048,Z1048⟩,⟨(R Z1923 u69 69),Z6924,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2849,Z7572,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z339 7),(R Z4822 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1217,Z5651,Z1217,Z1217⟩,⟨(R u57 Z2093 57),Z7073,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3055 121),(R Z7737 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z551,Z4966,Z551,Z551⟩,⟨(R Z1499 u125 125),Z5859,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7259,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3447,(R Z7835 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z745 71),Z5258,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1729,Z6831,Z1729,Z1729⟩,⟨(R (R (R Z2610 u82 82) u116 116) u122 122),(R Z7434 u28 28),(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R (R Z2610 u82 82) u116 116) u122 122)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4685,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1079,Z5547,Z1079,Z1079⟩,⟨(R u110 Z1961 110),(R Z6944 u116 116),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2866,(R Z7616 u116 116),Z2866,Z2866⟩⟩,⟨⟨Z386,(R Z4855 u76 76),Z386,Z386⟩,⟨(R u57 Z1245 57),Z5741,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2160 u58 58) u170 170),Z7114,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7760 u28 28),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z623,Z5009,Z623,Z623⟩,⟨Z1583,Z6716,Z1583,Z1583⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7283,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3517⟩,⟨⟨Z787,Z5301,Z787,Z787⟩,⟨(R u36 Z1768 36),Z6858,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R Z2660 u116 116),(R Z7459 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4403,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z5363,Z882,Z882⟩,⟨(R u36 Z1831 36),(R Z6881 u116 116),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7487,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4749 u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1145 7),Z5604,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),(R Z7007 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7661,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z446,(R Z4893 u76 76),Z446,Z446⟩,⟨(R u27 Z1353 27),Z5778,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u107 Z2228 107),Z7158,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3352,Z7791,Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5046,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1649,Z6760,Z1649,Z1649⟩,⟨(R u48 Z2472 48),Z7364,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4531,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 (R Z1017 u82 82) 84),Z5392,(R u84 (R Z1017 u82 82) 84),(R u84 (R Z1017 u82 82) 84)⟩,⟨Z1895,Z6898,Z1895,Z1895⟩,⟨Z2830,(R Z7541 u82 82),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z327 71),(R Z4793 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1191,Z5631,Z1191,Z1191⟩,⟨(R u48 Z2050 48),Z7047,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2963 121),(R Z7710 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4933,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5830,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u36 Z2257 36),(R Z7200 u116 116),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3413,Z7818,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z714 7),Z5204,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),(R Z6791 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),(R Z7390 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨Z88,Z4581,Z88,Z88⟩,⟨Z1054,Z5415,Z1054,Z1054⟩,⟨Z1931,Z6928,Z1931,Z1931⟩,⟨Z2853,Z7598,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z343 7),(R Z4827 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1222,Z5712,Z1222,Z1222⟩,⟨(R u121 Z2119 121),Z7077,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7743 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z559,Z4981,Z559,Z559⟩,⟨(R u27 Z1558 27),Z5863,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u110 Z2325 110),Z7266,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3471,Z7843,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z751 71),Z5267,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1755,(R Z6841 u28 28),Z1755,Z1755⟩,⟨Z2619,(R Z7446 u28 28),Z2619,Z2619⟩,(R Z4035 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4699,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5563,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R Z1973 u118 118),Z6964,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2873,(R Z7621 u116 116),Z2873,Z2873⟩⟩,⟨⟨(R u1 Z396 1),(R Z4862 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1268 121),Z5746,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2171,(R Z7128 u28 28),Z2171,Z2171⟩,⟨Z3254,Z7770,Z3254,Z3254⟩⟩,⟨⟨Z632,Z5015,Z632,Z632⟩,⟨Z1595,Z6726,Z1595,Z1595⟩,⟨Z2401,(R Z7292 u116 116),Z2401,Z2401⟩,Z3524⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z5309,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨(R u107 Z1802 107),Z6862,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R Z2664 u116 116),Z7464,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4427,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z888 u20 20),Z5369,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u36 Z1835 36),Z6886,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R Z2745 u61 61) u181 181),(R Z7508 u82 82),(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4771 u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1158 71),Z5609,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),(R Z7014 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2939 57),Z7675,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z456,(R Z4898 u76 76),Z456,Z456⟩,⟨(R u27 Z1360 27),Z5782,(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨(R u107 Z2235 107),Z7162,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3372,Z7798,Z3372,Z3372⟩⟩,⟨⟨Z683,Z5051,Z683,Z683⟩,⟨(R (R Z1658 u94 94) u128 128),Z6772,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),Z7371,(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4546,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5396,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1905,Z6902,Z1905,Z1905⟩,⟨Z2834,(R (R Z7550 u82 82) u116 116),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z331 71),(R Z4797 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1205 u20 20),Z5641,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2078 u100 100) u112 112),Z7059,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u57 Z3020 57),Z7718,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z492 u76 76),Z4942,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1484,Z5835,Z1484,Z1484⟩,⟨(R u36 Z2262 36),Z7232,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3424,Z7823,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z722 7),Z5234,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z6812,Z1712,Z1712⟩,⟨Z2560,Z7416,Z2560,Z2560⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4627,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1067,Z5515,Z1067,Z1067⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6936 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2857,Z7604,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z363 71),(R Z4833 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1226 84),Z5716,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2126 121),(R Z7084 u82 82),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3107,(R Z7749 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4987,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨Z1563,Z5867,Z1563,Z1563⟩,⟨Z2332,Z7273,Z2332,Z2332⟩,⟨Z3491,(R Z7852 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z769,Z5273,Z769,Z769⟩,⟨(R Z1759 u100 100),(R (R Z6846 u28 28) u116 116),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2635 u179 179),(R Z7450 u28 28),(R Z2635 u179 179),(R Z2635 u179 179)⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨Z265,Z4727,Z265,Z265⟩,⟨(R (R Z1123 u82 82) u94 94),Z5574,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u7 Z1986 7),Z6978,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2877,(R Z7628 u116 116),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z415 65),(R Z4866 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z5751,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u110 Z2180 110),Z7140,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7775,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z646 u69 69),Z5019,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1603,(R Z6738 u28 28),Z1603,Z1603⟩,⟨(R u48 Z2411 48),Z7300,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3548⟩,⟨⟨Z811,Z5334,Z811,Z811⟩,⟨(R u36 Z1819 36),Z6866,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u36 Z2669 36),Z7469,(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4447,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z935 27),Z5374,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1871,Z6890,Z1871,Z1871⟩,⟨Z2764,(R (R Z7520 u82 82) u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z306 7),(R Z4778 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),Z5614,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u48 Z2032 48),Z7022,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2946 57),(R Z7680 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z462,(R Z4902 u76 76),Z462,Z462⟩,⟨Z1433,Z5786,Z1433,Z1433⟩,⟨(R u107 Z2239 107),Z7166,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3378,Z7805,Z3378,Z3378⟩⟩,⟨⟨(R u110 Z691 110),Z5055,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u1 Z1672 1),Z6780,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),Z7377,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4565,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1032,Z5406,Z1032,Z1032⟩,⟨(R Z1919 u69 69),Z6919,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2842,(R (R Z7555 u82 82) u116 116),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z335 7),(R Z4816 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1210,Z5647,Z1210,Z1210⟩,⟨(R (R Z2082 u100 100) u112 112),Z7063,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7724,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4948,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5855,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2308,(R Z7251 u28 28),Z2308,Z2308⟩,⟨Z3441,(R Z7830 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z736 71),Z5243,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1723 36),Z6817,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7427,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4643,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1074 u69 69),Z5519,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1954,Z6940,Z1954,Z1954⟩,⟨Z2862,(R Z7610 u116 116),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z367 71),(R Z4837 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,Z5731,Z1235,Z1235⟩,⟨Z2145,Z7102,Z2145,Z2145⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7756 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z611,Z5002,Z611,Z611⟩,⟨(R u27 Z1571 27),Z5871,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2347 u125 125),Z7279,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3501⟩,⟨⟨(R u48 Z776 48),Z5288,(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1763,Z6852,Z1763,Z1763⟩,⟨Z2656,Z7455,Z2656,Z2656⟩,Z4059⟩⟩,⟨⟨⟨Z270,(R Z4737 u76 76),Z270,Z270⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),Z5579,(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R u7 Z1993 7),Z6986,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2888,Z7639,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z424 65),(R Z4879 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5764,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2219 107),Z7146,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3317,Z7781,Z3317,Z3317⟩⟩,⟨⟨(R Z651 u69 69),Z5032,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1614,Z6743,Z1614,Z1614⟩,⟨(R u107 Z2439 107),(R Z7305 u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3613⟩,⟨⟨(R u65 Z849 65),Z5342,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1823 36),Z6870,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2677,Z7475,Z2677,Z2677⟩,Z4275⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38149 ok38149)
