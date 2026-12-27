import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s30839 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117009264881107028) (lf 107764890763326) (lf 57349)) (node (lf 10847144907794593103878) (lf 981879282807259180) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731147) (lf 1035944469642133588) (lf 7449731147) (lf 7449731147)) (node (lf 3211529) (lf 1044917586049024008) (lf 3211529) (lf 3211529))) (node (node (lf 352267) (lf 819754098697338908) (lf 352267) (lf 352267)) (node (lf 130303739076749) (lf 98963160743988) (lf 130303739076749) (lf 130303739076749)) (node (lf 1558297154224275482) (lf 1130522262853320712) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3457357) (lf 81373255860236) (lf 3457357) (lf 3457357))) (node (node (lf 7748434236364146507923) (lf 6641602578033813061672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986125593821334) (lf 1008926175513018458) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 13208400238163494748198) (lf 1130507970409906202) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3506559) (lf 7010456384819777716246) (lf 3506559) (lf 3506559))) (node (node (lf 120956816408716) (lf 1008898681950879784) (lf 120956816408716) (lf 120956816408716)) (node (lf 55531042021381) (lf 954868679890862144) (lf 55531042021381) (lf 55531042021381)) (node (lf 132506990739632) (lf 1130512369932877872) (lf 132506990739632) (lf 132506990739632)) (node (lf 1035926877187244043) (lf 130857453862944) (lf 1035926877187244043) (lf 1035926877187244043)))) (node (node (node (lf 1138823) (lf 1035947767908483083) (lf 118760409858116) (lf 1138823)) (node (lf 2751782921) (lf 100067638427700) (lf 2751782921) (lf 2751782921)) (node (lf 14698586323) (lf 1117019159478976598) (lf 14698586323) (lf 14698586323)) (node (lf 3162391) (lf 7231862342004387381256) (lf 3162391) (lf 3162391))) (node (node (lf 112711552835717) (lf 954863187030343708) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450033) (lf 9150620987438333214772) (lf 1450033) (lf 1450033)) (node (lf 15101304989) (lf 1130507969470382092) (lf 15101304989) (lf 15101304989)) (node (lf 3318163) (lf 9395503116) (lf 3318163) (lf 3318163))) (node (node (lf 1252017190627065862) (lf 810740297675210792) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 483381) (lf 1117019163639873638) (lf 483381) (lf 483381)) (node (lf 136905372803303) (lf 138001460477984) (lf 136905372803303) (lf 136905372803303)) (node (lf 1116978478555529244) (lf 8191246163922941165590) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 14966579355) (lf 1080956277062664232) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177349128326) (lf 8486484164185122619456) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056371) (lf 138004280098878) (lf 2056371) (lf 2056371)) (node (lf 105557411708935) (lf 8191237164420267802660) (lf 105557411708935) (lf 105557411708935)))) (node (node (node (lf 1409392645) (lf 131950724382820) (lf 122059347443786) (lf 1409392645)) (node (lf 1044931881915957412) (lf 98963160514612) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 9002984002601856041108) (lf 1035951066711900256) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211559) (lf 93467615510536) (lf 3211559) (lf 3211559))) (node (node (lf 1695889) (lf 1035913683047759900) (lf 1695889) (lf 1695889)) (node (lf 132504104607913) (lf 954868686333313088) (lf 132504104607913) (lf 132504104607913)) (node (lf 1008928926708908190) (lf 1103489670777962516) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391851) (lf 1044928581433901068) (lf 3391851) (lf 3391851))) (node (node (lf 14496743560) (lf 100066833285160) (lf 14496743560) (lf 14496743560)) (node (lf 12819284126) (lf 116554004594746) (lf 12819284126) (lf 12819284126)) (node (lf 16175177901) (lf 1130512369127571492) (lf 16175177901) (lf 16175177901)) (node (lf 92368305733672) (lf 7231979445490303877146) (lf 92368305733672) (lf 92368305733672))) (node (node (lf 15235063971) (lf 810742498040643628) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 954875278302806092) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130743) (lf 1130534361642156102) (lf 16712130743) (lf 16712130743)) (node (lf 7114014727) (lf 1044946175365038118) (lf 7114014727) (lf 7114014727)))) (node (node (node (lf 73735) (lf 8264898035527627112476) (lf 73735) (lf 73735)) (node (lf 11476942986) (lf 918833286741590068) (lf 11476942986) (lf 11476942986)) (node (lf 66526426882133) (lf 137997836353544) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277113) (lf 7969885227341442498568) (lf 3277113) (lf 3277113))) (node (node (lf 11879456905) (lf 8265096193911231774748) (lf 11879456905) (lf 11879456905)) (node (lf 434197) (lf 1117004869988712524) (lf 434197) (lf 434197)) (node (lf 15101296856) (lf 1103489670912180246) (lf 15101296856) (lf 15101296856)) (node (lf 3506547) (lf 130851279847436) (lf 3506547) (lf 3506547))) (node (node (lf 981871590655615114) (lf 8265006128515753967656) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5033730115) (lf 123152013983802) (lf 5033730115) (lf 5033730115)) (node (lf 132507192058063) (lf 16845684774) (lf 132507192058063) (lf 132507192058063)) (node (lf 100067638829108) (lf 972874282441244704) (lf 100067638829108) (lf 100067638829108))) (node (node (lf 99517145063587) (lf 94563771826220) (lf 99517145063587) (lf 99517145063587)) (node (lf 182524098150412) (lf 1008922871206690900) (lf 182524098150412) (lf 182524098150412)) (node (lf 137455329968348) (lf 138004280361054) (lf 137455329968348) (lf 137455329968348)) (node (lf 1116998268757737483) (lf 1044957170749915178) (lf 1116998268757737483) (lf 1116998268757737483))))) (node (node (node (node (lf 548871) (lf 123154362794070) (lf 8191246185913173721150) (lf 548871)) (node (lf 127005875298467) (lf 8265123224305089069100) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 119853479051350) (lf 13893198023) (lf 13893198023)) (node (lf 3178765) (lf 7305604282303086018568) (lf 3178765) (lf 3178765))) (node (node (lf 1400971) (lf 7822230220953321111580) (lf 1400971) (lf 1400971)) (node (lf 1062944631225090188) (lf 9150566944242804670516) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610245066907) (lf 1103512759717183496) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424597) (lf 1044917586317459468) (lf 3424597) (lf 3424597))) (node (node (lf 10537312403) (lf 7822194198753371848744) (lf 10537312403) (lf 10537312403)) (node (lf 8120705077) (lf 1080983769551077466) (lf 8120705077) (lf 8120705077)) (node (lf 135805324288199) (lf 1130514567479771162) (lf 135805324288199) (lf 135805324288199)) (node (lf 774704907143184412) (lf 7231862349700968775702) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 2214846491) (lf 1080956277062549544) (lf 2214846491) (lf 2214846491)) (node (lf 954875284410613892) (lf 954868681233039424) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1666396739890462770) (lf 1103500667773452336) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1116991671687872523) (lf 91270471270436) (lf 1116991671687872523) (lf 1116991671687872523)))) (node (node (node (lf 1204363) (lf 123154362826848) (lf 1044953873959813188) (lf 1204363)) (node (lf 3288670217) (lf 1035927981933772852) (lf 3288670217) (lf 3288670217)) (node (lf 14698569875) (lf 8486511200076538052698) (lf 14698569875) (lf 14698569875)) (node (lf 3162395) (lf 8191093033839028895752) (lf 3162395) (lf 3162395))) (node (node (lf 7527046280383705464964) (lf 100066027929628) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446953) (lf 105565330604090) (lf 62126769446953) (lf 62126769446953)) (node (lf 8265136760400524181660) (lf 16845471756) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3473761) (lf 7231862344203410636812) (lf 3473761) (lf 3473761))) (node (node (lf 10671546515) (lf 8486313014205142695976) (lf 10671546515) (lf 10671546515)) (node (lf 532525) (lf 954868679756480570) (lf 532525) (lf 532525)) (node (lf 136355549880550) (lf 2007072) (lf 136355549880550) (lf 136355549880550)) (node (lf 810740301231980584) (lf 1044957169407737878) (lf 810740301231980584) (lf 810740301231980584))) (node (node (lf 999903581552459926) (lf 1080956277062713384) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5973254153) (lf 1008911876358930496) (lf 5973254153) (lf 5973254153)) (node (lf 9224480056518695862450) (lf 16845930564) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 116557292929082) (lf 1044953871812329508) (lf 116557292929082) (lf 116557292929082)))) (node (node (node (lf 9463472261) (lf 1117019160485757030) (lf 1071984268219891786) (lf 9463472261)) (node (lf 1400875) (lf 7822284277342989189172) (lf 1400875) (lf 1400875)) (node (lf 52232775720983) (lf 1117019159478976612) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162411) (lf 96766150443016) (lf 3162411) (lf 3162411))) (node (node (lf 1695879) (lf 7822284264148849655836) (lf 1695879) (lf 1695879)) (node (lf 1080969475564863632) (lf 105565330899008) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122610177917086) (lf 16845537300) (lf 122610177917086) (lf 122610177917086)) (node (lf 3211631) (lf 7453340366678639755276) (lf 3211631) (lf 3211631))) (node (node (lf 50029725442067) (lf 918826688061063208) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362592305) (lf 1117009263874179130) (lf 4362592305) (lf 4362592305)) (node (lf 62129856929895) (lf 1103500666968145956) (lf 62129856929895) (lf 62129856929895)) (node (lf 94561892663307) (lf 7969876230037792391194) (lf 94561892663307) (lf 94561892663307))) (node (node (lf 12013887651) (lf 864791195556511788) (lf 12013887651) (lf 12013887651)) (node (lf 120410416439491) (lf 1008918473160179788) (lf 120410416439491) (lf 120410416439491)) (node (lf 206716307161176) (lf 138004280197194) (lf 206716307161176) (lf 206716307161176)) (node (lf 136348502523962) (lf 8191327237512327004198) (lf 136348502523962) (lf 136348502523962)))) (node (node (node (lf 1122439) (lf 819749700650762268) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 9150503893848021368884) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510288981) (lf 1130494775062216712) (lf 6510288981) (lf 6510288981)) (node (lf 3227975) (lf 7969903241739952013320) (lf 3227975) (lf 3227975))) (node (node (lf 1812111379) (lf 85768618557468) (lf 1812111379) (lf 1812111379)) (node (lf 134152566751396) (lf 116560447176788) (lf 134152566751396) (lf 134152566751396)) (node (lf 7181492323) (lf 16442900502) (lf 7181492323) (lf 7181492323)) (node (lf 3424633) (lf 7010456383720266088468) (lf 3424633) (lf 3424633))) (node (node (lf 18143888236565) (lf 8855301938875533361192) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 7114358842) (lf 14161584323) (lf 14161584323)) (node (lf 16040902862) (lf 1130534359494672422) (lf 16040902862) (lf 16040902862)) (node (lf 864790088797028359) (lf 12751192096) (lf 864790088797028359) (lf 864790088797028359))) (node (node (lf 99517145063557) (lf 1035922479140782124) (lf 99517145063557) (lf 99517145063557)) (node (lf 130305886871693) (lf 1117009263874195540) (lf 130305886871693) (lf 130305886871693)) (node (lf 210014640521278) (lf 5534653800828964536328) (lf 210014640521278) (lf 210014640521278)) (node (lf 112157300195339) (lf 8191210149419573297200) (lf 112157300195339) (lf 112157300195339))))) (node (node (node (node (lf 548883) (lf 126452897726550) (lf 130854635290686) (lf 548883)) (node (lf 1035927981128999046) (lf 1080958476085919788) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 16040714439) (lf 1117012562409111638) (lf 16040714439) (lf 16040714439)) (node (lf 3162383) (lf 8781343808202534502408) (lf 3162383) (lf 3162383))) (node (node (lf 80999653353768227677749252) (lf 810733701544968220) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 8855446060660679245876) (lf 4228259887) (lf 4228259887)) (node (lf 9224362949183415074970) (lf 1103466580496564236) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3408215) (lf 7453178237092054122508) (lf 3408215) (lf 3408215))) (node (node (lf 12147990677) (lf 8486276985408123666472) (lf 12147990677) (lf 12147990677)) (node (lf 171531867521076) (lf 123157516992608) (lf 171531867521076) (lf 171531867521076)) (node (lf 131407143297191) (lf 138004279803930) (lf 131407143297191) (lf 131407143297191)) (node (lf 864776894657298443) (lf 7305703369191469744150) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 2080595991) (lf 981877084857778216) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 1008911876090413120) (lf 1630279) (lf 1630279)) (node (lf 2007251) (lf 1130534360165761072) (lf 2007251) (lf 2007251)) (node (lf 105565330604043) (lf 8781397866791225835556) (lf 105565330604043) (lf 105565330604043)))) (node (node (node (lf 1597587) (lf 123154631311456) (lf 8781560015069509140550) (lf 1597587)) (node (lf 97318121824393) (lf 864790088797077556) (lf 97318121824393) (lf 97318121824393)) (node (lf 1531272257522515988) (lf 1080983764853358682) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3211553) (lf 6494001586253917896712) (lf 3211553) (lf 3211553))) (node (node (lf 647185) (lf 1116992773615976476) (lf 647185) (lf 647185)) (node (lf 91882494649641645491159056) (lf 119858981978170) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 6510338135) (lf 1130488178797658132) (lf 6510338135) (lf 6510338135)) (node (lf 3391845) (lf 7453232280287582666764) (lf 3391845) (lf 3391845))) (node (node (lf 10134659209) (lf 100066832891944) (lf 10134659209) (lf 10134659209)) (node (lf 368669) (lf 105559827677242) (lf 368669) (lf 368669)) (node (lf 136355549880488) (lf 16443572256) (lf 136355549880488) (lf 136355549880488)) (node (lf 954855489039663144) (lf 10335027226) (lf 954855489039663144) (lf 954855489039663144))) (node (node (lf 10625756967207516225552) (lf 7084360466799689891884) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1663051) (lf 1035933474257403968) (lf 1663051) (lf 1663051)) (node (lf 2023543) (lf 1130534361507938372) (lf 2023543) (lf 2023543)) (node (lf 119852807700487) (lf 7969786164642314584102) (lf 119852807700487) (lf 119852807700487)))) (node (node (node (lf 10000375941) (lf 6641584557038233780252) (lf 15571075166) (lf 10000375941)) (node (lf 58827831894059) (lf 8486367063997741006900) (lf 58827831894059) (lf 58827831894059)) (node (lf 52232641372183) (lf 1117024657037197418) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178801) (lf 7231979435594699227144) (lf 3178801) (lf 3178801))) (node (node (lf 1140957193) (lf 864776897073512476) (lf 1140957193) (lf 1140957193)) (node (lf 12282405043) (lf 1116998272918945856) (lf 12282405043) (lf 12282405043)) (node (lf 1585320401457315872) (lf 1130488178931875862) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3408241) (lf 7453376395475658784780) (lf 3408241) (lf 3408241))) (node (node (lf 85231410240267290920763402) (lf 1035920280117526568) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 532513) (lf 7114244154) (lf 532513) (lf 532513)) (node (lf 7584211047) (lf 1130534359360454692) (lf 7584211047) (lf 7584211047)) (node (lf 954857688062918700) (lf 8781650062872800903194) (lf 954857688062918700) (lf 954857688062918700))) (node (node (lf 29140078370853) (lf 1008906383632629804) (lf 29140078370853) (lf 29140078370853)) (node (lf 981896882577490058) (lf 8265123241897275113548) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1121531563521933528) (lf 16443490398) (lf 1121531563521933528) (lf 1121531563521933528)) (node (lf 105558888153099) (lf 1044931881982099498) (lf 105558888153099) (lf 105558888153099)))) (node (node (node (lf 1122313) (lf 7822194192156302082076) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 8486457135990288580660) (lf 26941055082509) (lf 26941055082509)) (node (lf 136904298930389) (lf 1130507969201946632) (lf 136904298930389) (lf 136904298930389)) (node (lf 3457353) (lf 15570370568) (lf 3457353) (lf 3457353))) (node (node (lf 10403094675) (lf 9150566931048665137180) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 1117009268035223636) (lf 105015642841255) (lf 105015642841255)) (node (lf 195719848542276) (lf 138004279771158) (lf 195719848542276) (lf 195719848542276)) (node (lf 3187075) (lf 8191102047635353419796) (lf 3187075) (lf 3187075))) (node (node (lf 18143888187405) (lf 954855485751328808) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 1080990361923141690) (lf 15235342531) (lf 15235342531)) (node (lf 24696987696) (lf 1130512369530224682) (lf 24696987696) (lf 24696987696)) (node (lf 954862086109429812) (lf 127556502716448) (lf 954862086109429812) (lf 954862086109429812))) (node (node (lf 810740302977712260) (lf 7822284272944942678060) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 990904631520952460) (lf 1008922871475208276) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3227907) (lf 8190984947447971807240) (lf 3227907) (lf 3227907)) (node (lf 116557561380948) (lf 108863462883376) (lf 116557561380948) (lf 116557561380948))))) (node (node (node (node (lf 1138821) (lf 136347495612427) (lf 108864805060676) (lf 1138821)) (node (lf 2751782949) (lf 100067638198324) (lf 2751782949) (lf 2751782949)) (node (lf 5839167571) (lf 1080987063388209238) (lf 5839167571) (lf 5839167571)) (node (lf 3293455) (lf 127552475889672) (lf 3293455) (lf 3293455))) (node (node (lf 112710479126669) (lf 9150395794262824747036) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468971) (lf 1080962874132430900) (lf 7449468971) (lf 7449468971)) (node (lf 14832853197) (lf 1130493675819008012) (lf 14832853197) (lf 14832853197)) (node (lf 3359067) (lf 738667307118886924) (lf 3359067) (lf 3359067))) (node (node (lf 14295670933) (lf 810740295796162600) (lf 14295670933) (lf 14295670933)) (node (lf 4228341803) (lf 131953610063972) (lf 4228341803) (lf 4228341803)) (node (lf 8781695141208057757862) (lf 137999849668640) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 1008892087498440732) (lf 107762206408726) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 6375596055) (lf 1008898682622050344) (lf 6375596055) (lf 6375596055)) (node (lf 113263053914246) (lf 1080969471202082880) (lf 113263053914246) (lf 113263053914246)) (node (lf 2023635) (lf 16443228222) (lf 2023635) (lf 2023635)) (node (lf 12214919274) (lf 1044931881579446308) (lf 12214919274) (lf 12214919274)))) (node (node (node (lf 872488965) (lf 126450683117579) (lf 8191327255104513048646) (lf 872488965)) (node (lf 128104984289445) (lf 981883680853540916) (lf 128104984289445) (lf 128104984289445)) (node (lf 119311307415701) (lf 1117012562409242714) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195173) (lf 1044926382142177288) (lf 3195173) (lf 3195173))) (node (node (lf 81605370723245044590002182) (lf 85767678803996) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 12214681658) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376054863) (lf 1130494775867523092) (lf 6376054863) (lf 6376054863)) (node (lf 3359079) (lf 7305676342096147333132) (lf 3359079) (lf 3359079))) (node (node (lf 10067542152) (lf 981884785599922216) (lf 10067542152) (lf 10067542152)) (node (lf 106115691372703) (lf 1116998268757737530) (lf 106115691372703) (lf 106115691372703)) (node (lf 1630363545429098538) (lf 1130496975964553252) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 92368305569832) (lf 7969741122048971030554) (lf 92368305569832) (lf 92368305569832))) (node (node (lf 2886000675) (lf 8043591158634331406380) (lf 2886000675) (lf 2886000675)) (node (lf 58829979607107) (lf 9150620994035402981440) (lf 58829979607107) (lf 58829979607107)) (node (lf 974951) (lf 1103500669249847366) (lf 974951) (lf 974951)) (node (lf 9060515898) (lf 8191210143922015158310) (lf 9060515898) (lf 9060515898)))) (node (node (node (lf 13221666949) (lf 7527028272577902870556) (lf 1071984269562069086) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 7822338320538517733428) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 103367511432038939215052822) (lf 1130484879457419272) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3309873) (lf 8191210127429340741640) (lf 3309873) (lf 3309873))) (node (node (lf 3288473609) (lf 8486421093999130017820) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 112162400665676) (lf 12282388627) (lf 12282388627)) (node (lf 123709958095064) (lf 1130494776001740822) (lf 123709958095064) (lf 123709958095064)) (node (lf 3506545) (lf 8191264172823892541452) (lf 3506545) (lf 3506545))) (node (node (lf 120407194837147) (lf 7527136365566029725736) (lf 120407194837147) (lf 120407194837147)) (node (lf 1581246) (lf 1035947767908483130) (lf 1581246) (lf 1581246)) (node (lf 7449960527) (lf 1130511269750145062) (lf 7449960527) (lf 7449960527)) (node (lf 94565113888779) (lf 765703198936973344) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 88253503491431971867082756) (lf 1080963977670688812) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 182524098199620) (lf 1080976068271964236) (lf 182524098199620) (lf 182524098199620)) (node (lf 2056413) (lf 16443621486) (lf 2056413) (lf 2056413)) (node (lf 105560230330375) (lf 1044942877098541098) (lf 105560230330375) (lf 105560230330375)))) (node (node (node (lf 11342585993) (lf 8486276978811053899804) (lf 11342585993) (lf 11342585993)) (node (lf 95119232770189) (lf 981883680853770292) (lf 95119232770189) (lf 95119232770189)) (node (lf 136354476007636) (lf 1130514566271811592) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293515) (lf 8781623031379431981064) (lf 3293515) (lf 3293515))) (node (node (lf 12013723795) (lf 1080949679992897564) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322647) (lf 126456051843158) (lf 135802505322647) (lf 135802505322647)) (node (lf 1892455) (lf 1130493676758532122) (lf 1892455) (lf 1892455)) (node (lf 3383707) (lf 1044957169273520148) (lf 3383707) (lf 3383707))) (node (node (lf 121506572230797) (lf 954855487093506088) (lf 121506572230797) (lf 121506572230797)) (node (lf 5704884293) (lf 7822338327135587500096) (lf 5704884293) (lf 5704884293)) (node (lf 132507124990184) (lf 1130525563669954602) (lf 132507124990184) (lf 132507124990184)) (node (lf 98965375336500) (lf 14898937888) (lf 98965375336500) (lf 98965375336500))) (node (node (lf 10846892702916925472774) (lf 864785693569187884) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1062970472097415308) (lf 9150593983432754987092) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 3318163) (lf 6124994647185017716744) (lf 3318163) (lf 3318163)) (node (lf 116557293060180) (lf 122057602613296) (lf 116557293060180) (lf 116557293060180)))))) (node (node (node (node (node (lf 155653) (lf 1117009263874179083) (lf 7969876249829001691198) (lf 155653)) (node (lf 100616656707747) (lf 94565114232876) (lf 100616656707747) (lf 100616656707747)) (node (lf 6375989319) (lf 1080980466318524500) (lf 6375989319) (lf 6375989319)) (node (lf 3227913) (lf 693629111553441800) (lf 3227913) (lf 3227913))) (node (node (lf 614411) (lf 810733698726395932) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 1080962874132316212) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1558297154224209946) (lf 1130525561388253192) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3490125) (lf 6272568601973985820684) (lf 3490125) (lf 3490125))) (node (node (lf 1220629) (lf 819749701456068648) (lf 1220629) (lf 1220629)) (node (lf 1107989974220062870) (lf 119858982060122) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 128108608643239) (lf 1103489671180615706) (lf 128108608643239) (lf 128108608643239)) (node (lf 9328607239) (lf 747680004065984534) (lf 9328607239) (lf 9328607239))) (node (node (lf 990878240020267148) (lf 92365688324136) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289283) (lf 8265096213702441074752) (lf 117111747289283) (lf 117111747289283)) (node (lf 974947) (lf 1130514568956166192) (lf 974947) (lf 974947)) (node (lf 98963160465419) (lf 6272640672762163413028) (lf 98963160465419) (lf 98963160465419)))) (node (node (node (lf 1204359) (lf 1035947770391609434) (lf 122058944790596) (lf 1204359)) (node (lf 3288670245) (lf 981884786405228596) (lf 3288670245) (lf 3288670245)) (node (lf 14295916739) (lf 131948912394326) (lf 14295916739) (lf 14295916739)) (node (lf 3227927) (lf 7453223270889304653832) (lf 3227927) (lf 3227927))) (node (node (lf 112711552966797) (lf 100066027814940) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416622121) (lf 1080962874132480052) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832804045) (lf 1130512367516958732) (lf 14832804045) (lf 14832804045)) (node (lf 3375457) (lf 127552744325132) (lf 3375457) (lf 3375457))) (node (node (lf 10256777031044682629126) (lf 8043591156435308150824) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 483373) (lf 131953610063978) (lf 483373) (lf 483373)) (node (lf 132506789404841) (lf 138001863180320) (lf 132506789404841) (lf 132506789404841)) (node (lf 1116978478823964700) (lf 122055857782806) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 12819095703) (lf 1116985074618499112) (lf 12819095703) (lf 12819095703)) (node (lf 5973270597) (lf 981890278997311552) (lf 5973270597) (lf 5973270597)) (node (lf 1859795) (lf 1130534361105285182) (lf 1859795) (lf 1859795)) (node (lf 105557411708939) (lf 1044942876695887908) (lf 105557411708939) (lf 105557411708939)))) (node (node (node (lf 2483134469) (lf 136348770959460) (lf 15570911306) (lf 2483134469)) (node (lf 1044928033423917192) (lf 1080962874132086836) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 9003002017000365523092) (lf 9150621011627589025888) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227943) (lf 7969759126551875895304) (lf 3227943) (lf 3227943))) (node (node (lf 1302667) (lf 85769020981276) (lf 1302667) (lf 1302667)) (node (lf 132504104607889) (lf 105565330784320) (lf 132504104607889) (lf 132504104607889)) (node (lf 123160269373598) (lf 1130512368053829652) (lf 123160269373598) (lf 123160269373598)) (node (lf 3441003) (lf 8781415867995595816972) (lf 3441003) (lf 3441003))) (node (node (lf 14496727176) (lf 1080963977402253352) (lf 14496727176) (lf 14496727176)) (node (lf 1581121) (lf 1008922871206674490) (lf 1581121) (lf 1581121)) (node (lf 15906480301) (lf 1130514568150859812) (lf 15906480301) (lf 15906480301)) (node (lf 1116985075625295912) (lf 104463939911706) (lf 1116985075625295912) (lf 1116985075625295912))) (node (node (lf 11476983971) (lf 8855247897879028072492) (lf 11476983971) (lf 11476983971)) (node (lf 113813212455107) (lf 8855392030659290234956) (lf 113813212455107) (lf 113813212455107)) (node (lf 16577781943) (lf 16443326538) (lf 16577781943) (lf 16577781943)) (node (lf 7114014731) (lf 118758396592166) (lf 7114014731) (lf 7114014731)))) (node (node (node (lf 188423) (lf 756690506016423964) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 8486421107193269551156) (lf 1417261) (lf 1417261)) (node (lf 6510288983) (lf 1103472077786349576) (lf 6510288983) (lf 6510288983)) (node (lf 3162431) (lf 8191246156226359771144) (lf 3162431) (lf 3162431))) (node (node (lf 96766755176584) (lf 954848890023739420) (lf 96766755176584) (lf 96766755176584)) (node (lf 3557072917) (lf 116560447062100) (lf 3557072917) (lf 3557072917)) (node (lf 1859683) (lf 1130511268676403222) (lf 1859683) (lf 1859683)) (node (lf 3252619) (lf 1044953870201716748) (lf 3252619) (lf 3252619))) (node (node (lf 981870491076804746) (lf 864783494143279144) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5033746499) (lf 123152416636986) (lf 5033746499) (lf 5033746499)) (node (lf 16108085478) (lf 1130525563401519142) (lf 16108085478) (lf 16108085478)) (node (lf 100067638149131) (lf 999895880608120864) (lf 100067638149131) (lf 100067638149131))) (node (node (lf 99517413499043) (lf 981879282807029804) (lf 99517413499043) (lf 99517413499043)) (node (lf 121509793849541) (lf 116554944135252) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449862207) (lf 1130534363252768862) (lf 7449862207) (lf 7449862207)) (node (lf 1116998270033264704) (lf 8781650071668893925418) (lf 1116998270033264704) (lf 1116998270033264704))))) (node (node (node (node (lf 155659) (lf 123151745466379) (lf 118760007204926) (lf 155659)) (node (lf 819747502366670982) (lf 981879283881033772) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14966972619) (lf 1035947767908483158) (lf 14966972619) (lf 14966972619)) (node (lf 3195149) (lf 84671522357256) (lf 3195149) (lf 3195149))) (node (node (lf 1663115) (lf 810733700605444124) (lf 1663115) (lf 1663115)) (node (lf 1062946280693858444) (lf 1008905279289163828) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9224371956933029675210) (lf 1130534357481406472) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3473749) (lf 6125012663782550487052) (lf 3473749) (lf 3473749))) (node (node (lf 12147925139) (lf 8043555127638289121320) (lf 12147925139) (lf 12147925139)) (node (lf 8120606761) (lf 1117012566570106970) (lf 8120606761) (lf 8120606761)) (node (lf 128108608413863) (lf 16845586458) (lf 128108608413863) (lf 128108608413863)) (node (lf 810733698323546123) (lf 7305649325995941199894) (lf 810733698323546123) (lf 810733698323546123))) (node (node (lf 2214846487) (lf 1116985074618384424) (lf 2214846487) (lf 2214846487)) (node (lf 112163408068740) (lf 8855392024062220468288) (lf 112163408068740) (lf 112163408068740)) (node (lf 2023669) (lf 1130525564072607792) (lf 2023669) (lf 2023669)) (node (lf 1116991672963498036) (lf 7969741127546529169444) (lf 1116991672963498036) (lf 1116991672963498036)))) (node (node (node (lf 1335435) (lf 123152013983755) (lf 1071984267817238596) (lf 1335435)) (node (lf 97318121824421) (lf 100067638591540) (lf 97318121824421) (lf 97318121824421)) (node (lf 981901281160872082) (lf 1008926170412744794) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3195163) (lf 1044925282630533128) (lf 3195163) (lf 3195163))) (node (node (lf 7527046286980976582794) (lf 1035927980323160092) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91880723694654925561987088) (lf 112162400469050) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1826911) (lf 1103500665357533196) (lf 1826911) (lf 1826911)) (node (lf 3490145) (lf 90169349013516) (lf 3490145) (lf 3490145))) (node (node (lf 12282159251) (lf 810740299017388072) (lf 12282159251) (lf 12282159251)) (node (lf 532509) (lf 105558888153146) (lf 532509) (lf 532509)) (node (lf 1117024664621465768) (lf 2056224) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 100066833522728) (lf 1071984264730230806) (lf 100066833522728) (lf 100066833522728))) (node (node (lf 53330676293661) (lf 1116985074618548264) (lf 53330676293661) (lf 53330676293661)) (node (lf 180325813108804) (lf 8486511185782886891584) (lf 180325813108804) (lf 180325813108804)) (node (lf 2040053) (lf 1103500669115629636) (lf 2040053) (lf 2040053)) (node (lf 116553870163979) (lf 1044957170347261988) (lf 116553870163979) (lf 116553870163979)))) (node (node (node (lf 10000343173) (lf 1117019159478976523) (lf 122060286967896) (lf 10000343173)) (node (lf 58827026571307) (lf 864790090273521716) (lf 58827026571307) (lf 58827026571307)) (node (lf 48934106488855) (lf 136347495776356) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195179) (lf 7969786148149640167432) (lf 3195179) (lf 3195179))) (node (node (lf 1695903) (lf 864776896133988380) (lf 1695903) (lf 1695903)) (node (lf 1080969475564830864) (lf 1035933479626129472) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1843297) (lf 1103500665894404116) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 7969849200743446724620) (lf 3285391) (lf 3285391))) (node (node (lf 50031738724379) (lf 954855485616898088) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592289) (lf 119852807929914) (lf 4362592289) (lf 4362592289)) (node (lf 7584211051) (lf 1130525563267301412) (lf 7584211051) (lf 7584211051)) (node (lf 94567328596012) (lf 1044942876024799258) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 15235113123) (lf 954863188104085548) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 112156897624140) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905775456473) (lf 1130534361910591562) (lf 136905775456473) (lf 136905775456473)) (node (lf 136347495383051) (lf 1044953871946547238) (lf 136347495383051) (lf 136347495383051)))) (node (node (node (lf 1237127) (lf 774704901707366428) (lf 1237127) (lf 1237127)) (node (lf 3020251173) (lf 954862082821095476) (lf 3020251173) (lf 3020251173)) (node (lf 66526963769429) (lf 1130496974085505032) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260743) (lf 1044946173351772168) (lf 3260743) (lf 3260743))) (node (node (lf 1812127763) (lf 1080949679992782876) (lf 1812127763) (lf 1812127763)) (node (lf 134152566751380) (lf 1035944474742407252) (lf 134152566751380) (lf 134152566751380)) (node (lf 15504007363) (lf 16845553686) (lf 15504007363) (lf 15504007363)) (node (lf 3449251) (lf 84672327663636) (lf 3449251) (lf 3449251))) (node (node (lf 18143888236557) (lf 7822338313941447966760) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 131948912345146) (lf 15235326147) (lf 15235326147)) (node (lf 1974385) (lf 1130500274902138922) (lf 1974385) (lf 1974385)) (node (lf 864790088797028363) (lf 972881979022753824) (lf 864790088797028363) (lf 864790088797028363))) (node (node (lf 99517413499013) (lf 94565114003500) (lf 99517413499013) (lf 99517413499013)) (node (lf 121509793800333) (lf 8265123246295321624660) (lf 121509793800333) (lf 121509793800333)) (node (lf 3187075) (lf 5682227753418909384712) (lf 3187075) (lf 3187075)) (node (lf 1117004867103031372) (lf 107763951239216) (lf 1117004867103031372) (lf 1117004867103031372))))) (node (node (node (node (lf 548899) (lf 126450683002891) (lf 8191327250706466537534) (lf 548899)) (node (lf 1035927981061849222) (lf 1116987273641754668) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040845519) (lf 123152013983830) (lf 16040845519) (lf 16040845519)) (node (lf 3211535) (lf 747672307484590088) (lf 3211535) (lf 3211535))) (node (node (lf 81000833945388945089052676) (lf 8486313007608072929308) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 9150593965840568942644) (lf 7449485359) (lf 7449485359)) (node (lf 9224371956382669815962) (lf 1130488178260787212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3424599) (lf 84671790792716) (lf 3424599) (lf 3424599))) (node (node (lf 14295474325) (lf 774711501998358568) (lf 14295474325) (lf 14295474325)) (node (lf 171531867422760) (lf 1080987068085960800) (lf 171531867422760) (lf 171531867422760)) (node (lf 135805189808295) (lf 1130534358689366042) (lf 135805189808295) (lf 135805189808295)) (node (lf 954848891969896476) (lf 1044931880639922198) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 4228112411) (lf 9150566937645734903848) (lf 4228112411) (lf 4228112411)) (node (lf 6912925767) (lf 105559827857472) (lf 6912925767) (lf 6912925767)) (node (lf 2007219) (lf 1130511271360757822) (lf 2007219) (lf 2007219)) (node (lf 12214919254) (lf 1044928583044513828) (lf 12214919254) (lf 12214919254)))) (node (node (node (lf 1597603) (lf 1080987064931844192) (lf 118760544075846) (lf 1597603)) (node (lf 128104984289447) (lf 918833285130829876) (lf 128104984289447) (lf 128104984289447)) (node (lf 12544182333624451366932) (lf 1035947768177016922) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3244321) (lf 7453232278088559411208) (lf 3244321) (lf 3244321))) (node (node (lf 253963) (lf 864776894657544220) (lf 253963) (lf 253963)) (node (lf 106114751766697) (lf 123157516910650) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510338127) (lf 134700106776596) (lf 6510338127) (lf 6510338127)) (node (lf 3424613) (lf 91268860657676) (lf 3424613) (lf 3424613))) (node (node (lf 14563860629) (lf 864791195288076328) (lf 14563860629) (lf 14563860629)) (node (lf 1564735) (lf 1035933474257109050) (lf 1564735) (lf 1564735)) (node (lf 61030076801099) (lf 16846225440) (lf 61030076801099) (lf 61030076801099)) (node (lf 954855489308098600) (lf 6125057707475405668378) (lf 954855489308098600) (lf 954855489308098600))) (node (node (lf 1335331) (lf 7527082324569524437036) (lf 1335331) (lf 1335331)) (node (lf 50032947060803) (lf 1116998268758032448) (lf 50032947060803) (lf 50032947060803)) (node (lf 991351) (lf 1130514570432561222) (lf 991351) (lf 991351)) (node (lf 119852807700491) (lf 1044931881713664038) (lf 119852807700491) (lf 119852807700491)))) (node (node (node (lf 11074117765) (lf 819747501627473948) (lf 130856782774366) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 864790091615698996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 103367511432038939215151174) (lf 1103458883646619656) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211569) (lf 7305766411889671651336) (lf 3211569) (lf 3211569))) (node (node (lf 2214731789) (lf 864776897476165660) (lf 2214731789) (lf 2214731789)) (node (lf 12148170915) (lf 954875283403079756) (lf 12148170915) (lf 12148170915)) (node (lf 193520556818464) (lf 134700240994326) (lf 193520556818464) (lf 193520556818464)) (node (lf 3441009) (lf 108861046964236) (lf 3441009) (lf 3441009))) (node (node (lf 85232590831888008332066826) (lf 92366090747944) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362477601) (lf 131948912230458) (lf 4362477601) (lf 4362477601)) (node (lf 7584211023) (lf 1130496976098770982) (lf 7584211023) (lf 7584211023)) (node (lf 94567060389932) (lf 1071984264998666266) (lf 94567060389932) (lf 94567060389932))) (node (node (lf 55528357437477) (lf 100067101671468) (lf 55528357437477) (lf 55528357437477)) (node (lf 981897982089117834) (lf 1008918473428697164) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905574121688) (lf 16846143582) (lf 136905574121688) (lf 136905574121688)) (node (lf 981890277923356683) (lf 7231979454286396899370) (lf 981890277923356683) (lf 981890277923356683)))) (node (node (node (lf 9740061023700435124228) (lf 8043555121041219354652) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318390292645) (lf 954862084163272756) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101272277) (lf 1103489669972656136) (lf 15101272277) (lf 15101272277)) (node (lf 3490121) (lf 130851011411976) (lf 3490121) (lf 3490121))) (node (node (lf 12013707411) (lf 1008892085552283676) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 119858981978198) (lf 105015642841239) (lf 105015642841239)) (node (lf 195719848542244) (lf 1130534358420930582) (lf 195719848542244) (lf 195719848542244)) (node (lf 3219847) (lf 1044931880505704468) (lf 3219847) (lf 3219847))) (node (node (lf 2214830093) (lf 8043735271623384268840) (lf 2214830093) (lf 2214830093)) (node (lf 14161633475) (lf 131948912394298) (lf 14161633475) (lf 14161633475)) (node (lf 132507192107185) (lf 1130514568553513002) (lf 132507192107185) (lf 132507192107185)) (node (lf 954862082686615563) (lf 13288128544) (lf 954862082686615563) (lf 954862082686615563))) (node (node (lf 810742502000967812) (lf 864785692227010604) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1062962225558880396) (lf 8486511196778003169364) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3252619) (lf 1044912088490803208) (lf 3252619) (lf 3252619)) (node (lf 981901273039798283) (lf 111062486171696) (lf 981901273039798283) (lf 981901273039798283))))) (node (node (node (node (lf 1204357) (lf 1008926169741606923) (lf 1044943978355015748) (lf 1204357)) (node (lf 22542605918217) (lf 864791196093382708) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107603027) (lf 1117015860944044118) (lf 6107603027) (lf 6107603027)) (node (lf 3178773) (lf 6125057697579801018376) (lf 3178773) (lf 3178773))) (node (node (lf 112711552868493) (lf 100066027585564) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243495) (lf 1116991671688265780) (lf 4228243495) (lf 4228243495)) (node (lf 14832853149) (lf 1130494775330652172) (lf 14832853149) (lf 14832853149)) (node (lf 3391835) (lf 747674506507845644) (lf 3391835) (lf 3391835))) (node (node (lf 117108525670533) (lf 7084360464600666636328) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228341787) (lf 136351656640612) (lf 4228341787) (lf 4228341787)) (node (lf 9076843046387410583718) (lf 138000118136864) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 1035913683047514123) (lf 7969876227838769135638) (lf 1035913683047514123) (lf 1035913683047514123))) (node (node (lf 6375858207) (lf 8855446054063609479208) (lf 6375858207) (lf 6375858207)) (node (lf 1035941177349128326) (lf 1116998268757917760) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023603) (lf 16845881406) (lf 2023603) (lf 2023603)) (node (lf 131953610252400) (lf 7969849213937586257956) (lf 131953610252400) (lf 131953610252400)))) (node (node (node (lf 1409359877) (lf 9060565092) (lf 1044953874094030918) (lf 1409359877)) (node (lf 128104447385737) (lf 1008905279020417076) (lf 128104447385737) (lf 128104447385737)) (node (lf 121510330671253) (lf 123152416669792) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260709) (lf 8781397851398063046664) (lf 3260709) (lf 3260709))) (node (node (lf 1187979) (lf 981870486714007580) (lf 1187979) (lf 1187979)) (node (lf 132504104607917) (lf 131953610063930) (lf 132504104607917) (lf 132504104607917)) (node (lf 123710025195727) (lf 1130496974890811412) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424615) (lf 7453250294686092181516) (lf 3424615) (lf 3424615))) (node (node (lf 118757323341960) (lf 1008906383364194344) (lf 118757323341960) (lf 118757323341960)) (node (lf 12886466742) (lf 981896874993221690) (lf 12886466742) (lf 12886466742)) (node (lf 1630363545428901930) (lf 1130500274499485732) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 981877087072370728) (lf 1044926383350136858) (lf 981877087072370728) (lf 981877087072370728))) (node (node (lf 11208532131) (lf 8264952087519248678956) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 1080969471202246720) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974935) (lf 1130525565549002822) (lf 974935) (lf 974935)) (node (lf 6711361547) (lf 107763280150566) (lf 6711361547) (lf 6711361547)))) (node (node (node (lf 13221798021) (lf 7822176177757792567324) (lf 13221798021) (lf 13221798021)) (node (lf 94569476931722) (lf 918833285802065972) (lf 94569476931722) (lf 94569476931722)) (node (lf 1777753) (lf 1130485978969063432) (lf 1777753) (lf 1777753)) (node (lf 3178809) (lf 107761266884616) (lf 3178809) (lf 3178809))) (node (node (lf 3288604689) (lf 918820093004709916) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 1035940076695896140) (lf 1482805) (lf 1482805)) (node (lf 123709958095064) (lf 1130496975025029142) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359091) (lf 8781559983183671934988) (lf 3359091) (lf 3359091))) (node (node (lf 120407060603027) (lf 7822284270745919422504) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953567408) (lf 119853881704506) (lf 12953567408) (lf 12953567408)) (node (lf 7449960495) (lf 1130512369261789222) (lf 7449960495) (lf 7449960495)) (node (lf 94567328989228) (lf 11140382752) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 88255274414891845003001860) (lf 1116992774689718316) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1495237412451287052) (lf 1117004865827799116) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007277) (lf 16846274670) (lf 2007277) (lf 2007277)) (node (lf 105560230330379) (lf 122057199960106) (lf 105560230330379) (lf 105560230330379)))) (node (node (node (lf 756683911430455428) (lf 774704904928591900) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 97318390243469) (lf 1008905279020646452) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794139) (lf 16442785800) (lf 1794139) (lf 1794139)) (node (lf 3375437) (lf 1044957168468213768) (lf 3375437) (lf 3375437))) (node (node (lf 14161207443) (lf 1035913683316555804) (lf 14161207443) (lf 14161207443)) (node (lf 855784546461073558) (lf 12214681686) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 61029808136231) (lf 1130494776270176282) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408255) (lf 1071984264596013076) (lf 3408255) (lf 3408255))) (node (node (lf 121506572181645) (lf 8855392010868080934952) (lf 121506572181645) (lf 121506572181645)) (node (lf 6778626117) (lf 918839882871832640) (lf 6778626117) (lf 6778626117)) (node (lf 1085498367919587504) (lf 138004279935018) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 1008905281637974068) (lf 1900576) (lf 1008905281637974068) (lf 1008905281637974068))) (node (node (lf 88859811084653856798556166) (lf 8855301941074556616748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 116555346903124) (lf 1695823) (lf 1695823)) (node (lf 3482023) (lf 7305586267904576503816) (lf 3482023) (lf 3482023)) (node (lf 1035944471588290644) (lf 1044957171152568368) (lf 1035944471588290644) (lf 1035944471588290644)))))) (node (node (node (node (node (lf 286725) (lf 119855827861590) (lf 108864402407486) (lf 286725)) (node (lf 127004935774371) (lf 1080958476085805100) (lf 127004935774371) (lf 127004935774371)) (node (lf 7449731143) (lf 1117009263874359380) (lf 7449731143) (lf 7449731143)) (node (lf 3260681) (lf 6051225685288554807304) (lf 3260681) (lf 3260681))) (node (node (lf 1155211) (lf 7084360458003596869660) (lf 1155211) (lf 1155211)) (node (lf 1062946280693907620) (lf 1116991671688151092) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1558295504352788506) (lf 134705744773128) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375445) (lf 7453160222693544607756) (lf 3375445) (lf 3375445))) (node (node (lf 46732801187861) (lf 774711498777133096) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 1035947773277290586) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 131407277777095) (lf 1130511268944838682) (lf 131407277777095) (lf 131407277777095)) (node (lf 123154362793995) (lf 855766396733489174) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 120956816359564) (lf 1035920280117755944) (lf 120956816359564) (lf 120956816359564)) (node (lf 117111747289221) (lf 954868680830386240) (lf 117111747289221) (lf 117111747289221)) (node (lf 974931) (lf 16443113520) (lf 974931) (lf 974931)) (node (lf 1080962874132037643) (lf 6494001601647080685604) (lf 1080962874132037643) (lf 1080962874132037643)))) (node (node (node (lf 1335431) (lf 119856096428122) (lf 15570862148) (lf 1335431)) (node (lf 26940786647049) (lf 1008906384169500724) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295916691) (lf 136347495776342) (lf 14295916691) (lf 14295916691)) (node (lf 3277079) (lf 90169080578056) (lf 3277079) (lf 3277079))) (node (node (lf 6346382602072256233604) (lf 981884784794615836) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62125695672361) (lf 1116991671688314932) (lf 62125695672361) (lf 62125695672361)) (node (lf 14832803997) (lf 1130514566540247052) (lf 14832803997) (lf 14832803997)) (node (lf 3408225) (lf 6125057699778824273932) (lf 3408225) (lf 3408225))) (node (node (lf 1252047977422446598) (lf 8264952085320225423400) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 483357) (lf 136351656640618) (lf 483357) (lf 483357)) (node (lf 136904835915945) (lf 138001997414432) (lf 136904835915945) (lf 136904835915945)) (node (lf 774711497837576199) (lf 15570485270) (lf 774711497837576199) (lf 774711497837576199))) (node (node (lf 14966579351) (lf 1035920280386322472) (lf 14966579351) (lf 14966579351)) (node (lf 4765294601) (lf 8855419045659984740416) (lf 4765294601) (lf 4765294601)) (node (lf 1859763) (lf 1103492972534120516) (lf 1859763) (lf 1859763)) (node (lf 112155286781959) (lf 15570599972) (lf 112155286781959) (lf 112155286781959)))) (node (node (node (lf 4630618117) (lf 126450951569419) (lf 130855440597066) (lf 4630618117)) (node (lf 1044931881915957384) (lf 1116991671687921716) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 9003002018649834291348) (lf 1080987063388291168) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260711) (lf 1044928581165465608) (lf 3260711) (lf 3260711))) (node (node (lf 1695883) (lf 1080949679992553500) (lf 1695883) (lf 1695883)) (node (lf 864788446778294416) (lf 981890284097585216) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1008928926708908190) (lf 1130514567077117972) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457387) (lf 1044931879968833548) (lf 3457387) (lf 3457387))) (node (node (lf 1269787) (lf 1116992774421282856) (lf 1269787) (lf 1269787)) (node (lf 532543) (lf 116554944118842) (lf 532543) (lf 532543)) (node (lf 131957301805228) (lf 16443015204) (lf 131957301805228) (lf 131957301805228)) (node (lf 810742494416699403) (lf 7969849208440028119066) (lf 810742494416699403) (lf 810742494416699403))) (node (node (lf 12013854883) (lf 9150395803058917769260) (lf 12013854883) (lf 12013854883)) (node (lf 120410416455883) (lf 9150539935839179931724) (lf 120410416455883) (lf 120410416455883)) (node (lf 136356019617974) (lf 16845979722) (lf 136356019617974) (lf 136356019617974)) (node (lf 9329000506) (lf 122056931524646) (lf 9329000506) (lf 9329000506)))) (node (node (node (lf 319495) (lf 756690506419077148) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 918833287144243252) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526963769431) (lf 1130493675550572552) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277119) (lf 1044943974328483848) (lf 3277119) (lf 3277119))) (node (node (lf 1204243) (lf 8855392004271011168284) (lf 1204243) (lf 1204243)) (node (lf 3557072917) (lf 981901279213862996) (lf 3557072917) (lf 3557072917)) (node (lf 6913040483) (lf 1130512368188047382) (lf 6913040483) (lf 6913040483)) (node (lf 3375481) (lf 1044957168736649228) (lf 3375481) (lf 3375481))) (node (node (lf 981871590588432522) (lf 8486367057400671240232) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13356277955) (lf 1080987063388209210) (lf 13356277955) (lf 13356277955)) (node (lf 16108085454) (lf 134705745018918) (lf 16108085454) (lf 16108085454)) (node (lf 98959939239947) (lf 127555160375328) (lf 98959939239947) (lf 98959939239947))) (node (node (lf 99517413531813) (lf 1008900880973905964) (lf 99517413531813) (lf 99517413531813)) (node (lf 130305886871749) (lf 116555346788436) (lf 130305886871749) (lf 130305886871749)) (node (lf 210014640652382) (lf 134706148212846) (lf 210014640652382) (lf 210014640652382)) (node (lf 112156897542155) (lf 1071984266072408106) (lf 112156897542155) (lf 112156897542155))))) (node (node (node (node (lf 286731) (lf 123154631229526) (lf 122058542137406) (lf 286731)) (node (lf 1035920284480454790) (lf 1008900881242652716) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 16040714443) (lf 119853881704534) (lf 16040714443) (lf 16040714443)) (node (lf 3244301) (lf 7969687068957837836296) (lf 3244301) (lf 3244301))) (node (node (lf 1155085) (lf 8043591149838238384156) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 8486511179185817124916) (lf 3288719403) (lf 3288719403)) (node (lf 9224371956933029675162) (lf 1130484879725854732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490133) (lf 6272586616372495335436) (lf 3490133) (lf 3490133))) (node (node (lf 14295408787) (lf 8264916056523206393896) (lf 14295408787) (lf 14295408787)) (node (lf 8120705065) (lf 123157516943456) (lf 8120705065) (lf 8120705065)) (node (lf 127008828350631) (lf 1130522264061280282) (lf 127008828350631) (lf 127008828350631)) (node (lf 85765799510027) (lf 91269531746326) (lf 85765799510027) (lf 85765799510027))) (node (node (lf 4228128799) (lf 8265123222106065813544) (lf 4228128799) (lf 4228128799)) (node (lf 116561454579844) (lf 9150539929242110165056) (lf 116561454579844) (lf 116561454579844)) (node (lf 2056437) (lf 134705745100848) (lf 2056437) (lf 2056437)) (node (lf 12214919226) (lf 8191102056431446442020) (lf 12214919226) (lf 12214919226)))) (node (node (node (lf 1597579) (lf 1035951068658057312) (lf 111063962566726) (lf 1597579)) (node (lf 92919941079177) (lf 1080963978207559732) (lf 92919941079177) (lf 92919941079177)) (node (lf 46734814781461) (lf 8855446081551400173658) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244315) (lf 8781388844198808289288) (lf 3244315) (lf 3244315))) (node (node (lf 253969) (lf 100066027978780) (lf 253969) (lf 253969)) (node (lf 91882494582086001678942224) (lf 116560447045690) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332690034775) (lf 1130525561656688652) (lf 53332690034775) (lf 53332690034775)) (node (lf 3514795) (lf 1044925282898968588) (lf 3514795) (lf 3514795))) (node (node (lf 12282224791) (lf 8855247895680004816936) (lf 12282224791) (lf 12282224791)) (node (lf 434221) (lf 981890277923356730) (lf 434221) (lf 434221)) (node (lf 131957033582760) (lf 134704670638112) (lf 131957033582760) (lf 131957033582760)) (node (lf 100066832744459) (lf 747682203089240090) (lf 100066832744459) (lf 100066832744459))) (node (node (lf 10625612834976808796176) (lf 819754099771080748) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1477229060987322376) (lf 1008911876761583680) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 2007253) (lf 1130525565414785092) (lf 2007253) (lf 2007253)) (node (lf 9060401210) (lf 1071984265669754916) (lf 9060401210) (lf 9060401210)))) (node (node (node (lf 11074084997) (lf 131948912394251) (lf 15571026008) (lf 11074084997)) (node (lf 58826892337187) (lf 8265006135112823734324) (lf 58826892337187) (lf 58826892337187)) (node (lf 52232641470535) (lf 1117019159479009382) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244331) (lf 8191147077034557440008) (lf 3244331) (lf 3244331))) (node (node (lf 927828394321723526) (lf 8043645193033766928412) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 1466419) (lf 105565330948160) (lf 1466419) (lf 1466419)) (node (lf 53332690018337) (lf 1130525562193559572) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309935) (lf 107761535320076) (lf 3309935) (lf 3309935))) (node (node (lf 50031738740763) (lf 1008898681950650408) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356162593) (lf 123151745466426) (lf 35738356162593) (lf 35738356162593)) (node (lf 62129856929871) (lf 134705745002532) (lf 62129856929871) (lf 62129856929871)) (node (lf 864785690750451719) (lf 111061009776666) (lf 864785690750451719) (lf 864785690750451719))) (node (node (lf 8338730055520019054755) (lf 100067101556780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927853687049044106) (lf 112157300277324) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136905708437736) (lf 16443441240) (lf 136905708437736) (lf 136905708437736)) (node (lf 918839882200645643) (lf 1044957170481479718) (lf 918839882200645643) (lf 918839882200645643)))) (node (node (node (lf 1368199) (lf 7084324429206577840156) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 8265096207105371308084) (lf 24741897609229) (lf 24741897609229)) (node (lf 8120901717) (lf 1130500272620437512) (lf 8120901717) (lf 8120901717)) (node (lf 3408201) (lf 118756383326216) (lf 3408201) (lf 3408201))) (node (node (lf 5570256915) (lf 8486484144393913319452) (lf 5570256915) (lf 5570256915)) (node (lf 1098977826827436180) (lf 116560447225940) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15504007331) (lf 1130525562327777302) (lf 15504007331) (lf 15504007331)) (node (lf 3473785) (lf 855765297221861396) (lf 3473785) (lf 3473785))) (node (node (lf 2214830107) (lf 918826689671823400) (lf 2214830107) (lf 2214830107)) (node (lf 13624729795) (lf 136347495727162) (lf 13624729795) (lf 13624729795)) (node (lf 24696987758) (lf 1130507971483648042) (lf 24696987758) (lf 24696987758)) (node (lf 864790093830291508) (lf 999903577189629984) (lf 864790093830291508) (lf 864790093830291508))) (node (node (lf 810742502202319010) (lf 1080958476085575724) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 130305886822541) (lf 981901273710936148) (lf 130305886822541) (lf 130305886822541)) (node (lf 3195139) (lf 6124949611188743929864) (lf 3195139) (lf 3195139)) (node (lf 116557292945492) (lf 7969876242132420296752) (lf 116557292945492) (lf 116557292945492))))) (node (node (node (node (lf 77978150488493595035746308) (lf 131950455947350) (lf 1044953873557159998) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1035922479409578028) (lf 1384489) (lf 1384489)) (node (lf 1071978770998051014) (lf 1035951066443415638) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3244303) (lf 9127067656) (lf 3244303) (lf 3244303))) (node (node (lf 81000834017446539126980612) (lf 810733701947621404) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 1035926877187637300) (lf 3154468903) (lf 3154468903)) (node (lf 15101305051) (lf 134699569905676) (lf 15101305051) (lf 15101305051)) (node (lf 3473751) (lf 8191048000041778364428) (lf 3473751) (lf 3473751))) (node (node (lf 12147925125) (lf 9150359772062875484200) (lf 12147925125) (lf 12147925125)) (node (lf 171531867521064) (lf 1117015865104990304) (lf 171531867521064) (lf 171531867521064)) (node (lf 9076870068535266394310) (lf 134701180551200) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 85770967367708) (lf 7231979443291280621590) (lf 85770967367708) (lf 85770967367708))) (node (node (lf 6375596059) (lf 1008898682219397160) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 1035933474257289280) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056439) (lf 1130512370872401982) (lf 2056439) (lf 2056439)) (node (lf 123157517230176) (lf 7231916400593078714404) (lf 123157517230176) (lf 123157517230176)))) (node (node (node (lf 7158066364012550996100) (lf 1117015861950873696) (lf 122059079008326) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 954862082686664756) (lf 128104447402121) (lf 128104447402121)) (node (lf 1531270608053633044) (lf 8855473103149164445786) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3277089) (lf 91268592222216) (lf 3277089) (lf 3277089))) (node (node (lf 385035) (lf 918820090991296540) (lf 385035) (lf 385035)) (node (lf 97318390276241) (lf 12214632506) (lf 97318390276241) (lf 97318390276241)) (node (lf 6510338079) (lf 137998641659924) (lf 6510338079) (lf 6510338079)) (node (lf 3457381) (lf 7969741114352389636108) (lf 3457381) (lf 3457381))) (node (node (lf 14563860617) (lf 954863187835650088) (lf 14563860617) (lf 14563860617)) (node (lf 4362592315) (lf 105560230330426) (lf 4362592315) (lf 4362592315)) (node (lf 61030076604459) (lf 138004682096672) (lf 61030076604459) (lf 61030076604459)) (node (lf 92368037134376) (lf 6272640667264605274138) (lf 92368037134376) (lf 92368037134376))) (node (node (lf 2617548835) (lf 7822230229749414133804) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 1035933474525855808) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147495) (lf 16443293766) (lf 8121147495) (lf 8121147495)) (node (lf 119856096297018) (lf 7231979452087373643814) (lf 119856096297018) (lf 119856096297018)))) (node (node (node (lf 13221601413) (lf 756690503197851676) (lf 15973810286) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 8855301945472603127860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 103367511432038939215151126) (lf 1130480481410842632) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244337) (lf 104462731952136) (lf 3244337) (lf 3244337))) (node (node (lf 3288473613) (lf 8855301932278463594524) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 112162400550988) (lf 12148170899) (lf 12148170899)) (node (lf 193520556769312) (lf 137998775877654) (lf 193520556769312) (lf 193520556769312)) (node (lf 3457393) (lf 1044943974596919308) (lf 3457393) (lf 3457393))) (node (node (lf 85232590957989897477251082) (lf 1080956277062320168) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953567408) (lf 136347495612474) (lf 12953567408) (lf 12953567408)) (node (lf 7449960551) (lf 1130500274633703462) (lf 7449960551) (lf 7449960551)) (node (lf 94564711235595) (lf 747687700647411744) (lf 94564711235595) (lf 94564711235595))) (node (node (lf 55528894308389) (lf 1035927981396901932) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679437) (lf 1008918473831350348) (lf 1679437) (lf 1679437)) (node (lf 2056411) (lf 2007272) (lf 2056411) (lf 2056411)) (node (lf 1008911876090232843) (lf 7969849217236121141290) (lf 1008911876090232843) (lf 1008911876090232843)))) (node (node (node (lf 9731907717) (lf 8264916049926136627228) (lf 9731907717) (lf 9731907717)) (node (lf 97318390292621) (lf 8855392017465150701620) (lf 97318390292621) (lf 97318390292621)) (node (lf 16711885013) (lf 1103490769484300296) (lf 16711885013) (lf 16711885013)) (node (lf 3162443) (lf 8191327221019652587528) (lf 3162443) (lf 3162443))) (node (node (lf 14161191059) (lf 1035913683048103964) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 123157516910678) (lf 100617327796375) (lf 100617327796375)) (node (lf 1603336999258325028) (lf 134700509429786) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3416479) (lf 107762072190996) (lf 3416479) (lf 3416479))) (node (node (lf 86322065875085) (lf 8265096200508301541416) (lf 86322065875085) (lf 86322065875085)) (node (lf 8338874188302428700867) (lf 136347495776314) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132507192074417) (lf 16443064362) (lf 132507192074417) (lf 132507192074417)) (node (lf 98965106901044) (lf 999907975236206624) (lf 98965106901044) (lf 98965106901044))) (node (node (lf 810742502202318980) (lf 8043645201829859950636) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1062970472097464460) (lf 1008922871877861460) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 3260675) (lf 5682272789415183171592) (lf 3260675) (lf 3260675)) (node (lf 1008922873824018516) (lf 1044946176036126768) (lf 1008922873824018516) (lf 1008922873824018516))))) (node (node (node (node (lf 1335429) (lf 1008926172627337306) (lf 111063828348996) (lf 1335429)) (node (lf 3288670247) (lf 918834391621926964) (lf 3288670247) (lf 3288670247)) (node (lf 6107619411) (lf 7114358870) (lf 6107619411) (lf 6107619411)) (node (lf 3195157) (lf 6272631650169745866760) (lf 3195157) (lf 3195157))) (node (node (lf 95118293049477) (lf 864791194482769948) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 1035926877456089140) (lf 7449468967) (lf 7449468967)) (node (lf 15101305045) (lf 1130496974353940492) (lf 15101305045) (lf 15101305045)) (node (lf 3440987) (lf 765688905285763084) (lf 3440987) (lf 3440987))) (node (node (lf 7822230220957683957892) (lf 7527082322370501181480) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638576050203) (lf 126456051875942) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076870068535266164902) (lf 134701985955872) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 85771235967004) (lf 8191237156723686408214) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 10671579287) (lf 9150593959243499175976) (lf 10671579287) (lf 10671579287)) (node (lf 126457193447558) (lf 8265123235300205346880) (lf 126457193447558) (lf 126457193447558)) (node (lf 2056419) (lf 1103500668712976446) (lf 2056419) (lf 2056419)) (node (lf 136351656763512) (lf 7305793448880598712356) (lf 136351656763512) (lf 136351656763512)))) (node (node (node (lf 2483101701) (lf 131950455947364) (lf 8781650087062056714310) (lf 2483101701)) (node (lf 128104984289417) (lf 98962757861428) (lf 128104984289417) (lf 128104984289417)) (node (lf 9003002018649834406084) (lf 1080987063388242016) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3309861) (lf 7231889363602151653384) (lf 3309861) (lf 3309861))) (node (node (lf 1187975) (lf 1008892084880883740) (lf 1187975) (lf 1187975)) (node (lf 132503030833297) (lf 136351656640570) (lf 132503030833297) (lf 132503030833297)) (node (lf 123710025195679) (lf 1130500273425743892) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457383) (lf 93467883945996) (lf 3457383) (lf 3457383))) (node (node (lf 14496743572) (lf 100066833236008) (lf 14496743572) (lf 14496743572)) (node (lf 12886466718) (lf 112157300195386) (lf 12886466718) (lf 12886466718)) (node (lf 1630361895557480490) (lf 1130507971080994852) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 1008898684568207400) (lf 93468823470106) (lf 1008898684568207400) (lf 1008898684568207400))) (node (node (lf 11476967587) (lf 810742497637990444) (lf 11476967587) (lf 11476967587)) (node (lf 99740291179273090748661770) (lf 1116998268758081600) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986798679) (lf 134705745281094) (lf 7986798679) (lf 7986798679)) (node (lf 9328951354) (lf 7969876236634862157862) (lf 9328951354) (lf 9328951354)))) (node (node (node (lf 7231862348606289805445) (lf 756690505076899868) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11544125578) (lf 8043699249423435006004) (lf 11544125578) (lf 11544125578)) (node (lf 53332287348821) (lf 1130488177992351752) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211577) (lf 1044942874816839688) (lf 3211577) (lf 3211577))) (node (node (lf 9731940489) (lf 9150503880653881835548) (lf 9731940489) (lf 9731940489)) (node (lf 3557187621) (lf 112162400714828) (lf 3557187621) (lf 3557187621)) (node (lf 15101313244) (lf 1130500273559961622) (lf 15101313244) (lf 15101313244)) (node (lf 3391859) (lf 118756651761676) (lf 3391859) (lf 3391859))) (node (node (lf 711654513434574986) (lf 864783493203755048) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1581232) (lf 1080983764853276730) (lf 1581232) (lf 1581232)) (node (lf 7449927759) (lf 1130514568285077542) (lf 7449927759) (lf 7449927759)) (node (lf 1116987274648551468) (lf 972868784883023904) (lf 1116987274648551468) (lf 1116987274648551468))) (node (node (lf 88255274414894044227608580) (lf 864785690750566444) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 182524098199564) (lf 1117004865827848268) (lf 182524098199564) (lf 182524098199564)) (node (lf 2007261) (lf 134705745428568) (lf 2007261) (lf 2007261)) (node (lf 1080969471201902603) (lf 15570649130) (lf 1080969471201902603) (lf 1080969471201902603)))) (node (node (node (lf 106507) (lf 8855211860285916020764) (lf 106507) (lf 106507)) (node (lf 130304007577765) (lf 98962758090804) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232909840411) (lf 16845438984) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391821) (lf 1071984263790706696) (lf 3391821) (lf 3391821))) (node (node (lf 12013756563) (lf 8855473069064303984668) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220161190) (lf 131953610063958) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 13208400242012121219142) (lf 1130496975293464602) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3441023) (lf 693636808134836246) (lf 3441023) (lf 3441023))) (node (node (lf 86321998758028) (lf 9150539916047970631720) (lf 86321998758028) (lf 86321998758028)) (node (lf 6778691653) (lf 918839883811356736) (lf 6778691653) (lf 6778691653)) (node (lf 132507124990128) (lf 1130534359763107882) (lf 132507124990128) (lf 132507124990128)) (node (lf 98962757812235) (lf 127557845057568) (lf 98962757812235) (lf 98962757812235))) (node (node (lf 10847144904496058220550) (lf 9150449846254446313516) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302214727) (lf 1080980466318475348) (lf 5302214727) (lf 5302214727)) (node (lf 3514795) (lf 82472499068936) (lf 3514795) (lf 3514795)) (node (lf 1035944469373550603) (lf 1071984266475061296) (lf 1035944469373550603) (lf 1035944469373550603)))))) (node (node (node (node (node (lf 286727) (lf 119852807929867) (lf 7969885257028256448574) (lf 286727)) (node (lf 127005875314855) (lf 1116987273641639980) (lf 127005875314855) (lf 127005875314855)) (node (lf 7449862223) (lf 1008926169741606998) (lf 7449862223) (lf 7449862223)) (node (lf 3293449) (lf 6125012661583527231496) (lf 3293449) (lf 3293449))) (node (node (lf 1269899) (lf 7527082315773431414812) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907596) (lf 8265123228703135580212) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12765570287405265141786) (lf 138004279656456) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3391829) (lf 82472767504396) (lf 3391829) (lf 3391829))) (node (node (lf 10182836931262867980292) (lf 7084324435803647606824) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362510377) (lf 119858982109274) (lf 4362510377) (lf 4362510377)) (node (lf 131407277777063) (lf 1130512368456482842) (lf 131407277777063) (lf 131407277777063)) (node (lf 756690508365234204) (lf 891795194289324054) (lf 756690508365234204) (lf 756690508365234204))) (node (node (lf 1302559) (lf 92366090977320) (lf 1302559) (lf 1302559)) (node (lf 116561924366530) (lf 8486457142587358347328) (lf 116561924366530) (lf 116561924366530)) (node (lf 811091) (lf 16845766704) (lf 811091) (lf 811091)) (node (lf 1116991672695062580) (lf 7453232293481722200100) (lf 1116991672695062580) (lf 1116991672695062580)))) (node (node (node (lf 1597575) (lf 1117012562409111563) (lf 8191327254005001420868) (lf 1597575)) (node (lf 2751766537) (lf 100067638542388) (lf 2751766537) (lf 2751766537)) (node (lf 14698569923) (lf 1008926170010091610) (lf 14698569923) (lf 14698569923)) (node (lf 3293463) (lf 7969732104954111623176) (lf 3293463) (lf 3293463))) (node (node (lf 7526974222789667537028) (lf 1008906382558887964) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446957) (lf 9150666023434607001652) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832738461) (lf 16442818572) (lf 14832738461) (lf 14832738461)) (node (lf 3440993) (lf 6272631652368769122316) (lf 3440993) (lf 3440993))) (node (node (lf 10256777031044682629126) (lf 810740298614734888) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 532533) (lf 1117024661198012528) (lf 532533) (lf 532533)) (node (lf 136905372803241) (lf 138002265882656) (lf 136905372803241) (lf 136905372803241)) (node (lf 774711497837576203) (lf 130851950936086) (lf 774711497837576203) (lf 774711497837576203))) (node (node (lf 14966841503) (lf 8855473075661373751336) (lf 14966841503) (lf 14966841503)) (node (lf 5973270537) (lf 9150566950839874437184) (lf 5973270537) (lf 5973270537)) (node (lf 1728691) (lf 16443277380) (lf 1728691) (lf 1728691)) (node (lf 112155286781963) (lf 130852890460196) (lf 112155286781963) (lf 112155286781963)))) (node (node (node (lf 2483200005) (lf 1080990361923141643) (lf 1044957172897398858) (lf 2483200005)) (node (lf 1044931881915941000) (lf 7527136372163099492404) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 52232775721031) (lf 1117015860944126048) (lf 52232775721031) (lf 52232775721031)) (node (lf 3309863) (lf 8781415865796572561416) (lf 3309863) (lf 3309863))) (node (node (lf 1302663) (lf 1116978477548388380) (lf 1302663) (lf 1302663)) (node (lf 1080961228892078224) (lf 1008911881861857344) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 123160269275294) (lf 16442884116) (lf 123160269275294) (lf 123160269275294)) (node (lf 3506539) (lf 7231979437793722482700) (lf 3506539) (lf 3506539))) (node (node (lf 32437539397651) (lf 864783491727310888) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362592289) (lf 1080980466318344250) (lf 4362592289) (lf 4362592289)) (node (lf 1957999) (lf 16845668388) (lf 1957999) (lf 1957999)) (node (lf 810742500255236140) (lf 107762474844186) (lf 810742500255236140) (lf 810742500255236140))) (node (node (lf 15235080355) (lf 100067101327404) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 981896874993303628) (lf 120410282221763) (lf 120410282221763)) (node (lf 2039929) (lf 1130525565817438282) (lf 2039929) (lf 2039929)) (node (lf 131948912001035) (lf 15570616358) (lf 131948912001035) (lf 131948912001035)))) (node (node (node (lf 581639) (lf 6641602571436743295004) (lf 581639) (lf 581639)) (node (lf 3288703019) (lf 8855355988668131672116) (lf 3288703019) (lf 3288703019)) (node (lf 8120901719) (lf 1103473177297993736) (lf 8120901719) (lf 8120901719)) (node (lf 3211591) (lf 111059801817096) (lf 3211591) (lf 3211591))) (node (node (lf 1543675923) (lf 1008892084881113116) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 1008922876978135124) (lf 99517816152213) (lf 99517816152213)) (node (lf 7181475939) (lf 1130514567211335702) (lf 7181475939) (lf 7181475939)) (node (lf 3408249) (lf 1071984264059142156) (lf 3408249) (lf 3408249))) (node (node (lf 1286173) (lf 864783494545932328) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 1117015860944044090) (lf 13624713411) (lf 13624713411)) (node (lf 131957436235982) (lf 138004279902246) (lf 131957436235982) (lf 131957436235982)) (node (lf 98965375107124) (lf 882809985133166624) (lf 98965375107124) (lf 98965375107124))) (node (node (lf 95119098552453) (lf 94564711350316) (lf 95119098552453) (lf 95119098552453)) (node (lf 112713566560397) (lf 1080980466318360660) (lf 112713566560397) (lf 112713566560397)) (node (lf 210014640652350) (lf 138004683096174) (lf 210014640652350) (lf 210014640652350)) (node (lf 1035940071326973963) (lf 7969849220534656024624) (lf 1035940071326973963) (lf 1035940071326973963))))) (node (node (node (node (lf 286739) (lf 9060515926) (lf 15570812990) (lf 286739)) (node (lf 8486322021408760414342) (lf 8486511174787770613804) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14966972615) (lf 1080983764853276758) (lf 14966972615) (lf 14966972615)) (node (lf 3260685) (lf 8191047997842755108872) (lf 3260685) (lf 3260685))) (node (node (lf 42334217805837) (lf 8264952078723155656732) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 1008905279691817012) (lf 3288719399) (lf 3288719399)) (node (lf 9224371956933029609626) (lf 1130485979237498892) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359063) (lf 7010456379322219577356) (lf 3359063) (lf 3359063))) (node (node (lf 10537312389) (lf 774711501595705384) (lf 10537312389) (lf 10537312389)) (node (lf 171528109326376) (lf 1035951071812173920) (lf 171528109326376) (lf 171528109326376)) (node (lf 135805726941383) (lf 1130525562596212762) (lf 135805726941383) (lf 135805726941383)) (node (lf 85771235573788) (lf 7305676347593705472022) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 6375612447) (lf 981877084455125032) (lf 6375612447) (lf 6375612447)) (node (lf 116561924366468) (lf 981890277923536960) (lf 116561924366468) (lf 116561924366468)) (node (lf 2007267) (lf 138004279984176) (lf 2007267) (lf 2007267)) (node (lf 105565331185728) (lf 1044926384021225508) (lf 105565331185728) (lf 105565331185728)))) (node (node (node (lf 1335443) (lf 1035951066443415563) (lf 8191264204709729747014) (lf 1335443)) (node (lf 128104447402149) (lf 1116992775226589236) (lf 128104447402149) (lf 128104447402149)) (node (lf 1531272257522516036) (lf 9150593986731289870426) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3178785) (lf 6272640657369000624136) (lf 3178785) (lf 3178785))) (node (node (lf 385041) (lf 1080963976596946972) (lf 385041) (lf 385041)) (node (lf 91882494649641645491191824) (lf 12214517818) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6510338139) (lf 1130534357749841932) (lf 6510338139) (lf 6510338139)) (node (lf 3375461) (lf 6272640659568023879692) (lf 3375461) (lf 3375461))) (node (node (lf 819742003734659206) (lf 9150395800859894513704) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 434205) (lf 1008911876090232890) (lf 434205) (lf 434205)) (node (lf 136355080093864) (lf 138003608223776) (lf 136355080093864) (lf 136355080093864)) (node (lf 864783496760524840) (lf 855768595756744730) (lf 864783496760524840) (lf 864783496760524840))) (node (node (lf 10625756950164884652048) (lf 810742494819418156) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 180325813092360) (lf 9150593972437638709312) (lf 180325813092360) (lf 180325813092360)) (node (lf 2007221) (lf 134705745264708) (lf 2007221) (lf 2007221)) (node (lf 5771837451) (lf 1044928583178731558) (lf 5771837451) (lf 5771837451)))) (node (node (node (lf 13221568645) (lf 6346436651858344083484) (lf 130856380121176) (lf 13221568645)) (node (lf 58827831877675) (lf 864790091213045812) (lf 58827831877675) (lf 58827831877675)) (node (lf 52232641470487) (lf 9150666050922397696102) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260715) (lf 1044931879700398088) (lf 3260715) (lf 3260715))) (node (node (lf 1187857) (lf 8265006121918684200988) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 1080969475899916352) (lf 3959857203) (lf 3959857203)) (node (lf 193520556818520) (lf 1130534358286712852) (lf 193520556818520) (lf 193520556818520)) (node (lf 3375473) (lf 1044942875085275148) (lf 3375473) (lf 3375473))) (node (node (lf 50031738707987) (lf 92365688094760) (lf 50031738707987) (lf 50031738707987)) (node (lf 532529) (lf 6711590970) (lf 532529) (lf 532529)) (node (lf 62129856929839) (lf 138004279885860) (lf 62129856929839) (lf 62129856929839)) (node (lf 864785690750451723) (lf 15570518042) (lf 864785690750451723) (lf 864785690750451723))) (node (node (lf 1351717) (lf 981884785868357676) (lf 1351717) (lf 1351717)) (node (lf 981897982156300426) (lf 1117004865827684428) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 136905708437720) (lf 16846094424) (lf 136905708437720) (lf 136905708437720)) (node (lf 105562176667712) (lf 1071984265803972646) (lf 105562176667712) (lf 105562176667712)))) (node (node (node (lf 1630343) (lf 7527046286976412385308) (lf 1630343) (lf 1630343)) (node (lf 3288703013) (lf 954862083760619572) (lf 3288703013) (lf 3288703013)) (node (lf 8120967257) (lf 1103486371437723656) (lf 8120967257) (lf 8120967257)) (node (lf 3424585) (lf 122054918258696) (lf 3424585) (lf 3424585))) (node (node (lf 10134659219) (lf 981870487788011548) (lf 10134659219) (lf 10134659219)) (node (lf 134152566636692) (lf 1080980471016194132) (lf 134152566636692) (lf 134152566636692)) (node (lf 55531981545509) (lf 134705744887830) (lf 55531981545509) (lf 55531981545509)) (node (lf 3506553) (lf 9932374036) (lf 3506553) (lf 3506553))) (node (node (lf 15944730714125) (lf 9150503887250951602216) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 126450951569466) (lf 14161600707) (lf 14161600707)) (node (lf 202317723713584) (lf 1130511270018580522) (lf 202317723713584) (lf 202317723713584)) (node (lf 918833285130780683) (lf 13153894432) (lf 918833285130780683) (lf 918833285130780683))) (node (node (lf 774711505958748292) (lf 1116987273641410604) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1062970472097464516) (lf 8855419056655101018196) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 3219847) (lf 76974940848136) (lf 3219847) (lf 3219847)) (node (lf 116554004594699) (lf 1044942877501194288) (lf 116554004594699) (lf 116554004594699))))) (node (node (node (node (lf 1106053) (lf 136348502523990) (lf 8781650082664010203198) (lf 1106053)) (node (lf 26940786663461) (lf 1080958476085968940) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728595) (lf 123152416637014) (lf 1728595) (lf 1728595)) (node (lf 3260687) (lf 972852292208558088) (lf 3260687) (lf 3260687))) (node (node (lf 95118293082253) (lf 8855247889082935050268) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243499) (lf 98963160858676) (lf 4228243499) (lf 4228243499)) (node (lf 14832853205) (lf 137998104789004) (lf 14832853205) (lf 14832853205)) (node (lf 3490135) (lf 8781343810401557757964) (lf 3490135) (lf 3490135))) (node (node (lf 14295408773) (lf 819754099502645288) (lf 14295408773) (lf 14295408773)) (node (lf 1405189058732654632) (lf 126456051843172) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 9076870068535266394278) (lf 137999715434528) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 981870490002604060) (lf 7969849206241004863510) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 4228112407) (lf 8486511172588747358248) (lf 4228112407) (lf 4228112407)) (node (lf 127007486173379) (lf 105560230510656) (lf 127007486173379) (lf 127007486173379)) (node (lf 2023651) (lf 1130514569895690302) (lf 2023651) (lf 2023651)) (node (lf 126456052113510) (lf 8191147092427720228900) (lf 126456052113510) (lf 126456052113510)))) (node (node (node (lf 1089541) (lf 1117015860944044043) (lf 15570878534) (lf 1089541)) (node (lf 97318121808009) (lf 98961818337332) (lf 97318121808009) (lf 97318121808009)) (node (lf 1531272257522401300) (lf 1080983764853407834) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3178789) (lf 7969741112153366380552) (lf 3178789) (lf 3178789))) (node (node (lf 647215) (lf 954848888547131420) (lf 647215) (lf 647215)) (node (lf 132503030833321) (lf 126456051843130) (lf 132503030833321) (lf 132503030833321)) (node (lf 6376087639) (lf 1130493676355878932) (lf 6376087639) (lf 6376087639)) (node (lf 3506533) (lf 7010528436916257636364) (lf 3506533) (lf 3506533))) (node (node (lf 14563844233) (lf 100066833121320) (lf 14563844233) (lf 14563844233)) (node (lf 11732417495893935505438) (lf 1080969471201902650) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 58830516477995) (lf 1130494776941264932) (lf 58830516477995) (lf 58830516477995)) (node (lf 92364748423179) (lf 91269800181786) (lf 92364748423179) (lf 92364748423179))) (node (node (lf 2885984291) (lf 810742496698466348) (lf 2885984291) (lf 2885984291)) (node (lf 58829979639883) (lf 8855473088855513284672) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121147479) (lf 16845946950) (lf 8121147479) (lf 8121147479)) (node (lf 123154362794042) (lf 7969849215037097885734) (lf 123154362794042) (lf 123154362794042)))) (node (node (node (lf 11074183301) (lf 7084306414808068325404) (lf 1044957173836922968) (lf 11074183301)) (node (lf 90068884532267570048622602) (lf 9150449850652492824628) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 103367511405016791359471638) (lf 1103463281693196296) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260721) (lf 7969849198544423469064) (lf 3260721) (lf 3260721))) (node (node (lf 2214731785) (lf 9150449837458353291292) (lf 2214731785) (lf 2214731785)) (node (lf 12282388643) (lf 1008918478931624012) (lf 12282388643) (lf 12282388643)) (node (lf 123710025212121) (lf 1130493676490096662) (lf 123710025212121) (lf 123710025212121)) (node (lf 3482023) (lf 111060070252556) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957989897410068490) (lf 1116985074618155048) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953567408) (lf 1008926169741606970) (lf 12953567408) (lf 12953567408)) (node (lf 61030076833871) (lf 1130507971215212582) (lf 61030076833871) (lf 61030076833871)) (node (lf 1035922479140667403) (lf 11006148640) (lf 1035922479140667403) (lf 1035922479140667403))) (node (node (lf 55528894341157) (lf 100067101720620) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 112157300392012) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056429) (lf 2056424) (lf 2056429) (lf 2056429)) (node (lf 105562445217856) (lf 8781505956480817807402) (lf 105562445217856) (lf 105562445217856)))) (node (node (node (lf 11342520453) (lf 774704904525938716) (lf 11342520453) (lf 11342520453)) (node (lf 130304007577771) (lf 9150539922645040398388) (lf 130304007577771) (lf 130304007577771)) (node (lf 16711950553) (lf 1130512367248523272) (lf 16711950553) (lf 16711950553)) (node (lf 3195211) (lf 1044953869933281288) (lf 3195211) (lf 3195211))) (node (node (lf 10403111059) (lf 85769021325340) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 12214632534) (lf 105015642742935) (lf 105015642742935)) (node (lf 195719848296484) (lf 137999044313114) (lf 195719848296484) (lf 195719848296484)) (node (lf 3359103) (lf 15570468884) (lf 3359103) (lf 3359103))) (node (node (lf 121506572230805) (lf 954855486690852904) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613893) (lf 1117024657037197370) (lf 1613893) (lf 1613893)) (node (lf 132507057856689) (lf 16845717546) (lf 132507057856689) (lf 132507057856689)) (node (lf 98961818288139) (lf 13556596768) (lf 98961818288139) (lf 98961818288139))) (node (node (lf 1368103) (lf 8486367059599694495788) (lf 1368103) (lf 1368103)) (node (lf 8707854107422429315212) (lf 8855446078252865290324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3293443) (lf 675614713043927048) (lf 3293443) (lf 3293443)) (node (lf 1008922874092453972) (lf 118759067680816) (lf 1008922874092453972) (lf 1008922874092453972))))) (node (node (node (node (lf 1597573) (lf 1035947770123173978) (lf 1044946177378304068) (lf 1597573)) (node (lf 26940786663433) (lf 954863188640956468) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839151123) (lf 136347495727190) (lf 5839151123) (lf 5839151123)) (node (lf 3227925) (lf 6493992579054663139336) (lf 3227925) (lf 3227925))) (node (node (lf 112710479093893) (lf 918834390011314204) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449600047) (lf 8855473082258443518004) (lf 7449600047) (lf 7449600047)) (node (lf 15101305037) (lf 1130500272888872972) (lf 15101305037) (lf 15101305037)) (node (lf 3473755) (lf 855760899175350284) (lf 3473755) (lf 3473755))) (node (node (lf 1237015) (lf 7822230227550390878248) (lf 1237015) (lf 1237015)) (node (lf 532539) (lf 1080990366620844134) (lf 532539) (lf 532539)) (node (lf 9076870067985174806694) (lf 138000520839200) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1080949681536499740) (lf 108861718052886) (lf 1080949681536499740) (lf 1080949681536499740))) (node (node (lf 12819095707) (lf 1035920280117870632) (lf 12819095707) (lf 12819095707)) (node (lf 126457663250566) (lf 981890278594658368) (lf 126457663250566) (lf 126457663250566)) (node (lf 2056403) (lf 1130525565012131902) (lf 2056403) (lf 2056403)) (node (lf 136351656640523) (lf 107763145932836) (lf 136351656640523) (lf 136351656640523)))) (node (node (node (lf 4630585349) (lf 131948912345099) (lf 1071984267951456326) (lf 4630585349)) (node (lf 792726454291169416) (lf 1035926877187293236) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 9003002018649834406036) (lf 1117015860944076896) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162407) (lf 7305676339897124077576) (lf 3162407) (lf 3162407))) (node (node (lf 1302673) (lf 85768618328092) (lf 1302673) (lf 1302673)) (node (lf 106114751733905) (lf 918839889314283584) (lf 106114751733905) (lf 106114751733905)) (node (lf 123160269373646) (lf 1130507970007253012) (lf 123160269373646) (lf 123160269373646)) (node (lf 3359083) (lf 8191120057635816423436) (lf 3359083) (lf 3359083))) (node (node (lf 118757323341960) (lf 1035927981128466472) (lf 118757323341960) (lf 118757323341960)) (node (lf 105565935550622) (lf 1117004865827602490) (lf 105565935550622) (lf 105565935550622)) (node (lf 16175177933) (lf 1130511269615927332) (lf 16175177933) (lf 16175177933)) (node (lf 92368305684520) (lf 96767358402586) (lf 92368305684520) (lf 92368305684520))) (node (node (lf 12013838499) (lf 8486313016404165951532) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385855918090) (lf 9150666030031676768320) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16712130791) (lf 138004280164422) (lf 16712130791) (lf 16712130791)) (node (lf 126450682773515) (lf 108862791794726) (lf 126450682773515) (lf 126450682773515)))) (node (node (node (lf 1105927) (lf 8043537106642709839900) (lf 1105927) (lf 1105927)) (node (lf 94569476931722) (lf 8265060178308352278580) (lf 94569476931722) (lf 94569476931722)) (node (lf 5973401685) (lf 134699301470216) (lf 5973401685) (lf 5973401685)) (node (lf 3227961) (lf 108860778528776) (lf 3227961) (lf 3227961))) (node (node (lf 11879456909) (lf 954848888681562140) (lf 11879456909) (lf 11879456909)) (node (lf 434213) (lf 1080976072969683020) (lf 434213) (lf 434213)) (node (lf 15101313240) (lf 1130507970141470742) (lf 15101313240) (lf 15101313240)) (node (lf 3473779) (lf 15570403340) (lf 3473779) (lf 3473779))) (node (node (lf 8043492070650799079562) (lf 8043645199630836695080) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1597507) (lf 1117012562409111610) (lf 1597507) (lf 1597507)) (node (lf 110620845065368920025317422) (lf 16443031590) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 100067638149127) (lf 1071947978161569824) (lf 100067638149127) (lf 100067638149127))) (node (node (lf 95119098552483) (lf 954857684640153644) (lf 95119098552483) (lf 95119098552483)) (node (lf 1495237412451287052) (lf 981901273039814740) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1941725) (lf 138004280311896) (lf 1941725) (lf 1941725)) (node (lf 1116998269764829248) (lf 1044953872214982698) (lf 1116998269764829248) (lf 1116998269764829248)))) (node (node (node (lf 221195) (lf 9150359765465805717532) (lf 221195) (lf 221195)) (node (lf 130304007577741) (lf 1035926877187522612) (lf 130304007577741) (lf 130304007577741)) (node (lf 1558297154224275530) (lf 1103500665089097736) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3440973) (lf 7010429357724455305228) (lf 3440973) (lf 3440973))) (node (node (lf 14161240211) (lf 1080949679992946716) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974220161174) (lf 136351656640598) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 13208400242012121219110) (lf 1130500273828397082) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473791) (lf 6125012669280108625942) (lf 3473791) (lf 3473791))) (node (node (lf 120956816408724) (lf 981877083784003624) (lf 120956816408724) (lf 120956816408724)) (node (lf 55531042086981) (lf 9150503900445091135552) (lf 55531042086981) (lf 55531042086981)) (node (lf 132507124957360) (lf 1130507971886301232) (lf 132507124957360) (lf 132507124957360)) (node (lf 98965375451188) (lf 127558247759904) (lf 98965375451188) (lf 98965375451188))) (node (node (lf 10847144907794660253702) (lf 954857684774584364) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 6375989323) (lf 1117009263874310228) (lf 6375989323) (lf 6375989323)) (node (lf 3178761) (lf 8191029983444245594120) (lf 3178761) (lf 3178761)) (node (lf 1080980468130512980) (lf 7305793463174249873470) (lf 1080980468130512980) (lf 1080980468130512980)))))))
set_option maxRecDepth 524288 in
private def p30839 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45ea8b9cd2f1a1e45cc8bdc16b10d917be0318299010202e430a85f30c4604842f780eb1a1d17be03185d50242049400780eb08a217bc8bccd07211e34228aecc97191e32b48ae8c92a2e301cc0018120a0eb013483a42af855e02e28aac0910556182c37986528e9b376c003874d193d44d6075915a8e9b0a64040835d1a3e0cec19e80d305ee061c0d3819f19ba362c67f8649880e05ac89040078e9a014c04291511bb6455486d8187034e068c0cf8649000e08b41178cf11bc2101c8af8063226a347c67f8d6b18da03ac14c80d722b545ae8b480b8a26b018c8af8085052645ac8bb8263014a35ec0b39134a2d7018c67b8c6101d603648ad51638dc6188a5dbcbbb0aaa2eda003c649010a45448af81bb00a601b41069163052645ac8b8850b03de098c003806322f234bc6dd840522ed45e620380630526457c8bb8c6101b20d3c87c517781b60d4c87c400799aa33b406d8353080e001a8bac3531a4945ce1a98d2ea2e30d742eb857b22da45be1a98d32a2db259c2a58968a2d7014c036807aa2d3188c8b2c6e30c2919261ae808522a206ec029806d042a08348b191650a1601ec2ea864900c608a46308c5d18ee31ac6418353080a11445958b8f029644d28b3d0870241459610a807b0452321a8b1d15f1a3e33fc6b58cdd1b160a6403180eb080e048431185f30c2a02e406b807b18d90abe30c82af0bf317e432c46498452316a2f5c22f1a21001e14985d5055643e4328800700c6019c2f58cdb19ca1924847825522c314d4673515f80fe020467e474d8e9a436a8abc06305c60c3c090865b196f1bc4310474d8bae02148a8828500da376c05f8187034e068c0cf915f01020a6465b874d042a44ac8ab4cb79a76335c67c8d171a96036c2039121010a059c0b480a500a232da3a6c74d1b0d44860319120a1e7018c01e80d700e602e487985fe8e9b376c042915122be06dc0cf81a3034e061c2eb828504ca45841ae874ca2c3036c695474d853202042ea874d19ee335469780eb00c6101c2f780b91a4e185484785f31a4a188c8a1c451024d1d3614c8081228619442f586110c9209541a9874d0ab202e28a1c2992285457e0cf81a3034e061c6b58cfd19b635e468d829300fe45760758063080e036c8adc0b922b318542f98623024117be14c80810baa100429a8a0b04aa192c2f786130172036c67b847d1a5d455e111822718d9455605f90da9a7f34fc63283a51a81244648985551221454e1ae833aa2a3070c13046d58daa179a8a7d08b055545362f9864321fd452e159807a8e3b1c7405c511581d6048231fd1150c7d45260c88120a28f00ec0395145845a01ea8a1c35305554506378863ea27f175c89ec287051644ee0449136a2730a2c89bc1bd04c144d6040828d06a6441e06d91308e3b441c30c470f8bb2021404381810e3a093c3875133867a03341a183fb226306b405c912fa1e618ba896c13102fd44ae024807aa2531754893c08702c1333e667816b010a32ba892c5a10b2a01ac036830121d5448e2f585ff00e5448607580b90c22184c30a85eb0bde17cc317862b0c4606bc0a984ad0245447e0cf90d2a23b07e488dc6250d96191288cc12100e6445e31091158de217fa30ec6f30c39444e37c86daa223022412e510f8baa1322886c5b92139442e0318120a2130b8c02381d8a20f07e4882c5f90c8d1b0637a86c0a207191c87dc0b90bf218620fac5d521f507b60f6801d03e9440604390faa1ff06e40fc50fd8992378a87dc0f702c943e615590f7817243d632890f38de21842667c16702d205ac6678caf21e3014405250ef8baa100c1ff90ed9b82423c6e550eb818e0d02874c0bf0681439e03690e58376082a871c06921bd438603681bb04191b5637f856f0bf717ec36a50df80f6437605f80e121b70d7419e50d98b66179c833d0670b91435e2ce8595040e145a86ac0dd00f5434e2ea90d1810e0592867c40f099143362b480cb067942662379098838f07140e385a8a19711d485545fd8bfa1bba864c2c106b9431e2da85c8a18b16cc2f450c3822242f62d790bca1830b1c1ae50bf8b7a0e4c22950bd85a20baa85dc1a7067942e62e090aaa16f42bc26850b58b661722859c1bf006942c626790af8d0e1bd435250ad822605fa855c5ab0b9d1a263758688a15316ac29085bf0b99429e34286998df21a62852c45321471a14347c6f90d1d428616180cca13f129c04c8180a13b179484dc56d0dee1be436750998b92425e26790958dd21bac353509388be424620c842e84b702240de825a87970db41e5508f811610241b683d2a11b16bc174508b8c7e1bc432846638de2198a844c06f0731421e3658624a10b03140648034837f06fc0e085a8a10701bc2048398a103104c066507f893e0fd22e8c5bf0ba141f624f83f8a0f7150c2f045d38b56174a83cc5310a5a16fc2e7507780d2038411b807aa0eb01a411d807aa0e7042c0f180348797022c20483ca898731e423e8c82897f130c06584bea0e3129c2f0506f8dce1ac637a86b0a0db150c835c49f0bc141a62d38599033a067c17f50678dca405e37c86f691ab235418f832b1189235646a8325166d153e2118425006915362a6854f0171402680b900909f63ee2832c4ad20c7107423f506188c6416a82fc46708de2e4282ec46708de2bd282dc3930755) (ReplayFast.packedGroup 6 0x32c603881f50b42165409c8cb105fd47c603080d7031606b409091efa2c618ca8f5c0690096038403d51a38b42165417e519f99f2454e06f827b0589453604280df04f6468a872c6a10bed437e0fa80cb034215946768d0d8bc633ca668c01b009224460c28162889311244fa8a030f330ccc1ac475b8a8e147a2fec5fd0d19112655c89110f321d6c10a858d0b420c8451582e905d632c48728cfb044231741a081370262069c6868cd11a1e112457d4911a1be244234dc6f50d35437e3ad8343067616342ea8595061a2c9458385cf08ee2bec25f84b71b3d1ba637586e893af34040fa8cde8eb717ac4a9875b06660cd44eb475b8bd61d6c37d86f50d3617542f58991130e107425b8480a19b1a5c35687008d0f1bd4343475b8baa264486689ab0eb64312866c58d0b2a173c23b898723d226624ebc35912cd1d6e25b89868bd71c944eb85eb0eb6366a50bc3d31b2d282e2eb85650ad2148c2c049f984c235b23adc1f513f21d6c2d0859505fd27e62d0859505fe27d61a191f315711d6e1ab8a028bd7275c39290df0bd627d467d45eb9a021d6c8a885eb13d60cd41ab89f88bd7175c2f58284940747cc59a49f58e4a275c0fb835713e91d6e2eb8089010a0a1c3ad49f58e4a33fc4eb8d0123de275c68085a10b2a0bf48f949d78e4a47ac8a98cfe8e4b437c2d0859513ae27d40fa91e3033e0cf418082b30582081c50b85630e4a28524fad0df13ae17544fa833b06820acc0d38a0b1a1e12dc50149f5a1be433415982c12222285c67e89f519f60a548cf84f923e943762b18ddaa19b437c4eb85a10b2a0cf40d18301067a069c68781a319a2061c0618cf7045608c4866915119f231746ed8cfd22be101c14c90f293af45348f88d01066a45348f88d0113ae0acc8f982b70b42165486e91f7840e0bf286ec563176e344a4ebd1f10b42165486e89d6a3e70cd456651f183ea0d642d0859505fe2b3418f914d93d60adc1598b35229a47c28f6c5170a3610442b2514d96e60cec19e80cb034615946ed91f30aa2081c5b750df8b42165419191ed21be45340fa91e3033e0cf418082c1040e2dcc5b791f58ac61c928a6c263222247b419187c30f8233f48fa8cfb052a06e412c914d0c9947d62c685a1045633e417491f5148147ce2d0859506022ae286fd1ed064647cc13187c523e2097467e85a10b2a2ae486f822b05f947c62c685a10b2a2ae417e822b04660ba42e68a4106122dd28f6c32323da47cc8f851f583ae2da28f9c1f50b42165417f8ab8a3e30c8c8f68d0119fe0d5c8f7c349166947b68c085a10b2a0d7419d833d219a068c18051eb833e436a8f4c5bb096217a28f3cd970802368a8f2c08704b9478e0cf8340a1bf16842ca8cf904ca33fc48890dd85fa27d61198d1092230d6456641f5833a07d2393c0870baa1c9a481c0870baa00e401d8ca1197e1c9e078817502c51c962a88dda8def1be437b90c4829b444415085d50b4216742ca915313ea376c003829321be241448589130e4e1c94488854b0ab2145c28f908f21ba05348ee819f03ea0c04481414d829a46d487b51dd99fa14d468450dd920a16342d090dd20ea0ba41908900a1bf0a844fa800722a6449410e8223045234dc634804d21bd27d615089f521b5461610e8d5ca2df130c62e49f58542032c0d181a70ad20d748bf850722de17544fa89f3096e37828a9c2a122a6477415085a10b2a461418051e18b3a16542b485650a46146a8efc28d051e354a8eec2a123020d74866c33b040e43328e1c40307fe470a8edc2251a6d43c606e9196996303c488f4c93817e030c8784c8da3b632c46468169192532c60b8816b1961476e65a8cf702de325a8e5cd270316339a8d9d1b319a2062466a455d80ca185c32280b90aba08028d8d1cb236232728ecc405080201a48db8ca5009243528ebc5d51ae6423c6b851d5837213ec10051d380ca43fc0ff84fb1ae147463718642a39f048466d51cd842e087c63251cb84e209a469c51c98c66471e3718602a28f019410f9146a38b17542008405238735748478d5aa383018c093c0b922d2049a8dfc5d508a213246b151bd8a960ac28ddc36707f146e60658340a36f17548478db6a36b036c06c8c60976f2ed42a88bb6a367062c0c88cf6a363099464c51af9646154458e51ad9aba13ec6d951ab8de6182a87bd0f7055946a606d8d18a34f405c35751a59b6e466c6e951138b12444c35751a380a602928d0d12d232d467e04080650372461c12a86410de6192a8b2d1650c8546760329186a337103c88751998c221bc43045197810a012405251958a962dba8c9c5d5186a2dc40a588fca25b176489651918bb201240258182a31f10042028db28be717cc30a80b8a31b01940338d5aa317102c2645189836609828c3c1b903f546068c091858346436a8b3d1670c89460e32280eb22cd4606003917f8b4216541809152a2fb0d8c2288394a2f700bc13051738baa1004202913f9b06423c6c046498a6a0d8c23e83c083eb021c0fa45efa11e36ea003c007227e44446ed85ef0c9232728aec06322b51d3607280eb223e33f2324cd6b01aa01f4149835d1a360cec19e82f7030e069c0cf8cdb1af2192467e45ef9bb6001c89f85d901020a643a6835d06760cf417b8187034e067c0c0915d04d245cc20380d504d217bc66a8cd106a6)) (q (ReplayFast.packedGroup 6 0xf3c1f38da8920700f40028d4319e2085410f890299e3035c0c380cb00c244640fe829d09f215a46ed460f8bb205840c0806100e201cc10a821f0436183c6a18903a2a6360a307c0cb0186175484783cf07ce34fc051915304ba45fc9054161830e032c06185d50b4216540fa819f034246246788161060a483c6ab8d631a3248fc6ac8d5323ca0984131802f0066058c1e981671aba020c481834d2482355491c92150d96326c3078090920748fc90781ad23e218d490686cb1972183c3938091193505860659209244e19ac91781608cd702046bb416182c2182e9048d7682c348d4678819f030e01840b080031206048414b916a82c348d49138cf1033e061c06580c7018601842ea816102c600bc01880e507a6048431086250de21b2c2ff86170cd601cc05c8215052e0a641068d971b4613e4288917d1b29058603881612476067c0b0924f02ce489c678818700c202e43088615249a1bc4371860b0c5e188c13481252496347a927c297051a35fa0b0c167244e067c0c3806102c248d492680b9052e366a926ccf1030e018430886150de21b8c317862302420494073824b249712c40d7424b992e1c9c65a416182ce05148f9819f030e0184068860b04c6092c05c86110de217fc039821506b20582305c0d1244e33c40cf81870196031c03080910c1a182c37186f30c46184c09280b908a20a5c14c8d951b4614441cf5227a41233c40d0819f030e01846cf8d2f1af2035c0408297249602e430886150de21b8c31786230696489a925c1a10196030c2ea92491b5b371c84783d31b760d9c1d28daca493032c1fe84011b76378c923c5110ad1491629a8dc69ab346248e18cf1033e355c907814523e6061c065806101020a5c05c86150dc619a46ac8d5d0a6a35a42b484f922fa356c2828d66a47f00e401d8c9b0e4e32e26acd1890196030c2ea908f07a6356c1b383a51ab1470e2ea91c2a45f101c20190ef1a1b34342b4522d853e35f2915c34d056136fe06580c300e217546a1908f07a60d9c69f4d0d8a2248a46df4cf183ea0684676819f19be462466c8d0d19e248a606585070ad146260d0819f03ea061c0658061245a335466f8ced01ae0a6c914922f245602e430a86e30c86462410d8cd7240e336c0dc820109f215a46865189818643fc0fc918919b548be0fa819f245a337c14d8cd501ae16842ca81f7060a01841ad8cdd043e0d343c890dea45b01c4916922f2477035c8da8d1ea45f48b40fa819f0b4216540fb8305028a47cc0d0818701960184917821f043635fc6c58d1f2276488c36586250c6a48e49209226a45f061c917829b223148c606190ff03f2462468d511980c245c4350864703f2003c0029118a45b06840c380c300c248b4917829b247648c48b886a10c8e43fc0fc91891af145c603086070c4e45c291dd22d245e0a6c0c3806101ae034464b8727242a32d468d80e722ce43fa918d22d245e0a6c0c380cb00c248c436586170c8a07e40ff800d09f202e42b49233880e43ba918d22d245e48cc91c9230a46f45940ff5231819648c2919c6350c4a48b491781f5033e16842ca81f7060a032c2ea89392482178c56292270582159469a522f833e06840c380c300c217544818d211b3e035c03985ff0c061bc437186210c66048409280e5096248da916c14523e6067c10a821b247648bc69e922d1b4148be91780bf042a48ec165821b246a07d40cf85a10b2a07dc182814523e606840c380cb00c248cc91186cb2482491491f85e322a6352a922c1a1248648e46f185751bc1490e69985751a6949062ea8335156148fe10a821b028a47cc06581a1017e48ec1659233018617642ea85d70a6a178c8dd8dc6a47b349c8478d24a47318d43128187018601842ea8121024a0394256923782c6059c0d75233a47a481c6bc92371af548be05f821524760b2c10d9235034248bc9199239247b352c6a785e30aea354291dc21b246a06840658343245e48cc91c8d391a96479415d85650bc6354291cc1a1240e35e46bd9239246f15d491b5239a40e032c2b292378bc635f291ac0d71a5548ce0a291f30342061c065806124461b2c3128635244e34bc918cd330bc6484469a5227830e030c03085d5244d48be0a291f30342067c0c380cb018601842ea8d211a7a035c9038d6d24461b2c3128635244f04840d680e5244d44be05c912f036148b69038d6d019602fc06185d90baa175c16591530aea368c29a8d9723770f3c8dd83d2a1bf07d466a819f19be0d340d08ced2452061c05c86110de21944158856b21bd48ae040807d19b6485464752298baa0ffc2018ce7211e3392913c16702c548961ff80b8a4470a540dc80810c2e191405c820109f2155c2b490ef1bc54886075819101020c7490fc151243b44548b1862ca43727d459a52198aea158a89dcd3b227635aa90bd2171a25481e0de9206a42f0c746be5215810a09d412e521387f647146b492118aea15928ccd1990171483e06b8d18a41b03a40738cfb03ea3362905cd6b063a35fa904c08922a1481e044827304bd48168e481aca3db16742ca91eca4070c740a85201817e0b128ffd1c70c1947f618e8252890310742568480a3f7067c19e51f9863e29020b0c0870bb2175416280bf01be05848fad0d301e20612488c0870bb2175400d805700a624428f9c4491a16) (ReplayFast.packedGroup 6 0x48240b0854d166a259c5019217040e2eda2a6c2a5054e032c2b282a3241215344a3854b1afa09946a8822f1bcd153615282a7019615940b082a32412457c0c38061242e093c2a6916d0c2235ec11786f11a7217fc8c4414f8546032c8dd8565000e0d6c90481610baa48bc1a98ba5166e2eec1278d7d19fa35b42f1814f029635e40d291f119b548be1519209019646ec2b2800722460d6c0b0818700c20d4c8af82af166e2eec2ac92171b4546ee2eb91bb0af9463e8c78dc107fa372a911cd9f034a337a301c061007a089403986030dc61954156922b04ca35b2909c6110171483e9048d7aa377175c15192290b0145e61a6831d13b9448e92782911ad936b605c90f70c221bc4328922b1ada099469e42a39ac2483c1518dd28abb48446f042a38aba032c6d6856909f205840c380c300c2175491782a319ee035c891917904c200cc0d983d32206020c6845179a2be33f40dc9102a24717541ff840322f10a8e1518d2aa1eb030c0d981b923750ac689186108547035c03f922f054615740658dad0aca15ac0c38061242648ec91180b9069a43d4158523b819615a406183ff080648e41a6908b036606e413091d6a473363c2828d80a45f087c911cdad1b0e484e9088dd6854715740658dad0ad213e490981a3241e0a8c0c3806113ae34844fc8d9f00fe035c9179103043e488a917c5d507fe100c6cb908f1b2915766d692130346157414d828f244735fc877d2111b4115766d692130346355c148855d1aa936b690981a31b5a36c66d8829d053e355a6d8cd690536368a6d6d2352426068c9078161030e030c0308dad1ad2344c69a8da31bc643bc03f80b90c221bc42ff8db11afa09840de919f1aa136c60b08d1300fe061c03090ef0172184c379864b0c56032c05f80c30baa0c740dc825304c6333c0aa847d1b96423c1e98dc106ce0e946d84dada46a484c0d1920f02c217549118d631b3e343c9178d79063a36b420084050bdf17bc6e34dada45e35e40dc81611a1e01fc0c380cb018601842ea80b90c261bcc32582590a6a36b2917c1611a1e01fc0c380cb018e030c03085d504c200cc0d981bd07a6352c6e3821b0802440c27c84fb073636ea913c367074a3412691c3a51a45488e90981a30bc6366a90fc53516b5440e88181faa4270a8c6754ce386ce0e94671521181964842907c2a3034a33aa8efc5d50802101491e51c584c609728e1c5351ad9422e14780cb0ad2159427c856b03f6422c15851bb84c2346a6b3c1a71a411b7637a86dd0b110a8e1518d2a99f3036488c4cf1866a24c2327c26304a518b62ea8ac48c4312dc595455d819615942ba8d6685470a8c6b080d702c2061c2ae86210c9e33fc67c920719fa0a5411091188c43061c2ae80d700c201fc075911523e21884312816b0de21b2c2ff86170c8a467c678862ca33f018410d9189807a01ca678c0d7030e33c464c92070442327414a911899e308846785171863a0cda6acd1c70ca934fe075807f0c1e05424fcc0c3036606e44fc490386ca0e62307c5d50c561bcc3188557835e132c25f42a38686035c08f8161030e0184307855719f601fc88a86210c4a1bc436586090bfe185c48180b9054634dc688c03d044e01ca151c0d7017e030c03082a300e600dc01c8c9b229a02946aa827923bd0a8e0b08cfb00fe0d0c06b80bf042a0a8c6aa914d058a326c13180391a7d240e06585d50b4216742ca91c5238635a46b18569034e0c146ab9241069a27d41db8d551aba484c847851a8aaf035c0b08187019602fc06185d90baa175c481855d0aae33fc8f9864f19f2481c67e8295223208541658d110aea344c8dd91dc8c9f035c0b081870196018410d81b5223245c414e86a11a26191c6ac4557830e157448180d700c201fc88a86210c4a1bc436585ff0c2e19142ab8c9f0c5a00e410d80728abb035c10f828f2231155e0308187222a189436586450c421bc42ff86091206035c06585570aba4464039829d000a00f43278d5983fa13e42b4455d81ae02fc030821504360b1416582631ab2157414e864f0aea35ec9038d4e9ab301fc06181b3000a098464e8d3f82d602422aec07f030e1914065820109f215a42ae864f9afa481c6a8455780c2061c88a86250d96193c322861700fe035c06580bf03720a5405c91190402085427c82c50ad2098c12a82532446155c18e81a71b45240e06b8187017e0184481807f222a188431286f10d9617fc30b86450c9e33c410a821f043618b490a82c50596454c1318d391a9e06e414a857504aa02e410085571aa118b60c380cb227606e414a80b9040245cc27c85691b21183e1a181610bb206046b0890300fe17640b0818100c2061c48191150c421bc42ff86250d961914678821b043e085431186e30c5a03ac0b3860f02a6054423e8d3f2276362c12481a7241534fe90a91531a9634e40d392211a7933c606b81870196018488c8073051e0a5414e8005007a44ec0fe921509f215a46be490381ae05840c3890322320a3c14a8cff242a33f2481c161042a087c10d8cf08c1f059c06b8161030e01842ea860f0d96189431a9115024a06bc68484cb211e12fc68384511a1d183e2ec81610302059c06b811f030e0184302890300e6085410f821b19e2183c075921e99e3467c67f49038c8a17640b081810196030c2ea803f1206))) (q (q (ReplayFast.packedGroup 6 0x17545db81a7034a02ac69985571ade02dc847924723ce0c743078d3f0be1183e679840119cd02de0d281a7028e0584151920922be061c692860f016d35be9048d71248e330a699cd33052e0a646ca92471b4534ce9048d6d1ae2491c5dd455781562edc0d281a7028e0584151920922be061c06580610baa02e430986f30c56192c05b908f248e324c2ab8151001e03ac12c916119e5155e5db80ab19261844378862f034e061c2ea831d0aae3482649c6150dc6188c6b740b799ca35c46ca80eb240502ae0558649016e17c68ef8d34816f0a8c9048147198602dc0a4814b02ce053c0b0915f0196031c030816902d6376c20091b7198a32946d9914d1926350c131803d036e094c32686e30be200541ccc35f0731330e8eb84011af902ae5db81a70546482432480ab02db2eec91d40ab976e0694324814b02ce051c0a78161054648248af8187017e030c03085d50172184c379862b0c9619dc666864f211e05b469a8d671a4e004c29a83bd04ae0f5404782630156325a327c1671a4a05a40b58cc319464534649864f1a8133360b082a32412457c0c380610172185437186231a652ede0a38161054648248af818700c209546c78bb70c92376c14c80b90c2a1b8c3118ccd19c744546764ccd999a0a8c904814704aa05845db86491bb60a646c7915f030e175423e8ce3211e349c8908ce699c7051c0b082a32412457c0c38d2522423392666c161054648248af81471b1e061c03082550c92376c14c80b90c261bcc32585d502ce052c6718ccd1b75338e0a5816702c20a8c904915f029e051c6c7818700c209545db86491bb60a6405c86150dc6188c30986f30c96175423e8ce3211e349c0b4816b198a32948a68dbf1925338e0a4818719ca12dc8ee4bb78546051c6c7920904aa05848af818700c217540d1854d063a0a5c05c8ce30c261bcc315864b0c9205440078259176e36ec6f1908f24892ede0a38bb69b1f032c2ea8d0d246636ec92482a49a1b491c6db4ce382ce0a8c904814704aa068c2a68297063a05848af818700c2175405c86130de6192c3248ce31b76378c666cd2f211e05a40b58dc7199a32b429a8c9304c6095a671c54d176f11f42f18a178baa43b2324c1470546032c686454d8baa36546cf908f08fa365a12ad1d708fa35e20a3cdcf1b1e153415192090baa051c12a8b5b0c92069c6b68da31b2614d46cb464984aa192450b854d02c20a8c904915f030e018491680b924a249349174255828e19246c7818704aa2edc0d38d671a7e337a5dbca170a9a0584151920922be061c0308ce3176e02e2671cce304ab15340a48255034e2edc8794147828e19246c78a170a9a0584151920922be061c030924b24a202e491e922d8baa48b46ed52518c920584151920922be061c30986f30c56054c926c0eb19d5492e0a38d8f142e15340b082a32412457c0c3806119c602e45db923d834e48ee6b682991b452ede15192090196030c2ea8ddb053235e423e8d7307a60d9c5db4ce39b1e061c2ea86110de218bc67185571acd338e30a86e30c46061c03091150c92032c06185d519da11f46738ce307a519266c78a170a9a0584151920922be061c030811f0346488c6b68da3053202e430986f30cee364c3248d969b27363c06580c30baa0f4c1d283671b25051e0a58147245f09540d3854d04aa376c0d182a324121754879922d8532336c6bc84510ab63032879c2550346053c15181671b1e285c0b0920922be061c03080b90c22185437886e30bfe188c916816b191e47742288cad229a352c688c22721e5323e0308c8f229a344466b522d830e0184153914319a909560b38d8f142e15340a78161054648248af818700c235b46d18d21053205a40b580b9197e3284309914d19261bcc69e82630bda192c12a4d8f9b1e373a6dfc26302c20a8c904915f04a6095c0db8d510a6a36fa90bcd231af9373e2a681610196030c2ea91bb244e0f4a6c7c161054648248af8a17030e01842a68bbb0172185437186231b1e485c0b082a32412457c50b818700c215345dd80b90c261bcc315831d02a203ac1d38dcf19d604cc0748cc8a453346c0b48cbaa42f05b4695464f836e193a8eec0610245363e6c78d7ca3770a8c9048161231347cc8ee8d12a2e714d41e0516d8bc6372a6b7c1610546482467e818700c235ba6c7c2a32412058467e818700c2178c6bc8d6f834a34ce88a8cda9a47178c6bc4bbb852e48b25dbc3a51add285e2a68947880a376a2a6c2a32452375a153cd671a5d053e151814f054e35fc2a68006854f0a8c0a782a722e636442a6d2291b1d004e14b831d0022004c0ab83b904b10a9e0b082a32412457c0a78d6b052e061c03080b91b1e1854371862302c2053c67f82a3030e01849148d910bc6362c0d2911519b9053e15382a32452053c69942a7829e0a8c0038d210a9a0a8c9048007029e058469a8cf71a360d6c18e8b350a6a0a9a2a6c2a3029e001c1a48d20854f032c06185d51a4e423c1e98d2506ce348a152d08f1b8d095615192091ada05848af80cb018601842ea803d036e005412a835f0a6a285a0a7c35323760a8c0658565000e0d6c0a782a52412448c6ed8161054648248af818700c2154c11490f8854b032c2b282a324120a9c152854d1b4635b48b682651b4208bc69e454d854a0a9c06585650546) (ReplayFast.packedGroup 6 0x34fe2b485070b0133362b28569194715d428d4c998baa132431bc4131bb505360a3814d0baa0956008918a829b051c0088ccd1a7e182c6c7829f032635dc0a4814d028e064c03f8255002217548678d5a84ab0a7c03080b9011200442ea825d04c2098c0d981bd219e184437886510c6e0a7c6c08d41043e00f40ec83270555053614f819300fe018405c814d1aaa022430886f10bfe018413081bd1a6e00f41128072829b022403084fb04c2361c0d9814c8293022403f80610172051c0089207242a09741308263036605248cd8db30c261bcc2f686110de2182403f80611a82328c01e8254829301fc03080b90c261bcc2f686110de2182464c803d1b26357464d83630291364e03084fb0436440a64cc6130de617b430886f10c1201fc0308d4319320d8c01c8149829202426c7c147199a376a69fd19b231d34ce10f91189a2336dc1fe8dc499c70a4414d8d54999f175c2b285690a0a1602666c5d50022323e20984c882c3378c14c840500fe004403080b90c2a1b8c31181611ac60d0417b8ce282c30a64202816096a3358c6f1859d0b2a36ec505c51f076713ec5b7416180fe0184697818902c10ac60c48d2e828f051c6e942558c0602441d98149829200520a3d235028e48cc03f819504aa0ac43a68ddb0532018405c86150dc6188c0088d9b06820bdc2f9d11519d50ac691a8147246601fc0ca82551bb60a6403080b90c2a1b8c32185d50562423c6db829900c247546b04255828e48cc0ca807f0022282c6ed85f3241209546b68341067a323c17b834319b6346c075845123e247040a5855b16a117ce2f981471bb60ac46478ccd053a3582666c5d50116098401983d107aa09741318595211e167428f9233032a01fc03085d70172184437886090c0632a490a80a30afa324c8c98cc39ac2329627d8db69927152c2a89195029623ea2f9c5d50562423c0a39233032a01fc0308d7d1aa60a7464785f30c860a7411091d2991f03640688d771b0e48546544a0b828e1d362f18dda8c0700e404a42b1828e11f46e582b11ae60a64919819500fe018430180b901ae349a301c14708fa372c1588d730532065400880610c2a1b8c311864322da180c6cb42b1828e11f46e59233032a01fc50582b10e99282e06c80d11b064854652474d80c202248a882611aba009401981b3037a0a746a1821b220613e41cd91ac8c070d043a686031ab91d36030822121fd0ac6062814708fa372c919819500fe01848a882611aba06f414e8d430172086c01e82b0828f051c6e9460385ee44545db42a38372053610f9102828f0a8c00885d90baa175c0a386030c1e022c84783cf07a600cc013801f06ce03341fc809b01be282c0f7814d0e3b0e946d44649a24a4282301c47d081a3712151c333002217642ea85d7028e092414b860f0116423c20683cf07a615942b48033004e007c1b3856b019a0fe4067809b01be282c2c0850703de0a8c6a08d250c063602307c47d1b890efe6528287073309a48bc42a3832a01fc03084031a8e35846958d87043636b2010c025004209820a6c54d1a823604132814c82c306e4110871c829f022413080330baa10341e9414788fa17546e2808b081a0f4c01980b784c235da055cde308a233ca009cd6f1b95004691a82a302c2032c2ea81470022341c847924723750046055814702c20a8c904915f030e032c03085d50022069c0d28d330c92004c05b908f029e0e6431586f30c2602e430791e7063a2d6c69f85591a690e660a9815501d60c7466f414f81960a8c0a381a71a660584904915f030e01846618c930171004e3248011034a069c055814702c20a8c904915f030e01842ea83990026053c847860f23ce03ac18e921d02ad053e8db918e80270e6432480cb0546051c00881a71a660694055814f02c248248af8187017e01842ea80b90c261bcc315864b0cee333c1df908f002603ac0ab864f863a366a009ccdf19ce004c8b943bf9b2a0c7432743998c92032c15181470022069c69981a52412330c66640118156051c0b082a32412457c0c380cb00c219240088d330346376c14c8cdb0e9a0e6490e815287330a8c90480110c92051c6ed82991a36053c8eb8d8f015605848af80bf018601840b3922902d632748a680511a72029c01e822707aa01cc2ff86f10cea156c1df40118c920a8c0a781471b1e02ac0b0920922be061c03085d50172184c379862b0cee364c0d18ddb0732054c00880eb19ca336c847917319cd0e662ea8dbf211e053c6d18161054648248af818700c202e430986f30cee02ac6478d27073245ca647c5d5211e059c0b082a32412457c0c380610172184c37986770c221bc42ff80ab029e05ac647839922e632948a68d111a850e6606580c7073136fe0b38147029e0584151920922be061c6928ce502d6328c8a68d111a81368e0b38161054648248af81871a36336c0b58c9d229a344469c4d938c261bcc33b864b0c56457c0c385d51b7e05540a980111b260c746ca8da3211e45cc6cb4dbf830e02fc06185d502ce364c6678dbf1b2a3484847816902d6365c65f8ca10a6a01441df83d5014d36fe2ea831d0c9e2d6c84785e32489333e69a8da3199e0c741318157001e094a6c9d2171ad935be2f18dc6976f33b423e8ce68be3378c23e8a168aaf37042f18dba8157051c15181870196)) (q (ReplayFast.packedGroup 6 0x332334c1470826066c20883fb018a19a414b8081002201842ea80b90c2a1b8c3118d0d1a16328c0fa816519da33aa686c147002201842ea8d0703ea059467280e5024133b607291428cd3182c3344c3781be06125d1c147002217546808d6d16bb021c5d14669802219a466685690aca01bc28291931af519a65ae8147018a10342098411186e33b461a819b0536020c1fd814700c202e430a86e30cd2342c6518d9303ea45f46754ced828e00442ea8d07174635c261bc1470022175467d8ba31aa530d60a380110baa34246b98ba3a2f605920cdc197033633b40fa8d0e828f48d40a34b719aae376c2ea859d0b2a147c6ca84fb18652d7606880d71b7d251e1a68b2c8e3b13246cf462da3460d5c2f94147828e00442ea862d1b6e423c6e283ff234918b60a383fd0806371438e8dd28be7490431645ef869a18b20b0c5d50bdd05261fd814f199e34420a3c14702c205220a3cd9b128e30d40b08147063a17545ad85d70afa17cc6ed4947986a2dc403f806116ba05844a39209224602e430886f10ca2051c6be8d6d224617541ab8349045246f45d14c3596e201fc0308b5d02c2251c90491230172184c379864b0c56182c6cd8161028e01fc2ea831d0f6a055c0aa800f01d2059c129826304d209946648ca91a8e192402b80c10149303612f826321ed2dc60c981891a41251e4a38161028e17542d085951b360c7417e835724822cb24a3cb5d1ac235dc6cd829b011209840c981b3128d2d760b08d8696b3175489f494780fe018405c86150dc6190c10f81f88c93175c69f45f38a962d72152cd8b08a2337212ac5d5186e155461a416180220a940b083fb0be634349198ddb080209522f9c3fb07fa100c12ac5d51ba6371412a84c482c30a940088b71054a482403f801100c20584324834105ee251c6868ddb0be635da4a3c07f00c235dc4a385f3853202e430a86e30c4601842f9455ba1da156c4a38d9b0bc62d624a3cddb0ab710446db4161854a48240a380110baa19244a38da31bb630342ad84c902c1251e32482a500220d0417b9209028e01fc0308db31bb630342ad8161081635dc6e28299128d303632482a500220d0417b8cea928f02e44a386770c25156e03f85d501d61144606855b238136ce03f85d90baa104c65184dd1aee33ac39d80eb08a2303412891c09947104c6e94649854a48240a3806100fe366c3248d7696e3064c8b04b598baa36ec6bc8de3211e0c7490f8dc6969747bc0d8494786c645ca0b0c1611af1209661584b118191cee2ea8b5709622d2a324c31d052e02e430986f30c56192c0aa8157001e46ea152c011054a0fec3248ccd23362dc2324cddb246610148d242a59ac2209400885d5054a13240ca42a5854a051c412864916b2376a324c011067a17542b286490582088439d4825904a06246954825904a376c03f89471ac12d6603f894780c20a7405c86110c2a1bc437185ff0c860884039800503f120960628011054a0cf40a3807f028a01842ec85d5082606546b08d2b0442364c15882951b6635dc046816b04ba0604159885e856348dc05c4195832a0ac2411c29521fd0a961528d9a903f03342ea8089238620922abcddb1aae17542ce8595072213ec28f881f10460332152c01116b20fec1528ca3128e466c6db42a58baa2dc49198de3080a1004152855696e30fec2ea8ccd211e374c1ff8dc496b3436c5b881470baa16742ca80c5081e104c205863721da35846e2851f09f630cc5ac8535066a152c6bb8ba1186a475e15d825ca1b7436c6d191d2a1b7436c8e9c74d1ba546ee1988252a1b7064c0a3807f0022018420684111b8a374c6b08db7053602e430986150de61b8c31586691b2645f486d8cea9b2713e46c98562a36f199c33bc6f30ced46ce04480cc879f022c1e75195873613e41005193811209748c0c2bd019945e665092151ad9436e06485a10b2a436c8b2c2fd025d436e0c980c500fe00bc07280ef04c2055c0a9831d2451051e91a81468293004486d41478baa051c0088149099145860a281892366348489ac2f70681448606f8dcea23317546d6c08b07a52dc62ea8dac829b15ac2a88b70829305340a3840f082644646ca8149230126a64d3855513510526008814d028e103c88c8d950682104c6ed83fb00fe018469281890292482417b8d71224233920a4c147081e446469281890826376c20583fb00fe01846ad829d0442052405c916523a544660a681470826366c8c08011029a051c6cd83410826376c1fd807f00c234ac0c4911924120bdc6bb8ceb22430a6489a5119828e34ac0c484131bb6102c1fd807f00c2358414e84fb0442052488181b91aed2dce5b8855116e52dc68ca8b70a1e714d455c50ed881e36da0a6d2350299373e03680cc941737146ed8535141536fe68d9215192d36ce65492151aed33362ce859519993506315864b1a81282e1c8859d0b2a282c6b04d3f9a7e159238ec08b0baa102c1e983670e39095604585d507a60d9c01383cf0bae033406f907c829b05342ea8255028d36b600884c8829b051c00885d5029a0fec2644da9869a2cd2651c59d0b2a15942b4919b1945363e6c784c89b4715946c9c5751bad363e20784131b8105360a6829700fe064c03080b90c261bcc315864b1b1e37146a0c31d052e064c03f853504b2095c007833102a1) (ReplayFast.packedGroup 6 0x14d43e280cc8aaf0c748cd839101c201ac2ea85f10f6a0332152c5950b3a147c1d980e1054a365c6ab8d951bb6155c27d85350c6d0a962ea864f1b96178c152464f8baa13242adc31d1bb614d42f18b50802737142ca860f0b3a35dc1d980132336147c255855b1aae36546ed84fb0a6a2dc431bcb6f029644b447d455b863a282c8d24013882a0e440098dd308fa156a009c0131b2d0ece00885d50b3a16546348c7118f2322c18e853516b645bc8cd851f076631da307cd0b1aee18dc6668569233614146f0860f0bb2466c26e864f0e7518de6bb84131b363714651831d0bb2137423e873a87a7004463e419b83360a5c14a8d56833730dc6b64147847a3682093d1ed0ac502ae2098ccc802336fc00880ab19620d0205bc1f50602478a055c147002201842ea8637015634044eb808703ea05946eb802f0062039405b8d97211e0f4c6ca83fb081a102c5d1826102da367c0408199181a02e205bc1470156275c68085d5010e00440b280e50c6e375c8f98083016e355c9048d6d21b614d46ed82a30336018409380b885470fec1fe92471b2902de0a380ab13ae02dc0cdc18b1a4102de31b80ab1afe051c68085d5010e00440b280f1197e375c8a385ff0de21844147808300c202e41fd83ff0e3902ae31b81470022175405580b72412436c5ac819b0baa423c04583b1028e00441518a171a0e059401883d308160582151c5d50116004403082a3177605946eb803101ca0f4c1fd840b181a19ac05c4c0d80c21854371862319d6450c6e942a3828e07d41514b59881a192205bc5d50156051c00880b70337462c0cd40b78c6e338c2ea80ab211e0ec40a380b716b2341c6ad80d903ea34ca05bc0ab016e17540458011181a059401883d30816474a606c0b71777051c151c2a3244e4462151c40b1a1d02de2ea908f028e0044206911900620d9c8698d05074a341a055c14723e60a8c05b92091b7607d46c982a3016e48246dd85d5010e00440b280e50c6e375c0fa8bbb00c202ac6738d730102049c05c83fb24660a962648dc6824f01848ac40ab854602dc9048dbb0baa021c008816501ca00c431b8dd703ea2eec05580610106049c05c83fb07fe100487e4127828e47cc90480610c2a1b8c31181270a6a473a093c06d1b82379c285839c816f02ac15186371b6202dc0fa8127032e063466a41278c6e0a8c0558db1016e375c0fa812722462d62093c2a31b6218dc05580b7010e07d46eb85d50022059401780e5199e049c15282b18802376a152d1e504c6020c2ea808700220594072912902ce375c0fa80610172184430a86f10dc618242ff86231b460a94158923f0122326c039827923b50ac604180610172185437186430c221bc43288263028e47cc10f82ad0a9207fa152c06102423372093c5d5010e00440b280e50062008c0fa8d0d1ad102de0a380111a2636ec67f8d091a0e33ec0418401016e466c0cd40b7843e0364044814723e6018405c86150dc6190c15881f90a9206cc60640ab854618dc0a391f3054a48246dd81f51bae364c5dd80ab0baa004405b84c8815736ec2ea80870022059407281f50722463c0a391f300c2049c04180b90c2a1b8c3118ced19e614d4055812299e701848a18d7899db34fc679412780c235cc6738dc7010211440934c359b0635ac29a8d90854b051c152819b016e43b2152c637054636c461a85d5010e00440b280e5005e07d46eb8ccf09920a8c6d88637186a021c0fa8dd70baa00440b2802f01ca333c1c8918f00c236cc05c86150dc6188c67682a30c6e36c461a81f51b661754043801102ca03946eb8391231e33dc1524db38b2a0e442ce851f0106372c6738dc7235a11444094cf7843e01846ed84fb05610a966c18cdd054a020c8e04ccf84c236ca61ac391231e051c6898d0919f630d40c68cf6986b13ec041814719fe087c06c806105610a8e31b8c350c9218dc61a82a3199e07d46eb8ce30bae15a42b285810a0a48e46ad90ed1a6734cc6724ccf828e333c68342a3986a18dc3248c351b7e07d431b85a10b2a0c1415151239aba34cc67350ed828e00442ea84c90335375e06b80d91a3d33b666c91bf02450a8e2ea808700220594011802f03ea0e442b491e1019a098427c80cf0992338c0a3819b0546360c6ae8ce71b8e087c22889368547018404183fd1aee35841518d86986b03142ea80111b7e059401781f5019230d467685071bad436e92791231ad530d606285d5002218dc6df8165005e098407880e503ea051c209819b246a0fec0308ce3186a020405c86110de217fc91a8d611992451c6c34dbf828e342a31bc6371b3535a60308cf31afa35a46e081970372368c31286cb0c8a4652686c5d5010e00440b280e503ea051c8f980610106100429a8cdb0242189436586170172035c68d4669a336343231bc6370baa004426486689b77051c8c446378cd202de062814723e600442ea86370816342c6e281650a6a00bc05b46698cd2474a0b0c5e302c136ce1fd814723e6018461a80810172185437186231b4614d40908ce69b4701840908cf2986b0fec0628061186a020c05c9169239d364e0cb8cf319ce34fe29a8cda9a2335f427d8d529a1f051c6898d0d8bc6343a676c5a10b2a0bfc1094c378536354a334cd9b246a051c00885d90baa19a468580872252059401180f1186e)))) (q (q (q (ReplayFast.packedGroup 6 0x9642a6824100f509660088c6918c246d48e68065069a422a129c025003a00442eb85f118d905862eb808904ba09840de828b036600941318ce3032601fc008814902c2104c06680dd04a631b20b0cce3032601fc6c3825301ba0334208918d1ac201fc0c98ce302c2185437186430c221bc4328820109f2158c2b581551a5e352c06d82172455094e0088c6918c246d48e68065069a43e2047c013011e094c0088c79019615942b480bf018e0d6c69383990c6e3722129c08f019615942b5856909f202fc063801319c6064c03f85a10b2a0d6c31081a5060a17cc3168d77063a199c024807b042a1ed41298d19235233641a6922b00c62cd432c83b721f5094e18e819300fe01940dc91870c8e190c35086e30c32193412c8253076e098c05c919701b6059c9108cd48f6b338c0c98d5519ba01948c191868ccf00446368c61069a2aa231bc0490a9918b62d08595011e031c05f80cb0ad2159431081a5060a199a310c01306b6175c15282a7009217c62c0854d8a4601ea047c0130b4216540478d831ae60c7417e835706922aa21dfc5d5165a18846e343999ae6360c2eb83be854f17642eb828703020a9c18e854d0be211f46978399195917c62ea8b2d13c60d341348c968a9b175468f8c9f1b1605ac23e88ba854f17546b58c9d1a3635e40b5834d08fa2332152c0110baa31ac6368c6122de0c744a3408f811e354c18e80131aaa17541ad8d19069a2cb423e8c8f1ac5055623e862c811f004c1e98ce30baa023c647815181ba01940c9807f1aee0c740dc81610c261bcc315864b04a6098c8cb814702ce05540a880eb176d05866c38d2b1ba6036c912414781ba4682047c01306b617642ea85d707ea060464785d7050e17642ea84dd1aee0c746e9847d11762cec5ab8b2d13c6023c0d58c968027342c00980c30022058463881471ada0a94130414782c217c46ed80131b2e004463882a7072202fc06385a10b2a14d40a383050a9a359c31b80490c9e368231bc5d9194206040b588ac8a9b17542a68b06828f004463880bf034a051c3e2460f803a01ea2f8c16121de004a0b0cdc50026030c0b08261006616542f882a70196031c2ce83d3142e145c1cd4161802616842ca8161060a17c415380cb017e031c2ce860f0f6a012431b481f8a6a486a3dac5a10b2a0c142ec81810f6a0c7440f853513ea0d6459a481f9a6a32bc0b5889a8f6b327468d816b0636226a31bc07b047a145c1cf45f1802648446e480130196159406185d90b4216542eb85f1060a18dc90a825d07ea0aec0c085f30766052c38e46378b4216542f8830500260a9c6bb831d0c6d19a627084be8c6f032c06385d90bae18da333c5d90bae0fd46bb831d076518de1d9890307dd17c600991a30be211f41ac85f28be306942ae43b38baa2ae455883b515550a9e03f8013030e032c8c68ccd231e36c41d98d971aae376c6ca89f906c613ec2f88cdf01d618dc29a8d6d22f2481c69e8043002a17b437986130cce02e48be80d3054d18de2f885a10b2a0c146ab80cb199a376c6ca84fb0b3a147c58e45f19aae032c6668ddb1b2a13ec2ca859d0a3e17642ea811f2446348423e8b710a6a35b48bc921502d6060447643b38b2a004c0658ccd0b3a147c06185a10766372c8d685f1060a2adc58e831d066a152c6b98acb23ae2c7a2f8c1a51add0ece00980cb199a16542d08161060a17c490a8ddb07660c74879460f802231ac18e86368be316542ce851f1bb635842eb85d907ea32943da4161802616842ca81a505fa0d642f9847d1ba5004e30781611a02344c334801302c2183c6898cfb1a1248542ec85a10b3a16542eb851f1a0e13ec2f8830507ea1ed20b0c01301120984008816118e20a9650b8da082c3183c009808904c2009400e92150b421654152839123360f4c40f830511f6285c5ac81611b952d662eb85790bb20fd46ed8b518f6a2b6e2aa91ae942f0384012801d0c9d23ee07085578b3a16542ab481f802648542ec85a10b2a0bf4098818306b2323438e42a58c1e004c2d0859d0b2a147c2f88305103e372c8d682a4903f175c2ec921507ea16542ce851f1bb6330c3dac5d5160a2c741da8ada8e3b226c19a889c8be3004c04485f104c1183e68580130e3a10443078d9a8e3b0224130802523261592307c013011209841e985f11b8a02ac2ca85a1060a3334060808904c2009400e825d1ba611f48a585f28be300bc01285a10b2a45922add1990129004e2d0859500260c143078d0b0be2156c38e8d971bb614d43da47c5802231c41c8806f0baa153403d804b0092464464688ee8f6b0e442ea8b07219e153238ec5d50e3a372c2f190cf1b8d1c762d08595060a0e4418e85d515622ae423e85351b1e378a2adc5f10c1e16842ca8013060a167428f855b1b2e355c6ca8ddb09f614d458e455b8b2a183c2ce851f0be2342c2d08013060a0c742ad8dcb235a2ada2adc5f10c1e342c2d0859500260c142ad910f063a18dc2ea8ab1018203242ec85d7157214d41da8aab07ea379c024864f847a01ea31bc01121e6322a2f8c60f1a1616842ca8013060a17546b68d7d0766433c691455780f608f428b43b38b3a16546b8851f1a220a9618d8ab6802735dc3078d0b00260a948cd83910766038403585571b2e153440f8dda8aaf466c1c88d0b0aae058418e80e100d6) (ReplayFast.packedGroup 6 0xc6e0fa8cd519ba335c0c680db069a43e4131826523ca336a157c083042a05142f581f5010e00442d0859518e231b462d829100c6065c1ad91b518c204841a691e522a2098c18290f9076e17ba12ed20900ce1f6467282af19d9048604181f5002231b48da8c5b18c2018c0cb834d02423164073825d0342320c1ff915a84bb00440fa8c5b00c6020c2ea912902ce06b431a86cb0c2e02e41fd83ff0992320a090c01118d631b42eb872718aa0a1c134831913b9023e07381208027003c0a2808f063608543928231011e48240088c7918d6004c29a8c8a833709746bc4155808e0052058c03100360e32047cd9b001e05140fa85a10b2a0c14224859d07a602c418d823d06b2145c0aa91e5242a0adc2ec85d707ea06dc047415587a60c6c11e80b1046e08540aa408f811e372a0aac00f028a07d42d08595060a11242eb815505121c9c0cd91cb1a4e350c6738cc506960e6607391568637003c1e9825705630384152c06900f5095e02580870bb21754668408f8a96023a0dbc1b70be5066e6bd85351bb502c600783d30162085411b823d024e0adc8f2815586b2003c0a281f50b42165418284490336055469382531ae505562f981f502ae051422485d90bae0ed46bd8257032e05541fa8727056243fc32386a105490ac60cb8d19197234dc906834b22ad0a96313812101ce332212bccd504a70d2c554824f139102c600781f50b42165418281450892021c2ec85d70162485413083f5005e434c90883590be637240dbc3b502a902c61e980e100d2175c0db835901620b120aac155157d06de1e9816d809a41da0abc06300ca33620a6c32113b9003e0078d0a816344ac14440138022321c2839218801f366c007835b0026482403680110bae053463c8d831a4e35cc1cc834d063a012406e8b35077e02c46e5854b0aaa2cdc599854d0af505460dd81ee829b05b4009800f06b6055c0c9920921b6175c1528d77063a06dc18d8235045a0a1412982b1029a03742ec85d7010a02a48cb83ef02fe0d94089838c829b004c9048d77063a17642ea85d707ea05343d887c1076a1e920a6c0132412003c1ad8157063608b411a821502da35dc18e819321b6457c0a6820702a2379a129c5d7050a165410a915f0b3a463c28a8257029a03748cb85d902fe175409b8668829b379c0a682528637004c007835b02ae48240b68d77063a06dc152806d00f61754153c0bf01821322152cd770e9a0c746c58d2f069a0a9a129c253052e347c06a8c96852f036c0698c9e84af019c3d091751b01094e05c86110de218241298d1f1a76327c0b5804304da0242129d1b121ed06de2ec85d50bae012c0249191009e32341fb88bb11860ed445a416d8026003c1ad86490826482418d4157a412004463682a504a602c62098648801f366c6e2800f00260f4c0db829701620384118920902da01b40ab856b1bb614d46a086f30d92157c27c8256852f0384118920900da346c069912b1939095e307820c836f004c904915f0766003c1e980e1032605b403685d70c160c740ab8579036e095c207864f0a16007c1cd4257a31e02e403387c10a6a37020dbc31d01c208c403686130c2e1bcc365864b0cca0a5c162826304ae47f40d981b7041a153402685351aa10a5e0c9834322e1055e070823106b20b2a007c3b3082615942ba8da10766104c2b285751b92004c1d984130aca15d415785472412457c262823101c20d64162920f063a18b4007924301c208c4036912b0be1003e18e829704c6154c0c980b90c261bcc315864b04ae47f40078005036e055c1da855b1a8e09ec654462d855e104c03180670e0633940d28dce8c4334ac2f8c0d31951154e1fe8db6898b004464343b39b363714009920906b20c6e2ea8d2b1ba635dc23e831d06962cb2157c411248d004e68580131b35055619a83b282a30c7440f408f95b62c7a009c08f0026338c0c9807f0b4216541ad8151018605546ae8d831b96349c032834d01b645b46e381a5060a280c554831d0ab2152c6b991c5055d05560a8801306b616842ca8155034a0c142628d1f06920c6a262c5a10b2a0c141a3831a854f17545968b3508fa097629a8de282a3004c0478ce3032601fc00885d502a231e46ae8d831b96349c032834d01b60a9c8b68dc702c2023412e84c50be218d436586170cae02e48ec8553042a48aa12ec3fb04b90a9e6c18d27069a372c1ad85d71ae60c7459a854b0afa2cda0a8c01306b6023c0a88d8702aa0584310834923360a9a18dc31b15510a9e69a8d190b3a165428f82a71a4918866718d6101b60d340c9807f1932100412ec06501120974131827921f2085c6a345f1899606c20aac01302aa374a153c4fb06362cca0b0c0890bae44e412e415180260d6c047816102a2094c03482a7010a0374066840f1aee0c742f842a78026023c1ad81610bb2060415381510baa132418e840f0be3282c6db42a78bae0a1c68d8c9d069a05ac4368259864622ca129c011191631ac6308535063a36a20a8c013011e0d6c15382a519c605443a68d6282c3338c61a8d551ad6482c6c887c10bc635046c586f30c82466c8ea8d80811f023c0448261037a0974131801319c6064c03f81611aba360c6a18d2700ca085c1a680db029243e20b0c013011e022413081bd0366009400e8161017e032c2b4856504a6)) (q (ReplayFast.packedGroup 6 0x22c1e6431b81160f42109c06d0425083e036820e841b01b4106421180da0842130c08904c1097e044825e863316b421f43058baa1232177c5d5091d0bae2ea849085d31754245412f80d604ba053c085014d029604280a4855f16b422242a38b5a110214bc5ad087909762d6844284af16bc17542558b5e0bba129c5ab0b99057e043815e82bb021c0ae4163810e058a128c5d50925093e037839c849701bc1cf40138762004a0fac36d210506de0088c82833700446404195802231e20b2c01118ed05860088c6882af004463241558022316a0a9c01118b905260088c70828f481403941218a860a1205cc54307dd02de01981f2815701bc1d0407b843e33e2009c00f0b42165405b800f01061764055834121d243ac19d80c30196061c0d181a700f6481c90a911104c2060413182bb003a15946ed80130aae02e40908d0a8173003c05590e921d60d04065833b00f6444415d85650186098400e8083030e068c0d39207242a098c00985571bb602e40aa40138022004c62d40b9801e02ac1a080cb067601ec88882bb0aca376c0618261003a48540d390eb21d200448b782970aae2d4203dc0ab0baa01ec583807b1a16003c05583410346055c0d38187002217642c6859522de2edc23e8d631af20a5488a8ab90c4a052c36588ad0c8a05fc08890ff026e28ac2e7830b164901ee00780ab0682069c03d81471a1501ee00780ab06820f4c065833b0b3a16540a4800f01560f4c05c804921d643a403d414788fa15740cd40b99a161764007818101560d041e980cb067616742ca80b9028e0526160823d0aca05820a3c0ab0bb2003c0c080b906820f4c0d380cb067643a42ea81490a6a376c2b284dd0576051c45d824f10e5051e0a381528293052468d41539a5e05ac65641478baa1cec1278a09024f12c450040b9801e0d040d385d90bae0ed423e8d2f195a05ac1fa889e8157003c2ec858d0b42165418081a3067a0f4c0559207242a44441748181056604c414b8c8d026a173c09385a10b1a0ba405c83b5110e2374185885881731754446885f061623c2055c3d30b2a168418080b90156051a090c5d502422dcc0a58c9311fd051e2ec81810b1a168409882eb191a049e46183211129048612a8551186502e600785950b420c048928147001e068c070804922960cf2055c00f0b2a168418081a30bb217542ce85d7030202e48cd80ab0a3e376c68585351aa6346c64e8d7102d613ec47683b507ea236205ccd0b0bb2003c0c083d30b2a168418081a3067a175409080b9024e34ba05cc5d90302175405c812788fa1c5c0988c8c817303146bc819b017232b2090cd2b001e06541e985950b420c040d1833d224a16740908153058208f409381618a2e376c0aac54b04a9054e00785950b420c040d1912507a6038406685d90302020c2ea81490a6a376c2088621231a04c464688bb04a244ca0a4c5d51aa632740b5885f043235ec83a8d38824303840ca808308fa358c6bc8cad00ca0a540b580d3226502e62b2816b05761c3c384401380223174630916f18ca3154075804302d6034c04881530c121bc4314400f802216842ca85d7001e05140fa801306ae0bfc22480b918f2365c6c1806906922aa40a492091ae6093c0908287050a012406e9144829302e469380b90026360c8c28d5d06ae16842ca800f03ea0bfc6738d9706922aa43c8819700c60a440a2844901b605546b991e504c645dc2ac81491b95055687f824f229d04864e48335138d02e6041800f028a16842ca81f505fe112400983570242092c10a80b913ae34846bf8063031605546ab9209045a436c6b68d3d0a6a09946ed82a322ed05561a9814513ae062c0318083089217541478ac515520edc8bb8263049e47946b640b98496085400780130242020c0a285a10b2a07d417f844906ae175c2f983b7076a0554904822d21b60a140b281b70172345c68d834904ca272205cc19700c6436c0a285a10b2a07d417f844906ae058439380b8836f347c1298d6a8173065c03180b882cb020c0fa8cd519ba0c6c1a6825c82ab003c0a285a10b2a07d417f844900260d5c2f983b7049608540908083010e055c67181b702aa073c0b2818704ae0abc1828319226e02e218cc1871a3232d491880e722cd02e606d834d21f202e45548615049e1b8c65d8623011d0c1600785d90bae1c9c1fa42af9a3e44ec1a583191551095e0fa8cd519ba036c86f4165828a11240db8257010e17642c685d50b4244a40b2802f01e2061417580a303e5092e00780130242003c12b8069049602fc03d42978bb2175c1fa424b801e095c03480870bb21754894816501e243540c241218b4216540fa82ff06ae021c0088c7118da0abc1488349024224cc8a8821d18d105561ad81f502ae16842ca8305055e020c10a81450bd6338c2f983b707720ed418d8197076602fc14b8d1f1a32345c87a92310c8e1a8430c85f70172035412580e702a90a5e0cb8ce303ea055c0b087270736036c1a680b921f2184413186f1232e18bc0b381ac82c30a5c0b083bf069a46c487c43bf993e34ec6b5826d0086156a1d9c1f502ae338c18d80870baa059407280f10766346468b8cb5036a011c0fc801521ca191a1d9c5d5010e0594078912902ce065c67181f502ae0e6c06d834d22610e6e0ab8d55197a34ec0da911d011d) (ReplayFast.packedGroup 6 0x1bf44da487395221b562a886d490970c8418f85c114351f9e2e0859b0e2e1f9c41cc839063e0c9444e483991360cac5544821896242fa40fc8b706562ca23f3c59b211a04643c081030b621f9c1988325103e208441c89e1108f1e6437e48398b621e0408c859b211a1f9c1988325103e20840e7835d02060a8415d87990dfa2d3c41c884589ca13ca41cc6b70d62155c368882316a620be2a8856e9047106422e84309043073c5a089df09622d1427284f30d5e405c8f485e5066615441ab82bb168d207e2d885c10f02166c84681cf0fce0c94198881f156a13941ac835d09e60ccc15d86af1576405c2a885e6903f279423b881386b20d040d384de8fcf166c08c8717020617041ac8341034e1f9c45188a706661bf445047fd888a1aba3f3c47709bd1bf620c86fc8fb3106422e84b1216e10c23d8c6fb09ca1ac427947818b8216fc2cd8781064a1ec438b88aa8f8b11743e0c4b10f7f47a426887b58aba1c023d8c32114511bf622e91e908621a2437e47a588ee128426d47818b7e1c6a3abc35906ba0ae41598341033e068c0be8139013a0a9238dc5c1156d1c5e08882568d971294365470f8232095a381c49d052d1be6078815c87b7152c2f3438f8e1e0e3c1ed88210e2e212c37c8477105d1be622d807f010612bc362c4830d3f1a6c370448f8d8e154c35e444988420a5a1edc49b0baa1c5c42585ab07b6211c2f085410df10f6e24d85d50e2e212c2d585e107b61af436287e687b7020c040867b08921c0a1c7c07f010601f43c0882f071e123c3fe84a3092e1f9c3d88820871f1a7c38b884b0e361e04417838f0eae1a7c38b884b0b560f6c23488210baa17842a187e710720dec810478189c2127424787fc8e371ff414b859921551a7e41c8377108a139c35c84f10cff174436143db80fe020c33f86b4871f0e3c1968780871f0f6c19881110e350e1e1c3801f071d0e261f3836707110f6e3d287fd091e1c5c42585ab00fe020c34f86b5104217542f087a50ffa020c03e83db0d8b150c37c469f8f4a1ff433fc7b50f7e1a72247c48f105e1b1424f869d0fce1a241bc869e891f01fc041807d091e1ad4410849907b71f9c1bc83db0cfe1efe344869fa126204a247c08300fa1a7c24787bf104212643f3837907b51efe34e868908d2106c21787b586fa20e23d2c07f010601f43d088210f4a128c24e87e7105e1ec6241869f091e0f723d2c3190b321c5c855884a8e2f1c5c23388128f43125c21083188e2f1c5c3a6c6e721691c5e41c86c10e2d1cee34386b109e2161c2174487896e121a393c42104b91c9605181848e2f1ae4422470f8e360c943df47098b5e1782381c53b10891be63ab83230f7d1bd621886f38aae1bc637785c88a77152c29d46eb889219ea371c68709621b8635284ce890712bc24146df8dce172236dc1e50cc1046e08d825c8daf11ac218810303091b3621082e88d97044c18c46c580fe020c24a849d0d891b2615d835c8d8b208435a87fc8d7f123c34f46bd810601f41ee46b98106020435c46bb85660d5a35cc4e70a791ad620d84848d67129c84f80cd010a0602356c49905d518c60d6863101211aae1e78dad06ce41f2350c04100c6034c350808f0c1332dc30446a182e2024234bc5af03e11a4e25081848d1b01240534683833a03dc0ae46818a860fda323c647058d19f607e815c8cd303840278668869b0d340c681468ceb07b40f782d304ad100e8208403205919ce25285e086e30dc41b785a88ce3446c885466f84420eca334c23d0549199e1a581468ccb1044055466185a2423232fc0e90c8119660d183408c5701ac3154657887e18ea327c0bf0679193613f85e08c9715041444649834e4202323c53f0bc11916077812e807700ec0394631a35618c2321c04d0549190602382e3020d18f61b5838c8c7300e40b581468c6f103c3134635881e092a2c6c091020e1634306462d8742446c0ff462b834603320d7d1c9035d18a620790888c3f187c1d94015a10e0052313c36521111896019838a8c4716ac2f0461b996e186a310c4510245187e322843f061d18661d9911b0741185e2ad83cc8c2b0374152461386ca0e321b5c36b06d216a2140c2810bc1184603991170741183e2ae84ce86074414303807285f70bec2cd8302816f007c05b460b80fa4552301c065220517de08a90728beb0a44915408f8316023a2f9c0690c6d17c603e8602802300448b744c38022130a039c06100e507e603281f8812b01f404a409180fa02421dec08307790e56033839483fb01940fe420180ca08020fdc06503f507fe03281fe8247018c091412580c604921ddc0830775024e03e80928783020c1e045ef8dd61aea2f6c6eb0d2517ae375866e8ba31bac35945cf8dea19f22e6c6e30cbd1636371861e8b131bc4909457b8de219d22aec6ad0d55156e35686968aaf1ab434645538d5a1a0a2a6c6ad0ce5124e36b86c489231b5c35e448f8dae1a02246c6d70ce1122e36b86b487731be41dc44498df21afa222c6f90d71110e35086cc88831a8431e443f8d96198221ec6cb0c690ede37983b687a31bcc31c43cd8dc216221dfc6df0b110ee636d8588802b17d400a43b78bda00520a3c0d700c2051a1d9c06510450e86075806322910e7e25290ac873b16ac2e840a9810a02a2176c5af05d9082e036820a8737))) (q (q (ReplayFast.packedGroup 6 0x34367678e5d012300e40484d0598b615ba244c0ff091134060da829b03f11a3606e868c99ff06f40f74cf988420c1267bc4ed006933ce2d990670bc9199628286648387070c12f409181a202440394ced81ae01ca675cceb19da219c0ea887699db07440e9889099d7213c43181d710a1199e0c6866699cf068c19f47ed99ce1fd423287ec99cf11ac230880893af13ec4eb4ce5894e0612671c4a304b9337e20d842e87cb009c00b83e50715337637386872125336e2d684788c6305c406986308c43066431043b782e2336a0dcc08103720eda66dc0d3012533662a180a499af01a47384cd589560324063806b00d2009c01185d502aa4464869845100222012668c023002e11cc08e41af835e01ca667c271012933362a884fc9993406c1d4903a998b0e941d3902899870e9c8264cbf89f6320a65ec295233906560c581b08027004c0ca4cbb9cce0f5c6f74cb9835e467a10bc2171c7132d62d790708a3b1c840d587de8a3314742cb85189963062c7964caf8b661792656c54301460fe21ddc363077532a60eb84f699270df420c8c93217d329641181030271328e27284f0994312643844797804e005c1c645678b82323a225cca100de01ac0348ca30ace39d46ff8e63089642e43c94567994242ac6508ca30b7e17042e98ca50e56149c2b38796994b01b41108fc49947032406384c68acf13e4064806f00da159c7e2903509f6414a650c0c9018e01bc0348027002e11d42638e6f206a0e341d29022993f17a464dc60f0e0132662e08252842f085c7274c9789361782649d0a3085d323e036806b05a20c02370cc690dc1185e2de8617217d1a8e20c90bf099e1a3c35146978d2e0a22646c01d0415322e2d185a70399321e24d8184990706d44ebc29d03f519e628589d689131224868455f838e082a221c3bd0abe110c33c40bd817a02ec1b38059006903ee07d812e990316bc83d469383021a4c07890d098fb01b4106802b019931e6211838a98ef0df4638c4e709e131b625084dc98d70dec2784c6988d2161e1be873a885b161c21684f498cb1b442b84c61830205fc02880a898bb154c35b447f895e11fa62dc5d10da53166159835c98ab169c8464c378d1e115261ac1d309ed18e60c48638986716fc129481d896212dc40e4c0d88ee42aa5ddc37f09e10f361e68bb78aae10ba5d1c4a707e92dce160834106ad2dc61be842e96df030c5b2c34106b12d66042808905762c725abc3b508fd2d4620d8430965b022c043849716592cce8518430965b10841754b1f807201ca58ec541050d2b6e24584f09577139c2794a0383ca0a22500ca0314023bb40b78e9e9407280c7974ab182da0d7250bc029003216bc2d6811c94173d147b5816b1d952826042808709420602501cee902e23a3a500c16902d639fa4fcc1c3041927d60dd822b041925ae02a80a8839725dc1bd896a839307240e585a893af06ec117820c872b0ff41b18395236e0f024a3cf6702d63d02481c08307fe16220ecc21b036a076247fc11504a923ee0cf815c8bcf16e42f348f18822092a37bc6f70dc9236627384f4919b3b842008ed6909711f41dd4091a3fe0242417c0fd21a11f9e02d80348f4b13ac2e185a88eaf03042b247258182083400e82a481ef067407b812e824b062c8b581248e37037c0544659894e1c9221dc5c10876166c12b8659063e0c8450d832306420c9438d882f10cd1c6e19283210eae220232cc6590e361f9a32cc5c108761e9432c859b04ae1c6c51d465988ee04f432c83588fcf1e942cd843b04ae170419787e70eae236445e47e7865a0cbc47d878110d51c6e3d2843b0b821c6c197832d0fce21ac417c359068202fc0cf81a302fe05f409c84a7009202a23f3c71b065e1e9421d85c10eae226a38dc7a50b7e10ec38d859b04ae16c451b84b1119a212c4418331135e23c41ab82bb105e290c36785510fcd23c64418331135e0ccc8f486ff0bf60d74417c2a1057620bc521484b89620d6419991e90e02157442548cd8b3610ec12b8a3709621e942df871b0b8216c42c585950bc223344d7833111060d64476d1e302fd1e9621d859b04ae17043d28327143122ae1a887c4909712944258a348f4b166c21d8257146222ac3d28b2e91570cb44ee832f11662cac2df871b0b62162c2ca84b111e21794380855d11da17842a088ab166d23c62aa8b3491db1294594884b88ba133a3d2c59b0876095c3d28a308fcf405c2f247a5865e22cc3c0c4770dab1284270443b8fce212c2e08a19109610ec2e08327155110ee42587e70f02040c2e085b10876044c1ac835d06660a841a081a70f4a1b5415d88ed11e2211c47dca3b065a2792478c9e1065a28da476ca35065a277a36ac6d516a62d1c4238b648877212c2e0843b065e226a46cc5c111b110ee42587e70206170451b8883066226bc21d8a35108e28ec46cc3590682069c46c88dd88ee174a46cc5cb09bd10ee3f3884b146e1e042d8858b0b2a11d44538a3b096210ec2f088cd8a8222ac521443b946e28ec2588497094610ec25f8a33147a118c1bd90269157154484e484b8fce170419283211096044c44048a7893a1382425c7e706420c942e0884b110121ce02582a490971e043f3884b06460c8408185c10b620d641ae833305420d040d387a5114e0aec4398a1f0dfa2882453c9bb136e) (ReplayFast.packedGroup 6 0x21404583f497f301a4035814097d32fe4234846f17d12fe65fc846d183543ee0bf80f702792fe65f0846717f143de84485189837117c60d4be988c62fa2843c4a5022611d484383188d3f1204256869ea1eb26dc1948a4aa1e7159428a4d3b9a761a9a877c3b5208129e625884af14f143b648d83291201439607b81389ed340342668f68a1bf021c0428182a1b716dc5614945928a0c1c56850d58b6e2bd2840c4a52101183e231860ea1a716fc86550cf8226061285bc4b1171d42b62e191f6a14f15442b650a3962a0c24563509f8a36145c84ec411211112160a28484a10311d484050978a4a094a84ac52507393e7634486d288ff106c23f4f099f3a1144784508b87261f92223c4e5108a1abc2459017088a1bb46ab87e5088e431a843c5992195420e14990f8a06b408c81a83a51cdd420608982aea0fb14fc311507b86f6408a4fbc32d13ed360e2578d82921b075c0ea890ca0ef170c27685a8a0e7014406f80a4a0cf12dc2578c1a9ddb168c2cc8eeca05b0c34490502794a20ca44df4db3865e36ca80dc30b12793d9e252811304b93cb683785c89217075c4854eed8412147a74ac4b71825229e23988a6910b3a544424ee9a12e42d2770c2b705153a7e20c8e9786fa10ba5dbcbb70d6d36fe0eb81d5120d22166df88670652221274ac327065e3a525b8c46916e13a56196886c93fb0c9c4fe4e8f86ce354273fc5550b7217926e3c37f0e7510be6e3868b085d27f619689fc9ceb0ca44e24e63864e2eba727c3271765379e18489629bc7162c2c785149bc3127c26c4889936a0cc44444da39b461ada6edc3311121350625885e489d313a42aa8d409baf119c5f24dd38aba12c42674dcb8b860c026d4cda918ed37262e08dc09b8f122c6384dc5861223426e0c52704a536fe198832b136136ee19688709b6f0c9c19689f09b670cb443b4d7795e235dc50f4db1861625826cac3091b2935866d88d61113136c6195832f14ad36a683790b49b47155c21b49678612259a4b7c30712dd256618589589b430c3448e4d9fa1522a726cdc30916f9365e1bf909086db0db4204839a9b2b0c1c4ce4cd580d633523b2ce8f1d2e178c74a470b8e160cbc190870c8e171c2c19287649b27119c2e44d918b7e147a4a1c30b1285363e18589409b17032c19f49ab93562ef26c3c4d1212a17226c1c4b11811046e25183850235360623a8296966f0c8459b4d69819635a26bdc3271af535fe51d831f14992d261908b489afb0c3448f4d7b86422ce26bcc01f03e135de1848ac09ae70c9c5c54d7186122b226b7c2b3051535b625b8a7a995b160c2e446d7894e1b9c34386d6911b0c94446483f995a20fa27fc21909fd35ae2ab86b6881b10346b4c261006636b26b3c55121b1358e1848b869ac30c9c46b4d339a6610c26aec40d0ac9356e368856c9aaf16e42a885e49aab12bc2588bde88ff11fc853842e9aa712dc60a4d5180b60e326a3c32f113926ae1838309135504ee23c813a8c8b19140a04b299a8e0c841938b289a8f28d418f8a489a87119c86c4d41872613f269fc54b19e534f619a8b6c9a7717b422947bf83561efa69cc105104534de1be90929a6b11a453d4d338aae1bbc85a4d2fa112147a690c11f08a9344e2ab85b70de1342627386dc9a0f0c245664cfd86122e4a67dc309172d335603481388bcf15442f34ccf988e0c245d64ccd86122ea2092c063024932b6190832f1185225e44b8325148519fe33f84f292cf0c2c4b3484d909a32b2664c46317c5223e447832f064222f2447ca3b064a223a38cc77b065e1c62662c889064a28d2459c321065e0c9c4594cad910a0c945184895947a0c94448484d86560c7c441483f94820c9444a41af81ae06ba221c40108851a4e25086928fd30694097460b81aa182a22bc5b708ad1a5e2ed86968fcb16e4666407b851e01ea3c2c043199d06e603281b88f07331466441d9807a0762243c41d090d17d606d85f4876f01041db4759894e32b2361c1a3226917ce06e85f2811f018c04745f181a217c20a7c07f0baa020c684908f1a0e020467e920919f6053c689859d0b2a1b0a3aac5d502c600c489380cb1b5a067c00746c7818e01a403781650baa032466a84c9036d12260d084888c2b012430a455380a607ca247c3cf073610841b3825c87bf123c1ef85528d8713ec28f838e87bf0cb436386c3010601f43ac83df0ea91d66361808300fa15041ef883e8d8f21342a08758891f154c24783210f8510b6150835a85cb10dc21782e50859123e363848f0d871b0c3f28543065a1d52363c083010214ea361c32d0d8e150c36187588edf15c43a2c2a106b91b1e3f486c38d72139c36185d105be13ca2a9c6c70aa61d143be87830d72139c3b786c28aa7020c03e85430aa51dbe2e8826f09e51b1e041807d1a421e1429f85538f061dbc3be83df8d721b1c2a9837b07bd34863c18d210f061b04695c6d10a9615ba693c4e518d534962928c329a47139c6354d218d721df268fc02f003607c268dc1bb041d34662d2851a86070c0c0ff4cc18b4e0c02599c22b21cd1916322814283f306d410c81f888af106422b481f903e0c7c19288c88fd70c7c19288ca88af115c2308b3288af118420c84568e471e2c42187230fd604141bf8cc09a2f127418c4d118b86093a687c0e10595330e7388cc3206d)) (q (ReplayFast.packedGroup 6 0x12e62258456877f0efc22bc3210f91113e36385e0889b125c2f043bf804e112c36384b1095e201424b8622876712c43c9413f820a10da013c0271011017e25586f6804f009c41683bf106a01bc036806b0f2a170c17d805f0666147c2a38d4280bf01b403585a50b2e0c02013c05f0ef6009c3db405f8f2a0efc41a8661039e20a427284f309161bb423390c6804f1e54036806b05f60ccc01383bf106a16dc167882908ce139486386f70dce113c36e402780da01ac013805f0ef61e5417d83330f6e0b3c09f845b0e7a0efc41a85b700de01b42e486f721b21b94226854709f60ee441684e323e1017e09f83bf00d601a409c811908f1009e0358069027201ac1df883500de040c783802706121dec08c84570fe9009e037806b00d237ec06b873d004e1c1406480c700be131c790818f097206c4319862f238e47442c4919f07660a3c7858f0f240e3c4209fc3bf106a16dc0358069027e040c38c87ed0fe91c660358069027e046408987188e7b01ac0368f0c877f112c013873d00da01ac78487950b82372464c830110661494166882d1052139440485bd0726113c1df84910fc93c267848c990f293c26037806b1e3e009c39e8525105a0e4c40440278f2a47cc41a844b042a01bc0358027002e00942b390b90ef607c441481d508ea20243fa838d06fa3c228f9d1f3105a16d4185877b0f2a0b4438782570fea040c40487ed8fda106437a45398d621b0442282498a72073c1248284a3e70c2c3bd8795191f170c64751f18b86147a8f7c7ed1002117441a51ed879e14fc35551e78a2208328f2d0bd03e11a060518680a277129489d478581aa1e12224c497089132e62e08c0c87e7035c65c43f187e6177c1f841238316048a0fdc073000a07ea859c04d2165478615c80cca3bf079484645fd8bfa39d268bc4731a2d47760d584d0a3b715a42bc46f78dee42d28ecc05500b205f28ebc0cb0ac90fde042808b07ed1e0e3c18e76a3ab04ac1804fe78b86081c84f40dd81ba02a27b0cf611fce0d4c7b550a3a14628928e9c5a50b2e0bfa872d0e502f9437e2e1851a884b108421290d0a0cf129408990de9b2b0b648684a69a0ce36546174a4784c20a224b7c96f14d125664ac8a46a39f0b443d251cd863e26ba8c3c46d230d470604591c0a39704440c251c981760b128e2c5e123ea06028e1c4c705dd30460cf90d0979f30445e78c24a3830d9c01a49e5865a0c844f2412381ce048a88fc033005e1754868911f019643f688c800e9fe3169c12b4feba1fa0baa724ce491fd60e947f851bf88160baa64bc5d5192d05660ac8304a37b04b40d451bb92fa11a44ce51b78b8646a42d440f581ea2b428dac4b116a9110e29a8442a3630d948d74cf199e224ca3f4c7e90271262e4c5830717353fa67f48a4b21ff0c2c4ae4d7da1fe35f452451af85a60b5401a51a985ae46a28c8c06d232146b60d28140a3530b6401a4e659c021144732502d82ea050a7f4c309205936562588c109aab35547f44a4d9b2a29328d2c419180d468e0ac817ea343107425b90bea33b445c1848baea32b46545c6519b81462e8a8ccc11104a9465e19a8aae975f446c5c68469175d446e236911a9ec30d241a58f609fd32f8425b8bea9ec73d8c1a483531ed93d8e7f4834b1ec546564be830714ed03d619a8abc81e703cc07a85a88d03129c3404db189360ba26cacd951b622eba526ca93124a0c345265193895e42c28c8c06b018e463e19e82fa928b440c4a2518d86f211a48104945928a28ba88eca57154e0aa44975103a20644728c5c427073545d68ba8b8aa313119c54049ff88da119c4ff4dd788da375a8c3c46717012f7e236846717bd461607b817e8a7b09241d8853c867f02fc19f49ab93562a928c1c1d703aa24528bec5310a2945ee2cd90aaa2f30d941274bcf876a2f3a607c41b0832303a216c3330859341e68383091455341e6838a52a2ef170c28b5175861229d28b9d1572119356e3588d5aa29f453c66f47458e8a15ba8b8c47709c130d61be8c349ae335c4513426b84d642d28b7c423213d33de2758cf6a2db13b4102851aa2d741dc01a516988ce29ea8b3c38304b9459601981eea19b433422a516183a641ba8afc79923d1456e1a884d0a2b3047c17d4c37986e1b928abc1e103d200d2133c54b04cd33366668a8aa2ab0c245375151958a0c24511426b9b8e1b9a133c2670da21ac43608abb04d614e2837c5c920de2aea8a7cd6b11b11afe35f83d8a2970c1c4ca4bd186f62f428a4c09f19c9242e0ea890a8dc311a4370454d8a9a1ada8a3d1a7157541f6253907ca28b17ec2b65143824e0cb453c467fa3d20d1c268426f80ae0542133c4e70ade099c137867f0a7127ee4fd8a54a27f12bc2588c0e824f12bc093513b822611d418c49fb865a27ea85bc4af216d14e62738538a273316c2b8513798d2356a89ac46906fa106c2174435886a35ac638513388d23a5a898cd6b09ed44b6081845b086144ae1bc9020a24f03042635093a24e133a371c4690dc6424a858c37908d242c466f51298962355a893c55d0db1449622286ce8817102c1cd51238b6e1bcc8494e7586f2424a4fec9fd1cea295a88ec917061a286a88dc46f1705445e8879115952611a453b510f88de11b45365105928a440e184830b126543fe184830b12b543f620584c69837) (q (ReplayFast.packedGroup 6 0x11842184a03810a0224501474b86420cb43a5464b810a0224325444f803200ac22781f0a2270314061808b010e470a838c54320e143362cd85a50a2938ee1038244963b02140448b1c9a33166c68c4e2f9c5e14d471d50a5840e146c2d282fc9e5b07948cc4d1d8a82188a010c289004246ca677c5b70ef1200601884270d5a200417447799e5a31c23afc1130cb10f1606f80a68247177c2bc401585c20052073c615027100562d585af150a3c2c00a85af06ba292c68e85ad0bba16ac091835301ce34b2091c5ad0b5e0d745258d1d0bba16ac6c480e788f2011e02f84dc802b0f142d78a21020600540a1830d0ef217742c585930b5616b423c84dd214a0bf41198dd4802b0c343bc8f0b0b16164c03b8231046e08f400a910b060100561a18f0b0b5616b42d78d77144e1d8c3af837d1bba35946988d4d1b5e04d40da8047071a33bc1af80e7002a048a3bcc5af12410f1678590cd2226038403485dd09ba16b42d785910ef229ac53e8a4b14f60d641998a21067242d406686f70dce29e435882e9078a296c540837f18e1444e2ee90cd09ba040c2d585ad221b11e40a1510b826a377287fc2b30c2943f613a90f0a19b3c2c2d78a4b206f40dc1ac50a5866612ac78586f6a08b137423c4d1d86960d2468e5039a3fe17c281bc33300bd409628f852899b716ac66d498b93160c2487f4fc98aea14c269ac5ad0b5e34d45354fb381b236127bac46f12e93da65ff81d512f928362d585af128924364928a8b03a626ea0e8c90d141a07444ca4c5d87c2317427b41bd8b5e01340f881bd03da176c30a816d050d3c462d685af17e225d40ea8a6c9e1f444c2784f0b8b5a116c2ee85ab09c22fa2784c3a91b4d3c1e06e81429e0316ac2d68be89d1b013c3094dfb8b5a184a6c0c6150285359e8a383da856b0ad4145424985420922339c5ad0ce50bc628f855f05e216a26adc20b038a4232079c0f30069356639d86de9a870ed418d901c8c4b00743124d3385a6423210fc2270452085e89c84f680cf019c10b8e2a80cf019c10f821b1f31019e7c782251f65018e030806300ce37ea682c191031237da67cc5df0301205e4048225102d11362d685d5089917a62dd90cd0bd1335e20c85bb23d212c422e90cc82bf1254250815e994b177c14340dd80920372650d0fd06ce003a64acc7708da3cb2648d09118b710648524b57883a2d5a5a5c4130ac92456252825c917b154488648758a4e174a424c84919ea05c4648484982de05a464a4835934624bc0eb8914906707440e98a9a901300f4404482d805a0e2a414c039008638aa40bcd59055520560c68f0090130894039480588e6050a3e7c01b0f9d20060d0815c8feb0bdc1aa47ed810201fc74647df8a7e1d5a3e7c03107151f26070835c8f6f062c5a5910a8f633da480547ad83da05443cec2d100ae095a3cdc407099d1e5e25d84d88f2b2afc1848a1c8ef7016c0f94775a35e00d408582568ec310642308d328e8b175424d86228e5716bc8e747198a96356c55d470586f61bfe2b68c5b09e11b1e08c82548927124c21685e48c5f0df423686099e5a13da2f2c5511a0a21122e2c1f50a3d147646788610a3a0acc43a8323117914761ae88ce89c70ce41aa44b989221bfa249c7b10bcd0926273848b0926092427944818a9616cc1ac833307b61bfc2fd874488af1754650445587fe101c82241c7838e083a1dbc3b70c12023a227c2b703e5112e24b8cf8876701ac034879480f701ec1d98027019316dc258909880f70ecc5fc807b0b8e116c06480c7098e01b403584790f260bec18087970666169c37b876109710ece22583b30ee9112e3bd844b08ae1e1a1f2c4e3004d0ece19087ac80f701ec22d8bf880f7120403d844f0766112c1f2847908aa01ec22783b30192031c263844b004e01bc03580691eea1e5428e4455889e0ecc240844b0f3a170c1c9884887cb032406384c70896009c22a859900de01b41f290391f9220042f287010aba477436587208903113c1d9844b102d0ece22780270ef6205c2e083b288ab009c3ef84810895113e03d8455089e009c240c4b10f9d1156184844f004e12c43ba444f80f601b4035844f061218ba227c06d00d61c643c743bf81ce107c22a407b8f36113c36383bf0616032406384c70b8e16c424085c50e5601ec37b44818e0a12023cdc02708de0efa03dc06f00da01ec28c854719e501ee036806b00d2148c2e4879b0dda3c8c7e28e6f0bf6065c03d85708f2f031c0358069004605743cac11302711206036806b05f5052e0a58480889f113c3bdc4b1004d113e25c86c7077e01ac034879306161cd422781408ec3125c182444f80da01ac17d83330b8620441df85c70b1601a400b802508b6359c40a82c1047e11e40f984970a82113a39ec41908a51c6617d870586661bda363c0270eea12c41df846500da01ac317c6f706660bec3b043bf804e0efc3c3877509c712c422543e580de01b431743bf804e0efc1f284e30192031c2638801102e47bc037806d0d8e18be7e490390c5e17962d885e509f61e742e188488d8f0efc1f284788c5f01ac03486fb0d0e32921f2c3e50b9601bc3cb8cd70b2f40dc1d290248973009c25884af10090f962e080c700d219121dfc599004e032406384c7077e177c25c84e3096212bc40282e907ca3602271c4b1102d) (ReplayFast.packedGroup 6 0x29062df90aa88e311c45209189154911c62388d9f0af2290455290b50dce1ac47f38523152e2a7427284f106fa229c5394fe794822a9485a86e5202e12ac862833306b224aa7c9c5c32149367e540854714822a942558cf31482119c5524a65893e1382520ccb9145511c625585df0a7e2a5c5328a810b76290455284e106f6116c2388a7319220e4c6cf4a418a7e299454b8a4108b609ac2398a729483177c27049c188da09aa4d5c9c1064629024b3c387071a015483f492b9356259c495830d14a531465168acf06122c9a627cf93189e15546284f938a9615446264f698f3a1dd20c6c18f031a1bda7acc4ed04c13d562728d5709721f9279ac5510dfd3cce25182969e230ddc6388c1e9ddb45ec8464bbb89ca2eea770c0dd02713b5e85e8661022a0542760c46520dd3a2e1bb8cee9bcf0cd48f44dd1894a06125e1c37d06f62f0a37ac4190b6e1bd2436c18b028d096612c886d063e21aa12cc32904b13676198832513dd365e03791b09a6b05740b181a105d1072e69a81cb12d9011601c8043008a388269ec371211106be0c581ae87af0f5c7f941cb86f2072a69ac37d039534b62928c989a3f469c6384d1587f212646d683f09a0708c41064cf59eaa3a6c1368f5899c33a2c79a826d1e650d36112834c90970ffc42546678cce0bea669c2d10e5645aa659cf771e9a05ac76b40a780a2029a646d1971585320e8e18221043238aa024c4bd009131be017801b03dd317e29f906a98af15040f38ee098a7108c7f34c29870a338a3cec79d0cc10bb6168811505d909a62a1828a84cb09a47628ead04ca3b02605cc0b096230a261bd13f18592d5e2cc85a705fd1bfe27286fe8d7f0ed435f8b56968b10842d987a104ba116c1bb8778947715242b64a3188c2365a4ddc9bb064628ea506d1850271267601a854f070624524c5c543233509a61348fd104da3e62134c27104d23e4a337c19f02f90ab68a0866e851b0a3415649098f5a2cca481c575059511062208606855b0994156466586ca199207fc0fd01fe23ea264c47b099123ee28685130b5121ce16b8eed20ed07260e482609013036440448498a1608323f3c273058d1c9608f81388d2f068c09740ab846a02aa333c23106a9197e1be89088157142c39280aa8c6302ec152458980d203840664291831a0a442c4461b86d61f9a308c1bb045a0832301c2310be3323415240058b12180c2ff800519d9025e04b8184888740841d28e6c86db00dc191832914610af669e8bb285332e1419a8b4482b32b2419a8ab4829b2b2c19a8ab68253139428040498936056201bc327065a0532011c129004600dc62f40238b5616bc15b82bb128a00dc0118f0b1a59008e15b8049006e008c2c58593026a334c18082ff0532185468a8cb30bba061447d8cf510920e8430d865e80930adc15e8872806f04a463d85f1026e0adc01b82bd04c60a94024836c8533013422140378be20a6409482b70576098c09a811f08b6283409982f718ae31bc1a58015031a184463191530886314c01b86308c2331bc2d585ad0b5e0b8c5248a57083216dc64285751912178c306cc37216917c62ee84e11e023732221c5af037607c214cc299025231ea14cc2990262331c14c82bb056e04d4221811f0b16164c2d585af128a293417e8333002a16b42d785f119ae35f22f8ccd70b5616b42d7919488871774270436d994e331c3508ce885330adc15d91f282530a642ee858b0b2616ac2d782b70576251427084dd025204cc85d82fe8253331c09485ab0b5a16bc15b822705c6249c497891f124216dc64a892a85330a6403880230b5616b42d7836d088644321b6ccdb02ce0aec15b85af0b5604a41138945007a01c40a0812d06da34b4333833d1b390db62d5899d131634d21b0cde7124d0a66094803d0b5616b415b82631baa15d429784f9194e376406882991abe142c6da83a51b4e0e1c1ea85f10c1a471c1b0429981a20a621b0c22700e50a6610d919f0c7e320a094c2b706da351413985410d2e3514139836d0bba16ac15b85410ad63754297857509f20d846538d7507f237641d28299025236d2221c05102390e2602a85ad07110db613d8d4486c347bc6d3419980b20472094c36d1b860d841eb8442804704a401782b70b16164c01180ef057616bc2d58945060208340788f111a3e00c400d85ad0a8206646a2803d044e0e348fb8d030c223382094cf691e21008e7888071004604a409c4199a3ce142c2bc40238b5e0adc2d582bb23fa0adc2d78d1f1a8a3c4415b8023005246047b48031003633a490185ff00c216ac2d6838d1b4e37542ba852f1bb20e946da8409081e142c6e18dd11abe066414e8902a4073c44018801b0b5616b415b919f1baa357c1c6852f0a1647fe6d391f7874a36d27b4c0d71a513c4615b801b057a0a9463d499d8b5616b42d7899d1e2211742328a769e2326742d585af23ee3c424cec5ab1ed23c442308c3f03aa26727b4c5ab0b5a11742328f68a3e7162c2c985ab0b5e47ca8fec12b128947de2308a92a3eb013c15246978b5a0a246a88033003e1a5a8f9c301128947c602a8dfaa3df17742d6838700b60fd48e7c3670719470e7c782271c71451e19a8ab29237246c6df8962963b11dc25f4767803a00cc1c6474b86121ca23a3c74b0ece0c8c3a3444f8c96113c58e51398832)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1be2f880ab193201342f8908901820a94176840f009e18540fa80ab0a22144c1ab82091bf6133409a82ff1f4a01bc0e182651256311c32f82231fa23ff429a8ff4899b137c82884cd149937ee1048615009a09841414631809618c407945f1a11203042f84d87936a277e19089de8c4f178c80546119e523dfc77286a11df108b6003800e8203101c2009040809f0d940278069020245e4116820704120a9405d812b006908b60278365020245e41c68dfb211204c409a80cb025e03e407d83190bb223ea080d179045a013c6fd836500d20e3431380c5018210241528205006a374c2a7861111f604048f1800e8c23374c0e2813c845b013c11682a5040e45e2116c36501824222026c1bb045a082c3088eb91d222ac402682a50c9e361a75cc04d037608b40f84e91845a01340dd820b02624792732c07d01063a4272fc0c3067937d6040807d01063aea6d0c54f04b9366e49b8aff061a2b0a6c3c5c31a7d350e6e982a29a7f0b4417f4d3b8b6e3b021b9c08b06e63da2682c5d50b5210a62148d049a1312840bf4d05884e00d249ec32b064a2aa2074cb1b127a0c3456440d590a6227418688b08083035402080e886e70dcc395496f92de2dfa3dbc46108d62602075c0eb0f6d32c61138cec919732e446788cb1132232465886e2875b1394345821b8916123424884f5075a086c2804cb186fa234244cc5c1219520561928321113106467328e7a831320540c481911e0520566588efe832f3414701818b1be9064e0c981910316065c7974193902a06240c98f04902b205477e4cd983ca0952055c2350156142c019820c995f067c33e490f961e0e4c57a465f8cbe243a643c4e503aa13d2623d02b1fb214d480f44cd899a3dea079c069009603ca266c4cd209921ae190886a98730bdc1094c2f8662277a2c6c1a306b24802074c0e902de16325e7cbcf02f930ae0be8185093630425eec67d01fa031c24c8801235d2f4612a825703ca185432180bf0cfa434424d91ca979f321c6604bc9810201f475c4bc78b36169428b4bb39a7a147a5afc463083a12b430b4b1f88b604f2416c01910590476018801f02392c1e0ef81e700692b860688b1e812b034c04a49599b36298244bc9a317660c1c54d488b92b20c246d04795988639fc62346f18f2a2b8221cc59b0b2610e2354c89706420cbc462453781f21a5a21cc5a10b4e0722175cd3505d503f607e8162838b0e4422d847303ea422420786cd00de0b4c0e282d7087214dc86a8af50de22c0229bc5a50b36093c84f845b03ea422420786cd049e0e4429b8c2b160e288c18584b1127234fc2918b088a6f2abc1908a2088a728dc192888a887307d4844840f00de0b4c16b86cd003a114c23a853708720e2c3548ae121de350c256837b183d1aa66128bdd189612b483d443983ea4224060840f00de0b4c16b84530722116c23a85370b4e128c21c825d06ee0eac336848d0d621aa426784ad1e22309229bc4750d9a14ce5af83211511114e23a8473162901be5e3847308ea01bc84480c51ba614dc5e4845b179e0b341c8841d0b6e12dc22986910ab61a6c36e8701195e14cc8314bc988b62f3c2d38bd10b66304c3bc837706f6338c5e44bcf979e305c5e8c4af1fe52f3e1c885b70de3107425b86f08a6f116c1c88537184a2f44623453783ea422420786cd018a116c166839100de2f3c20e853714d216ec22986911a1230fa29bc06f03ea4224062840f179e427422d85bb059a0e441308536979f1b342d38bcf185246bc5aa8321150914de20e84ad08a61a4434d86dd20ca14cc29b8fe2868f1bdc1a38d86985716dc20e84ad0de3114c2ad86f097a3107425684cf0b7634ea5e7cbcf14d2410235fc4ad0d7d2f1e0379089018a374c0fa840f0d9a11d4239845b178e301c61786cd0b4e30ac6138cef06ee338c5e84bc783ea42242078475213a2f1c61c845b1dd130e63668c3920a6410429a82611fb52f1e0379089018a07d420786cd018211d4239839119b229a422d90b50dda12341d58bd11b0612c41bd8bc697a32f446134dd3821a045c01a4cd98d9a11d4239845b0b4e10e46718c2906ee46a466c84b115e533666138a69180e33bc6154439894610e408b811307e233641f74d5988be374a6a0c5bb1a8120061e38800825316d40944797892a1e5a1ddc3fd0775115e2a184568c070384301436d84c60db2697c4a322cd348604291209a1f08c46874d0184323402366c4970d991fb603e87ec998306748804cad80d242ca391c5af0e45327e2df8d2e9923126c8d14c6b85ae41da1b7c36506de09725abc1f507e92a968a88b0a951f01541b383e707152a060cf91b294a71664660444394a6110c1d383a31cb5294e81990190752397a4d5c37f08d63562374c46f099e1a9435386b10dd232b463546d788321b5a2a6c54d20c111c623891f914a5183e2588c9e88e3183c5528471151e0324540460f950211c454784b11356183a551c2bf06b92a761be8c90952f0e4c2588c9093571b244d54a73882e34845ab460f954611c4547860f0e0244a454e8a4108ea2a5c3708a728c1f11c43078a8e9fe711bc77441cd841207326cfcd9f1a6d3f9e23986ca945707d405c4471950228ac2388aa319722a946c986ed0bf647e43b78a529b2716ec6c94d139a2639d2238c83f08e231b26cfcd6b09e1) (ReplayFast.packedGroup 6 0x9262d782d11a7907ce1bf89ab0b0616145db84f08307371c36f416f81461a040c183b1090904ee85c912d2179031e2a180a3051101ee2fd82490add01b600b917280d742bc8ee406987063cca013c20922ed005e00b861100f6005c2b380270f2501061d28fba804f005c30883e5002d009601e886c802f009403680270e3e005c39a84650b6e172437386870082040c3ad84cc808301b438f806b00d2010409d401780da005c3938239018e05bc0f9875b07661c4a0b7c06d0855031e3938017047205bc159806d004a031c215c50d00f5031e013846b216a1b9c34380c7020607ce12a807a818f208c3a983310e2901b600b872702de031c03682390e1e07ca1d9c3250f5107ce0128bf908b642d4393816f00da0acc66a81030be207cc3b8832d0ea107ce3738687086e0df40b782c102de20f4240883a80db1c7c0128cd502062fe422d85f10e6a1bd439840258e4e1c7c3a1816f05661d74215832d0f0d005e1d9872702de1c7c3a182b300da01a41218017004a07cc215c72702de1c7c3a182b30eba1434198872087672fe40b7835908b60ecc87590bd0cc2323c081811908550ece22d816f00f63354668903718d903ee24f8708808305bc1d9807b008203ec192870681f703ec0b7475b823201ea393c35d02dd1c7e0b7835d02de1c7c15d821500da01a400b80250e4e38d410c81ef1c491c9e10a806d002e0094113822103de3e2238fc21500da1c7c11085311f8d1c7e10a80690a6239c2387c66116c91a8611382211f191a3610c8e288cbf0e947b9450d80d601a4286463186fa13946cf461188ee2fe22f8c47317f1165e24b872680cf14ac0334269814609a22bfc68b0a27139456d450d822204e20b7d1910f1a0c7c0b7442b885620443b087fa8857431c37386b10d0e10aa266c73522721cc2215c1cf108a203c89c87f8881313941c984f10ffa1f921dbc21d1c3d0e76520852c838b1504384416f818e01b4035918f0f1d05a66d98ddb137903ee07d8069100a01ea07dc5ad0e1e0954020816902de42f466c85a70b42166c2d282d508b611d407d9157195a07141d980b9018e0e745b983b6873b10ac2e4806d0ad60e743ad8408885716dc3c94409a28a1bb21cec06d0a520914150839d076f0c9438f439d873a431c2e485b710210e7637685fb0ae103ee66c870f0b4e34bc07d816908ea010405c8cd90e1e169c69780fb217a0e742db89cd0662228a1cec25519b21c3c2d38d2f01f605a422d8041039e0e74191832510de0dec43b439d86460c94304887686af05b409c422d9f5e0884722421b8232095438782d506ba05b485e8139040b1a5c1ac41d18d9214c20b7c119217a2dba0b4c11904aa0d740b6814281730c94191887e8083229c02040ab86f61822020c70f0b4e0464020891505aa097424b816319c602e42cd90cb04aa073c0b4811919c6046485e80ab03a105a65b68b3f118e0dec62e8f4702de3bd207cc5971ce102ae555837b1569010608c90bd16de1c3c2cd90cb04aa073c16a85a701560b6c1bb805b01f2098c66c81691a5e08145b68957167e317427b808d0d621b4410d8b770a62087c77b85711ce20874020820b17a23cea10dc2bb0a82098414342058172046412a90bd06ee073c0e8c46f156a18242db8aae82d31e3401a40f98232095402d90bd16de1c3c16a80ab01f205a43dc803482d3046438785a71a5e03ec07fc9e7066222fa07cc11904aa42f45b7870f05aa169c05580f881f7046485e84a502fe061407b8ee081f3016c1bb81cf0f1a00d46978aab01f23174252808d030903e64e38331113502e608c90bd156502ae169870e809f139410d404d894a0aba003d0890182144400380ab0afe08c4152804b0c2a013c00390890182032c05580b90a2215fc11882a5009615e42a0804c81e70744486404d8462180c30a804d015619840798ceb1f4903ce0798e931dd605c479840f381e605bc0b58eee81e73a040b48ea081731444055857f04620a94025801b0c2a0574027c5790bbe0612003c04f009a001c11880f903ea02e42ed85dd07de099406e40b98a22001c11881f5045a01a403b820501f2021401a850d0a26013c05580f301fe02e407d835704a611e207dc39d01f62fa482640b99a121a34878849f01710996904828481f303e484440fb8a9e350a07cc511000e08c4204822d040a01dc842840f0196081c02780ab04ca04c409a80fb01f20e7426f82a311f62fa46e64265809e10242888007046208b41028077081e03142868513015601340348265026e03cc1ce84df00dd099610284090a2208b420780c50a2604f41328357076d0f5e537837914c10ede09e851304a611e4636825505160d7444243578b5a07142a788fa84cb177c1298da12089001e02680ab0c2a17c4104800701c2343c16382a50cc2098c00c801b0096099409a8357019610242078fa50c220d64615815d148e177c26e82ef07320b8c77b439994f235b4543435780d24784176c33906b1099609e82f706b1062e24a849d085501be2d68be91bb9001e288806f000e17c4104850d0a2602ac0c581370c620e742d685dd06ba13846ee8d311b1a0d4c5d7418b8be201bc30a804f0156013417b8fa5031609947b28ef31e263fbc0fa83d7076d09967bd8f2504e21a8477b418b9d8a3a047518ead1d120d4c0c582230731)) (q (ReplayFast.packedGroup 6 0x22764e48d4714350d1e1a3883890d321a444e4347957e0d1c18f836d1e5a0c344984347957e16cc1938a21144a11942588346957f2afc5648ac71586436c2328b2a98af15b426a84cf0ae21e6c149818f220d314e2308182985f1b5c5c4416f96a2337c081816e984f022404282888df319f437c4c0186ee1d6249ec93d01a92f1e236846714d5237e23388de975b119c5f34b9788de119c60a483d907a366a597c4e71e1d03a608c85c719b21b1c5e380e896570dec3bc4a1786ce36c24ffc4a1030a027432c8fe708e631e402649eb8942044c23990fa93cf2dec6e38b80889710848df844a838b175424a81c493631d642fb898a923736fc48d81d31361272619583271101254e3588dc71802349c5e048db91b623da438c32b065221c2434c32b065221a2391c5ab0e4507ce23581f291870aec46149098646254a013c4ed004d23b601e8cb090031264400453780fe3992179c2f30a6d234e2118d2e800b019400246f58b5e1bd2391ca170e450d3601e834c8523036c14848c38472242243ec46719dd205e06c88168a7b279c59040c7818e14f43404237907a08dc2e182d1040e1b6c33090c305fa073c43d80ff0666432443e85b31acd08de11b883d0436171c46988c317d1234e11b883d0436432462c88b7976621f211bc83d0436171c45b8717022246644618479028604f411b853706a9230e0888359094223b245bc83d0436230c43d88b71b5203fa461cc59107922de45b8325185d22de45b832310e121ee43d83310646230a43dc9eb064a21ea41ec8d308b620f412c87170b4e1b2c8c3832913fd20f60f28f2d0d8e11b440f47eb8fd620f459548d391a60964861836c91a7079479686c711a6207c6d488d0913b227419889c8919f233c1928b2e96571fac5954b35975a2e244118b96919327c419888c891a7309c59a832511a51c862cc8720984f0cac18f88c291b7236c0c188e29817477c0f282b30872048215ac54301360ad25fcc5a50b36169c1ba8d5d0a3d2f661be8ad297a3119c7454bc7839e41ba5d9c4811bad026604c8ce4948704647f88d168be33f7c30f8fca80db17c40364a35878643ca496c92d064225524fbc323065a290a483d0ed065a0c9c48349df93be26d41918a3493bf0cb44ef47258e4a27dc8134baf9b6e26d41948a4896e72a0c1938b9896d72b241938a26966f29f41938b92966328342538b6a82df0ddc0b748779ae629d207fc0ff06460c9443b48d191a222fc1958b309387290c19189c293db27b459b8a5493db0c7c1938a42918b2ea41938a8a90fb27b4462832310f927b6192833113d9234618f832511a12db61c8873c96d7439455180a89287250c516406d8c2200bc0364b3f834e0d0238dc27b0e3526be1ac88ff8c8a068c0a0488383d223fa433c9af10ce0c8c4414adba12223aa51ec99b08ca2622077c14301de05024f4c5a70b36157c5e349019b0624020cec19d02ea04e2459c09d18ad2136459884c918316d459f4879981612bc6a9485790ae21e419289e890af0cc419188c0909f2b6c42b8329109d279e56583091451271e657819f0df31be412b49ad938e0c8c19089ac938f271c1968a18937b279c51e832313790db61b68329063e271a1b6caa90646272201bc03706da47344d849af86620c944d74b3f8b6e2be2583c0310c2127ee4fd8329064e270a56dc3310656241a557cac3061228824a9c331065a220a432c953064a2192555c46708da2f8a543c37917b12846508832316d5279e190832d13cd2a06383851694f3014c02b81848ccf199c09c49dd88520ba24d5c0bf058d2546494832112a126761858a9e8f6f1edc7ba44bd892a12f426e496192c20c9c492431986720c62491c4b123b924361848a70920b322c00b4725864e409a2f4c419096217a437e81030e4920461848a7e84b30964408832506622772480ce95184d23ee545830b13292216442832d0642241245cc13923ea0972448d1d30a29221648c8323120121fe485892290df02fc893483d865622e241dc5ad0baa10842d447718356217218cc12d05f50abe2ed8580852f128c1578319052e0e0c38942af8946108c2428713070a0aba2d1c4ed0b4613ac3898318850f0a143b8828690230cac12c480f80360274615411b8226046a402c0f102c50b6616c91d4897712ec63647fb99fa29f23fccdc511211f96195832f149d1ee60958034899b0b4485e84cd21191ea65d8830915291e4e134898b1d1e1d623c7c54b0ad91e361ac8341034e31b23c3c0a3094e0602398c7310146374203dc54b00f505be253816e8eeb127c640477180a607c23aec113030a05fc06e875b998204e23a9c11921791d4661480348e8732ec72d4731894a0c6415784230e610a0e16582828237046c36f473586de3462398c38b00ab01540c247278b46314a390c5a30b4e2eca26dc19f02fd12262528fe7022611cc26d848902fd005e00b8da08e3f005c6824429802e10a21b9c01706e51c5600b8b068e27005c6e9470f802e2a02383c01719ed1bd600b8cd28c37005c30d46df802e2672359c017236d192600b91e08c23005c3ba45f7802e47022f8c017235d161600b91a88acf005c359454f802e1922286c0172141133600b85f6819b005c0664035802e00d2242c0170a9d10ae2fd876e87cb044432c43b38a86188a1bfc35309a9) (ReplayFast.packedGroup 6 0x8cc11e8529042a0d0c16d8317087e18142e686330cc242342d2859b0d42132c1ac89c705e605540a5851f015e2b8430980948d4311e44d7436b86d6195a346c7c90549195e04985308a1314242c6c371210a34f22a4c2d10b5e09241b89084845b05042c6864481d308b437f40938686024c2a280e904a6166c846825700ae32646198d1b0ac60d748a685490cae473c90386fe8caf03e40fa824b01821f9c37f454980ae158c16d865704b6152233cc2211f8d195e16d82730a9316a41c683670a9116a607c81f50a9308b42a4884a845b08841168fcf0a6a3f022a2cab10a8903a604980e90a59157e114822704423e12021c2ad008a0d9c5ad82f1036a086418b865d0cb60f4465b81db0086215a178ce231c5a14d470e40459bde38d40228e25036a08640ed8657062d0ab60a8836705e227fc18b8039007a196c75382ad1d4905465b589ff0072025601e809481d303a4330835902aa03a484680930cc20d6421c813b02a22272178c22704423e447c185351f0d0546846859b0b5e16942d385a105e207d4330855f195e3bb422d834305b6098c59f825102a22afc4f586a10d1a2d6a0a8c8f90a963e9c01e8227062e197421f83d10c0a07646768f5e81d30d641ae8bef022a042c5e8809301d202ec06082b90e0e05440f780330eae327a074cbd10b7e42ac5f7813305ce03a4283830102ab46e42b240e986ba024c16381eb03c60d0c5f7810b17a216fc855813305ce040c0e782db17ee0c0419c8311138e140c33c865b196e03a40a9c15307420552074c2a1027616fc855845b0b5e0dcc2d484171806373c3ff80e91a551ffe3ff8b111081300e2d780c50e3e12fc20a40e98d621a1c55d843117fa03a45f84bf7858e07ac0f185bf21ce2fdc2ce85c500252fde2df85af17ee34f46c8870701860d025fbc5af018a4214383837114852fbe12b82f302712f761c38c8107d632925e8c0930a592d1e5a38b6b844201060208fbe96c7390c73c85351cd12d6e7178e3284db084c12241f99c7a09b471040938276024a0d8c0d7036102be18b865b087e45043028ced00e62b840578e9903f23a6a508ca111e312d1e18b843f0c0a2b8476983a51d9928461d28f1e93ff0c5c21f860519da228e5708ea08297065c18b865b196e052c42b80d303611526302843f062d03fe02c805b04a9024e07f821506860b6c4418aa3062e197432d85cd087e46ac65b91410c66181404985d304a631642cd80a504ae04dc4258e708127228c0498548914708ec2a2ceed026e0952049caa31106349410a834318b20294049854506ba08e4846866104aa169c2d085a505a62dbc09983590c46184465784a911460f24066818713fe215c0a580d3035a05ac70548a391460942049c3d511062a8c62c80a5042a0fc404581f500da00cc2b1835d047208cc846825504be2f74099809313ff2b847508ced11da025601f8ea88127215c0a5804501a60254049816b19c238447048cbf1c09215e6f483a11bd503fe6929179070e08541a182db11062a8c6058317014a0e3432e865b0b9a10fc01983670cee32dc319860510ae03fc22d8eed0476158c12d88f9074e2b8476948f99ce6399c29a8e4090af302c69282150ba6094c2b1859b04ae04dc12f86ff10972b8476f46ff9cd6391429a8e7c81ff03fc1b4c23d06b903fe1c383690bb2126407f85499dda0dae11c835c81ff220c1c6836706be00b41c38c0b1546029410a85af0b960dac5ee80fe86d32a8c1c38c0b1106029410a83691cda2b8476e436991060e341b38aa3070e302c05283f50bae0da41af8031005a08542d785cb06d62f7417580ff81fe0954099835d054215245708ea111da3aaa2a4c38707aa0d0c0cb814b0a9223e455f84bf1c1e05ac6f845498a9206c40d68a0d1966212c705454981a637ba0a5cdf70742380a07fc387181634941bb81cf01fe23e44ff814b142103fe42b854910ae1bfc07f4b2ba0b23f8429a9046957f44fc55f4b1f8b4a0dd2588c37d1b4631da56ecb4b09bd04ee1ae8cb908ee3bb40b689ae81d328342b886d10d621a1c55d813b01d127fe5fb89ff18792afe60c84b7186d290e2d7851f05e22ccc62a4a0da12615c24ffce97229e46920a5cc710d5e1a640a58c0f2265052e5f38b4702962fba47cc8f911d63a7c47249eb92f6268474f89889263117c61248f38d9e305c5fa8c410c6230ea477cc4518461bf460148ad86fa44c469b46cf8ae21b44367901723d22f946348c1c914718d41ba48a191460c9447988a111dd228e5b18b5b114312bc370489d86ba20f61ac883993560d023d2c11313fd1d36400858488c31e9438386b287cb16d42db8b9481d312c45f140c981d22b34064832b1159032606483e50e9903260748add01922bec4f58aed08c2344a3a6c0e91a0d03260748afb01922c421a3c615141903a61a380e915920ca449889d281d30d1c41e80e910721284088919902fe073c07b8b1f20dd0f961f2836c88d70cac4514347868e171c6bb8d710b6632521a3c0e9148635c4074889d08e6044c5578bd1009903a61b680e9068e1d344988ac708d62282498c31f061a20e47968930914336a4564474d95820cac18688a11e5a24d2074c347107a4174074836c868f171c851846f068e1d3436086b116d600dc2738c7115760ddc0e780c7113920f62db85c71079))) (q (q (ReplayFast.packedGroup 6 0x12c09b82a5042a08f42f84095812a31640564041808238d20dcc1fb1ced02f68958bd50dfa2f3204ac095017a01cc298904d01ff375c4988c04817b0e742e940ad80e621ea04ac09504aa423433080ad012a4234169866100e6082c6418940815b166c2d085a70a5a14c41ac8caf06ba0a841ac833300e611dc08a810311de2cfc05e81f504a21b3c5fa88a11875025604a80ff015a05568b2838c815b055404a8387015a11e42628774815b02b40aac09501fe01cc2d7852d0a620e1c1c68033006207bc22b816302aa168416882e704c203ec5ee4155871a0d9c23b85bf0c7a342c58e84c3104a06da04ac5af012a0d741ac8bef05ce055416380c1098a03e41258d3d0b8622720aac1550b8e11e41ac8bef0216015c1738095098a116c0f1877500e613142d780f90b1a16c40dc88db064a2ae20dcc5b10b86172446d83250dce2da44a98b3c82ab073c0398155184a30144568c4a82ab0254056c07308ee30cc129859b04ae040c1ac835d06660a8447988ee812b025405685310a5a16fc44e80e9a17a0b443d68133060102b6298852d015a439c07485d70b4217542ec825702660d648bf91b9229a004c076c3f9079d03a6298852d015a439c0f581e301d203b41ae815384ae0b5407dc3590d2e0d5a076c5af05ce042c28440e98b7e02f412b85a505aa147c2b28bf9210902f6085835906ba0d040aa8a4301861c1a056c4770b7e07ac0f182db00e60d0c85e82d10622040c09983590cb60c041ae8333138e32dc281914d04fa23bc0a9835d05420b4403985bf0b5e188c1b983f109521b3c418871e8127016c1c3838d0eea4592039c09300e602b4558908d0cc2095416981150f920a9411b80bd0426090205ecab104aa045433087c9054a085409b85c706860b6c11882b3222217c44098be880e7024c074908d0cc20b4c0568073046e084c1214073812603a40568255022a4234169866106860d74105807319060e1c1e281cb06b23dc47678e5d195e18e47a5407384aa045484682d305aa0b342d086610b8e0d0c2d782db0416320c0ed84cb06b203ec3ba849f05e610e46578b6f0c8e184406080df06be1f7c4f488c1049603e41bb80bd0dfe212c0398edf0c022cbc4148fdd1f8e3d3c07681b883b72fa423c8e771efa3ea47e588ff11da40542ff91411a0102b604a809280e70774122803d036a076c1e8822d0c0202b40394245861e187c21f8ea70c0a2b820eec1891f1200f411681db03ba093467a8ce10c723aba116c63b07a210f430081b1114508ae187861f0cb6391c71f914113ad07a60f484de83f7096c17b865683d3125415341e191fe08b41aa419596d60c3c50885cd0c66196c65b819507423cc2077c0d9051e0aac32a91c723a207ea074c093012a0b6c074823703c207940778141045622dc0f4422b848a30e41aa41e9842a0d0c115875681df03a40f281e90126085404a85c706860b6c23c835d229a096c21a8387239e127c26e8b4b0dfe0c3c21f80ee886b08dc10a809506860b6c2b180f9061e07d421f86ff01df181442540e98126025426285af01d205040a180ef02060b9c02b85a906b226bc17c863d086a07bc01981bf0316138221ac9af06ba025426281e30eea09f42a48709092a1e0c5558bb317be2eb45e1841b0869195e7ef87e71f9516a604980950b8e052a074c093012a0d741ac8bef05ce015c08580e90f390dae12780f881d3171c23c8095098a078c3ba835d240e02541b589f5070e158c07c81f501d10dae1c3835d098a16bc1b58b3301f207d42c6850f01d303a40e58c4686d70e1c26285c306d502562e38529046e14c2049c5a904aa198432b8137102616a48468255022a195c3e482a5026e024c04a8be906ba08542cd85a10b4e0d0c2d782db046207242f84657868616a4330809304aa045484682d3012a0b6c32b8215048e090c18b82bf0566070c2e6843f0426029431986050d4208542d2859b0686132c1ac834123720554879818703ea215c37f46578cc20954081908d05a626bc22d820b19061b0a2d4c09501260d0c2d78657042a07a40f081e50ffe2a8c1ae8359014a05b41158bef04b60b9c08585a9135e050417c8add0d0621046278f811dce39f431c8f52908325f486b84eb108116a61a1835917de132c16d8215062e17343198095012604cc2d48c4f0ac63e047958e7d01ae06522d4c35917de042c55180a5012a25f404a85a892fb421484485650a3116a626283430b5e0b6c27588410b520e1c1b2849f0a322d2c26e485795c206c475147ff95621ffa420c58d0a351ffe04984790cae02540a087ff048a0d543fa88fe8fff024c23c8be906860b6c32b8215062e10fc3028095229a39dc5708ee28caf024c04a834305b62ac432b835d13ea481c62785631fca3f3c73e87e78442187a3cec1ef058e00cc060838d211203e23abd2070be1195e32b835c8d8725f458889a28caf025404984c5229a195c59986a106b22fbc90382e700ae042c3ab8775070e1b0a3abc1ef058e00cc060875721ed1b0e26283430b5e0b6c0f186c30b5303e40fa850f0b521bfa361c58d01f1195e26290bd0f3a170c085814b06b2195c0a08add0d86009c2a485188caf131416885af0f3a170c31e90bd021604cc180820906d7152407c414b97d202be23c904c812b0d741b580930cae0acc44182bf014a) (ReplayFast.packedGroup 6 0xc19d8215026e04cc58e81a91902116c080856305a60cec0108d972022098410980f9007206fc7e98fb51e2a18647a040398a962da419288f68043150c01c836707d61054010410182b206c41be81008243220c0c580a70a86280c0368cd923be0b4c0f280f5036a054440286c70006166c6e081030b4a169c19d8525212a069c21c845b026e04cc58e81210512090c0d482a11a420e5c86683750a8e0ddc091833b201d048e0d884370d1617ec2b788d4820305640d8814d0afe10da053c18b03ca03d47768003031607943638cd90206477c2cd80f51b8206d46928195070e0b5416985a7067604dc01c81370206098c10a81f504960304053810104c2177c1444101832a0e1c19d8d35024606542b1833b02024042091ce511d8e251c0484101837e04042a58122837f0df440f41b588ee3bb20cac71d02b206c40a6837d19461adc2ab843708d20cac46740f5831603d48ef85a10eea065207ac18b23be0654001888305a605440f286c719b2040c19d80f5019211e45f484bf14d2404a07ac15901ea06c40da837d086e1a2c2ab848b0dde17242c184f0832b062c0f286c700060cec06480f5070e40040c8c191032a2ffa0dcc47710e906d607a846d03632b0419a8aac834f13ac8478a3482a3054440080290c21065e42288d9189906561bc837d17b506461bd837d1789062e00182588313234c24b82eb0792123a0afc8711191055662184b11841054e72b83a5200d05464008499222600d209dcfeb06090496025825482472a1c5fe410197f60de45eb40f996322c8c5888aee81db17642ea85d7001e328407640eb8a62131205cc0b91b3a231a074c5b30c11034606082c68073400472a83a52009000e001803915620952001c111000502f61be86e2814b129425383868073000c08880388007086c001409581760b1a039cb6b1c49019673d82211f99016622081d8808b2f6456c404380b20e32001c073008a010c03985af0072000c08a8661211a166c16982530b420d0c36490c906ba0d640f082c3041632bc23c80a51906317c1c381cb00c73dc47a58ecf0c723972001c07300724324001403997de0d62001c2e70216015c0218073068616bc364835d06b2000c2e9814103c200e40318be900ca15a420984de80cb174c5f4812309c1018e16d81b880730be417b80630a2e167401c406381d2330a01cc519004e1632001c07306ba45341ac86c904b6019409d810b0266018c2b980950fda02f44788547008609bc22d833300ae0d0c16d80f9239e004c38484d723b60fec01c90d90005018e039806500861b2405e80570246137431a8062817b01cc02186c906ba019413782e700ae16bc05e80d101d307d484e850f00260dc2068c0730d92010c02b8062817b146409184dd081e07bc019908880cb019423c40399c72391470c8df31c02064414a80d30249000e33c89ff062e000c01c865b196e414474486211da901960398043186632641ac86c900ae06d4031c15501f1010e0398043008b2ac412a804b21921a32021c07321920d740228661211a0b541028141008a095484682d50cc2168403985770e12081408a82c30576029488882d3041615d402183430b5e0b6c23c8359092a317c04a91b923da0e1c031404586ba011485e8152808b01cc15d805702aa042c46185750aee010c02281f500261c2405e820500ca02561ac8141012a11e2032c04300e615d446182bb00ae0554022857703ea004c38480bd229a096c1a182db00c70fc40a084790996135c03180eb0e8638546fa8065113e2334080845502d63d4205ed14d03ea0fc400982e70216015c08180730576096c1a185af05b60c6437c80d102660d6419982f906e215240df818b17d23f0c0758b630e8602f45e040d183ea37d41a183010b86092c0a083fb08f2132c03180eb00cb01940cb80d11bde03a470a40eb8442187c187843f0c0a2b8475e406380c6384c6f68df91c0e034c075406383123d6c0d8863322c63cdc1d08f0c808b01cc15d805702aa042c461914d0aea15dc02182db088611e41ac8133012a011403140958eaa067c0af870880c7010426580630576096c1a187ed16de02540cb8def01a2385407483fb0a1a069c25e81511ce5011602b80730086011429741518d560402074c0d3225d034614a829d1c8d02560208221032a187c06880d71d39011615d85c302aa03a4221404380e60d0c2d782db0b8e04ec29080950cc2423412a8eed0b4e16842cd82d505a62dbc081811508b60d6409981c7006a1b241ae8439195e0b0c2ba80a5036a010c1a1804506ee0e1c400815115da10dc342868f03ba08641108e2483bb261c4cc89a51322106425690be82a3219471a82271f1101160208aed02a237bc0228e2506fa08640fc8912808706d408185c7008506d68dc824a808706d41b381dd055a010c1788b11043224d20eec2ad16b506d602082ad1c4a08640da822a812b0d740398095057621ea07dce35074e3efa04ac073012a42e436481e0815b02b410e82211c9502b671b82291f6102561ae8095015a172c0748c6f01f5076e14a829d05363f5a056c0730b96148404a80e921ce171c02b835903de055467f835d006615dc2ba914d0686093c16d91b91a2a0e6c5a388f8812b1b24039c09500e60d0c16d854501fe0d740b680e10cc2423412a84390c06)) (q (ReplayFast.packedGroup 6 0xdec21b40e98a3e00841a082070a32044c252906701d2148429c8545047e42d433986e704ee09fc35883c506ee13dc63882df08e1151610380770a42419c0898731026a372c17d8a53073e161485d8f67142e365229cc5a1067a42b2290c4a5022604b426d82fa81d3073c0ef81e7002e0ddc0744097894a044c04b451f8a3e00840c1c2f9045a10dc0c18b288a3f14642e38529056e1504244804d045e080c28ec26105090136010834102260be4240906f0ef2073c1bb823f1ece013409a8a5289030d0485a84810dc9146662c837288df11bc03dc07b107d11be237888e89031204238450f88e20c5c1848d37171114362ea85ad0842200463587130ea101760508117070a0172240c68f202e0c241a082f90b8e333c18b8bb523d212c41c9833322b211621cac6e70d620e545c3445594e20e566008ca286ff0be417b85c90dde157437290170dda17ec3738687072a11541bf818314b644a4531437f94920dfc2404509970e111c5c044c380420be417b85c90dce1a1c18489e709860b8489c44c3970e130c5c545038b921b9c358884509ff224c1928a3e87ef129c043802d07ee47641c644fd826e1962279c003075513c6010811123320aac32c8674875726b41ae86c905660eac4a144ed894e028c0c091e30d75135e0cf8b64898742d437685fb214d12d62538ce50302042460844a9894e044c15a817f07da1094671448f807e21b21e0cd5d13150aae087914881b71edc185910e801300cc6bc4001899e13542b886bd0f1e15b425784b501b60a4c15590f90ca6000400486770c160f041ee44818ae20e5222aca7b14da28c452f444b8d6211c4691858714b10eae2408d8f08e109be22585c7075609ba225c00304dd01ee85a86ed00f61aa2221c02105390dce010884c84df09bc1b9422b86fa08aa220c6250ef507e62588ee882d305a433081f8887b16dc6294437886e0c245bc826b16f510de52c826b14b510d6691892a82d305a42e381f90757008449e41f9909a05a60b481f90cc20e721b4c927065e218a0b4c36903f219840b4843506160eaa21ac91d065e21621b8c4b10dd105a60fc8661086a05a421b843d0d52110422186d10da61b6435885cf0bd615741b844438d521e3c41f44418b6610a68538551085110f6330888e886b07e41b483a30cc210d221bc1f90cc21b2414e425b924a0cbc43041f98006096a0f2c1e5064a07e212dc25b06160dca214c4290da5096e1b4825b086b21441928918885313942e885ef09fe21121b9ca19064a22021b4c36900420e721b4c36908de0dcc0b4821506861056197851c8737297c1bd83e086e70da40b4802104890da61b4832f064222d40b4821506860da4197851d216a1bbc2ae86ed091a1b9c2e786b106e50da601083ab216a1b9c010839a83e707cc6624169914e0da40b48661082a108e18583a2882b22541fdc4530b6e2f1c2e486e70b0e33121b4c16918b2198414e426b86fa0da2128c4e5211505a6453800302d20944185825b865e214a128c16904a2287c4e08a1c84a3406c5134169914e008462c816904b2096c1358251113d0e761ce889487e328ec6918a6287d727944dd43e5892e112a0e6c4ed039901a62118068800b088400243d9892e2d12037c5ab00dd0f3e445896e879316ec30743c584ba017448240f18bbe09fc0c0818501e230420f9c3ab03e6223a1cac39514cd0eae443832514650e8e197832110a90e861bb80168093282425d8048873b0cbc19088be80cf27e4033439b8d62348c2384395952207cc53a43739a4e0dc623784cf06f6348c25784b107b20e541d5436988da448a153c2a709bd0d7e2ea8b2d08421aca1abcd6314e10d562fb89dc80ab043c02a435392ca0c2c5284341a0be0c24122433186620c343a543318eda0c2c397431799f611c2188cbf51246238a17cc5b70b6a20441f242f78b8e4672179c13323a50bc688d830d0f6d0bae6be91231fd10b9e4fb8a0485ab3bec1718fac85a7044c78382b48277108424b813b10750ad625290ce855b12943ae429d90ce2424197886a839b0b5c0e6429b847e1fd409c429594ea29ac8948a6c85070c844f1426f865e0c8444d425b88da0966444832f1b750946198832f136509361b48142827719f409d424588de45a211bd03915c108b68c38309178d06860d080cc845711b466f420f860204cc85e420b8b6e1832102c4290de907ee044808501760a0a0fcc94b129e25340f9894883d71c5c088825505aa0d741ac8c2b00a7014c38d41e590c6218442d81f310b1078643083251299071e010820f1a3634ca0c5c1c711ae0c9459c41539c920d4c0a940218042062a0eec429078e1ab40ba8ba28043430c01040f5872603d20eccde71849062e01086db0315071e195831f118d06fe00c81be82530e4c09441bf805a0e341fb41b5a3f642ec18241a78b8e2fa20cad147158d056673f85550a721bea0a9ce150cbe3dba0a8c49b105d012602480cc829b3c746ff83a51e41048e4788578824311d443a40f9824203e40a941219ffe39441d39002820346b432240f987520e8c72940f589ca13f43fe84f2814f169c58f406da0fa16546e0402180423cb4001836c8073117c5ff40218316079407a8eed0316477c2cd80f51b82048444180a70a86280c0368cd905a607940da8151100a1b1c15a81030b42) (q (ReplayFast.packedGroup 6 0x4cc25f91bd05fe19241e18397014d01be25185ad0bc2167c075806f21c5031e2a1828b050a185426285ad0b863d640e4920922dd01a603484a30b86031a044c0270d92022413e846e81df0df44bd40678b8e019c23c8be900ae4132044c35d004d019e2d680ab004e015c03382b5094a1854262864d06b9019e04480ab004e1b240b485b300ce0a8407780fd0b921bb43728491202e1a3c09484e5029a0c2c54184e908e105364c4899b072647a42588501066611640fb9158825326744d340fd848a0c2c51e40ef8b6603bc2e486ed0bf615bc2a881290616261407e8996825329fc54680fd89622832077c5b308b609145cb85510bca13942b782dd0da21b74358841719460ddc7994067804e02240b485b301561b242a185c705160a1430a806701fa1724372901701de26244cd89a91a8103be1318057004e0d0c04480ab02d2150c1458615050a27e42e386c900ce16cc07e85c90dce1ac4077802702d216cc2e486e5202e171c364854305161854142806712a20b7c12d912908a503be7cc8e2b1f1e211407740fd87460912044c0ab039e03f413d82b5011103f60558009004e138c07e875f094a0e7c53c838b023710947b340fd8156073c044c5b3004e1b2404484230a0502261228b9701120c2c197844710b902ae62c802681130914197846711d501be0258c28809b080c0ef8240804f01bc2e38fe90b6e009c23381e308e612240c9402780de171c1988089009a015c7f485b70b86293423284b10b9233cc37b86e70dca151c19986b10d1e009c53980ab1afa16b41b884a3052e24ac63883771ece097408b8137021a0bcc26284610a2a10e43a681f5097e2caa055c5b70b921b9434785c308321cf41058391023e2242044c06f1fd20cc40268057011202ac07e849f0b8611cc03480c78b46427c10482968157119c2db85c7079e10f40558d7d039e1e940b4408980de3fa407e806f1fd216dc2e38a4d08ca02243af884c81131724377855d0dda17ec37385cf0b8e0f3c26a837b01560b7c1f0817306a201f452a876918ad01be02685c3040e0b6402b806f06e628243d2808905561c1c86f81f50c261a02044c06f078a0dca037c04d0b86081c16c80570b8e0dcc1a080890a86129c0518c1b018e11e40378ddf20e1031e25385c30e4e046c5ab916c8113171c1b98341009a015c05785c3040e0b643939067022612942908f670a7218940448545048502262d687150e6a186a026c0c702523fa402680890a82015c0918467072640ec2398d7d06fa0baa063c05701120adc2a085808113013442680891fd21e9407e4089809a21340b3805704c608543d2822d029a150c0518659021242d437386ed0d6217ec04481cf018e060c27e8d0d0ece291a0c1c2ab20521d9c2fb907e829b013442687a5030504a61a98309061a24a2063c37d06ae429c8ba408985f218bc8ba8845121a142202ec1e700b90136026802b003200a4198884d20ce113c4d880c6809b171c0268a4d1fd2119417c8129109a028c3af80888253171c2e486e70d6210d41e740ff85be2a7a026c2f90b8e013417b884d01fe0adc09480a304d2073c85a906f062e11c41848c2f199d04a602682f700ae171c23c838704ee40a207fc84d009a0bdc17c85c90dce031c07f8c010e7503fe37386b1072a0c2422a40c789860dfa026c2f9109a044c25280c7056e22cc1a085c90dce1ac407f804d18e2080c1d040c782260be41a085c90dce1bb437286b10d8217ec07f84e7157631c40e78377018e0ddc1bd84ef122a105c1dc82dd08e20fc453340ff868242d4376849109020c5c23881f7061204a45da405d80ee0172074c3f7184d015e0d4800303e6015c0d481c50cc2073c85e81190206430c07480ff0b6641bc379814c81ff171c8c38bdf01fe2aec35b832b0aae08ac46f414d829a2e241868978835303a42e381d101d2171c7f485b70352078e6be8c95125506a60748fe90b6e015c239848908ce064e0c98a6502d1064e2e381cf20de24aa067d0e10601015e06790bd0232430c08181f300ae2d6411d4057819e42f4085811921860b4484681e3039e015c08185af01d20a242e1870700061c7c2d982f10b9241bc37386ef0d0e15740a68b3506222f920a6cb51227225fc1868b8e819f03a40f980cf0d923fa407ec26b1af9033e07481f3086e171c14485c306e21b247f48a4d0682112c2db85c9096233cc37386e50dee1b043478333053e29cc49584e710fa1ae42ac837719c63ccc08b8133026e0bcc17f82fb059a0b5c2c288490dba0dd420f83c3018e1d3407e84bf032605340d4915d019e0332225c1cf0b8e3fa45268d3b12550dc636485c7079e3fa41b88a4c886f2d6419842898b8e03a429741f381d2171c298408981b6171c7f48a4d1afa16dc36b85c8810b021c044808519f20a220f2c1e5061607ca1fbc02b003207c211dc81f0ec21faa074cc5901d1077660881dd006903a607485190ebe08ec15b87928477171c07485190a861d7c1fb8021045a066c32c81090556028c29485c3040e1c1c1e085c520fd066e3af823b01460f5410a826308f2066c8388cab046e31fa11dc23d047609a2074cc590a32008407483c58f4a08b485a86e70d0e1ac401084371a46143a074c021068203a485a86e70d0e1ac41a0844b06120f14638850e878b0df41bd8b7884ef) (ReplayFast.packedGroup 6 0x38ec16c807700f2028438385610a360334309812d1f7a3fb478d82fb051e18b48fd8f488277129c051819b16ae40ea094c37d175d03c61be80da80bf005c02f837d00422ca206cc6a50df6041a057c71501e1017e00b80d9004204a4696805f04c602ba094c02113d9049e234811b8b722a5a086c6850d0e405c3528107896219fa07fca8d182a283c0eb88ac81e3090c03b8707213e146c1b28a2a81d744a48d38ca281b3005c010802701b2036c07580f081fb03c406d80fd222a424454240fd85c20c9c4118b9a81e3398c54940eb804227f4131821501d60c9c3c480b881d71f8405c40e597720c9c55040db971a0c9c53b40d9977e0c9c55340a7814e34b41318021015f02bc79a8021042a0e3c05c8bab064e2a3205cc6e118d244dc234866d0d4a1b443cd83af09aa15c403080d906a2063c84140af815e328c3579017088a0a541288327170102be5c3832714e1029e696802110ee2dcc22f90910d16122c4568ca301fd027e234808f8832208202ec19108f22fa4810404d896222f200bc8a7002e027c057804d013e009c10a8343062a196c8a08017014e226405582b309c6043408b8899042a13e42e182070e0e04ec06d404d813e005c057809f1132009c10a8343062a196c8a08cb70cba0f4400b80a7056602e4469805d01ca14a42b18c4f009a3bec01a812b1e56023c7c040e580ba234c131821509f2170c10382d90a1a1c5401a84bf14d206cc0fe8ef122123e3205cc4e31132085405584f90b86081c16c815d0172036e25f8a691f8a3fe414781fe817310840c483e4815f1b2422140a7804e005c44c80b8813f005c010802711323582018c4752129005e0188c5900621d7c00b408d822611d43984017806202340ef81e7090a1b2c22d81132276073c013809f01560adc2a084a5002e0ddc01381970d5e1adc80b855d015e29a43ca915b014d02be3e7835509561e540758159015d02ae2948c4f0ac6415204fc113094a16b410385210a720a040c2408da10e00c4013809f097e29a404680db0a820adc14281130e624824290823f067a02aa06dc529189e158c82c408d94d212fc08984a50b5a081c2a281b70119029e5cd8b7f177a1afc5d3409f8062044c2528021004e1e84210809f014e06d406d80f101ca031a078c541056e0992072c563189e0b52053c5970c4a14a42a082b70a39027e08985d5094a16b41038545011b08fc2f0827f030900c608985ad00420854013808d0686421c15a90c9062a197433b803107aa234c04f858501ca154c01781c1014e20ec1af847b0b2e344462785630a522a3c81f83bb20910396089803111a6023415a809f0b0a009c10a8343062a197430e90c9210e059c07884bf14d2029c072812b00aa14a47d586411df103c608984a50b5a175464884a90bc100c601080f100620ab2078c08d094a044c0bf82b501ba067414d82bf12d6046a075c155099d036e0558242818f295c18f8a44815f2ef40ec8b74815704d417d408d8042009c4fe84752102425443a837700bf27ec79a87248063044c2208596804f017c0138031003200ac0f786610e8d017e018802700421d1a02ac2071b9500c60188003004e0a74018805f00a9015e226808c80ab015c02a845b01b6044c6c082b480ab42d4373805500ae009c442830b0156161c4da40ab910a0c2c2d9916108e1015602b802700aa0236252811302fe0ad430a875a80af00c402b805f8daa0d6422d833300be31b202bc057034e00c48648057042a42d4372868f0dce16cc0b38343004e0fac0468d870e760e04055830f136e19743b084b10c3a0efc08340ab86420b843b089e0811b27dc196826708e1015e0138031114e015c22d811300aa023415680a70256199c1f58333024e1bda046c0270062229c02b845b00aa42d4377855d0dce173c15a808d022608541a1832d06460c3c1cc865b19e61bdc331829f06660cdc333818d02561344053839a80af044c16982970f4200bc0534055a16a1b9c35885b3094a044c0bf82b50b5a17542cb83d91922056c1bb8055151e328c366886f098e18dc4b584130dbe21cc02b8a14814f044c15584a502fe1b7c101831921a102862e182070a462a02033c0211dad00de358868705c900c601880370b66430c050918700cd028601380310042430c186884e80cf172437380270b0e057a02bc5c90dce1ac43bc8ca908e100de3a98031806e009e01380030061011e2ea82048063009c85e81192186040c11d4027804e00c462c805706b20ce41ae82b900ce011c0b48a090f4a19240378089897603c2037c3870942012430a84c50bc236bc6a68c85044e072a023c02700620d64199849f09c2116c0234067804e00c41ac833906ba0ae462c827d04f6229c033804989421a4c8e285910091019e21183fa806301bc0558057004e00c4033807b0b8e11e406d904c810b377c6ee85e080f702142d6875f056a044c04b84a5013a0d7413a81cd090a005c30a88b90f9e0e2c262846106de0bd468c406f804e02ac033803100d2036c03480570b8e02ba034c5ad056a044c1cf809d04f6479488f84e3084a31aa018c0ab0062036c0f28543004e1b2403d403180ce02ac01380570d92171c04481690a86128c6138069018e01bc01880a701420e141fc40a78b86161417e82ff04121ee2018c5c30062234c1c1880102c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae033802b002e009c01b86c9114e0d741ac82b906720104298807300d609f413d804880e70754039406b9a9a353c8368191070e3e8a033c0270056019c0638067004e00ac6bd406780d600ac01386c901c9015e1ae82c30d92129408982b500ae05fc29f806712d63d9a035c02b002e009c0358aa7125e02e406780e914ee01ec54940e98056009c0898a85004e00ac5538a93002e44742b886d90aba295c1a884d509a6116c25687a11511033e01580271ac202e6015802700d6005c01b8aa7152624bc0d48aa1008201a453b807ba22e069a034c0690a6201ea035c037008201ac013802b064203f45b391b50056009c3708b6680e70c844ab406b856a0e7c3af809d00ce044c0158017122a14c431291e51dee0b8c7d24067a0d21092020c02b004e055201bc02701ca00ae2e090ab005600dc00185c1217a04cc72f8d3e805700dc05d80190056005c1fb804100ce01ac85482a5041a060c32591c880d7005c020803707ee07ec44c8cb901e604a2033c0370082005c39783270e51010644c8017006e0fdc06280bb005a006401582a521120e34033806b21520834020807280d732e401b801700d602e407485df222502e63a3803680d700dc44c8cb9002e019c03581d30fee20340a6883080d7030c06284c1003200b41c680bb054a0fdc04a818d030a062440e837d0fe1019e3998739029a1d0201bccb9006d011e2d59070806f005c01b90bd0cc2019c02386610006073c3a990c300d60704456832b11cd01ae5c1832b11c1019e2e090a9215604cc06740478b8242ac03380370cc2133401990bd022a042c08182630b82005c09981371a7e033c199804708b6000c3a990c3002e2c7407780b9227e06dc395841701e20364218806b11d503c647287bf17cd02e607881a7017103c66aa832b10b60aa450640efa16e1b841e48b8081b31bf41a587d8819f0b44067403780ce170400b889901de42a4855845b006e1b2406c80f106fa04fc53d8a8d1a6e0e4c2de83ac827f0df41838bab1722321c6b58d3681e3265c318898081b307444ba403783ae06cc01b80ef0b8242ac22d8067215203c406c8a4b063e28da06ccd370d0a1a1c347809f01b22942078c37d0b8242ac22d854121520c1c05e8b9509ca16e464380f10d6e2e3c2ab813f0e8a232a0ebc1b311322ca20d9c0ef0d92019a01bc067113203bc85485c12156116c36481e3002e0df401b8921024e24a201bc37d006e1a441938965013e2572077c89900ce005c0eb80ef12c206cc0ea8d7e81df03bc594812d017a2e641838a82825b11a40d340ef84c6005c0f180b988d202e40778969025a26220f1c017123e0c9c4ad41d79132019c00b81d303ae079c0f141ef83aa22b20f3c1e714f6053423841e783aa22b41908b4c83c729b41908b4283af2534190892483a742e422d826303ae074c0f181e7017a2a0a0f3c1e506422d4a0f2cd590e02457a0f1d0b908b6069a0e9d0b908b6078c0e98a6a83c70c840e98b4083b312c41e4842d1419075e00b81d712f603bc371898883af005c0eb80b986fa1b8c39b80b883af25c40e9c799079107465368307170507261a288aa835316e421441a786fa31a4336821f075d026e04d80e281ff1b443b7406781fe170403390aa83270eb469b406785a21704033820e81ff03fc0c98899002e241c0d481a7175e22b41968a4a8253005c09481b3836607241838a7b115a29b20e4cb83038322b45c841b392ea22b44c04129920e04a40d4c307065226dc45689b48253069c0948baf065a1b8c87a41a793e222b44f9419786fa256a0c9c0ff113203ce00b80f312360c9c5d78351068a1f1487a416390fe242c0e989b881ff17042d58017193242e422d90cb000607b40c9835d06b20bb40cb81a7215215dc64b81a902c603fc42286b70aae0df44568cdf180d058e5a18bf317c229b45f582cf09ca35540b141a9800612fc4ef914306fa352c7d0907d070d069e19982a1000603442c483eb033a000c2f482e706fa085a0cec00313bd065e1ac833305da0d7485c80030b82432c22d8017033a42a407989df110a0b7c0e9837d032d067607980d10b12277c44282df03a617a44db4197936e049c4df419380060a720c6c0f303a6088c11381d5137212bc72641899f2e08a47144041843201020c2cf95045238820c1c1830abe0edc70d4183844608641138e3082e70c7c1908a5682c7107430b40f583ae03d20afc37d14b103c620d83cd19be0b74345848b09e9036e1be8126814f16f463b87fd09d1017e1bd854d1a4d005e01080170e8e316401080170e8e113c013884d1412419c594805f06fa029a02fc7e3064e1e2a00bc05f19720084013801718b2039200bc0270042017c65c801701e2036a0adc2df064e22b45cd40f181e2031a0accd1f07b5053620c845f1d2d017e00b805f029a42e422d8c991b92316401083eb06ba0d6411e833313be161c2f486d10ede0b9a0a6c027004205320aac815148a0cbc463414d81ca03f4364802101ca098c10a814d06421e2454980b9154d05365bb8b670f9602e207ecb4914ed02e61be80b881e30b7c19088ad16a9039607289c506462912072c32d064227ba050c1d7092501761c3805c80bf009c010801700be372407889fd056e11e45f480fd01421a2c28980e4825b043484840a1842a13e42e182070a46) (ReplayFast.packedGroup 6 0x62e6348c6482b7056c2f3418980022b020c2cc8d01f1060e496800312d20c7c4aa40e7894e05fc67280f701cd05ae2c8816a81e70c1c01b407b81e601ea0b9c001220905be88f891103e1035e0008aa4800b035c002416b8b3e1c820aec00114490166343869b00b1056e2a8909a82b30004851415392c205360008ac7060e28920a5c001164d05067ce856e82770004559404f86fa013a062c54b018904c62a88251224a15b2094c12907fe101c8184129a05e100481e404981922a9437883b5164900e60008696806f00045178037116201240008038806f13c40008abd03d600da085ca21004224da06acacb024e2b0a056c00118a1016620d816e8097044409d8129009633c47db80591cae04c40a58f6b1e2e24cc42981ab021624ec056815d100a005c0e29200815b3d14505861921fa3f5202cc13b009602b4038813b0252012c6788fb705b63dac02c814d0b8e03540a08683141505360258cf102760b6c0948fb71ed601647658ae10c0a10fc1894059a29a41cc7cd826300b223b20a5c13b015b3d84499404b8252012c0a681290276012c0a58153022202b438e81591c6e089c7c5914d02823ad4341816b1e71056610c82211552389c9038e43063a383434181408097012c15881291f8608747fb415382763d848f5813b0252052c1a5814d9eba088470b414b9f6e088472b413b867e04ec09fc2a50036012c34b813c8277339c0a041298252439c6ad894482532904108411588be064a083c00115cd03f62fa82910ca103ee23d8dac81e700041d540ed80022c82074c00116c9033e0008d76818f00046b840c58962326c6a040c386162882055c001155e2bfa052c35900022cfa04ec0fb1f85025e41a80971066460c4e24097934620cc509408b803e0f4c30a82a5018243a4076408988ee30342e985bf0a590216000833a80f70004881407380022512037c00109e60322034c00101910176000853c80930cac5684039800628ba01bc31f15a100ae0fa917907dd006628288f0802f02fc165400f832e258a000c0010116030c00b800f006e0cf200bc02b002e00040108037007201242e18037000200ac16880210b5e031405d8019002e1d4c85482cb054a092400c87d70c7a054a024c001018a030c01580371cbe0b4401080bb002e31f417e85c1004200e639f87d7061a210a01bc0030057000400b877f06421ef2000c017000200ac86188d08057000c000c017000232e401c802b01fa225a015c017007200dc0008cb9114e0d641ae8115005602241ce402b8d92005c298835906720ae41ce8049014609ec0374001825200e401b8017000203f403d8073112e2264074802b010a015e1bc86e2805701ec60086e2800304a401c8037002e000402b847917d203cc08386c90a6200ac81483790eb201740fc8bca80af005c85c845b06b20ccc0ad83c914fa0c845a74001800204a401c80371132015c034408596fa25b41838a60800300e400b800101fa01ec039889708c6226407480c7019e0c1c05c899e800300e401b813b0a5e00040a5402b870e02942a18084800300e401b8129027614bc3af82b500021854019862506d5000600b8039025200dc1cf82b50c2a40b422d809d012e1d7c364834302ce098c0f8820d005602ac4ca89a1000225b209dcc990d9214b208ac35906ba0ce4324410791f630fa079c10717fd03a6074897681df175424c83b2800316cc2e48ee90dce1bb437784b30b9e17ec2ae8000815f05cc6bd8a44811b12c40794039806e045462c8cb9015e023400b814d01de00e40aa90b50bfa2562057c115006e32e462c87a5002e02ba08ac13b022a023409f40ef81de2ffa09fc01717d2017423c813f070e304c5f1918d179504fe85a86e70d0e07e45e98e7517e104ee00b803718b22cdc00b803718b2231401b8c59022a04fc292909508b604ea09fc03718b204540ac413b8b76005c25883c9099e0ccc3538f930bda2db414c4115806e226400b8c59029a045409f406788c6019a046c13b006e023432c8103002e32e462c814d0f4a060c3b080ee8307005c62c8cb902ab393c54d413b802e00dc0468c59197202be6b087e50ff100e65558038811b005c01b812902aa150c25380a316ae023409f814d08c6066c0c184790276170c103851b05b213ac057413b802e053409f84630a8604ec1c987a91891060e3af803682ab129c051854305660d6c1558d6f0cb206040ef810903b902360948037002e055459b8017011a056e545832116c1023601b812902aa02346968159802e01041e48345018d05560518543056644f208ac4630b7612c41e49099022905363fd8c1e827f333461f4129802e0e7208ac0170579041e4bb830b14dd03f61b0830d0616293a079c5bb1cfe12e427440f19ab21c046f34067a342156c03340efa2aa2e12074ca6f060e2e1205cc4690171033e5378a95013f3564033809e818f2ec45c280b989621a8a03dca8b22962ea2035c4b100d501ce53e8b93060e260a035c4cf0f6a355a033c7010bda1a9c083404188d2332201bc017137900ae29782a51905009e10e8ffa802f005c861802b006e009c0c540378006005e0158027002e031c00b8027005600dc03380410f4a29dc1be83590d920ccc5538a850b760564238401780ce01cc0358489004e005c015815b232901ce013802b1ac2)) (q (ReplayFast.packedGroup 6 0x2b5c00086c901062c4a023c215000205cc05a8001042a05cc19689db05b6009c0238af101860aec0a5812d1635030e10a835d02e502d658a800101660cbc45840b380021e3202cc4750099011e24b821500020cbc45882b502260d1a013c027009a08540238027009a0854000807b00b2118c22f8b15114e2bc202cc215004e013403d80370002016457888a7004e013410a807b00ca000458a84ad016612fc82b40b3804e013410a80c280b30854013804d00f600dc00080b4804f019422d802708ea11dc02c819702b9016600080b300b22bdc57e812d15c5016625680f3018a2ba4858832d099e2b644e986a50d0e01640828b50818b046457780c515d9046625686e081e7287c3708a268167000485480b3095a03cc50f8a291926289a079c001215202cc0798aeb15d213945af82cf155903ce00090a9016607bc05c8b1681672bdc57c8a2115c607541be84e508362edc27a4027842a02cc01380c38a62000419686c9032502d60f78b1a8167085403d8036804f085403d80b30d92009c04b8001163602d401380b30002085403d8b150d92025c0f68065008e12b425f8faa804f0194000847718662c74040802681670194059847718662c740138901157e06a443c4027842a000410880268167085403d814b042a01ec0008b1b006e07540598b15016b11cc57888ad008d02ce10a807b00022c6c01b845b025a2bc4023869f065e05141cf88b0810739d4215868a810312bc25b8af4804f3f3410c80271f550196032800101022c2c0268b030006288c0ea847515e622b45724081800201941858003144501960008ac5061a03cc0408b0100ca3032040c001158a0c340798083215202041838a230166166c57982570206046406c8ae48167000458190cb15ca0df40938af2810700045818ac5061a03cc58481a9160a16fc60690cb160204b457240658b360004562830714461c5c19588a4804f01947e6816d004d02060008b0480ff0004584407d865a0a0a023c001018624da006c0c706fa033a005c001001a002c184830d0ec60084396400d801a0004279800a801b00043c8400b827e002c0068711064a1e8a006c32b001604fc386831f0e21002e0db813f0f02002c006874f063e1d22006c32306521e8a005c179027601fc29b807d0106020475d800b1d92193c387400b810601fc03e813b0016055476d400b827601f4041807f0a6e47ec764804719823a140e78ed9029e114476888f100fa020c006800b016602d427c85111d6219c41004155839e05520bcc047027601fc0e7807d010614dc6608e851db247ec7648179082207047684179810601f40bc407f839e011c09d807f036a1fb403e8081193a47ec75b81d120fa0f020e8c08100fa1fb46608e831d7e0f2c5e481c188a2053a0dac13b0fda47ec09d81cf036901fe023840d03a20cf40e081cf027601fc03e876483a3011c6b441cf808e12fa0dac07d01023b0c75f85e31d6d05e676d81558bc63b62023c5d5008e175424d8d1d02a9053e3e883350f5d04ee051814f0276020c03e81cf0cf60f740bc414f829e126c051807f010607440e98f4d1e860cf40da80cb2315074e03f80811e7a09d41a48f3e83a31e8c190876b21861e4209dc7d5063e04ea0e7c1cf0fa60c7c3d941cf8d3201fc041848282ab05e40aa87dd063e1f1a0aac1550f860c7c3ed41798f9a0c7c3d3414f82ea05e42d5814f0bc20a0412a83de838335a45ae414f829e447c130866a827f04fc0e081c588ee013209fc1c5039e074440c81cf038a07440e9808300fe209c09f880308ba1b120e9c1c5039e07442578826827f07140e781d1043604fa0e8c00303a2013423a87f303ca201a0e8c04d08ea074419081d283a3074434e86890eee1dcc20e8b710ef9074e0e8869d0d121eac20d8b710f75074603f80830d6a41943f741cf838a20dc40d880b009a01fc04184870d3a1a2423a81071a6e20aa0e2c1c1038a000c38541c58b56325c00183de8383000c09fc13f0f1106de000879e82ab020c03e808107ba1bac29d413f86421f2a08bc53f0af9031e0638154820309bc6b040f580460aba053c4f3140d02862de893e809b174c0e28003014242e451380a7014242e4080855114421394026815d07261c147aa8a1d09563782026c0a1217204040268a20814f000c0508a9908e203d408080a7011a05744538a7481eb02840018a82814303d409f80a1020242e457e8aef1632029c59140f5827e03d405085d3215616643818449097e2afc08b904b02b7408c1d48e6e827f07142e940a1814203d62e981c1217226ba050c0a12172040402680f5161a1b5419788a881eb04041c985510ad642ac2d885d3217216ac0ad840901ea3d5483c833306fa12dc35d89cf0892272a050c56b0202174c85c85ab20f22bdc0ad83330d7602844e6411785460d7408b823d056104060808a4121720c8455b4101800629040808a71210e13fa080ca410202000c53f4101800606dc080884702b9040685c84df020213842e990b9092a0d641ae82a7047a04fa0e0c66906b906de0db81030381071629381b6838309342e941b7a1720d644d7835d01c204fa082ca27020a22a20d9cf0d09f63c7a0d3c001127500a6097802f0052006c583419b81da0004279805c832f0c8409d419389e6276a0c6c0011605030e00080c315fd) (ReplayFast.packedGroup 6 0x23401e852b13f200ac6a68285012500ae00385db0b5e06ec015403d800e0274046803d048d027600081bb045e0234003826c811b31ec04e8263011a01746ea8507045e35146ec8293069e205a04ec09d18f6023402e8dd50a0e08bc6a28dd90b5a36d420283a51b4e20241c385ff0c020f542bd91ab0f0a329c1c48dc303860d8c1de85351ae9029e2d585311ba90236046809d8a163752046c08d0a0e3752046c58f0b1616ac8be4071804e060a02ec0071b09013e003823e807b16ac294402b850e07b2011c5af000e16ac027400d8b5616b42d7801d0019007e2d585ad0b5e003200ec35d000f001c2d5801d003e08cc7e4401f803a00f40628c84803b001c05c85ab0b5e007400f88f1004636f4000802b0566029c1c9819a805716ac2d7805d0155008e00385ab0aea14a200fc01d007a02e42d5801f047208f42918c630002036c00080070a8e0a842d585ad0b5e02b406380cf015610641be845f19ba364c51782e3028210ca00fc01d0b1e162c2d585ad0b5e146c84f83651b5e008c00f82b30019007e000803d190a038405c85ab03260b2200ec03d0b1e162c00e8071213e321400f82b0803b16ac2978dd4800f00f42d585af000e00ac2978c851bca0384152801d003e340c1278d651b7a13ec03d80ec805700f40158233016900ae00385db005608f4046812301920272046c02b047a001c2d585af1b7a37946b284fb033500ae0648007007a17742d585db01da02cc015808c800f17742c585ab0bb6001c06a8233047a148c02f81f50192030c05940c9800202e42d580c901b70acc0c940d580e2001a062c0010c05001e01e858f0b16145c6f180c5000e3212059c03d0b5616b4059400781c20a9400f8006818b00f405ac231190902ce1c3819118e500f601e85db03ea177406185ad070e369c2d683871baa3c2405a82390b5606446e68169000202cc06440238b5616bc01182c100d227f2061c0c316ad01c62d585af00e100f601e80b58b5616bc6ea80718a62008c0f680b4807b36d410a8dd5046608e405c85ab0b5a176c1d383a51a8a369c6af8dcd007a0e1c058800108f20f5411b84cb194e0e244b380d5025e33a403885ad0b5e34a409c80c5035d035626585af000201c42ee85ad030e34a426e83f30fd203160b3811c818747c41f7405d8726017205ac5ab0b5e02d2059c0b308f102e603782630171025e04b8d48817316ac2d780e4816b01ec04b8d44813f16ac4ed409d8b56158c6278de4812701ec04b408d98ce31d427d8c888103127c0df406783663c9a032c00115f1017e2c790248017002c07e40058016001202bd0e71ab5013e1ae8072808f1a5c09c4041817e1c5c0a891ca806f0dec0af4027804e011c3c08001006e009c2658047016a11dc02689c9143500de00082db0006010406480368083009c00182150002303423b80ef0b7e013c0208af915d6117c025814280830854013804f181a166c2ca80ef08ee000c000804107220e4c19d818501264232020c027181a166c38b8003000201042358ac280830854013804f181a16fc00081c70081013e23b8eed0c8607a48b84041804e30342df859b08ee000c10a80010082092c31a91790f2e095c032804b096e056a020c02708ee0104110809c8083009c077847700060004730845f067606c47294027808e015c00080ef004e2c4c08390a9161e16e4586837d15ea243c08a4027808e03bc05c80570002009c5678ac1159242a41be80d4804f011c01380ef009e02e402b800100822bbc58c804515f9010607780012152010458b8af915d60116231810d1a6d01060778001008a0104574809f15ed0116077806710d2115c022805f08d501165698ad5008a049a033c5d5093634741b6404f80ca011c02b800101de013c58981072152000458785b9161a2bd448780810185013e02380ef00ca02e402b8001095e013c5678aef08d2106c8c98adf16320df45b8847f0d161a1c1d8848b0d4a30d48ee89d9131622ba027c065008e02e485480ef0002013c57b8ae3226a2bea027c00108c610740278b1715962bac0868b70809f16ec23180010726468403386951582013c56440278172011c2e3802700ae00040a68a2d000242a45148a21011a11c205cc0470b8e009c02b8001000601340ae8a2d08ea42a45108a1f1452036c5134047818a0c2c0234057842a000405c800300f6009c517805900ad02e610a80b901e305cc062c06f006d02e600080c501de02e202bc05702b9031606280ef8876432a062c001018a11a4560831f1559031600080c4817302e4062cac7063e2aca05cc00101722b2457b8ae901e22ad205cc001025a2b8c56083450791015e0008a1f025a289a013c047016a031402c8027215200043648057065a275202bc001065a273405c89ca804f02d416d80c5004e016400080f315ee2ba419680570dc6274c077804481e7031405a82db004e016400081d501e604b438c8aec81e72bf4577832d00ae27640778ade818b02d418380011592031456781a9025a2b2c8698188818b000418380b521522b2c561808d159902d616d8215016a054c062849522e103161838001016a0b6c10a8153158630342df8acb0726019425b85b11592030c0c4849d22e1030e22f8a9c816b0b6c013804d000211dc05a832d13a102d6026847700b2041c0008af501de))) (q (q (ReplayFast.packedGroup 6 0x12401592071f7239648048f6d03b6001203ac53f0ad215f2007c00900160084296900e801300ec02b80ef00b603dc013800b000e42a401481a5001e005c1c3800900824032004c0cb0011005e0059000801f00ec02d8029034a42a402b80ef01ee000c0038021002e032c013800f03963d8c0208009802a00248eb816a805300a402dc05b0076001c010802701de000c005802f0272040c08881e1004201d437e8771003d01d60c481ab10b5016e0038021004e002c02d803b0042009c0778007126e24ec22e893480b724ec3e0893680af008402b404b80060cea003c00b0076000c60680010676009c2ca80ef00420224003838703964002024c03b04aa040c07780488083008425b84af130100be0108615005e46640888643008205f2017c021005e190c09282a4807b0004001833b00420654500802710c100be01d80c1017e00bc43784c900b645c2017c03b010203bc01080010006137c017803d020e009c025845f130100f600080030676008401e402f810201d405f80bb000204f4097802f160d020605f813704ae04dc00080210c2a000c19d867d001628040008021004e214a005c003000200840054049804e000c000802105b624cc085893b01b224d2022c0ef007500f600587b08077012401d8003007900ee022804918b2009c190803a808b0b6c022401d80460072024c049004203c203fd0af212101f60138085000233c40a44065896e019203dcf4f20a211f4821405f9ef23ddc23e8f30805b017c016407380e6102c02e800880f3017400c407786ba006406f827f218101ce23d831a80df11ec8684009860a0022034c2ef001101861e3800880bf109c004405d8936002202dc495001101562ea800880970084025404f804e1862021c027008500f6000803c809301bc057404580de0392021c06f062900f60378a2e807701bc4ab403195b62392016c2e9001100ae20183fd0251008e1ae83d3004643fc2ec85d7148e447c0c040238bb2168462c871706ba09ec0b78180803f00045614007800e317a00ec00720e1006600385e0802b1264004400d800626f2005c02719e100260048019173e00545d28019001200340058009003206e40908b9d171e02f40c44015801200645cf8b8f002a2e8400e800b00120064292803111ba062405e8b9c803b0064004800c802b002400c8131171d002600e80150012007c6188bed0106302200fc009004e43244c74009802a009c004801f2192008c4c6401f801600741ea800906f60e1c00f804d163a0d7481182a1157e062c6aa4023804e25cc05e897e803f002c00e837b004e0024083898d185a34940418f3500c9002600587810011007600e801f00460024000835901ce12d444e81750f0d008e0048001000613b400089ac803f000c52e832116750076001800b009a002400090c90d9207b45818163003a039c83e813702ad007603e8a5c8033002c004878100020054572818d1602011457940158002009c49c800b031a0024840848900620484579837716022c14075807e8017002c00084f3004e000406b80211271002e0058532801b009c4af400b8042009c4c940098016009c004802112be0cac42f400b8006002600483211119002645d832f1471001e7858015000e176c2be800d0012001c00e8019001604d41ae801f1b550076006910b0011003600e8ddd0046007400c800b0019008e00a80070bb615f2006c00d1b5500766ea80230039006600a8018804700f466d86370c6a07d42078629005a008c003835d0bb617741f780090b2616ac2d685af00f201540348191019a369425e8048803b005400385db0afa0066004858b0b5614c411a805e802b151c00385dd0b5616b42d7801506ba033c00c846d19e612ac26e4019801200542ee8019026e138200cc0150bba13740048015003a17740bf85ab0b5e16b4003835d019e006403980790826068200ec5af0b56001c1ae8001020100662d685db010228244168722802b16b42d584790b5616b45f4806f0a8e16ac2d7802b003a27f4004801900ee16ac2d685af003e056406380cf1b5644dc1c3838d23e202b40518db9023a03d466585f3002a0e4c076402b800e002400c80790bb632ac01d802b051500ee0038d89000200ec6a48271013d00ee004802ba0ea377200cc0270012001c2d585ad0bb616bc30a81bd00f60a2c8dd8096801700242d68e8c801300ac0048c7b0016002463d83a71b69002e00385db055e15f43328f08801331ec004802b000e176c15780190af9002600491f70b5a0e1c6d34009a3fe36d42d685db0bba06fc030802b000e013c08b804312ce370c01983fd0012016c6a24009806634a40038d85007600ac2b585af00121dec10a809b0016153c6cc405b9a52001c6c28fb300c200ec015856b044a202400586071b3217e42a7828d0136097c6ba40439a52001c6c2803b0b5a0d9c1c480431aa2329c0718cc71a8a153c0b8834d1b31013e2d68dcd0b5611e201dc03b007b17742d585ad208a373201dc5dd08b61364780402b98f601740538215005616ac6af828f0076375429484f91b4e00fc0038fb3060500ee0158d5f000e3ecc05382150bba16ac2d685db0b5e0e1c0588dd50a5213e401e8d5100b600cc1b380b707ea26c413c81991aea331c65e863f007500f6053804f0057001c2d585db0b5e) (ReplayFast.packedGroup 5 0x8540b3800f009a0d0c0008b3102660074010803f004a0b7c7ab4025828e21b40c78f22804339bc6f78e15031e034c0d686330b9a010a00ec3430037396c7b78f19004a3e7a00cc00906b20d74009801780360d640878c2a8027037c054801b00a2000402340098076005c052835901d2067c25381810026032c0008d2506ba00241198213006603ec03d4013894e015403c83e900d1002601d804d094e0d6407484db026e067c0c080171a4a032c125800b014a00241f383e9206a006403290dd02c213ec0b2400980760134253835901d2136c09b819f0302005c69280cb0496002c8eb81a3014a08541ae801d2222059c1a180130c460fb481a806500ce001c02f848f0011005e01d835d003a071488882ab094e002c00180d1058e26ac04a85670132042403781ed002e326429684c7039a00d4030802c802f00741ae883d001700ec00b84a700da41f400083590556002a00bc6c90076005c29380270006221200bc03b19322dbc1ac835d058646e4315803b19320d641ae86c9058643248548211000607b400b8c83000a072c1c383430272043c05484d700c5005e01d8359193243240268615026e19bc5b2400f8006001400790c9002e29ac541801114f9005e00790c90076000c0e2815d002e003c6928005009a116c0108a7502362a7a010c03b000607140ae8017001e3494002804d08b612c403584cf00fe29c2007c0270076005c002800f009a116c001891d1242247c49390910d16122c01090a9177624a2010c0050006247c0088182802f003c0018005006e0f5a007c0170006003c002801d13be00444de40178042000400b4021807600140018471009a116c8648a7515063a7c54c40178076003c1558359003a000c253800b20fa270a005c5d70116438c005400f801e000c44a4015838a00ea007c00f2192000c0008027122d003e01d8003038a057400780110076000c0028a6b009a116c0ec40118076013422d837d0e7603fa007c03b00060014026845b150629d420c837d085e11c2005c03b0c4646e459f84d700aa44640084009a03a11f47a340079c8238d46fe804f1c15001602c803a8007000402580050016400401d8015001200bc00580290196092c010900f00b6001407c813304aa14b42a0800300fa03bc07b811f004e003c0e59153196a001a00ac03b0016002401480cb0042403c00280ef0006009c9008017001f008429680750395001e00580070042280401e885d19ae216a002c03b01de016c00280b1025d001601d800922f20084001802f00fa015c077805b004e002c00380bf0196061c0d2800f070e403c03a8903058a347400a83e30082)) (q (ReplayFast.packedGroup 4 0x45654005800e00141be800b18b20032002c00b18b200140ce4007800a002c62c8003000e096400a800f065e00ec00980050012001c026845b002223f400b8030802300ec0048007009a116c00888f500d623a200bc68b0d0a122c347808f194623a200ac00f000e0d0c0058015042a1052009d0c9001700ec01381c5034e00ec00580270012001c007804d08b600140008935127e214c05084b10726316c69c400b804e000449b400980763494854807100763494003800f000a009c0048011065e216a004c03b1a4a001c013800306d1001e005835d0012014c0b680010026439401d804d000604cc0f6803b07a60004599802702ce098c13e82730c4605dc00380911d263acc743804f1d79004e01d835d001605b40048053002e00041ac8aa3056608e40528b3104a6166400991e318c1004e001805d02ee01ec05b80728017006c005801306ba0acc0118359003201dc0bd8139034600e40958b64803300ec026801300360074099800906ba0acc0b38027000a0e1c1a18018803b2f3c09c401b80760d7400982b905660d640268137101e0a92009c03b00120d641ae800b009a004c06e80e1026e0b1c0be866f047a021c0668c992371004e000800b06b20d7400988388033072c00d4013803200241ac835d002600141c3803b014a) (q (ReplayFast.packedGroup 2 0x5743c089c88013000401381c90215001e1938005800a002c0048007003d002e0008027000a00ec2df90971265002601d8a41000a0024000801f001640cc1c98aca8017001447886350496413c8258d8b0c4d0026002801f08be01140c4400780760014000845b08ea0624564837d21221a2c246905b000a) (ReplayFast.packedGroup 0 0x50002001c0018045064e287a003c03b000e000400180050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30839 : (runProg 6 (evenMask 217) (s30839,get4 s30839 0) p30839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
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
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h40 h46 h52 h54 h63 h64 h76 h80 h87 h93 h94 h100 h104 h107 h114 h117 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have good : Claims4 f s30839 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4582,(R (R Z7771 u40 40) u104 104),(R u1 Z3 1)⟩,⟨(R Z943 u27 27),(R Z5277 u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1993 7),(R Z5779 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3352,(R Z6762 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4937 u27 27),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,(R (R Z5386 u107 107) u117 117),Z1121,Z1121⟩,⟨(R (R Z2318 u46 46) u61 61),Z6016,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3675,(R (R Z6896 u40 40) u104 104),Z3675,Z3675⟩⟩,⟨⟨Z436,Z5057,Z436,Z436⟩,⟨(R Z1391 u92 92),(R Z5481 u27 27),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2637 u52 52),Z6260,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3885,Z7179,Z3885,Z3885⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5158 u107 107),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1732,(R Z5608 u107 107),Z1732,Z1732⟩,⟨(R (R Z2930 u104 104) u128 128),Z6508,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩,⟨Z4295,(R (R Z7488 u52 52) u80 80),Z4295,Z4295⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4631,(R (R Z7808 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u28 Z978 28),(R (R Z5318 u27 27) u107 107),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u121 Z2115 121),(R Z5809 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3422,Z6798,Z3422,Z3422⟩⟩,⟨⟨Z292,(R Z4956 u27 27),Z292,Z292⟩,⟨Z1182,Z5410,Z1182,Z1182⟩,⟨(R u126 Z2390 126),Z6068,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3756,(R (R (R Z6941 u40 40) u80 80) u104 104),Z3756,Z3756⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5079 u107 107),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5501 u27 27),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2697,(R Z6316 u80 80),Z2697,Z2697⟩,⟨Z4114,Z7275,Z4114,Z4114⟩⟩,⟨⟨(R u71 Z746 71),(R Z5180 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1817 u107 107),Z5627,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2960 121),(R Z6596 u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4369 u93 93),Z7543,(R Z4369 u93 93),(R Z4369 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4684 u114 114),(R (R Z7834 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R Z1018 u92 92),(R (R Z5336 u93 93) u117 117),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2186,(R Z5843 u117 117),Z2186,Z2186⟩,⟨Z3500,(R (R Z6824 u40 40) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z322 71),(R Z4974 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1226,(R Z5433 u27 27),Z1226,Z1226⟩,⟨(R Z2449 u107 107),Z6138,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3803,(R Z6980 u52 52),Z3803,Z3803⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R (R Z5098 u27 27) u117 117),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5542 u93 93) u107 107),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u126 Z2813 126),Z6376,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4176 u117 117),Z7362,(R Z4176 u117 117),(R Z4176 u117 117)⟩⟩,⟨⟨(R u65 Z847 65),(R Z5204 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,(R Z5713 u117 117),Z1897,Z1897⟩,⟨(R u121 Z3048 121),Z6652,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R Z4405 u93 93) u117 117),(R Z7621 u52 52),(R (R Z4405 u93 93) u117 117),(R (R Z4405 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4914,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5367 u114 114),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2245,(R Z5972 u80 80),Z2245,Z2245⟩,⟨Z3585,Z6865,Z3585,Z3585⟩⟩,⟨⟨(R u71 Z366 71),Z5014,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u30 (R u28 Z1300 28) 30),(R Z5462 u27 27),(R u30 (R u28 Z1300 28) 30),(R u30 (R u28 Z1300 28) 30)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6202,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3840,(R (R Z7030 u40 40) u104 104),Z3840,Z3840⟩⟩,⟨⟨(R Z649 u93 93),Z5120,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u1 Z1666 1),(R (R Z5566 u93 93) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2857,(R (R Z6432 u40 40) u104 104),Z2857,Z2857⟩,⟨(R Z4254 u27 27),(R Z7440 u80 80),(R Z4254 u27 27),(R Z4254 u27 27)⟩⟩,⟨⟨Z892,(R (R Z5226 u93 93) u107 107),Z892,Z892⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5754 u107 107),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6704 u52 52),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨Z4463,(R Z7685 u52 52),Z4463,Z4463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4594 u107 107),Z7779,(R u1 Z11 1)⟩,⟨Z958,Z5285,Z958,Z958⟩,⟨(R u71 Z2016 71),(R (R Z5790 u107 107) u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3372,Z6772,Z3372,Z3372⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4942,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u94 94),Z5395,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2334,Z6026,Z2334,Z2334⟩,⟨Z3710,(R Z6915 u52 52),Z3710,Z3710⟩⟩,⟨⟨(R u76 Z467 76),Z5063,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 Z1407 28),(R Z5485 u27 27),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2647,Z6272,Z2647,Z2647⟩,⟨Z4056,Z7207,Z4056,Z4056⟩⟩,⟨⟨(R u7 Z707 7),(R Z5162 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1760 u100 100),(R Z5613 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6518,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4307,(R (R Z7496 u40 40) u104 104),Z4307,Z4307⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4650 u114 114),(R Z7813 u52 52),(R u65 Z28 65)⟩,⟨(R u28 Z987 28),(R Z5322 u27 27),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u121 Z2128 121),Z5818,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3441,Z6803,Z3441,Z3441⟩⟩,⟨⟨Z296,(R (R Z4960 u27 27) u114 114),Z296,Z296⟩,⟨Z1200,(R (R Z5418 u27 27) u93 93),Z1200,Z1200⟩,⟨Z2396,(R (R Z6084 u40 40) u104 104),Z2396,Z2396⟩,⟨Z3761,Z6951,Z3761,Z3761⟩⟩,⟨⟨(R u76 Z520 76),Z5083,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5511 u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2713 u100 100) u114 114),(R (R (R Z6330 u40 40) u80 80) u104 104),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z4128,(R Z7290 u52 52),Z4128,Z4128⟩⟩,⟨⟨(R Z754 u80 80),(R Z5187 u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u36 Z1833 36),(R Z5632 u114 114),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u121 Z2964 121),(R (R Z6612 u40 40) u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4382 u93 93),(R Z7562 u52 52),(R Z4382 u93 93),(R Z4382 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4702,(R Z7842 u52 52),(R u65 Z62 65)⟩,⟨Z1023,Z5342,Z1023,Z1023⟩,⟨Z2196,(R Z5855 u114 114),Z2196,Z2196⟩,⟨Z3517,(R (R Z6834 u40 40) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z329 71),Z4981,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1232 u87 87),(R (R Z5437 u27 27) u114 114),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z6152 u40 40) u104 104),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3820,Z7003,Z3820,Z3820⟩⟩,⟨⟨Z606,(R Z5104 u93 93),Z606,Z606⟩,⟨(R u28 Z1611 28),(R Z5549 u93 93),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2826,Z6386,Z2826,Z2826⟩,⟨(R Z4199 u93 93),Z7373,(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5209 u27 27),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1908,(R Z5718 u107 107),Z1908,Z1908⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6668 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨(R Z4414 u93 93),Z7627,(R Z4414 u93 93),(R Z4414 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4922 u27 27),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,Z5371,Z1079,Z1079⟩,⟨(R u36 Z2253 36),Z5980,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3645,Z6870,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5023 u107 107) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5467 u27 27) u114 114),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u57 Z2518 57),(R (R Z6214 u40 40) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3860,Z7059,Z3860,Z3860⟩⟩,⟨⟨Z653,Z5124,Z653,Z653⟩,⟨(R u65 Z1694 65),(R (R (R Z5573 u93 93) u114 114) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6448,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z4261,(R (R (R Z7456 u40 40) u80 80) u104 104),Z4261,Z4261⟩⟩,⟨⟨Z904,(R Z5230 u93 93),Z904,Z904⟩,⟨Z1960,(R Z5759 u107 107),Z1960,Z1960⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6714,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨(R Z4539 u117 117),Z7702,(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4602 u107 107),(R (R Z7790 u40 40) u104 104),(R u1 Z16 1)⟩,⟨(R Z968 u87 87),(R Z5300 u114 114),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u71 Z2022 71),(R Z5794 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3382,Z6778,Z3382,Z3382⟩⟩,⟨⟨Z268,(R Z4946 u114 114),Z268,Z268⟩,⟨(R u7 Z1137 7),Z5400,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2346,Z6038,Z2346,Z2346⟩,⟨Z3718,Z6926,Z3718,Z3718⟩⟩,⟨⟨(R u76 Z478 76),Z5068,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 (R (R Z1417 u12 12) u27 27) 28),(R (R Z5490 u27 27) u117 117),(R u28 (R (R Z1417 u12 12) u27 27) 28),(R u28 (R (R Z1417 u12 12) u27 27) 28)⟩,⟨Z2658,(R Z6288 u52 52),Z2658,Z2658⟩,⟨Z4071,Z7241,Z4071,Z4071⟩⟩,⟨⟨(R u7 Z716 7),(R Z5168 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,(R Z5618 u107 107),Z1765,Z1765⟩,⟨(R u121 Z2952 121),Z6532,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4319 u27 27),Z7500,(R Z4319 u27 27),(R Z4319 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4660 u117 117),Z7822,(R u65 Z32 65)⟩,⟨Z1002,(R Z5327 u93 93),Z1002,Z1002⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5825 u114 114),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3470,Z6807,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z306 7),(R Z4964 u27 27),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1207,(R (R Z5423 u27 27) u93 93),Z1207,Z1207⟩,⟨(R u63 Z2407 63),Z6108,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3776,Z6965,Z3776,Z3776⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5088 u27 27) u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5515 u93 93) u114 114),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2718 u100 100) u114 114),(R (R Z6342 u52 52) u80 80),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z4150,(R (R (R Z7302 u40 40) u80 80) u104 104),Z4150,Z4150⟩⟩,⟨⟨(R Z783 u12 12),Z5195,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1871,(R Z5638 u114 114),Z1871,Z1871⟩,⟨Z3018,Z6628,Z3018,Z3018⟩,⟨(R Z4389 u93 93),Z7584,(R Z4389 u93 93),(R Z4389 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4905,(R (R (R Z7846 u40 40) u52 52) u104 104),(R u65 Z66 65)⟩,⟨Z1038,Z5347,Z1038,Z1038⟩,⟨Z2207,(R Z5869 u117 117),Z2207,Z2207⟩,⟨Z3545,Z6848,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z335 7),(R Z4985 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1265 121),(R Z5441 u27 27),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6172,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3827,Z7016,Z3827,Z3827⟩⟩,⟨⟨Z620,(R Z5110 u93 93),Z620,Z620⟩,⟨(R u30 (R u28 Z1618 28) 30),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u30 (R u28 Z1618 28) 30),(R u30 (R u28 Z1618 28) 30)⟩,⟨(R u63 Z2830 63),Z6400,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z4214,Z7396,Z4214,Z4214⟩⟩,⟨⟨Z875,(R Z5215 u27 27),Z875,Z875⟩,⟨(R Z1922 u117 117),Z5725,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z3121 u92 92),(R (R Z6678 u40 40) u104 104),(R Z3121 u92 92),(R Z3121 u92 92)⟩,⟨(R Z4435 u107 107),(R Z7641 u52 52),(R Z4435 u107 107),(R Z4435 u107 107)⟩⟩⟩,⟨⟨⟨Z141,Z4927,Z141,Z141⟩,⟨Z1088,Z5377,Z1088,Z1088⟩,⟨Z2280,Z5996,Z2280,Z2280⟩,⟨Z3656,(R (R (R Z6876 u40 40) u52 52) u104 104),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z418 65),Z5034,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1378,(R Z5471 u27 27),Z1378,Z1378⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6228 u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3866,Z7104,Z3866,Z3866⟩⟩,⟨⟨Z663,(R Z5148 u107 107),Z663,Z663⟩,⟨(R u65 Z1701 65),(R Z5578 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z6468,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,⟨Z4274,(R (R Z7466 u52 52) u80 80),Z4274,Z4274⟩⟩,⟨⟨(R Z914 u114 114),Z5237,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1972 u104 104),(R Z5768 u114 114),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3321,Z6728,Z3321,Z3321⟩,⟨(R Z4556 u107 107),(R (R Z7713 u40 40) u104 104),(R Z4556 u107 107),(R Z4556 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4615 u107 107),(R (R Z7798 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u28 Z972 28),(R (R Z5313 u27 27) u93 93),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u57 Z2086 57),(R Z5799 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3388,(R (R Z6791 u52 52) u80 80),Z3388,Z3388⟩⟩,⟨⟨Z288,Z4950,Z288,Z288⟩,⟨(R u7 Z1145 7),(R Z5405 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2382 126),Z6048,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3733,(R Z6932 u80 80),Z3733,Z3733⟩⟩,⟨⟨(R u76 Z482 76),(R Z5074 u93 93),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u30 Z1449 30),(R (R Z5496 u27 27) u114 114),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2662,(R Z6300 u80 80),Z2662,Z2662⟩,⟨Z4094,(R (R Z7267 u40 40) u104 104),Z4094,Z4094⟩⟩,⟨⟨(R u7 Z723 7),(R Z5174 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5622 u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z2956 121),(R (R Z6582 u40 40) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4354 u27 27) u117 117),(R Z7520 u52 52),(R (R Z4354 u27 27) u117 117),(R (R Z4354 u27 27) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4675 u114 114),Z7827,(R u1 Z36 1)⟩,⟨Z1009,(R Z5332 u93 93),Z1009,Z1009⟩,⟨Z2177,(R Z5833 u117 117),Z2177,Z2177⟩,⟨Z3489,(R Z6816 u52 52),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4970 u93 93) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,(R (R (R Z5427 u27 27) u93 93) u117 117),Z1222,Z1222⟩,⟨(R u63 Z2418 63),Z6120,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3784,Z6975,Z3784,Z3784⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R Z5094 u27 27),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨Z1585,(R Z5519 u93 93),Z1585,Z1585⟩,⟨(R (R Z2741 u54 54) u61 61),Z6356,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4156 u107 107),Z7328,(R Z4156 u107 107),(R Z4156 u107 107)⟩⟩,⟨⟨(R u1 Z823 1),Z5200,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1888,Z5645,Z1888,Z1888⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6638,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,⟨(R (R Z4398 u93 93) u114 114),Z7602,(R (R Z4398 u93 93) u114 114),(R (R Z4398 u93 93) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4910,(R Z7852 u52 52),(R u65 Z70 65)⟩,⟨Z1049,Z5363,Z1049,Z1049⟩,⟨Z2214,Z5960,Z2214,Z2214⟩,⟨Z3550,Z6853,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z340 7),Z5007,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R (R Z5458 u27 27) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6184,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3831,Z7024,Z3831,Z3831⟩⟩,⟨⟨Z629,Z5116,Z629,Z629⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5561 u93 93),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u63 Z2839 63),Z6420,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨(R Z4239 u117 117),(R Z7411 u80 80),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨Z885,(R Z5219 u27 27),Z885,Z885⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5740 u114 114),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z3198 126),(R (R Z6686 u40 40) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨(R Z4453 u117 117),(R Z7665 u52 52),(R Z4453 u117 117),(R Z4453 u117 117)⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4932,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1108,(R Z5382 u107 107),Z1108,Z1108⟩,⟨(R (R Z2289 u100 100) u107 107),Z6008,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3668,Z6880,Z3668,Z3668⟩⟩,⟨⟨(R u65 Z427 65),(R Z5044 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1386,(R (R Z5476 u27 27) u107 107),Z1386,Z1386⟩,⟨Z2613,Z6240,Z2613,Z2613⟩,⟨Z3881,(R Z7170 u52 52),Z3881,Z3881⟩⟩,⟨⟨Z687,(R Z5153 u117 117),Z687,Z687⟩,⟨(R u36 Z1723 36),Z5598,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2925 u104 104) u128 128),Z6484,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩,⟨(R Z4280 u107 107),(R (R (R Z7480 u40 40) u80 80) u104 104),(R Z4280 u107 107),(R Z4280 u107 107)⟩⟩,⟨⟨(R Z938 u27 27),(R Z5243 u117 117),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1976 u104 104),Z5772,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3326,Z6751,Z3326,Z3326⟩,⟨(R Z4566 u114 114),(R (R Z7724 u40 40) u104 104),(R Z4566 u114 114),(R Z4566 u114 114)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4583,Z7772,(R u1 Z5 1)⟩,⟨Z945,(R (R Z5281 u107 107) u117 117),Z945,Z945⟩,⟨(R u7 Z1995 7),(R Z5783 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3353,(R Z6764 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4938 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5387 u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6020,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3677,Z6905,Z3677,Z3677⟩⟩,⟨⟨Z440,(R Z5058 u27 27),Z440,Z440⟩,⟨(R Z1392 u92 92),(R (R Z5482 u27 27) u114 114),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2643,Z6262,Z2643,Z2643⟩,⟨(R Z3918 u93 93),(R Z7189 u80 80),(R Z3918 u93 93),(R Z3918 u93 93)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5159 u107 107) u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1743,Z5610,Z1743,Z1743⟩,⟨(R u57 Z2939 57),Z6512,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4299 u117 117),Z7489,(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4632,(R (R Z7809 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u28 Z981 28),(R Z5319 u27 27),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u121 Z2117 121),(R (R Z5811 u107 107) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3425,Z6800,Z3425,Z3425⟩⟩,⟨⟨Z293,(R (R Z4957 u27 27) u107 107),Z293,Z293⟩,⟨Z1187,(R Z5412 u117 117),Z1187,Z1187⟩,⟨(R u126 Z2391 126),Z6076,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3758,(R (R Z6944 u52 52) u80 80),Z3758,Z3758⟩⟩,⟨⟨(R Z515 u12 12),Z5080,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5503 u27 27) u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2699,(R Z6320 u80 80),Z2699,Z2699⟩,⟨Z4116,(R (R Z7284 u40 40) u104 104),Z4116,Z4116⟩⟩,⟨⟨(R u71 Z748 71),(R Z5181 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1820 36),(R Z5628 u117 117),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u121 Z2961 121),Z6600,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4371 u93 93),(R Z7544 u52 52),(R Z4371 u93 93),(R Z4371 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4688 u114 114),(R (R (R Z7835 u40 40) u52 52) u104 104),(R u1 Z41 1)⟩,⟨(R Z1020 u92 92),(R Z5337 u93 93),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2187,Z5845,Z2187,Z2187⟩,⟨Z3501,Z6825,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4975 u93 93) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1228,(R (R Z5434 u27 27) u107 107),Z1228,Z1228⟩,⟨(R (R Z2450 u107 107) u127 127),Z6144,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3805,Z6981,Z3805,Z3805⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R Z5099 u27 27),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨Z1606,(R Z5544 u93 93),Z1606,Z1606⟩,⟨(R u126 Z2818 126),Z6380,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4182,(R (R Z7365 u40 40) u104 104),Z4182,Z4182⟩⟩,⟨⟨(R u65 Z849 65),Z5205,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1898,Z5714,Z1898,Z1898⟩,⟨(R u121 Z3059 121),(R (R Z6654 u40 40) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R Z4407 u93 93) u117 117),(R (R Z7623 u40 40) u104 104),(R (R Z4407 u93 93) u117 117),(R (R Z4407 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4915 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,Z5368,Z1076,Z1076⟩,⟨(R u36 Z2247 36),Z5974,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3606,Z6866,Z3606,Z3606⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5017 u117 117),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u28 Z1302 28),(R (R Z5464 u27 27) u107 107),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2507,Z6204,Z2507,Z2507⟩,⟨Z3854,(R Z7032 u52 52),Z3854,Z3854⟩⟩,⟨⟨(R Z650 u93 93),(R Z5121 u114 114),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1672 1),(R (R Z5568 u93 93) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6440,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨(R Z4255 u27 27),(R Z7441 u80 80),(R Z4255 u27 27),(R Z4255 u27 27)⟩⟩,⟨⟨Z895,(R Z5227 u93 93),Z895,Z895⟩,⟨Z1955,(R (R Z5755 u107 107) u114 114),Z1955,Z1955⟩,⟨(R u63 Z3231 63),Z6708,(R u63 Z3231 63),(R u63 Z3231 63)⟩,⟨Z4464,Z7686,Z4464,Z4464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4595 u107 107),(R (R Z7787 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R Z964 u87 87),(R Z5288 u117 117),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u71 Z2018 71),(R Z5791 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3373,(R (R Z6774 u40 40) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4943 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5397 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2342,Z6028,Z2342,Z2342⟩,⟨Z3712,Z6919,Z3712,Z3712⟩⟩,⟨⟨(R u76 Z469 76),Z5065,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 Z1409 28),(R Z5486 u27 27),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2649,(R (R Z6276 u40 40) u104 104),Z2649,Z2649⟩,⟨Z4059,Z7208,Z4059,Z4059⟩⟩,⟨⟨(R u7 Z710 7),(R Z5163 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5614,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u121 Z2949 121),Z6524,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4308,Z7497,Z4308,Z4308⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4651 u114 114),(R Z7817 u52 52),(R u65 Z29 65)⟩,⟨Z997,(R (R Z5323 u27 27) u117 117),Z997,Z997⟩,⟨(R Z2131 u107 107),(R Z5819 u117 117),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3443,(R Z6804 u52 52),Z3443,Z3443⟩⟩,⟨⟨Z297,(R Z4961 u27 27),Z297,Z297⟩,⟨Z1203,(R (R Z5420 u27 27) u93 93),Z1203,Z1203⟩,⟨Z2401,Z6086,Z2401,Z2401⟩,⟨Z3762,(R (R Z6954 u40 40) u104 104),Z3762,Z3762⟩⟩,⟨⟨(R u76 Z522 76),(R Z5084 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5512 u93 93) u107 107),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2714 u114 114),(R (R (R Z6332 u40 40) u80 80) u104 104),(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨(R Z4130 u27 27),(R Z7292 u52 52),(R Z4130 u27 27),(R Z4130 u27 27)⟩⟩,⟨⟨Z774,(R Z5188 u117 117),Z774,Z774⟩,⟨(R (R (R u36 Z1839 36) u40 40) u52 52),Z5633,(R (R (R u36 Z1839 36) u40 40) u52 52),(R (R (R u36 Z1839 36) u40 40) u52 52)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6614,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4383 u93 93),(R Z7564 u52 52),(R Z4383 u93 93),(R Z4383 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4703,(R (R Z7843 u40 40) u104 104),(R u65 Z63 65)⟩,⟨Z1027,(R Z5343 u107 107),Z1027,Z1027⟩,⟨Z2198,(R (R Z5858 u114 114) u117 117),Z2198,Z2198⟩,⟨Z3519,Z6835,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z331 71),(R Z4982 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1233 u87 87),(R Z5438 u27 27),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2454,Z6154,Z2454,Z2454⟩,⟨Z3823,Z7005,Z3823,Z3823⟩⟩,⟨⟨Z609,(R Z5105 u93 93),Z609,Z609⟩,⟨(R u28 Z1612 28),(R (R Z5551 u93 93) u107 107),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u63 Z2827 63),Z6392,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨(R Z4200 u93 93),(R Z7375 u52 52),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨(R u65 Z856 65),(R Z5212 u27 27),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,(R (R Z5719 u107 107) u114 114),Z1919,Z1919⟩,⟨Z3105,Z6672,Z3105,Z3105⟩,⟨(R Z4415 u93 93),(R Z7628 u52 52),(R Z4415 u93 93),(R Z4415 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4923 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u30 Z1081 30),(R Z5373 u107 107),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2254,Z5984,Z2254,Z2254⟩,⟨Z3647,(R Z6872 u52 52),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z398 1),(R Z5026 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5468 u27 27),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u121 Z2547 121),(R (R Z6216 u40 40) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3861,(R (R Z7063 u40 40) u104 104),Z3861,Z3861⟩⟩,⟨⟨Z654,Z5138,Z654,Z654⟩,⟨(R u65 Z1695 65),(R (R Z5574 u93 93) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2878,Z6452,Z2878,Z2878⟩,⟨Z4263,(R Z7457 u80 80),Z4263,Z4263⟩⟩,⟨⟨Z907,(R (R Z5231 u93 93) u117 117),Z907,Z907⟩,⟨Z1968,Z5761,Z1968,Z1968⟩,⟨Z3318,Z6715,Z3318,Z3318⟩,⟨Z4548,(R (R Z7707 u40 40) u104 104),Z4548,Z4548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4603 u107 107),Z7791,(R u1 Z17 1)⟩,⟨(R Z969 u87 87),(R Z5301 u114 114),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u71 Z2023 71),(R (R Z5796 u107 107) u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3384,(R Z6780 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z269,Z4947,Z269,Z269⟩,⟨(R u7 Z1139 7),Z5401,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2347,Z6040,Z2347,Z2347⟩,⟨Z3719,(R (R Z6927 u40 40) u104 104),Z3719,Z3719⟩⟩,⟨⟨(R u76 Z479 76),(R Z5069 u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 (R (R Z1418 u12 12) u27 27) 28),(R Z5491 u27 27),(R u28 (R (R Z1418 u12 12) u27 27) 28),(R u28 (R (R Z1418 u12 12) u27 27) 28)⟩,⟨Z2659,Z6292,Z2659,Z2659⟩,⟨Z4082,(R Z7246 u52 52),Z4082,Z4082⟩⟩,⟨⟨(R u7 Z719 7),Z5170,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1773 36),(R (R Z5619 u107 107) u114 114),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u121 Z2953 121),Z6572,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4334 u27 27) u107 107),(R Z7510 u52 52),(R (R Z4334 u27 27) u107 107),(R (R Z4334 u27 27) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4662,(R (R Z7823 u40 40) u104 104),(R u65 Z33 65)⟩,⟨Z1003,(R Z5329 u93 93),Z1003,Z1003⟩,⟨(R Z2160 u58 58),(R Z5828 u117 117),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3471,Z6812,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z308 7),(R Z4966 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1219,(R (R Z5424 u27 27) u93 93),Z1219,Z1219⟩,⟨(R u63 Z2409 63),(R Z6110 u80 80),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3778,(R (R Z6966 u40 40) u104 104),Z3778,Z3778⟩⟩,⟨⟨(R u76 Z576 76),(R Z5089 u27 27),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1553,(R Z5516 u93 93),Z1553,Z1553⟩,⟨Z2731,(R (R Z6344 u52 52) u80 80),Z2731,Z2731⟩,⟨Z4152,Z7307,Z4152,Z4152⟩⟩,⟨⟨Z811,Z5197,Z811,Z811⟩,⟨Z1876,(R Z5641 u114 114),Z1876,Z1876⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6632,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨(R Z4391 u93 93),(R Z7586 u52 52),(R Z4391 u93 93),(R Z4391 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4906 u27 27),(R (R Z7847 u40 40) u104 104),(R u65 Z67 65)⟩,⟨Z1044,(R Z5348 u117 117),Z1044,Z1044⟩,⟨Z2210,Z5954,Z2210,Z2210⟩,⟨Z3546,Z6849,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z336 7),(R Z4987 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1270 121),(R Z5454 u27 27),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6174 u80 80),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3828,(R (R Z7017 u40 40) u104 104),Z3828,Z3828⟩⟩,⟨⟨Z621,(R (R Z5111 u93 93) u117 117),Z621,Z621⟩,⟨(R u28 Z1623 28),(R (R Z5556 u93 93) u107 107),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u63 Z2833 63),Z6404,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨(R Z4218 u107 107),(R Z7397 u52 52),(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩,⟨⟨Z877,(R (R Z5216 u27 27) u114 114),Z877,Z877⟩,⟨(R Z1923 u117 117),(R Z5732 u114 114),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z3123 u92 92) u128 128),(R (R Z6680 u40 40) u104 104),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩,⟨Z4439,Z7652,Z4439,Z4439⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4929,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1103,(R Z5378 u117 117),Z1103,Z1103⟩,⟨(R u76 Z2281 76),Z5998,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3658,(R (R Z6877 u40 40) u104 104),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z421 65),(R Z5038 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1379,(R (R Z5473 u27 27) u107 107),Z1379,Z1379⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6232,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3868,(R Z7126 u52 52),Z3868,Z3868⟩⟩,⟨⟨(R u30 Z666 30),Z5149,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1703 65),(R (R Z5581 u93 93) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2908,Z6472,Z2908,Z2908⟩,⟨Z4275,(R (R (R Z7469 u40 40) u80 80) u104 104),Z4275,Z4275⟩⟩,⟨⟨(R Z915 u114 114),(R Z5238 u107 107),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1973 u104 104),Z5769,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3322,(R Z6729 u52 52),Z3322,Z3322⟩,⟨Z4559,(R (R Z7718 u40 40) u104 104),Z4559,Z4559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4623,(R Z7801 u52 52),(R u65 Z21 65)⟩,⟨Z973,(R Z5314 u27 27),Z973,Z973⟩,⟨(R u57 Z2089 57),(R Z5800 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3412,Z6793,Z3412,Z3412⟩⟩,⟨⟨Z289,(R (R Z4952 u27 27) u93 93),Z289,Z289⟩,⟨(R u7 Z1146 7),(R Z5406 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2384 126),Z6052,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3735,(R Z6933 u80 80),Z3735,Z3735⟩⟩,⟨⟨Z484,Z5075,Z484,Z484⟩,⟨(R u30 Z1450 30),(R (R Z5497 u27 27) u114 114),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2663,(R Z6304 u80 80),Z2663,Z2663⟩,⟨Z4103,Z7268,Z4103,Z4103⟩⟩,⟨⟨(R u7 Z725 7),Z5175,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1814 u100 100),(R Z5623 u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2957 121),(R (R Z6584 u40 40) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4358 u27 27),Z7535,(R Z4358 u27 27),(R Z4358 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4678 u114 114) u117 117),(R Z7828 u52 52),(R u1 Z37 1)⟩,⟨Z1012,(R Z5333 u93 93),Z1012,Z1012⟩,⟨Z2180,(R (R Z5839 u114 114) u117 117),Z2180,Z2180⟩,⟨Z3493,Z6817,Z3493,Z3493⟩⟩,⟨⟨(R u71 Z318 71),(R Z4971 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1223,(R (R Z5428 u27 27) u93 93),Z1223,Z1223⟩,⟨Z2429,Z6124,Z2429,Z2429⟩,⟨Z3787,Z6976,Z3787,Z3787⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5095 u27 27),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5534 u93 93),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6360,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z4160,(R Z7330 u52 52),Z4160,Z4160⟩⟩,⟨⟨(R u65 Z840 65),Z5201,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,(R Z5647 u117 117),Z1893,Z1893⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6644,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,⟨(R (R Z4399 u93 93) u114 114),(R (R Z7607 u40 40) u104 104),(R (R Z4399 u93 93) u114 114),(R (R Z4399 u93 93) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4911,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5364 u107 107),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2242,Z5964,Z2242,Z2242⟩,⟨Z3581,(R (R Z6858 u40 40) u104 104),Z3581,Z3581⟩⟩,⟨⟨(R u7 Z342 7),(R Z5008 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1288,(R Z5459 u27 27),Z1288,Z1288⟩,⟨(R (R Z2503 u80 80) u128 128),Z6188,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3833,Z7026,Z3833,Z3833⟩⟩,⟨⟨Z632,Z5117,Z632,Z632⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5562 u93 93) u117 117),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u63 Z2840 63),Z6424,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨(R Z4240 u117 117),(R (R (R Z7418 u40 40) u80 80) u104 104),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨Z888,(R Z5220 u27 27),Z888,Z888⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5741 u114 114),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u126 Z3204 126),(R (R Z6688 u40 40) u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨(R Z4455 u117 117),(R (R Z7679 u40 40) u104 104),(R Z4455 u117 117),(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4933 u117 117),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1114,(R Z5383 u107 107),Z1114,Z1114⟩,⟨Z2295,(R (R Z6010 u40 40) u104 104),Z2295,Z2295⟩,⟨Z3671,(R Z6881 u52 52),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z428 65),(R Z5047 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1388 u92 92),(R (R (R Z5477 u27 27) u107 107) u117 117),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2632,Z6244,Z2632,Z2632⟩,⟨Z3882,(R Z7172 u52 52),Z3882,Z3882⟩⟩,⟨⟨Z696,Z5154,Z696,Z696⟩,⟨(R u36 Z1724 36),(R Z5599 u107 107),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2926 u128 128),(R Z6488 u52 52),(R Z2926 u128 128),(R Z2926 u128 128)⟩,⟨Z4286,(R (R (R (R Z7481 u40 40) u52 52) u80 80) u104 104),Z4286,Z4286⟩⟩,⟨⟨Z940,Z5244,Z940,Z940⟩,⟨Z1977,(R (R Z5775 u114 114) u117 117),Z1977,Z1977⟩,⟨Z3335,Z6757,Z3335,Z3335⟩,⟨Z4570,(R Z7730 u52 52),Z4570,Z4570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4590 u107 107),(R (R Z7777 u40 40) u104 104),(R u1 Z6 1)⟩,⟨Z947,(R Z5282 u107 107),Z947,Z947⟩,⟨(R u7 Z1996 7),(R Z5784 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3355,Z6765,Z3355,Z3355⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4939,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1124 u94 94),(R Z5388 u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6022 u52 52),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3707,Z6911,Z3707,Z3707⟩⟩,⟨⟨Z459,(R Z5059 u93 93),Z459,Z459⟩,⟨Z1393,(R Z5483 u27 27),Z1393,Z1393⟩,⟨Z2645,Z6264,Z2645,Z2645⟩,⟨Z3947,(R Z7193 u80 80),Z3947,Z3947⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5160 u107 107),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1756,(R Z5611 u114 114),Z1756,Z1756⟩,⟨(R u57 Z2940 57),(R (R Z6514 u40 40) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4303,Z7490,Z4303,Z4303⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4636 u117 117),(R (R (R Z7810 u40 40) u52 52) u104 104),(R u65 Z26 65)⟩,⟨Z982,(R Z5320 u27 27),Z982,Z982⟩,⟨(R u121 Z2119 121),(R (R Z5812 u107 107) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3427,(R (R Z6801 u40 40) u104 104),Z3427,Z3427⟩⟩,⟨⟨Z294,(R Z4958 u27 27),Z294,Z294⟩,⟨Z1195,(R Z5413 u117 117),Z1195,Z1195⟩,⟨(R u126 Z2393 126),Z6080,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3759,Z6946,Z3759,Z3759⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z5081,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5504 u27 27) u117 117),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2701,(R Z6324 u80 80),Z2701,Z2701⟩,⟨Z4121,(R (R (R Z7285 u40 40) u52 52) u104 104),Z4121,Z4121⟩⟩,⟨⟨(R u71 Z749 71),(R Z5183 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1822 36),Z5629,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u121 Z2962 121),Z6606,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4377 u93 93),(R (R (R Z7559 u40 40) u52 52) u104 104),(R Z4377 u93 93),(R Z4377 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4695 u117 117),(R (R Z7836 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R Z1021 u92 92),(R Z5338 u93 93),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2188,(R Z5847 u117 117),Z2188,Z2188⟩,⟨Z3503,(R Z6827 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z326 71),(R Z4976 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1229 u87 87),(R Z5435 u27 27),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R Z2451 u127 127),Z6148,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3806,(R Z6990 u52 52),Z3806,Z3806⟩⟩,⟨⟨Z599,(R Z5100 u27 27),Z599,Z599⟩,⟨(R u30 (R u28 Z1607 28) 30),(R (R Z5545 u93 93) u114 114),(R u30 (R u28 Z1607 28) 30),(R u30 (R u28 Z1607 28) 30)⟩,⟨(R (R Z2821 u114 114) u117 117),(R (R Z6382 u40 40) u104 104),(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,⟨Z4191,Z7366,Z4191,Z4191⟩⟩,⟨⟨(R u65 Z851 65),Z5206,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1899,Z5715,Z1899,Z1899⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z6656 u40 40) u104 104),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,⟨(R (R Z4408 u93 93) u117 117),(R (R Z7624 u40 40) u104 104),(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4917 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R Z5369 u117 117),Z1077,Z1077⟩,⟨Z2248,Z5976,Z2248,Z2248⟩,⟨Z3610,(R Z6867 u52 52),Z3610,Z3610⟩⟩,⟨⟨Z387,Z5018,Z387,Z387⟩,⟨(R u30 Z1305 30),(R Z5465 u27 27),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u57 Z2509 57),Z6208,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3858,(R Z7034 u52 52),Z3858,Z3858⟩⟩,⟨⟨(R Z651 u93 93),Z5122,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1689 65),(R Z5569 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z6442 u52 52),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨(R Z4259 u93 93),(R (R Z7442 u52 52) u80 80),(R Z4259 u93 93),(R Z4259 u93 93)⟩⟩,⟨⟨Z901,(R Z5228 u93 93),Z901,Z901⟩,⟨Z1956,(R (R Z5757 u107 107) u117 117),Z1956,Z1956⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6710 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨(R Z4531 u114 114),(R Z7687 u52 52),(R Z4531 u114 114),(R Z4531 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4596 u107 107),(R (R Z7788 u40 40) u104 104),(R u1 Z13 1)⟩,⟨(R Z966 u87 87),(R Z5292 u114 114),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u71 Z2019 71),(R (R Z5792 u107 107) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3375,Z6775,Z3375,Z3375⟩⟩,⟨⟨Z247,Z4944,Z247,Z247⟩,⟨(R u7 Z1132 7),Z5398,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2344,Z6032,Z2344,Z2344⟩,⟨Z3713,Z6920,Z3713,Z3713⟩⟩,⟨⟨(R u76 Z470 76),Z5066,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1412 28),(R (R Z5488 u27 27) u114 114),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2655,Z6280,Z2655,Z2655⟩,⟨(R Z4067 u93 93),(R (R Z7222 u40 40) u104 104),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩,⟨⟨(R u7 Z713 7),Z5165,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5615,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u121 Z2950 121),(R Z6526 u52 52),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4314 u27 27) u93 93),Z7498,(R (R Z4314 u27 27) u93 93),(R (R Z4314 u27 27) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4654,(R (R Z7818 u40 40) u104 104),(R u65 Z30 65)⟩,⟨Z999,(R Z5324 u27 27),Z999,Z999⟩,⟨Z2145,Z5820,Z2145,Z2145⟩,⟨Z3445,Z6805,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4962 u27 27) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1205,(R (R Z5421 u27 27) u93 93),Z1205,Z1205⟩,⟨Z2402,Z6092,Z2402,Z2402⟩,⟨Z3763,(R Z6957 u52 52),Z3763,Z3763⟩⟩,⟨⟨(R u76 Z525 76),Z5085,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5513 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2715 u100 100) u114 114),(R Z6334 u80 80),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨(R Z4131 u27 27),(R Z7294 u80 80),(R Z4131 u27 27),(R Z4131 u27 27)⟩⟩,⟨⟨(R Z779 u12 12),(R Z5193 u27 27),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z5634 u117 117),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6620,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4386 u93 93) u107 107),(R Z7566 u52 52),(R (R Z4386 u93 93) u107 107),(R (R Z4386 u93 93) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4711 u117 117),(R (R (R Z7844 u40 40) u52 52) u104 104),(R u65 Z64 65)⟩,⟨Z1030,Z5345,Z1030,Z1030⟩,⟨Z2200,(R Z5864 u117 117),Z2200,Z2200⟩,⟨Z3521,Z6836,Z3521,Z3521⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4983,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1235,(R (R Z5439 u27 27) u117 117),Z1235,Z1235⟩,⟨Z2461,Z6160,Z2461,Z2461⟩,⟨Z3824,(R (R Z7011 u40 40) u104 104),Z3824,Z3824⟩⟩,⟨⟨Z615,(R Z5108 u93 93),Z615,Z615⟩,⟨Z1614,(R (R Z5552 u93 93) u107 107),Z1614,Z1614⟩,⟨Z2828,(R Z6394 u52 52),Z2828,Z2828⟩,⟨Z4201,(R (R Z7383 u40 40) u104 104),Z4201,Z4201⟩⟩,⟨⟨Z859,(R (R Z5213 u27 27) u107 107),Z859,Z859⟩,⟨(R Z1920 u117 117),(R (R Z5721 u107 107) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z3119 u92 92) u128 128),(R (R Z6674 u40 40) u104 104),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,⟨Z4427,(R Z7630 u52 52),Z4427,Z4427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4924,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,Z5375,Z1082,Z1082⟩,⟨(R u36 Z2256 36),Z5988,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3653,(R (R Z6874 u40 40) u104 104),Z3653,Z3653⟩⟩,⟨⟨(R u1 Z405 1),Z5031,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1339 u94 94),(R (R Z5469 u27 27) u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u121 Z2548 121),Z6224,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3862,(R Z7073 u80 80),Z3862,Z3862⟩⟩,⟨⟨(R u30 Z655 30),(R Z5142 u114 114),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1698 65),(R (R Z5575 u93 93) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z6460,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,⟨Z4264,(R Z7458 u80 80),Z4264,Z4264⟩⟩,⟨⟨(R Z912 u114 114),(R Z5232 u93 93),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1969,(R Z5762 u114 114),Z1969,Z1969⟩,⟨Z3319,Z6718,Z3319,Z3319⟩,⟨(R Z4554 u107 107),Z7708,(R Z4554 u107 107),(R Z4554 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4610 u107 107),(R Z7792 u52 52),(R u1 Z18 1)⟩,⟨Z970,(R Z5303 u117 117),Z970,Z970⟩,⟨(R Z2024 u104 104),(R Z5797 u107 107),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3385,(R (R (R Z6788 u40 40) u80 80) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z270,(R Z4948 u117 117),Z270,Z270⟩,⟨(R u7 Z1141 7),(R Z5403 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2377 126),(R Z6042 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3721,Z6929,Z3721,Z3721⟩⟩,⟨⟨(R u76 Z480 76),Z5071,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R Z5492 u27 27),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨Z2660,(R Z6294 u80 80),Z2660,Z2660⟩,⟨(R Z4086 u107 107),Z7257,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩,⟨⟨(R u7 Z720 7),(R Z5172 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1791,(R Z5620 u107 107),Z1791,Z1791⟩,⟨(R u121 Z2954 121),Z6576,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4342 u27 27),Z7514,(R Z4342 u27 27),(R Z4342 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4666,(R (R Z7824 u40 40) u104 104),(R u65 Z34 65)⟩,⟨Z1006,(R Z5330 u93 93),Z1006,Z1006⟩,⟨(R (R Z2161 u46 46) u58 58),Z5829,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3472,(R (R Z6813 u40 40) u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z309 7),(R Z4968 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1220,(R (R (R Z5425 u27 27) u93 93) u114 114),Z1220,Z1220⟩,⟨(R u63 Z2411 63),(R Z6112 u80 80),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3780,Z6967,Z3780,Z3780⟩⟩,⟨⟨(R u76 Z581 76),(R Z5092 u27 27),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u63 Z1557 63),(R (R Z5517 u93 93) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2735,(R Z6348 u80 80),Z2735,Z2735⟩,⟨(R Z4154 u107 107),Z7320,(R Z4154 u107 107),(R Z4154 u107 107)⟩⟩,⟨⟨(R u1 Z814 1),Z5198,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,(R Z5643 u117 117),Z1879,Z1879⟩,⟨(R u57 Z3020 57),(R (R Z6634 u40 40) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4392 u93 93),Z7597,(R Z4392 u93 93),(R Z4392 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4907 u93 93),(R (R (R Z7848 u40 40) u52 52) u104 104),(R u65 Z68 65)⟩,⟨Z1046,Z5349,Z1046,Z1046⟩,⟨Z2212,Z5956,Z2212,Z2212⟩,⟨Z3547,(R (R Z6851 u40 40) u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z337 7),Z4988,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1271 121),(R (R Z5455 u27 27) u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6176 u80 80),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3829,(R Z7020 u52 52),Z3829,Z3829⟩⟩,⟨⟨Z623,(R Z5112 u93 93),Z623,Z623⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R Z5557 u93 93) u107 107),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u63 Z2836 63),Z6408,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z4231 u114 114),(R Z7398 u80 80),(R Z4231 u114 114),(R Z4231 u114 114)⟩⟩,⟨⟨Z879,(R Z5217 u27 27),Z879,Z879⟩,⟨Z1924,(R Z5734 u117 117),Z1924,Z1924⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R (R Z6682 u40 40) u52 52) u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨Z4443,Z7656,Z4443,Z4443⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4930,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1105,Z5379,Z1105,Z1105⟩,⟨(R u76 Z2284 76),Z6002,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3661,Z6878,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z422 65),(R Z5042 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1381,(R (R Z5474 u27 27) u107 107),Z1381,Z1381⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6234 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3875,(R (R Z7147 u40 40) u104 104),Z3875,Z3875⟩⟩,⟨⟨Z683,Z5150,Z683,Z683⟩,⟨Z1706,(R (R Z5582 u93 93) u117 117),Z1706,Z1706⟩,⟨Z2911,(R (R Z6474 u40 40) u104 104),Z2911,Z2911⟩,⟨(R Z4278 u107 107),(R Z7471 u80 80),(R Z4278 u107 107),(R Z4278 u107 107)⟩⟩,⟨⟨(R Z916 u114 114),Z5239,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1974 u104 104),(R Z5770 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3323,Z6748,Z3323,Z3323⟩,⟨Z4562,(R Z7721 u52 52),Z4562,Z4562⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4624,(R (R Z7803 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u28 Z975 28),(R Z5316 u27 27),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u57 Z2095 57),(R (R (R Z5803 u107 107) u114 114) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3413,Z6794,Z3413,Z3413⟩⟩,⟨⟨Z290,(R Z4953 u27 27),Z290,Z290⟩,⟨(R u7 Z1148 7),(R Z5408 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2386 126),Z6056,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3737,(R Z6934 u80 80),Z3737,Z3737⟩⟩,⟨⟨Z491,Z5077,Z491,Z491⟩,⟨Z1461,(R (R Z5499 u27 27) u117 117),Z1461,Z1461⟩,⟨Z2664,(R Z6306 u80 80),Z2664,Z2664⟩,⟨(R Z4108 u117 117),Z7269,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨(R u71 Z742 71),Z5176,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5625,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 Z2958 121),Z6586,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4362 u27 27),Z7539,(R Z4362 u27 27),(R Z4362 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4682 u114 114),Z7831,(R u1 Z38 1)⟩,⟨Z1015,(R (R Z5334 u93 93) u114 114),Z1015,Z1015⟩,⟨Z2183,(R Z5840 u114 114),Z2183,Z2183⟩,⟨Z3495,Z6821,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z319 71),(R Z4972 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1224,(R (R Z5429 u27 27) u93 93),Z1224,Z1224⟩,⟨Z2431,Z6128,Z2431,Z2431⟩,⟨Z3789,(R (R Z6977 u40 40) u104 104),Z3789,Z3789⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R (R Z5096 u27 27) u114 114),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5538 u93 93) u117 117),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6368,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4162,(R (R Z7338 u40 40) u104 104),Z4162,Z4162⟩⟩,⟨⟨(R u65 Z843 65),(R Z5202 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1894,(R Z5648 u117 117),Z1894,Z1894⟩,⟨(R u57 Z3032 57),(R Z6646 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4400 u93 93) u114 114),Z7608,(R (R Z4400 u93 93) u114 114),(R (R Z4400 u93 93) u114 114)⟩⟩⟩,⟨⟨⟨Z87,(R Z4912 u107 107),Z87,Z87⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5365,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2243,Z5968,Z2243,Z2243⟩,⟨Z3582,(R Z6861 u52 52),Z3582,Z3582⟩⟩,⟨⟨(R u71 Z361 71),Z5010,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1290 28),(R (R Z5460 u27 27) u117 117),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6192,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3835,(R (R Z7027 u40 40) u104 104),Z3835,Z3835⟩⟩,⟨⟨(R Z646 u93 93),(R Z5118 u107 107),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5563 u93 93),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u63 Z2842 63),Z6428,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z4246,(R Z7419 u80 80),Z4246,Z4246⟩⟩,⟨⟨Z890,(R Z5222 u93 93),Z890,Z890⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5748 u117 117),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z3205 126),(R Z6694 u52 52),(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨Z4459,(R (R (R Z7680 u40 40) u52 52) u104 104),Z4459,Z4459⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4934,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1115,(R (R Z5384 u107 107) u114 114),Z1115,Z1115⟩,⟨Z2310,(R (R Z6012 u40 40) u104 104),Z2310,Z2310⟩,⟨Z3672,(R Z6883 u52 52),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z430 65),Z5048,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1389 u92 92),(R (R Z5478 u27 27) u107 107),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2634 u52 52),Z6248,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3883,(R Z7173 u80 80),Z3883,Z3883⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5155,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u36 Z1726 36),(R Z5602 u114 114),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6492,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨(R Z4291 u114 114),(R (R Z7484 u52 52) u80 80),(R Z4291 u114 114),(R Z4291 u114 114)⟩⟩,⟨⟨(R Z941 u27 27),Z5245,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u7 Z1990 7),(R Z5776 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3337,(R (R Z6759 u40 40) u104 104),Z3337,Z3337⟩,⟨Z4571,(R Z7732 u52 52),Z4571,Z4571⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4591 u107 107),Z7778,(R u1 Z10 1)⟩,⟨Z952,(R Z5283 u107 107),Z952,Z952⟩,⟨(R u7 Z1997 7),(R Z5789 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3357,Z6766,Z3357,Z3357⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4941,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u94 94),Z5390,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2321 u61 61),(R Z6024 u52 52),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3708,(R (R Z6912 u40 40) u104 104),Z3708,Z3708⟩⟩,⟨⟨(R Z461 u12 12),Z5060,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1405 28),(R (R Z5484 u27 27) u117 117),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2646,Z6268,Z2646,Z2646⟩,⟨Z4050,(R Z7195 u80 80),Z4050,Z4050⟩⟩,⟨⟨Z705,(R (R Z5161 u107 107) u117 117),Z705,Z705⟩,⟨(R (R Z1759 u100 100) u114 114),Z5612,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u57 Z2945 57),(R (R Z6516 u40 40) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4306,Z7495,Z4306,Z4306⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4643,Z7812,(R u65 Z27 65)⟩,⟨(R u28 Z984 28),(R (R Z5321 u27 27) u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u121 Z2126 121),(R Z5817 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3428,Z6802,Z3428,Z3428⟩⟩,⟨⟨Z295,(R Z4959 u27 27),Z295,Z295⟩,⟨Z1197,Z5415,Z1197,Z1197⟩,⟨(R u126 Z2394 126),(R (R Z6082 u40 40) u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3760,Z6947,Z3760,Z3760⟩⟩,⟨⟨(R Z519 u27 27),(R Z5082 u114 114),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5506 u27 27),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2710,(R Z6328 u80 80),Z2710,Z2710⟩,⟨Z4123,(R (R Z7286 u40 40) u104 104),Z4123,Z4123⟩⟩,⟨⟨(R u71 Z751 71),Z5184,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1827 36),Z5630,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u121 Z2963 121),(R (R Z6610 u40 40) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4379 u93 93),(R (R Z7560 u40 40) u104 104),(R Z4379 u93 93),(R Z4379 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4699,(R Z7840 u52 52),(R u1 Z43 1)⟩,⟨(R Z1022 u92 92),Z5341,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2194,(R Z5848 u117 117),Z2194,Z2194⟩,⟨Z3505,Z6828,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z327 71),(R Z4977 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1231 u87 87),(R Z5436 u27 27),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z6150 u40 40) u104 104),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3808,Z7001,Z3808,Z3808⟩⟩,⟨⟨Z605,(R Z5102 u93 93),Z605,Z605⟩,⟨(R u30 Z1609 30),(R Z5548 u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2825,(R (R Z6384 u40 40) u104 104),Z2825,Z2825⟩,⟨Z4192,(R (R Z7372 u40 40) u104 104),Z4192,Z4192⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5208 u27 27) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,(R Z5717 u107 107),Z1902,Z1902⟩,⟨Z3071,Z6664,Z3071,Z3071⟩,⟨(R Z4411 u93 93),(R (R (R Z7625 u40 40) u52 52) u104 104),(R Z4411 u93 93),(R Z4411 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4921,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u30 Z1078 30),Z5370,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u36 Z2250 36),Z5978,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3644,(R (R Z6869 u40 40) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z389 1),(R Z5022 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1322,(R Z5466 u27 27),Z1322,Z1322⟩,⟨(R u57 Z2512 57),Z6212,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3859,(R Z7036 u52 52),Z3859,Z3859⟩⟩,⟨⟨Z652,(R Z5123 u117 117),Z652,Z652⟩,⟨(R u65 Z1692 65),(R Z5570 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z6444 u52 52),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨(R Z4260 u93 93),(R Z7453 u80 80),(R Z4260 u93 93),(R Z4260 u93 93)⟩⟩,⟨⟨Z902,(R (R Z5229 u93 93) u114 114),Z902,Z902⟩,⟨Z1957,(R Z5758 u107 107),Z1957,Z1957⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6712 u52 52),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨Z4535,Z7701,Z4535,Z4535⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4598 u107 107) u114 114),(R (R (R Z7789 u40 40) u52 52) u104 104),(R u1 Z15 1)⟩,⟨Z967,Z5293,Z967,Z967⟩,⟨(R u71 Z2021 71),(R Z5793 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3376,Z6776,Z3376,Z3376⟩⟩,⟨⟨Z267,Z4945,Z267,Z267⟩,⟨(R u7 Z1135 7),(R Z5399 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2345,Z6036,Z2345,Z2345⟩,⟨Z3716,Z6923,Z3716,Z3716⟩⟩,⟨⟨(R u76 Z477 76),(R Z5067 u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R Z5489 u27 27),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨Z2656,Z6284,Z2656,Z2656⟩,⟨(R Z4068 u93 93),Z7231,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨(R u7 Z714 7),(R Z5166 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5617 u107 107),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u121 Z2951 121),(R Z6528 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4318 u27 27),(R Z7499 u52 52),(R Z4318 u27 27),(R Z4318 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4655,Z7820,(R u65 Z31 65)⟩,⟨Z1000,(R Z5325 u27 27),Z1000,Z1000⟩,⟨(R (R Z2157 u46 46) u58 58),Z5821,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3469,Z6806,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z305 7),(R Z4963 u27 27),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1206,(R (R (R Z5422 u27 27) u93 93) u107 107),Z1206,Z1206⟩,⟨(R u63 Z2404 63),Z6100,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3775,Z6959,Z3775,Z3775⟩⟩,⟨⟨(R Z545 u107 107),Z5086,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5514 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2716 u100 100) u114 114),(R Z6340 u80 80),(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z4140,(R Z7298 u80 80),Z4140,Z4140⟩⟩,⟨⟨(R Z780 u12 12),(R Z5194 u93 93),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u52 52),Z5636,(R (R (R u36 Z1844 36) u40 40) u52 52),(R (R (R u36 Z1844 36) u40 40) u52 52)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6622 u52 52),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨(R (R Z4387 u93 93) u107 107),(R Z7576 u52 52),(R (R Z4387 u93 93) u107 107),(R (R Z4387 u93 93) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4904,(R (R Z7845 u40 40) u104 104),(R u65 Z65 65)⟩,⟨Z1032,(R Z5346 u114 114),Z1032,Z1032⟩,⟨Z2202,Z5866,Z2202,Z2202⟩,⟨Z3522,(R Z6837 u52 52),Z3522,Z3522⟩⟩,⟨⟨Z334,Z4984,Z334,Z334⟩,⟨(R u57 Z1242 57),(R Z5440 u27 27),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6168,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3826,(R Z7014 u52 52),Z3826,Z3826⟩⟩,⟨⟨Z618,(R (R Z5109 u93 93) u114 114),Z618,Z618⟩,⟨(R u30 (R u28 Z1617 28) 30),(R (R (R Z5553 u93 93) u107 107) u114 114),(R u30 (R u28 Z1617 28) 30),(R u30 (R u28 Z1617 28) 30)⟩,⟨Z2829,(R Z6396 u52 52),Z2829,Z2829⟩,⟨Z4203,(R (R (R Z7390 u40 40) u52 52) u104 104),Z4203,Z4203⟩⟩,⟨⟨Z864,(R Z5214 u27 27),Z864,Z864⟩,⟨(R Z1921 u117 117),(R Z5723 u107 107),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z3120 u92 92) u128 128),(R (R Z6676 u40 40) u104 104),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,⟨(R Z4434 u107 107),(R Z7632 u52 52),(R Z4434 u107 107),(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4926,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u30 Z1087 30),(R Z5376 u114 114),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u36 Z2259 36),Z5994,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3654,(R (R Z6875 u40 40) u104 104),Z3654,Z3654⟩⟩,⟨⟨(R u65 Z415 65),(R Z5032 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5470 u27 27),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2570,(R Z6226 u52 52),Z2570,Z2570⟩,⟨Z3863,(R (R (R Z7077 u40 40) u80 80) u104 104),Z3863,Z3863⟩⟩,⟨⟨Z657,Z5146,Z657,Z657⟩,⟨(R u65 Z1700 65),(R (R Z5577 u93 93) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6464,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z4271,(R (R (R Z7463 u40 40) u80 80) u104 104),Z4271,Z4271⟩⟩,⟨⟨(R Z913 u114 114),(R Z5233 u93 93),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1971 u104 104),Z5765,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3320,(R (R Z6726 u40 40) u104 104),Z3320,Z3320⟩,⟨(R Z4555 u107 107),(R Z7710 u52 52),(R Z4555 u107 107),(R Z4555 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4614 u107 107),Z7795,(R u65 Z19 65)⟩,⟨Z971,(R Z5307 u117 117),Z971,Z971⟩,⟨Z2083,(R (R Z5798 u107 107) u117 117),Z2083,Z2083⟩,⟨Z3386,(R Z6789 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z287,Z4949,Z287,Z287⟩,⟨(R u7 Z1143 7),(R (R Z5404 u114 114) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2380 126),(R Z6044 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3722,Z6931,Z3722,Z3722⟩⟩,⟨⟨(R u76 Z481 76),(R Z5073 u27 27),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R (R Z5494 u27 27) u114 114),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2661,(R Z6296 u80 80),Z2661,Z2661⟩,⟨Z4092,Z7261,Z4092,Z4092⟩⟩,⟨⟨(R u7 Z722 7),Z5173,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1803,(R (R Z5621 u107 107) u117 117),Z1803,Z1803⟩,⟨(R u121 Z2955 121),Z6580,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4350 u27 27),Z7519,(R Z4350 u27 27),(R Z4350 u27 27)⟩⟩⟩,⟨⟨⟨Z35,Z4667,(R (R (R Z7825 u40 40) u52 52) u104 104),Z35⟩,⟨Z1008,(R (R Z5331 u93 93) u107 107),Z1008,Z1008⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5832 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3488,Z6814,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z316 7),(R Z4969 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1221,(R (R Z5426 u27 27) u93 93),Z1221,Z1221⟩,⟨(R u63 Z2413 63),Z6116,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3782,Z6973,Z3782,Z3782⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5093 u27 27) u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1574 u27 27),(R Z5518 u93 93),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2738,Z6352,Z2738,Z2738⟩,⟨(R Z4155 u107 107),(R (R Z7327 u40 40) u104 104),(R Z4155 u107 107),(R Z4155 u107 107)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5199 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1885,Z5644,Z1885,Z1885⟩,⟨(R u57 Z3021 57),(R (R Z6636 u40 40) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4394 u93 93),Z7601,(R Z4394 u93 93),(R Z4394 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4908,(R Z7849 u52 52),(R u65 Z69 65)⟩,⟨Z1047,Z5350,Z1047,Z1047⟩,⟨Z2213,Z5958,Z2213,Z2213⟩,⟨Z3548,Z6852,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z339 7),Z4989,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),(R Z5457 u27 27),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2481,Z6180,Z2481,Z2481⟩,⟨Z3830,(R (R Z7022 u40 40) u104 104),Z3830,Z3830⟩⟩,⟨⟨Z625,(R Z5113 u93 93),Z625,Z625⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5559 u93 93),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2837,Z6416,Z2837,Z2837⟩,⟨Z4235,(R (R (R Z7406 u40 40) u80 80) u104 104),Z4235,Z4235⟩⟩,⟨⟨Z882,(R (R Z5218 u27 27) u117 117),Z882,Z882⟩,⟨Z1931,(R (R Z5739 u114 114) u117 117),Z1931,Z1931⟩,⟨(R u126 Z3197 126),(R (R (R Z6684 u40 40) u52 52) u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R Z4448 u114 114),Z7659,(R Z4448 u114 114),(R Z4448 u114 114)⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4931 u114 114),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1106,Z5380,Z1106,Z1106⟩,⟨(R u76 Z2287 76),Z6004,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3663,(R Z6879 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5043 u114 114) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,(R (R (R Z5475 u27 27) u107 107) u114 114),Z1384,Z1384⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6236 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3880,(R (R (R Z7165 u40 40) u52 52) u104 104),Z3880,Z3880⟩⟩,⟨⟨Z685,(R Z5151 u114 114),Z685,Z685⟩,⟨Z1712,(R Z5584 u93 93),Z1712,Z1712⟩,⟨Z2917,(R (R Z6476 u40 40) u104 104),Z2917,Z2917⟩,⟨(R Z4279 u107 107),(R (R (R Z7474 u40 40) u80 80) u104 104),(R Z4279 u107 107),(R Z4279 u107 107)⟩⟩,⟨⟨Z917,Z5242,Z917,Z917⟩,⟨Z1975,Z5771,Z1975,Z1975⟩,⟨Z3325,(R Z6749 u80 80),Z3325,Z3325⟩,⟨Z4564,(R (R Z7723 u40 40) u104 104),Z4564,Z4564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4630,(R Z7806 u52 52),(R u65 Z23 65)⟩,⟨Z976,(R Z5317 u27 27),Z976,Z976⟩,⟨(R u57 Z2099 57),(R (R Z5805 u107 107) u114 114),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3415,Z6795,Z3415,Z3415⟩⟩,⟨⟨Z291,(R Z4955 u27 27),Z291,Z291⟩,⟨(R u7 Z1149 7),Z5409,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2388 126),Z6060,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3738,(R Z6937 u80 80),Z3738,Z3738⟩⟩,⟨⟨Z493,Z5078,Z493,Z493⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5500 u27 27),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2665,(R Z6308 u80 80),Z2665,Z2665⟩,⟨Z4110,(R (R Z7273 u40 40) u104 104),Z4110,Z4110⟩⟩,⟨⟨(R u71 Z745 71),(R Z5178 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5626 u114 114),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u121 Z2959 121),Z6592,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4363 u27 27),(R (R Z7541 u40 40) u104 104),(R Z4363 u27 27),(R Z4363 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4683 u114 114),(R Z7832 u52 52),(R u1 Z39 1)⟩,⟨(R Z1017 u92 92),(R Z5335 u93 93),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2185,(R Z5841 u114 114),Z2185,Z2185⟩,⟨Z3498,Z6822,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4973 u93 93) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1225,(R Z5432 u27 27),Z1225,Z1225⟩,⟨(R (R Z2448 u107 107) u127 127),Z6136,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3801,Z6979,Z3801,Z3801⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5097 u27 27),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5540 u93 93),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u126 Z2812 126),Z6372,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4168 u114 114),(R (R Z7348 u40 40) u104 104),(R Z4168 u114 114),(R Z4168 u114 114)⟩⟩,⟨⟨(R u65 Z845 65),Z5203,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1895,Z5650,Z1895,Z1895⟩,⟨(R u121 Z3046 121),(R Z6648 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4403 u93 93),(R (R Z7613 u40 40) u104 104),(R Z4403 u93 93),(R Z4403 u93 93)⟩⟩⟩,⟨⟨⟨Z88,Z4913,Z88,Z88⟩,⟨(R (R Z1074 u93 93) u117 117),Z5366,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u36 Z2244 36),(R Z5970 u80 80),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3583,(R (R Z6864 u40 40) u104 104),Z3583,Z3583⟩⟩,⟨⟨(R u71 Z363 71),(R Z5012 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u30 (R u28 Z1299 28) 30),(R Z5461 u27 27),(R u30 (R u28 Z1299 28) 30),(R u30 (R u28 Z1299 28) 30)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6200,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3839,(R (R (R Z7029 u40 40) u52 52) u104 104),Z3839,Z3839⟩⟩,⟨⟨Z647,Z5119,Z647,Z647⟩,⟨Z1659,(R Z5564 u93 93),Z1659,Z1659⟩,⟨Z2848,(R (R Z6430 u40 40) u104 104),Z2848,Z2848⟩,⟨(R Z4253 u27 27),(R Z7422 u80 80),(R Z4253 u27 27),(R Z4253 u27 27)⟩⟩,⟨⟨Z891,(R Z5225 u93 93),Z891,Z891⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5753 u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z3207 126),(R Z6696 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨Z4462,(R Z7683 u52 52),Z4462,Z4462⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4935,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,(R Z5385 u107 107),Z1118,Z1118⟩,⟨(R (R Z2316 u46 46) u61 61),Z6014,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3674,Z6892,Z3674,Z3674⟩⟩,⟨⟨(R u65 Z431 65),(R Z5051 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1390 u92 92),(R (R Z5479 u27 27) u107 107),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2635 u52 52),Z6252,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3884,Z7175,Z3884,Z3884⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5157 u107 107),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1729,Z5606,Z1729,Z1729⟩,⟨(R (R Z2929 u104 104) u128 128),Z6500,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩,⟨(R Z4292 u114 114),(R (R Z7486 u52 52) u80 80),(R Z4292 u114 114),(R Z4292 u114 114)⟩⟩,⟨⟨(R Z942 u27 27),(R Z5268 u107 107),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u7 Z1992 7),(R Z5777 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3351,Z6761,Z3351,Z3351⟩,⟨Z4580,Z7769,Z4580,Z4580⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30839 ok30839)
