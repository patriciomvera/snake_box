import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s17516 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 855785093397463048) (lf 155653) (lf 155653)) (lf 11745452199) (lf 15772442787) (lf 136349643374616)) (node (lf 2214731785) (lf 105015844126878) (lf 17248936113) (lf 128658296356966)) (node (lf 1269787) (lf 129207314784459) (lf 3178761) (lf 1130485978969063432)) (node (lf 6778298403) (lf 135254830104726) (lf 3178821) (lf 1130514567882424352))) (node (node (node (lf 1409359877) (lf 8191020978444014092300) (lf 1409359877) (lf 1409359877)) (lf 864788446912544912) (lf 61029942616135) (lf 1736788)) (node (lf 5570207763) (lf 5033746499) (lf 2056371) (lf 126458065109076)) (node (lf 4228128799) (lf 120960037978252) (lf 3277077) (lf 1130485979237498892)) (node (lf 126455515504802) (lf 9224362949183415074970) (lf 3490133) (lf 1130507971215212582))) (node (node (node (lf 13221798021) (lf 5903651740395191353366) (lf 13221798021) (lf 13221798021)) (lf 34638576050203) (lf 9076870067985174806694) (lf 125356808634426)) (node (lf 954846693886673028) (lf 125907840311491) (lf 2056427) (lf 8412697176895033917484)) (node (lf 14966579351) (lf 1728595) (lf 3211559) (lf 1130500273559961622)) (node (lf 1053944579064422562) (lf 6510338079) (lf 3391859) (lf 138000118644778))) (node (node (node (lf 112159850864772) (lf 101166210547750) (lf 112159850864772) (lf 112159850864772)) (lf 1564735) (lf 7315742797) (lf 128656551526476)) (node (lf 18143619768329) (lf 1630403) (lf 2105593) (lf 8634058116775067467840)) (node (lf 1008911880453079184) (lf 12544200349672429731860) (lf 3424565) (lf 1130507970409906202)) (node (lf 846773498580074636) (lf 140752589668572) (lf 3539325) (lf 1130525565012131902)))) (node (node (node (node (lf 548883) (lf 5903624713299868942348) (lf 548883) (lf 548883)) (lf 16040452263) (lf 59930430971941) (lf 125354526933016)) (node (lf 5436088337) (lf 175926223028256) (lf 17181819056) (lf 125355869110316)) (node (lf 1270064574955216914) (lf 128657491845314) (lf 3326217) (lf 1130494775062216712)) (node (lf 125905692565637) (lf 66526963769429) (lf 3227975) (lf 1130494776941264932))) (node (node (node (lf 2483200005) (lf 855785093665898508) (lf 2483200005) (lf 2483200005)) (lf 2523156) (lf 131407143526599) (lf 1884262)) (node (lf 14161191059) (lf 15235326147) (lf 9224480056518695862450) (lf 126459138850916)) (node (lf 6375596059) (lf 7449747535) (lf 3293463) (lf 1130496974353940492)) (node (lf 10994520702001000833058) (lf 6241869901) (lf 3342687) (lf 137999850078246))) (node (node (node (lf 145136608681988) (lf 909828289865531414) (lf 145136608681988) (lf 145136608681988)) (lf 103916399648923) (lf 59930565173291) (lf 112163071557696)) (node (lf 116558434312324) (lf 13758931077) (lf 2105595) (lf 8265006138411358617658)) (node (lf 53330676293657) (lf 14295916739) (lf 3162411) (lf 1130512368188047382)) (node (lf 59926403915789) (lf 15101321435) (lf 3408249) (lf 1130525564072607792))) (node (node (node (lf 647199) (lf 891817192172601406) (lf 647199) (lf 647199)) (lf 4362592287) (lf 7315497005) (lf 125358553464916)) (node (lf 48929945329673) (lf 13289160840) (lf 17248821441) (lf 8412670172889455689804)) (node (lf 2885984291) (lf 1098995421161226388) (lf 3408183) (lf 137999044706330)) (node (lf 4228259887) (lf 140752589652128) (lf 3441023) (lf 1130525565549002822)))) (node (node (node (node (lf 1335429) (lf 6493920523659648335884) (lf 1335429) (lf 1335429)) (lf 1369121227842879504) (lf 13134568226422340206628) (lf 7527136356769936703512)) (node (lf 11879456909) (lf 106115557105825) (lf 2056437) (lf 123158187999296)) (node (lf 120409073868947) (lf 42336231399437) (lf 3260685) (lf 1130512367248523272)) (node (lf 1026915284114751620) (lf 52232909840411) (lf 3195211) (lf 1130512369127571492))) (node (node (node (lf 10000343173) (lf 828752501322055700) (lf 10000343173) (lf 10000343173)) (lf 20804255782) (lf 135805726941351) (lf 116559775957036)) (node (lf 14161240211) (lf 1613893) (lf 2040055) (lf 8412580083304722071596)) (node (lf 10805829787) (lf 6375989319) (lf 3277083) (lf 1130525561656688652)) (node (lf 102815948431523) (lf 15101305051) (lf 3309929) (lf 138001058709546))) (node (node (node (lf 83572548509828) (lf 855785095008075808) (lf 83572548509828) (lf 83572548509828)) (lf 9224227824150620029098) (lf 131407411962027) (lf 125357211287616)) (node (lf 87421443301523) (lf 117111747289221) (lf 2105565) (lf 8043699252721969889338)) (node (lf 10625756967207516176400) (lf 1744981) (lf 3178801) (lf 137998776467478)) (node (lf 103915460059301) (lf 1843297) (lf 3506553) (lf 16845832272))) (node (node (node (lf 1433745) (lf 999903583229689918) (lf 1433745) (lf 1433745)) (lf 516143) (lf 7449960527) (lf 123159932829786)) (node (lf 101715094462601) (lf 1663051) (lf 3252619) (lf 8412724216084984234060)) (node (lf 12013838499) (lf 14967005335) (lf 3391803) (lf 1130534358689366042)) (node (lf 7449468971) (lf 7181492323) (lf 105563317338136) (lf 1130534361910591562)))) (node (node (node (node (lf 1597603) (lf 7305577262904345001996) (lf 1597603) (lf 1597603)) (lf 106114751766673) (lf 134155788370084) (lf 1409068)) (node (lf 792721505079361672) (lf 9445602264933595480224) (lf 2023635) (lf 125358016593996)) (node (lf 981886983952621714) (lf 120960038027460) (lf 3244303) (lf 1130525561388253192)) (node (lf 11678310562) (lf 122610245066955) (lf 3244369) (lf 1130534359360454692))) (node (node (node (lf 11074117765) (lf 101165002522644) (lf 11074117765) (lf 11074117765)) (lf 16644513944) (lf 1108016365720846502) (lf 112162668904506)) (node (lf 10182981044251920580612) (lf 13758931139) (lf 25233924200) (lf 8265060173910305767468)) (node (lf 10671579287) (lf 1513254010252525584) (lf 3244321) (lf 1130488178931875862)) (node (lf 837765199746654370) (lf 15101305037) (lf 3309935) (lf 1130514568553513002))) (node (node (node (lf 112709673787525) (lf 909817290588504100) (lf 112709673787525) (lf 112709673787525)) (lf 9224227823600260169882) (lf 1126030764498763946) (lf 116561923440716)) (node (lf 1253401) (lf 1468229558850871362) (lf 7449862207) (lf 8634058113476532584506)) (node (lf 123705863905425) (lf 51133264076821) (lf 3309873) (lf 1130494776270176282)) (node (lf 846773498580123812) (lf 53332689952801) (lf 3375485) (lf 1130512370872401982))) (node (node (node (lf 1140957193) (lf 12348883032) (lf 1140957193) (lf 1140957193)) (lf 105565935583406) (lf 16040943847) (lf 128657893703776)) (node (lf 720660063086346376) (lf 12175328513094859710530) (lf 3449251) (lf 8412724220483030745172)) (node (lf 15235080355) (lf 16577716375) (lf 3408193) (lf 1130500274231050272)) (node (lf 11879702699) (lf 15369789603) (lf 123155503644696) (lf 1130534363252768862))))) (node (node (node (node (node (lf 286725) (lf 101164197281800) (lf 286725) (lf 286725)) (lf 12819226795) (lf 1876069) (lf 102264782405656)) (node (lf 3288473609) (lf 1581121) (lf 2097390) (lf 105564659515436)) (node (lf 50031738740763) (lf 119860459299010) (lf 3227913) (lf 1130488177992351752)) (node (lf 6778363941) (lf 135254024700054) (lf 3227973) (lf 137999447359520))) (node (node (node (lf 2483101701) (lf 666609717644263436) (lf 2483101701) (lf 2483101701)) (lf 12550824099) (lf 61029942616103) (lf 1785946)) (node (lf 1812127763) (lf 13356277955) (lf 1859795) (lf 123159932829786)) (node (lf 6375612447) (lf 5436465227) (lf 3162391) (lf 1130488178260787212)) (node (lf 1400875) (lf 1810525) (lf 3391835) (lf 1130512369261789222))) (node (node (node (lf 1122313) (lf 7010456384819777716246) (lf 1122313) (lf 1122313)) (lf 172627486793770) (lf 66527500755045) (lf 126456320278586)) (node (lf 116558434312338) (lf 125908377182403) (lf 2056411) (lf 8634085127377715462188)) (node (lf 14966841503) (lf 6107603027) (lf 3227943) (lf 138001058545686)) (node (lf 1417261) (lf 6376087631) (lf 3424627) (lf 1130534359763107882))) (node (node (node (lf 112161729912964) (lf 855785095679164458) (lf 112161729912964) (lf 112161729912964)) (lf 4362592315) (lf 7315742765) (lf 136353133035596)) (node (lf 48930482233367) (lf 1892551) (lf 17249018081) (lf 8634103152771341254720)) (node (lf 1008911880453030032) (lf 121510330671253) (lf 3473717) (lf 1130511268944838682)) (node (lf 1433647) (lf 123709958095008) (lf 3359103) (lf 1130534361105285182)))) (node (node (node (node (lf 548899) (lf 6051198665889813790732) (lf 548899) (lf 548899)) (lf 16040583343) (lf 57731139018789) (lf 126454038577176)) (node (lf 5436219409) (lf 106115691389105) (lf 2097328) (lf 126455380754476)) (node (lf 1270064576834289691) (lf 1679437) (lf 3178765) (lf 1130496974085505032)) (node (lf 94569074278532) (lf 66526426865689) (lf 3260743) (lf 1130496975964553252))) (node (node (node (lf 4630683653) (lf 101164465651724) (lf 4630683653) (lf 4630683653)) (lf 20669825044) (lf 131407143526567) (lf 1917034)) (node (lf 10403111059) (lf 13624729795) (lf 2040053) (lf 128658162139236)) (node (lf 4228112407) (lf 5302214727) (lf 3326231) (lf 1130507969470382092)) (node (lf 10994736874783114616866) (lf 6510321749) (lf 3391845) (lf 1130525563401519142))) (node (node (node (lf 145137145610249) (lf 101165136805910) (lf 145137145610249) (lf 145137145610249)) (lf 105015911276715) (lf 61030076604459) (lf 116561118134336)) (node (lf 1237015) (lf 15369674949) (lf 2056413) (lf 8486367067296275890234)) (node (lf 53330676293649) (lf 14295916691) (lf 3195179) (lf 1130514567211335702)) (node (lf 97318390292645) (lf 15101321375) (lf 3424633) (lf 138001461477438))) (node (node (node (lf 647215) (lf 909831590682116158) (lf 647215) (lf 647215)) (lf 4228341807) (lf 1957999) (lf 126458065109076)) (node (lf 48930482233353) (lf 13289160840) (lf 3187075) (lf 8634031101774372962380)) (node (lf 2886000675) (lf 9003002017000365523092) (lf 3424567) (lf 137999044771866)) (node (lf 7449485359) (lf 1859683) (lf 3539327) (lf 1130534361642156102)))) (node (node (node (node (lf 1597573) (lf 828743704692031500) (lf 1597573) (lf 1597573)) (lf 1369129474381430800) (lf 13134568224772871192612) (lf 8412634115505134338072)) (node (lf 10805715081) (lf 106115288670369) (lf 2007219) (lf 125357211287616)) (node (lf 102265185853586) (lf 44535388872717) (lf 3293453) (lf 1130514566271811592)) (node (lf 125355869642884) (lf 12765570287955625001034) (lf 3342667) (lf 1130514568150859812))) (node (node (node (lf 11074084997) (lf 738671708655091732) (lf 11074084997) (lf 11074084997)) (lf 20804255766) (lf 131407143297191) (lf 125355869110316)) (node (lf 7748434236364146507923) (lf 55531042086981) (lf 2023655) (lf 8633941012189639344172)) (node (lf 10805829783) (lf 7449731143) (lf 3326235) (lf 1130485979774369812)) (node (lf 129204227498147) (lf 14832853205) (lf 3342697) (lf 1130507971483648042))) (node (node (node (lf 1206988890464952324) (lf 101165807894560) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 9224227824150620029082) (lf 131407411765419) (lf 126456722931776)) (node (lf 10268893331) (lf 8412670172895966150788) (lf 2105533) (lf 8265096210403906191418)) (node (lf 106113677910169) (lf 48933972369477) (lf 3211569) (lf 1130534358420930582)) (node (lf 103915728511141) (lf 53332690051105) (lf 3539321) (lf 138003608961118))) (node (node (node (lf 1433759) (lf 1071961177267748926) (lf 1433759) (lf 1433759)) (lf 106115691405487) (lf 7449960495) (lf 126458467762266)) (node (lf 88520954912905) (lf 58829979623499) (lf 3260675) (lf 8634085144969901506636)) (node (lf 15235063971) (lf 14161600663) (lf 3522875) (lf 1130493677161185312)) (node (lf 4228243495) (lf 15504023779) (lf 112160387203096) (lf 138003608223824)))) (node (node (node (node (lf 106663500726404) (lf 7453151215494289850380) (lf 106663500726404) (lf 106663500726404)) (lf 12953460909) (lf 1099004218327990436) (lf 1523770)) (node (lf 1204243) (lf 1597507) (lf 2023603) (lf 126457528238156)) (node (lf 1302559) (lf 112713499443340) (lf 3260687) (lf 1130534357481406472)) (node (lf 126455515504802) (lf 122610245001371) (lf 3293521) (lf 1130496976098770982))) (node (node (node (lf 13221601413) (lf 101165002588180) (lf 13221601413) (lf 13221601413)) (lf 136352328261784) (lf 1071983720075411622) (lf 116560715481146)) (node (lf 117108257235091) (lf 14295802051) (lf 25233924184) (lf 8043735273822407524396)) (node (lf 12819095707) (lf 12396644407632502292496) (lf 3277089) (lf 1130491477466808342)) (node (lf 1053937981860438178) (lf 14832804045) (lf 3342703) (lf 138000118448170))) (node (node (node (lf 112711552868493) (lf 90165859713060) (lf 112711552868493) (lf 112711552868493)) (lf 12953559227) (lf 1126030764498567338) (lf 123158993305676)) (node (lf 18143619768341) (lf 179227241013314) (lf 25636487262) (lf 8486421113790339317824)) (node (lf 123708011454617) (lf 48933972254741) (lf 3326257) (lf 1130496975293464602)) (node (lf 792728653582860428) (lf 53332555800657) (lf 3391869) (lf 1130514569895690302))) (node (node (node (lf 2214731789) (lf 130854232637528) (lf 2214731789) (lf 2214731789)) (lf 105565935583390) (lf 16040943791) (lf 136354475212896)) (node (lf 828750302635278484) (lf 12175328519692063694914) (lf 3514795) (lf 8486511196778003169364)) (node (lf 12013887651) (lf 16577519767) (lf 3440961) (lf 138001058627616)) (node (lf 11879702695) (lf 15772475619) (lf 125354526933016) (lf 5460866824533992112136))))) (node (node (node (node (node (lf 548869) (lf 5534689831825006821388) (lf 548869) (lf 548869)) (lf 16040452267) (lf 59930162520101) (lf 116558433779736)) (node (lf 5435957257) (lf 35738356162593) (lf 17181819056) (lf 112161729380396)) (node (lf 50031738707987) (lf 128656552321218) (lf 3260681) (lf 1130491476527284232)) (node (lf 10773348923200854310916) (lf 135254830006422) (lf 3162439) (lf 1130525562998865952))) (node (node (node (lf 4630585349) (lf 8781316788803793485836) (lf 4630585349) (lf 4630585349)) (lf 12550824083) (lf 57731273252903) (lf 1835104)) (node (lf 10134659219) (lf 13624713411) (lf 1859763) (lf 125359358771296)) (node (lf 2080595991) (lf 5436465223) (lf 3227927) (lf 1130491476795719692)) (node (lf 58827831877675) (lf 6510321755) (lf 3277151) (lf 1130514568285077542))) (node (node (node (lf 1188963496839159812) (lf 7010483406417541988374) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 172627486793754) (lf 197919140266084) (lf 128655343566906)) (node (lf 954846693886673028) (lf 14295867589) (lf 2056379) (lf 7822284280641524072506)) (node (lf 8191210140627843104918) (lf 1745107) (lf 3309863) (lf 1130507970141470742)) (node (lf 26941055131685) (lf 6376087583) (lf 3252619) (lf 1130507971886301232))) (node (node (node (lf 253969) (lf 855785096081817648) (lf 253969) (lf 253969)) (lf 4362592315) (lf 7315693645) (lf 119860995244116)) (node (lf 48929945346057) (lf 13356277897) (lf 2105569) (lf 8043735291414593568844)) (node (lf 1335331) (lf 1098999269653364932) (lf 3522869) (lf 1130512368456482842)) (node (lf 3288719403) (lf 1153045214564941984) (lf 3383707) (lf 1130514570432561222)))) (node (node (node (node (lf 1161964990027153412) (lf 6124985642184786214924) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 1450033) (lf 59930162274341) (lf 7527046284777389129752)) (node (lf 9731940489) (lf 106115691389089) (lf 811091) (lf 105565599039546)) (node (lf 10404369013426501148690) (lf 44535388921925) (lf 3195149) (lf 138001058430984)) (node (lf 125355869642914) (lf 66526963769369) (lf 3293511) (lf 138001058660388))) (node (node (node (lf 4630814725) (lf 101164465717260) (lf 4630814725) (lf 4630814725)) (lf 20669825044) (lf 127008828350631) (lf 2031736)) (node (lf 12013723795) (lf 14161633475) (lf 2007269) (lf 136354743648356)) (node (lf 6375596055) (lf 6375989323) (lf 3195163) (lf 1130512367516958732)) (node (lf 10994736881380318601250) (lf 6510321741) (lf 3457381) (lf 1130534359494672422))) (node (node (node (lf 10268778629) (lf 7010483408616565243930) (lf 10268778629) (lf 10268778629)) (lf 105015911211163) (lf 13355938164705535475754) (lf 119859653066816)) (node (lf 2080579607) (lf 14295801989) (lf 2056381) (lf 8633941019886220738618)) (node (lf 10625612834976808763408) (lf 1794259) (lf 3244331) (lf 137998776270870)) (node (lf 103915728511147) (lf 14967070879) (lf 3449251) (lf 138001998348358))) (node (node (node (lf 1216014783430770704) (lf 104465953325118) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 516155) (lf 7449960551) (lf 128657088397396)) (node (lf 88520954929289) (lf 1622152) (lf 3195139) (lf 8265123241897275113548)) (node (lf 11208532131) (lf 1098999269653250196) (lf 3522871) (lf 1130525562596212762)) (node (lf 3154468903) (lf 6913040483) (lf 1245208) (lf 138002265931850)))) (node (node (node (node (lf 1335443) (lf 7010429357724455305228) (lf 1335443) (lf 1335443)) (lf 11879702701) (lf 13134568226422339960868) (lf 8486457120597125791768)) (node (lf 11879456905) (lf 141300197630113) (lf 2056439) (lf 126456722931776)) (node (lf 119859250970779) (lf 59928820162573) (lf 3162383) (lf 137997836746760)) (node (lf 6912598055) (lf 12765570287955625000986) (lf 3178833) (lf 137999715794980))) (node (node (node (lf 13221568645) (lf 828759098391920660) (lf 13221568645) (lf 13221568645)) (lf 12886417560) (lf 135805189808295) (lf 128654404042796)) (node (lf 1220629) (lf 11953868503918561476612) (lf 2039929) (lf 7822338316140471222316)) (node (lf 12819112095) (lf 7449862223) (lf 3178785) (lf 1130494775867523092)) (node (lf 129205167038635) (lf 14832853197) (lf 3457387) (lf 1130511270018580522))) (node (node (node (lf 1207006482650996740) (lf 855785095276511268) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 9224227824150619963546) (lf 129207851638955) (lf 128655746220096)) (node (lf 10671562903) (lf 1630279) (lf 1810621) (lf 8265123232001670463546)) (node (lf 123705863954585) (lf 48933972369429) (lf 3244337) (lf 1130491477735243802)) (node (lf 97318390243469) (lf 53332690018385) (lf 3187075) (lf 138004682702958))) (node (node (node (lf 11678236816) (lf 122058139484240) (lf 11678236816) (lf 11678236816)) (lf 106115691405471) (lf 7449927727) (lf 125359358771296)) (node (lf 101715631349909) (lf 58829979607107) (lf 3318163) (lf 8265123246295321624660)) (node (lf 11476983971) (lf 16577716423) (lf 3350935) (lf 1130494776672829472)) (node (lf 7449468967) (lf 15772459235) (lf 116558433779736) (lf 138004682096720)))) (node (node (node (node (lf 1089541) (lf 666609716033650700) (lf 1089541) (lf 1089541)) (lf 11879686289) (lf 134155788124324) (lf 1572928)) (node (lf 1543675923) (lf 5033730115) (lf 2056419) (lf 123159530176596)) (node (lf 2214846491) (lf 120960038027404) (lf 3293455) (lf 1103463281961631756)) (node (lf 15436406946) (lf 9224371956933029675210) (lf 3342673) (lf 1130500274633703462))) (node (node (node (lf 11074183301) (lf 101165002719252) (lf 11074183301) (lf 11074183301)) (lf 136352328261784) (lf 1108012517094375590) (lf 119859250413626)) (node (lf 117108257235077) (lf 15369543875) (lf 206716307046488) (lf 8412670155297269645356)) (node (lf 14966579355) (lf 1513262256791076880) (lf 3178789) (lf 1130494776001740822)) (node (lf 1053944579064430763) (lf 1826911) (lf 3482023) (lf 138000118513706))) (node (node (node (lf 112711552835717) (lf 855785095410728998) (lf 112711552835717) (lf 112711552835717)) (lf 12685107373) (lf 1126029114627145898) (lf 125358016593996)) (node (lf 13745439023113) (lf 179227241070663) (lf 25636487230) (lf 8633995066380284166208)) (node (lf 864779649745617040) (lf 51132995510293) (lf 3375413) (lf 1130500273828397082)) (node (lf 846773498580123788) (lf 53332555800609) (lf 3416479) (lf 138001460625470))) (node (node (node (lf 3288473613) (lf 7453367415764194721854) (lf 3288473613) (lf 3288473613)) (lf 864796144299262110) (lf 16040911023) (lf 126459138850916)) (node (lf 828746454143238280) (lf 120410282221763) (lf 3547567) (lf 8634085152666482901082)) (node (lf 15235113123) (lf 135254830104774) (lf 3522881) (lf 1130507970812559392)) (node (lf 12819243183) (lf 15504007331) (lf 126454038577176) (lf 828743704423596040))))) (node (node (node (node (node (lf 286739) (lf 5682263784414951669772) (lf 286739) (lf 286739)) (lf 12819226791) (lf 59930430971973) (lf 123155503644696)) (node (lf 3288604689) (lf 175926223028272) (lf 1949872) (lf 123156845821996)) (node (lf 1270046982769172498) (lf 128657491853515) (lf 3293449) (lf 1130493675550572552)) (node (lf 125905692565667) (lf 1108007568218308758) (lf 3211591) (lf 1130534359092019232))) (node (node (node (lf 1409392645) (lf 738667310608580620) (lf 1409392645) (lf 1409392645)) (lf 2523172) (lf 61029808136231) (lf 1867876)) (node (lf 10403094675) (lf 14161584323) (lf 1728691) (lf 126458870415456)) (node (lf 4228112411) (lf 6376005711) (lf 3277079) (lf 1130494775330652172)) (node (lf 58827831894059) (lf 6241869909) (lf 3318163) (lf 137999850012710))) (node (node (node (lf 1188963496839159812) (lf 855785094336987158) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 105016045559979) (lf 1925227) (lf 136351925076026)) (node (lf 116558232961156) (lf 15369609413) (lf 25502253148) (lf 8043645209526441345082)) (node (lf 1318945) (lf 14698586323) (lf 3326247) (lf 1130511268676403222)) (node (lf 26941055131661) (lf 12913153249393756454942) (lf 3375481) (lf 138000521101360))) (node (node (node (lf 385055) (lf 882809992917844030) (lf 385055) (lf 385055)) (lf 532543) (lf 7315693613) (lf 123159530176596)) (node (lf 18143619751945) (lf 1622212) (lf 2105537) (lf 8265096220299510841420)) (node (lf 2617548835) (lf 1098999269653364884) (lf 3359031) (lf 1130514567479771162)) (node (lf 3288719399) (lf 140752589668512) (lf 3408255) (lf 138001997496390)))) (node (node (node (node (lf 1204357) (lf 6272559594774731063308) (lf 1204357) (lf 1204357)) (lf 11215908654132681342992) (lf 13134568226422340206660) (lf 8412490000317058220056)) (node (lf 10805715085) (lf 106115691323553) (lf 24831082578) (lf 119859653066816)) (node (lf 102815008776339) (lf 44535388921869) (lf 3244301) (lf 1130507969201946632)) (node (lf 125355399856260) (lf 1794139) (lf 3342663) (lf 1130507971080994852))) (node (node (node (lf 9463472261) (lf 828744804740546580) (lf 9463472261) (lf 9463472261)) (lf 4228177943) (lf 135805726941383) (lf 112161729380396)) (node (lf 14161207443) (lf 15235375299) (lf 2007253) (lf 7822284272944942678060)) (node (lf 6375858207) (lf 7449731147) (lf 3244315) (lf 137998105182220)) (node (lf 129204361732267) (lf 6241820749) (lf 3539301) (lf 1130500274902138922))) (node (node (node (lf 10268844169) (lf 738678305724858400) (lf 10268844169) (lf 10268844169)) (lf 102816351084699) (lf 131407411962059) (lf 123158187999296)) (node (lf 1252017190694215698) (lf 15369543813) (lf 2105589) (lf 9150449853951027707962)) (node (lf 87046201075363972919787536) (lf 1728659) (lf 3326251) (lf 1130525562327777302)) (node (lf 97318390292621) (lf 123160269373598) (lf 3473785) (lf 138002266783818))) (node (node (node (lf 1302673) (lf 104465953390654) (lf 1302673) (lf 1302673)) (lf 4228341807) (lf 61030076833871) (lf 136353669906516)) (node (lf 101715631349911) (lf 1605768) (lf 3219847) (lf 8412697194487219961932)) (node (lf 11476967587) (lf 14967005383) (lf 3359035) (lf 137999044902938)) (node (lf 4228243499) (lf 7181475939) (lf 94568200896536) (lf 1130525565817438282)))) (node (node (node (node (lf 1597587) (lf 7231790286609372577804) (lf 1597587) (lf 1597587)) (lf 12953460911) (lf 134155788370116) (lf 8486511163792654336024)) (node (lf 11879587985) (lf 9445602264933595545760) (lf 2023651) (lf 119860458373196)) (node (lf 119859250946194) (lf 112713566560397) (lf 3211535) (lf 137997836812296)) (node (lf 1324114368627269666) (lf 122610379350219) (lf 3211601) (lf 1130525563267301412))) (node (node (node (lf 10000375941) (lf 882806691967041556) (lf 10000375941) (lf 10000375941)) (lf 16644571321) (lf 1108016365720846534) (lf 105565599039546)) (node (lf 5704458261) (lf 11953940561512599404548) (lf 206716307046488) (lf 8043699245025388494892)) (node (lf 14966595743) (lf 12396644407632502292496) (lf 3211553) (lf 1130507970007253012)) (node (lf 129205167022243) (lf 15101305045) (lf 3285391) (lf 1130512369530224682))) (node (node (node (lf 9887797121270329483268) (lf 101166076330020) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 9224218816401005428890) (lf 1126030764498763978) (lf 136352327729216)) (node (lf 86871620378770) (lf 179225630400578) (lf 1153058959936684220) (lf 8486484160886587736122)) (node (lf 123708011454623) (lf 51133264076869) (lf 3260721) (lf 1130493676758532122)) (node (lf 103915728511117) (lf 53332690018337) (lf 3219847) (lf 1130511271360757822))) (node (node (node (lf 1187857) (lf 130854232637520) (lf 1187857) (lf 1187857)) (lf 864796144299262110) (lf 13503516619794991923246) (lf 126458870415456)) (node (lf 101715631349897) (lf 12175256455500821782594) (lf 3350935) (lf 8412697198885266473044)) (node (lf 12013854883) (lf 14966907031) (lf 3375425) (lf 1130496975696117792)) (node (lf 7449600047) (lf 15369789635) (lf 119856968712216) (lf 138004682096728)))) (node (node (node (node (lf 872488965) (lf 666609716570521612) (lf 872488965) (lf 872488965)) (lf 12953460881) (lf 1892455) (lf 1671244)) (node (lf 1812111379) (lf 5570601027) (lf 2056403) (lf 125358553464916)) (node (lf 2214846487) (lf 990904631520952460) (lf 3326223) (lf 1130484879725854732)) (node (lf 15436464295) (lf 9224371956933029675162) (lf 3391829) (lf 138001058676774))) (node (node (node (lf 13221666949) (lf 909808493958610964) (lf 13221666949) (lf 13221666949)) (lf 1531963) (lf 1108016365720617126) (lf 123157785346106)) (node (lf 83572884127876) (lf 117111747289283) (lf 140754200477940) (lf 8634031084182186917932)) (node (lf 12819095703) (lf 1513262256791060496) (lf 3162407) (lf 1130496975025029142)) (node (lf 1053944578930204834) (lf 6510338139) (lf 3359091) (lf 1130525563669954602))) (node (node (node (lf 94567664820356) (lf 909828290939273254) (lf 94567664820356) (lf 94567664820356)) (lf 12953559213) (lf 7315742821) (lf 126457528238156)) (node (lf 48929945346069) (lf 1468229558850871362) (lf 25636356158) (lf 8634031095177303195712)) (node (lf 1008911880453079192) (lf 12544200349672429731908) (lf 3391797) (lf 138001058578458)) (node (lf 846771849111306380) (lf 53332287299617) (lf 3441021) (lf 138001460691006))) (node (node (node (lf 5435957261) (lf 104459510874174) (lf 5435957261) (lf 5435957261)) (lf 105565935485086) (lf 131407344877742) (lf 128658162139236)) (node (lf 828750302635278472) (lf 129206375243971) (lf 3383707) (lf 1130480481410842632)) (node (lf 1351717) (lf 122059885166742) (lf 3547567) (lf 1130512368859136032)) (node (lf 16040468655) (lf 15772442819) (lf 128653061865496) (lf 828744803935240200))))))
set_option maxRecDepth 524288 in
private def p17516 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7bc040806c91c70a14109479180e6238c4d688df098613043c988b506121e4414d82d69363261c4d7878a935b238c4c389ab026204ec08d8073098613040cc801906121e043ed89ad0f71238e4c389ab020225cc098813b0236238c22587b30eee07dc4d789150f1526be03988de91c701cc4d789b1083e24ac471843311be1e42471c07311c526c603984c1034211fc0b68798935f261c4d581310276046c03984c1135e11fc4c3841f125610cc3ec877f135a1eda4d7c7e30f0e1f0c4d6c1ef122926ae08c813d0e9e267c09d874501ce1cf44c3873f03de04c439d8081023601b428a85d50b2a1d344d4c3d90679045e1848017022d24c64988776934f24c43df49a5866a239a4b1c781116a1dfa073c96301cd268e03685150baa154410940e7823204f43a7899f02761d140f981310e76020408d806d0a2a175428089610e66008407380449343073c390499f8986130419683310e9622d43a44963826204ec11789630efa020407080450a02175429187369317262c0e04737827604c43be80e10236258439b899d813a033a4cdc7c5045e1d024ccc9210a5d1b3613386cc932f07fc23f41bf82de06fa2c1c5c50b0526560b781dc8b1f15d42c741cf898213140e781bc923f247c036499382de062a1c2c06d067a0e1428a499183fe120a4b2c08112ca1dd20dfc4c1098a072c0df498f8482041a287c94d0a1d263612081a89317005408b498984ca0a1a4c3c4c1098a25f22b8c5dd0ae126162c482d8930702440ea8220930302440ea88f492ff172c2bd497d82ea08040e0497b83f606624bcc4b912eb131c2e485dd0bb525ce4b9826d12e90d861a1838b074e0d824bbc1fb11bd25ce4b989758982131432245a38bba168a4b9c97312ea15a24b9c233019625cc26f85e712eb17742b8895e92e70ef424a849f07011216106846b0909172e2e685ca92e31474036459f8bba167a4b7c3090fb525b60e087b292d71304262826d0d9925a63ed832f0fc5259e09d828092cb04c408a4119827204624b0c4c3098a25824b1c4c3098a008439b8961814e045a4afc26d048925763ad844b0ecd256e04980ed00a1227644e870292930cc4196894892b305b40c549578992122a4aac13f01ad240e03689030a9515262ea8548811b02340284953898613043dc88b50f6d13ae0f5806d0a2a13ac2a884c504f20a0c10949518b8a150a4a7c539129b1714281494b89861304197833312931e9445a87a2928f089c2e882448adf17942b749458986130445a87e69247152c49182109287131409a828092831e9421387e48a1b175c28648eb91d6084246cc4c309821d643b38427116a1d922f1c8d909bd13fe27f85e309bd24fe3f383770fe524f62eb854a923f14542ea850a89ef163c03684f70a3d13d629f854509d613d4280858d123d24ee28c806c89e301b428a851909d613c42808589123f247c024493980da0b6428c89378b8a162249ac5450b4e1632499c559042124c60b281c0925f05ac0cb492d884e24ae15082de9253109c16c491d838e01f448e4927916a1fa2492c765116a1d9a491c5d70aa524862e285248ab313d42ac491f800a0b6248ec1eb11d9246e225874a923317542914917805e017a48ac02301020384489c04511d301b447485008a6316dc2984911883e0b7a487c4c5051609e2486c4eb0a46033a485c5d50a7d24061c889009213175c29649078baa1612482c325025201b428c84f10b120b5a481c5d70a2d240608484ef8a5a13bc28b806c91ff04d426281fd051e09f247cc0a311f123f6037822091f701b447cc51911ef13c429280ce91eb00e402f4193898a13040c948f389ea1512478c8b5070d23be2a2806d09ea147208cc4c5098604620c9c203037906360c680110325045626284c302290466055811891db083c475c06d0aa223a62ea851491cf130c2608331065a23963f588b50fe1238e46f879891c3081c46fc16d0331237624e8491006600d420d48db89ba23662f184ff0bb3176426348d7898a130c08c427b8992120a13cc27b00e609e2469c20b08fd15b625782c507760d9227ec4fd0ad91746469856e8b4305dc0bc84a886c30d8427dc5a1097613ec2e848cf919e15ba2afc5c909f317742af44e18b9613e42bd8286897f12ac27084be8aef0a2411985770acf17942b345618ac20a2427c857a91ab178c469c5e50ab923461148173898e05cc2b045c38b86123a467c5e50b8d233604b8220919712ac25f48c989f215ac11948c78b9a158210bc21f042e01d2462c2030371230e1da83010631105e25684169183099c11848bf84a622bc0b788bd840606ea0e8c16f03a206e245dc37706de02ca45cc09500a122de1558302916b0aac18448b3842222c629f85d50aa1095e262825d04ad22be2628256915b033c455c58b115316dc29341738b9a177a0b8c17102e612a2453c4b1097d2296241848b114707fc03a48a1892e128c1c0433b86460cea44fc09301ee01420b1c3b90641057e0b1806f02bd0e162ea859486ff0e1424c837e913b1c4c1c887189137131c14385db0bba15e244cc38d0975225e1b880fa912b12e420888938b9216ae2ee85aa91230ee426b488f88662202446c4b911171374444c5c7110f17942f148858946126421e8437041206621a5c3490696006a441c263048522060ba82010341) (ReplayFast.packedGroup 6 0x4cc4d94013838e064c08d80730e7a1d3c289899f00261cfc07a875303ea0d4415a808300f226843a0435188461d4207ac19300421ce40e3874f09861304262807300261cfc0e0801906121d2c1c8873d133e144c08d84cb099211fc20f80f5056a07cc3a289430e761d341f283d90d450ad647781968027064c0e3874f133e1cf4289811b00e613040f680130ea611fc20f81970a8a169c28e806d01eb02143a6401383261cf40f681c70e9e267c0108739023601cc009874b0722112c26c874512861cec040806d0a2e175c296859101830bec04fc0090211004e28980210e72046c26184c1116a0c1c18487490616005c009829b054a109c3a3802505b216142c385890baa175c2e2858109da146415a800d00da0d4404f80810e661cec3a180f50181071e0c9814102861d14133819302821cf428980210e72050c3a281f3026e1cec040811b00e6130c2608511032e107c237847f0e821d4c2138749116a1d2c197806d0a2a145c2ea85d70a16152c0e3873f0482112c0d6446f8a261cec040874502361334264820d053225ac275875308de1daa289c073098213140b2816b03821cfa288c1930282050c3a2873d026e1cec04081f30a7e17542a885110426266a288c141032604dc39d808100421ce439e81430e8a07cc08d85450b4e147403685430b8a153428980730986127424a84c1038e1cfc0b58241035a11c43a9847f087a1d3445a83230e95071e0a081370e76020403984c1098a06f40e781c300a61c820dfc4c309820cbc19989628327071c117802103261d840df877d038e032c03987270a4614443e585390d8e1f8c260807308fe130c24e84950d1e10f2363c0210ec22584065811b00e6130c26081f5066a1dac4cd8779032e15142d3851d0b1a01b436380790fb61cac1c881cf0dc2112c3d947798986130421387d90d1f22d43ed83910d1d1dae0fa8083134514e64b0811b00de01cc26084c50526266c04181e709d61f8c19a88ed038606f43d9891d038a1cac47a878e89d7079c03984c108fe107c0cb88b10425064e03981bf0e4e148c28881c7128614e427581e703da1de43bb821b032513ae08d8073098213143bd828b0ef2020c275878708fe107c10985550b8a150c0cb892f12611a5e0e0877689d71de419a84ea8a2306fc01080730a221c9c34b876112861d52393c13702861df234bc073019606fc28885230506071c26584c30982131429c872703ce07b44cd87b30382073c00c872b06121f7418e87db061e0e4434b472792c2028c08d8073098613043ee8085064e01b428a85170a3217542eb85c50a0213b42c88543032e107c23f87e3084e1f6445a87db07221c9c39bc00500911c9e037800d05ee007400f830b00c21caa363c4c3098222d418487d905360cc416f45c18bba17042474539898a09e2291c7e112861e12288c22f038f06fc039877512861e8413381bf0eea04dc3d5873700e6250c3d080210eb2046c26184c1098a071c3cd81c1037a00640e183090f4a0e44135821b0f3a020c0f488ec84d7130c262826d0d8d071e0df8775026e1eac03980cb12861e8401087590986125426084c5093e09040e3826b0d8d071e03981bf0eea250c3d081ef026e1eac39b81c70f3a0a4c3cf41c7823601bc04188ed0386071c0e2872711ea1e22135c39111e21e920dfc8e904d606fc4ab890f0f3d06fe0708081037e14e42e285030a4a0114070811b0002033a0dfc1bf02860384040811b029e144429185d50aa21dac3e483d90f8d1dae0f382128a23046c04080e1029e050c01085110eda0f5c3b545118236028c06741bf8286038404080210236243c3af87d3014606fc3c6890d062d06fe010875f01c2020408d81bf0f6223e40f6806d064e0cb419889450f9d0c5e011804484d723a418b826b0f410b6e4a6855484d70b6c39380210eb223a40708081023601cc26084c5029a23dc29d826b048216dc3cd8557037a073c0e1820f0f390b6e010875911d20384040811b00e61304262814d11ee14ec12085b70f36144416d81bc91ef028c47b4317845e0204065811b00de1f744b6801d003e008c012872b0f1e1f5c02f80611302070c18b899b0fb6079c19188ec91d3038404080cb023601bc262828304f2252411787dd12da007400f8023004a1cac3c787d700c2260418b899b0fb6079c19188e9009525b6010876101460384040811b12cb011c486c90d0a01258603984c1098a05940b5896c92930a0c262827904ce1e8247bc1070a5f23dc29742db8386014e00f80528343107c23f40e78f8606fc3cc40219356039c098813d0276046c03984c3098200843d587e10f0a261c04080e10f7e07bc4d787970046245402285010baa16143c887ef116a0c243f480190536068420f82da8f2301cc260832b065e1fa43fc8735886611fa08bc44b0fdd008607380730986130426281170042262c3cd402181ce008439b89ab02621dd4070813b0f42259408d81ef1225008601089610e691cde26184c11291045e03984c30982131439b832d066a0cc4473847f0866045c3f2473793561e442c585b70a4e1cdc4d680230f2216142ea8501130e26ac09889b50eee02040708044936f07dc3e149b58f2216242e285190262046c0f7806d136702044d8c0850f0526b63c885890b8a1464098813b023626bc4d8878f0ee6)) (q (ReplayFast.packedGroup 6 0x1f9a138c523037f26cc07ac013004201cc26184c104e203d43b288b50d1e1cca07ac2710026261c08d807301ea06fc0998135026e04143b8806d0a2e175c29681090dc21cea0dfc0f504e2004c08d80730986130426281bf02860504082851f0a5e22d42a286e10a5a175c28b806d0e9225a412086d90b0211c43c346e18212042c05182410e891516039801304e2050c082898702361de4370806c8a4f1d143a582f50e41147e0398013037e1a3c29741bf837e09ea28ec7b30f7e13643e141bf802609c43b8811b00e61d443ba859d027e15d408281178a3e01b207ac2710026261c08d80730986130407a8133026a04dc3a381050e861dc4120806d0a2e175c2968117116a14743a783910e95045e26184c10fd20e443f28545061103d61388013023601cc26184c1022e050c0a0810501ea149c29788b50d1e25a412087490b0206fa3a4c753065e1d2a297c141028609c4009898702361dfc3a48785014603842974527930e1edc3478778820b04140f781f10fb21a3c3f14105930e1ecc3db868f0a4d03d608b8141028609c40098987023601cc26184c100da145c2eb852d0a961e1445a868f0dc203d40838007014606b448d875281eb045c37085190b8a14940a183bd0236041412080f50ef91b8628a85d50a6a050c00989870f661b843bb47858e921edc3ec80a3131d06fe0df87868ef3254c19787c2822f045c13d877592ae004c0108145121e09c4039868f0f99045e00982710ee2261c3a1811b0986130409f8747048207bc03685150a2e17542eb85950a5a152c3a88107000e06b43ba87e90ff222d408b477584e20e4426c876a8ee301cc26184c10ee226943f48791038d1dc634787e9064e1f9a3b5c4c3098223923a8c271002601cc34787e90efe26a43f34747898613043ec87e1116a0e443ed474392a60e443df474188961f6a39dc0a30e7d03d607a873581c2033a399c013130e0084393c97312ba1dc2390c44b05f51b860108013130e1d6c08d81410e7e038447b82630299149e0f789b684e309ec16a804309861304138832b064a1fb4175c309054a0baa138c527098201cc23f841f05ba046c2c485c50a3209c403646c7898613042cc859d0b8a15d42c4851f05b201b414d82a103de0c243dc46a387b20e12293c9570042149c3b0890f0ebd149e4ab84c100e611fc20f811b0d461b1c3be87dd02661d1405182dd0b0a162c2ea85b70b2a149c19e80cf07a203643e5829302bd1b1e4ab890f026a1dea351c4c100e611fc20f811b0d460ef40a180f501c2028c36388ad05b11b1e002896c8d47255c35187e1121e1f4a351c4c100e611fc20f811b0dc204fc36380a30d451b8626184c10fba0f6419e85990b8a162416c829b054225ba363c14712ae00840a2890f0e851a8e0708697819e22ac16e468f89821cd217ac1ef04820024005810d05ea06b22c0c0e111ed151600c81988a470b5424a849f026604dc1c344ed89ee0b720dfc32f098613040df833509d91476051810689db0ccc09b850a838f22d43f740f58fc205043a240538a2a01b2009c013026613b407a80730982014c23f841f002604cc0e3851d0f0a020429184c100e611fc261849d092a10f43f988b506461fba291c11b00da14642e2854300e6130426282b5125e269a28ec0f500e61304029847f083e004c09980210236131428e87550102148c2a281c102ca0ad22a2c75b0a7305ac15a45238986130419683311249147607a80730982014c23f841f002604cc08d84c30a3a148c4d882b5065a0cc44b1452380e61304262816502d61a5a28ec0f500e61304029847f083e046c261849d092a1314040843d05aa22d428e8165000e05ac0e08953065a240228ec2b5064e144e19687ec8a23090436a40f5802604cc09f81c70996132428881f30efa1f841f280f50fb91446009813309db071c26584c90eea1eac1f287a701eb0f643124053802604fc02980c1818207d40fb87a081831eb40f987e280a703d4009813f038e046c03984c1098a014c3f187f911ce01b428a85d50a0203043e181c102de1e640118048818300843b8811b11ce01b428b85d70a5a130c2608241020e042c00483910fe222d43f589050fe9014e07a8013027e071c01084c30982014c3d587e10eda03043df824109da0cbc199850b924e1fba276c0c10f7e05ac08d84c3098201b428b85190bae17142a58589035a112c3f788b506121fa414d89288183046c03984c3098213140e0801902de0c243cb87ef00460cbc275405381ea004c02980c1066a046c03685150baa154409f84d900e6130426287b30f8a06f40e182108183004c09f813300a60cd4010811b01821d643b087550eba0a143b54053866a03d4010811b09861304029897309da1d6c4ae806d089622d4184851911b21d9414d85c5130913b6010811b00e6073c391801f09d701b41a8c5150baa14040244053866a03d408d806d018214542ea850b002604fc26c8073098213143d981bd039e070c029872a818303d426184c1002604fc0998335023601b428b85d70a5a16440608309053622d428c85c50b120d443ba89290efd0d4600984c1098604fc19a811b00da145c2eb852d0b220304183830b0a2a17542ca84d906a111be21387a686a31f741ec833681830cd408d84d90fb60e4422580c08327112c36c40f58026) (ReplayFast.packedGroup 6 0x7ec009868f0ee20f640e7877e8043008413d82d5013e07ec4c38193020e1f820c9c01309860f3c1e88792820f010c26184c10f7e0bd417587ee804309ec04f81fb130e03d40098021020e073c3be4107877a041c3514021813e07ec260847f083e261c00981cf05aa010c26184c104de064c03682eb004109be36389a8838f027c00981fb0a45042e12081ef00da145c2eb852d0215069e09381290fc1041e26584c9028e0f641f2810683271df40f78776820f130c26084c50daa1bf40d3826f0f65008628c85c50b12145c2eb852d0a860b6401087da813f004c262809f01cf07f414040c1802607f4262827d051623fc3bd409f813e1f7404f80130986130406080e70e76041c3f388b506ee1d243fa822f1295041e19987f481cf130c26080e7134a1fe4199832f038e1f4a073c4c309820d4445a85130fe50306093809f0026039c39d80c100da14642e285890a4a1fd4237873d01ce027c09380130e76030403685190b8a16243fa846f077a08bc3a640e7824e027c08380c101ce13643f94107802607fc0de87a70f7607cc0b5819281cf049c03685170bae14b407a80e70482042a04fc09f020e0c9419483230f3e1daa083c107013e004c26183cf0f3e0f4406087410f1a1e8a0fbc5d70b21041e04f8013020e0c9419483230e761daa083c127013e03d400984cb0986132426083cf0e76030403685170a32175c2e2852d0a9616442c485250f46041c3a9873d116a0ddc117852707d207dc04b850b83f201d2083c4c300261cec093806d0a3217142c487a30a2e175c2c885150baa165428083cf07a213043f583370616041c18387e4820f03d439b830f0e421cb408387b6813f1e1c17b809f0fc21e84094827b002613040ff847f037a107c3d981ed0f5d0bde26184c1064e0c8c285409f8f0e1f4406087d3024e01b426084c3116a145c2eb85910a5a14542ea8501024e03d404f82f704820434000804701b2144439087308a23004c28887a90fa90bde26084c3116a145c2eb859101ea039c26c82f68f53025c3d447d38fd213643f547d189820d440ff87cd85c611fa3e4c1f30f5f01b428a85d50a02012400182b4837b130426281bd0f5b087403a473189b21fba17bc7ef0f7e0bdc083830f0e611eae01d8060813f145c2eb852d024e03d404f47a9852605723c3c2d5064a0d4406087a90fc204a43c347a985aa0d440608325024e1e1e03685190b8a16243d145118992132c1f280f5098613143fc878701ce0f6428847a385aa0b5c16e829b05421e5c4a087f08043049c07a800905420434120802081eb03d413d47418fb20ddc3a287df0146049407288fa81eb1d0407a479f80261cea3c9c2090f251e76262811d05021df23c9c325098211fc20f87928f3323fc3ee446f86660b54237829b05421e5c4a082dc8f2f130c260830888df0ccc23782de8f271e3416e479186a209ea3c6c5850baa165419e478983f601d23c2c72f020e1eea1a8c49d092a13041a841638986130418482a5060e07ec03a809102c51a3e104868e8ef3012c4a7814e8eeb130c00983cf07a21dc44ab47538ea6028c06780e50fed1dc60fd833d0a3d1d3649f874c8ea71fac1bb8752832713040c9435183fe0d4239ec7a306ee1cf405180cf01ca1ea23a8c0d901ad1d2e0cb873f80160b7a399c4cb0986132439983ce83ef07dc093806d0a3217142c487b90f3624b43db83770e7d039e28a85d50a021f0c4c387ad0026130426280e703f20c5c0e080d9002a08bc06b87528e871d0c3f2874786461f9a3a1c32b064a1fb23a0c0130e76255a39fc22f0e7d1cee26183cf099613240ff873387d2073e04b8074820f07e40e74007800e041a370c90f0fa1151600f805681eb03d413d4543864624aa17ac4c108fe107c191808503de01b428b85190bae1714296854b0b12150c17a82d90fd21a3c49787aa81eb03d4262861a8a47131414041bf80da14542ea85950671040e19382dc81eb040c07a81bf041615143f041bf802613142a282810fc103d607a84c309821b84184829b0a46078c10587dd037e1d1a291c4c10dc2130c18384cb06120a9429183208dc303d41c88013098a1f6c2c0c20b0501151626084c504821efc4c382050a5e07043d587ef02ca07cc3f984c1010a0c8c0c945238026132403a8091091503d61c881030982131412080f50e86261c10281c102ca148c297c4c5098208140e0801909860c22291c4c10fda1e94042832703e6064e23f841f056903d6120810301ea0cc41c880130996130c2608021060e0c2400c829b054a0c840c9808f037e01d410287ba8043130426287b90fda261c102808500410d4621e847e81eb0cc41c880130996130c26084c501ea0c1c184801905360a941908193037e1eec138c205038106fe04289048327130426281e303d201d40e080910f5d03d626084c50f021ee40408987040a00860e087a502de07cc3c9806d00460d42009c02101ea02143b480f5010a004c03984c3098213140df8135026e09c44a285230a3e14bc2a287e10fde1fe412081928a8b14bc29180f5010a09c44a281bf026a130c26084c50a8a1b642c084d90e811606009807301ea0214138851f0fe915160df813501ea021429782410fb914be00980f5010a261c3dd452384e203d404289450fda06fc1c880f5010a04dc3f9451f8d1e))) (q (q (ReplayFast.packedGroup 6 0x3dc3af40c189820484044806d03421462003c0c10f9603040108007029a1f14009870f0126261c3d987db099a132c07b81a700a21e3c0ec802f006a071439581050fad0536009870f0126261c2668977038e077c017805101ee1f2a085c13301ad03060608956820b0c7c188862e8183001c0108987099a025c085810502a625dc0e381df005e014407b87d5029a03043e7414d8042001c085898702a613344bb81c703be00bc0a641c7812e07ec110826f0299054e0fd80130e36073c09b8732820b001c04b8021130e004c3858153005e04120a9c021000e261c4bb809703f6133413d8021130e001c14987b0829b025c02881530f11042e00380970042004c085871301e600bc0e3805082170084347800702160534079802f12b6125424f838281e7132c18e80f284f7077c11040f381e609be008897a832704cc03a40f3893a12444bb84190d1e025c265849f00a203cc4bd836705ce0064169414d84821a3c17980130e220534150868f00261c440f7809703f613040c982211306070c3838169131a15340d0c5c50b12068416c419380260a4c386414d80261c5404b84cb0986131437f831d061e1b4444e81370f11042e0108007130e004c265870b0f76042c019802f11ba00d43c5831d0e521ed418787c108161972085c013130e1c2c04b810580a203dc3d840f581aa0e0a003c95704f600840fd84c10d1e11fc20f80070fb61df40c987dd020a1f6415082d90b0a17542ca833d07be1f7a003c02103f6130423f841f0d1e261c09380070f721fb408587e503de0c942764007824e00840fd84c108fe107c347898701ea0254179814d0442070c13781ef000e0bac3c1877f00fe0a8439282d91306161c3b985d702d2152c4c642eb83de070c34782f303f6130423f841f011201ec28f82eb054205a44c6854f0b1e0b62003c1c3000d0bae3ca81d50e5d001e12081ef05e6049c03685170bae14b42a58007131909be17989870eee09bc3dd414d80421a3c1798987098207ec23f841f024e03d4141821b05d6053417a82f70f0601fc39242f7811201ec39742f5812a245a179c32b0e8d05360f7812700da053428c877f0b8a0a844c2414d83de0254093806d0a2a175429a897b0022014406c814c85d71a3c4c387770f761d0c137c7b701120a8416c85850baa165419e83df0f7903d6009870b01ea1c5438881ef06460a8449c426b920606b2060c4c1098a090406041cf8026136438c41c781ee1f3a0dec51b00d900860108956834f00cc44f416380fe0ad2060c44b0d99008613d80210f22130403987cc804300840fc81bc80af247c02b4021804209ec0d38761025603040b18738834f049c09281a70e8a058e1bb8350804309ec01081ff013e004c3848701045e1c3a010c27b03fe073c01040ed81da035c007895a804307fc0098021013e1c0a010c1ff0042004c1a8837702c6027c38c416386ee07fc0098163013e22720b1c4c909960ddc1f281ff0026058c120809f0e1d058e0ff80130986131436a8075012a1c5c1ea871482171fb40448780820b1f74044877c81eb004c38280890e29008601080130e161ee408287c3065e058c07680f5021601b207ac0f50f71042e08587ba82c71ee408287c3065e00843bb816301eb1f0c19785190b8a162428e83770f6e0a8407a82de82c701b404487ba821701fc394808d805e0232082c1ff00261c2c04fc09500e9008601081ef03da1e82010c10b0f65004e04f81c702c600840b1801281cf16dc2904013813e004c26280e70207080c14040e7813e004c26281028043039c01087590eba079c082827a838f004c26282070501040e2c0810281cf027c00984c501cd064e195868f0fb1041626084c3116a0084009852f0f2e005c15288d70ec61d743b287590eb6009404180490a02175429f8105125d027e04f895682c7004c08a410380421c9a04fc09f04f503d63e184270f35027e0108013020603d40098217013d042e0f9879a820b10943b740f58042004c07a8103822a1d8207ac0210026042c010801301ea040c34781150ec9040e26084c302c60d4445a80f503fe11fc20f810503de0084009873b01820bdc03685150baa165408187af0f49040e0b1802112e60bcc19c40f5898207fc0b1847f083e04140f7802109860b5419283510326030403680f50a2a14642ea85c50b2a162408183390fde0c2c18341638042004c042810b822a1da2082c021002604144c381150eb5041e4838500820b04140ff8021002613041a8847f05aa107c0de89530f761e6c19181f30e6603043d7410580f202143c240f5804225cc17981be818304ac097874f02321db2010c021010602143e380f50042020406040f5802603d4010808300f2021408284c3093a125426084c50f8e1f743fa87850482136436c844b08da1fb436b88b502161102082c021010a020c03b801311461f1a04fc26704d500864ab8013013e07ec0108105020e041419583310217130c3f987ed02c60f3a082c4c3064a0ca419182f70ed60f3c34781630fc9008604f81fb0026008408281270f321e72083c51f04f5041601086e10042027c4c380f50fba042c3dd4021813e07ec0098021024e073c3ce4021838e027c0fd8021020a01b428a85d50b2a041c13d868f0eea1fa2083c09f03f60084082806d0a2a17542ca827b013e) (ReplayFast.packedGroup 6 0xb5a3bac08b0425041e04281068e3304a438c46d786661b5a363c1fd0d8d1dce272848a8ee307bc4c6449181121242247c087091d18be22f862e8173082405c476f84ce137a263c143098d074610181d08edb109c001476b87920f823b4c1fb033d1d9e00a800f031d1d961fa82f489eb020c001c00309e91d8e04b83e288df22bc0e5846e8ec30f7c19e475f89ce12223aec28104fe096c457475b88a61b4215bc02d08160ada3acc0ab12a91d5e30c81830c4d1d5625984368ea706d40ec474f906a1ff40108830807700ec02f471387da1c4c25c474d897217042e44725884e1c921afc3a706860d7a123c1670e55074612381d08e8f047c3a34749851609fa3a3c08711f51d1608f899c80ab0ed418e4027804e01ec02a474389660e1a3a0c39f078d1cfe220822c8abf12e42af82288e7b020c0f3873b80a623ec280800100891ce60f6892e8b8b171425c40c9868a03220a7c0e3023e053a271c4b109c6232a39bc3ef08be104239ac3f305e9103e1f6840e8e23139c388443f89f208b221dc43f092e10ea2a1c26509bd000e00580030a851cce1d285e2832b0c5c280819500a50bde17b8226897f12c425f473184ce137c143872f88b217aa396c73f0569162e008819885af14142c5804785ae0014023472b83ce0ad227ac4f5032d15de09281270aed1ca612e82528e4f059c392c1f5032d145628a85988e4701c423f4721854a0c0a38dc5a103311c661c8810c8a9f0e6c45b40e7824a028c06d80e6835706ac2a7841908ed1c5e0a4857f09791c5615783048bf717ec05b86688e2717242d5840e8e23131412d84d68e1f0fbc207470d826a1772385c3f3082d0e4e1d283bf07251c2615e82cf0035004e00780128e0f099c14447058076018a381c3f305c610f2380c2290882174c25d46ff876e16b20b9c173044d1bf62e486e189f2089a2a5c32b0a9513f646485e8846708cc25d84fd0ba515161a6827a8a1f007c023850f0a89127e114849f04651b66131857688bb11742f4417b82f605f425446d7884e0b72368c30506120ed42c346cd83e604bc49d41138276093408946c7812e04d403a468f812e04dc03a41b983f2072c0b781b88a27024c2894683912612e2317c3ef0825179629d82d68bc3207c07288048bbf023c40e4107864a041c16e40b98866066a015c02b0171177610180748bb7027405188068baf04ec126820304ed175612688c48af7231c2bd45cd8976171644484de8b8701840ee45bf876e135a064c3b7038d030e064800f018515b6158835e868f0d1c2b645bd840609fa2ddc347038d16e61d9834705d512362cf85ab081e12341af45b7859616d61a281ce8b6713941f445b184ce08ca2d6c34505d516a613082528b4f0ed4180826e8b4b0ac40e3459d8596105a2c9c4d3090516462e484ba8b130fe41fb801a8b0f0d3416c4585842a1eb22bfc97f051115f60da82f28aeb06d408a457392ea12ea2b5c203049a259a2b2c32f00a515361da827a8a970a842a1c2df020f041c024453f87f6054a29dc107008d0f9e09c80ab02250f8e1f384d107c513ce0538131022510be49985288853071427940f3880203ca14ac429085e12a20aec09702b909ae0f7824104d5015e02b886a85230a5414884d68a6f0d140e34535827e01d2297c28b044114b6284839d0679149e0a080d68a4b0fd420b452383fe0882290c3bb09ad09d613a80748a3f050c288451d868a15b2286c50d0a6d146e0f3842308ed14661fa829289db134c245435b9166065a084c08b09d902e61ad80b881cf033c4cc8108801b039c0064517921a012a28ac94d00910bde17b855c8a2700cc0284235851a08d2288c20b00e913b60f284ec8a0708fc141827689e707940b484ed924606aa154c36508b20a22153c2a9054e12a2263c20b04fd127e2b3855c893b24d416f4495823e2452248c3271351123e0f488e288df131445f418b823e1cd201ec03d031511b625588a688bb17342e1445b8b9a15aa1a8c5dd06a1014e2ea805288b315fc2be44578afe15ca220c57f0ac910762de85b4883716f42d642f78bca0bda20cc5750b750e862ba85b2873f15d42d4439d8aea16721b6c5a70b710dae2d385b086d316dc2d243678b6e14ea1b2c5e1098d0d462ed84c6863f177c26342f78b7e123a006c4f300190bd6256841885e7130422c4253898a094a175c4af06cd0b66261839e8527130422e427b89860e82137c4c307390966256841c84ab12b420d4251895e0db20e7c4af06d1071e2578364834f12bc1b541a18982116a0a9c4c108ad053626282588233131412a4115898a0942085c13301de035a082c3df0ef103ce1ff801a81db140c2e285550425030627283e080fb097c0ec406d826603b202bc85f045e2122017c5750b25008601988b88027005c1694007800e046424a849f022a04f41c040078042261c00387670e4e1a3c3b2832b05420304036875d0ec21d7c00987030126261c3ad81ef01ee069c0288757001e00740178035038a042c39187630e7201f4188812b00ad01b64c387610eaa048434787650eb607bc3ae808700da14642e28589050a13242668299041203cc0b68911033503ce3ae89870eb613343ab81d9038a1a0a060c0070ece00844c387270d1e1d94150832b04121d843ad81ef00261c0c04a876901821d54079802f00a2)) (q (ReplayFast.packedGroup 6 0x1600486d7000a14ea004c33302d6002245cc0f1102517e62fa85f907121802307c60f0c2711a4309460d88ca183237cc38b071a1be2286c2670a1920fe1b783750b411b2636785d184ce17441c4863184da1b222f7c43308b9095e12e825686230dec25440fd81aa03f205bc5ef016e18c2186c30d107e0c4440e430d86260c3440d4515848206b2226c0850a2a11323b0c3250ec122ce02082d28a1f01e428748b1861a1134225859703ee0be2456c03f018d1136186844c8f5f07d43d740d181a202ca455c3350929095e12b813b022905560aa83e2915317f405b866a829305242f648a7894a11443ae41498c4a052430e489d868a1e6203dc07b0edd224e16585369117134c2364877861e06fa43ac80b0816205a42fc4d509a60b1c19082591302122a425c63f075618ea337c66f075619ea1d2c63d074a18fa421c25d0fee06c43ed47f7803604443ec47f5875a18fa3bac2650eea1f9a3f8c28d098d1f563ea86a48df70ddc07c46158df60e3430a461787120e2c30b47e9816e19ba3d6c80309051db60d187ac891b081c38d42ad855a0e641844063891a1de201bc03700c51cbe09e87f08e2b0d343f444c381061c52107c20f062d0ece25784c30766135a26dc3bf09b513ee1c484fa848709b4121470787f61fd2054c0a701520b6229fc4790a7d1b2e434842510b9143613686ca82a30ccc3b6407b8e5e1c1a013c07b004e14340a842db828e0fa2107c2db041d1f1609088428e5b08bc406471583ca084a100c175040206621d0c4230e4e151c1d0844489ef13dc396446388c611da2a6c3010a991176104819e889b0c8c19c43f385c612cc1f9870b0e6a0b3c4ac843c84f7128c38a827a883b117426f441b894e126c1c0441187de106c20e844d08211efe3ec80ab003513d60f384f489fb13f426f42b7861a0ada3bac7750af115f61fd857c85e308dc07f415385e2054a3bac57104891136226817f034607622bac25d0ae91d4e2be81b50b491d16165870a8e23050c2638711050117960f5877481b7036c3a2444d88be1132209c3bb082515de3df87c4893b09743a942d787621fda0c5c11d0aed0026213849d0e49000607082d71152062c00480010bc915fe2bf84b8900707fc347457b8af61f9a238c4710905037641d880301ba212a424c3bf09bd126624c849b01650b0e1fb82c3082d20d621884a8830f0fe40c382f4887325f441a843882fb05f40e0483588f211f40e0483187f20bd23fcc1df03c208540e0448988f61fb424447f78792161a3fac47905e51fce23484630db91c8e39184868fe3050c12947ef84ca09123f6c1f903fe0bca3f2c3f505ea1f9402084168fd701cc47e4139827202ac06b40078f2e001a3f4c2ad060515862b082268fcf099414442fd85fa0c62301c2410c051b3e13386ce8fbf1f7c43a47e587ea0a4c4c982f48fc711fc243468d84ce09b434646cf84da1b3a3f0c86d07be21423efc87709b221b2062c03f0189174613686c48b97089c13285d084d705ac13545278b96136a13ac3cb07c509ce139827486fb0e0c293837c8fbb0bb43cf80508d4f060c37e45a980e201bc13f456384ce0a1a209c2c506310e561c5860686830d0c2e485c70b46221c2d4839485ef060c23382f70682060c11385630836104a2d7c2e305cd0d66045833886af110c353422d845a0d5c1ac85ae8deb1dbc46a8226889b0fbc226457b8af608a21e7c3cf07011bce104871a8ddb222c25d45bd915e16f412946eb85c60bb2373c2e30ea91b9637686e489f713ec1af46bf8dce11a423086be8dcf1bac23186b48dcb1b9c1d683a50dc91b9e37383a90de91b0e361846108c61ae2361c6f308d21b0a3edc7d702291f6612987d78446089400d46fd8dfa12e20b9c46702e51f560c186868b770ecc2dd47d3877e1dba0b9c18302e51f4645788bd04a51f1e32683a50c9d03061db80c08b4b129408a44138b4a104a317c17f05e916be2d7862e8d63117c358431f863e231c3e347cf8cea0eb432e47c78f8e08a23e6c3ad0c911f1e05a82ea8b53137c08085a88f8b1f1433244e189c212e23e2c3a50ccd1c3e22f86830e1d1f0e27284828b2317042c847c1856612323dfc3a7075619c2376c3a7075e0eac37646b188c61ac23dec3b907c11eee24d84a5086d1ee63ab82268e8f11ac3db44739322122a238c997091502762398471013a1d1a1aec6fd097508b625d85c90b5613e4317835d04591ede10684868f6b139c24147b3887625dc24346598f6619641d686668f670ebc1d5865a890b121414347b18072018239fc585091516be39f85ae8f5b08340ec47a987121c023d3c46108be1bc23d2c44309711e8e23287128f430aac182479f85ce00d4176479d841612223cdc05d03b91e6625984a8839b0734244443f887e12ea3bfc2630efd1e56133877e8f2702d41144361816e0d823a6c26709b90fc61f8874c8ba3174412142af84ca12e44678242854b0abc152841682fb05f40b782f48b97172c2f44791858e1c2a3c7c3890ae51e3637e84bc887f10fc2e4478b803608941a784a88f0f0d3c059478589ba11ac24143e589ca0f923c1c4e70436122a3c0c2c906411dfe2bf84ba8b97172c25c477d826201d23bdc21b0ebd1de62e484b68eef029c0634717871a1c5a135c12704d5041604281048e27110c38942d7810a) (ReplayFast.packedGroup 6 0x2074044819301c600b440680450ab503e6016880d01f220840258501129a24643668045102903e6016880d010705040a1855b10090206043808300a3202401a87fa808b046c09f813b029a2012016c045005a1fea022c19f01f20144099880901020504410813f102a046c022894d0402203c2f28145864e207207cc0730046144a028c80501f2209401687fb033e05e402840f980e6066401687fb01f220240ba847681f31fec402814701c203e40a2417582da202c0118175101e046c4048135102a07bc40e8085064e13aa028c0730332202409a88150262201c0bb817500a2203a0a6c5db019d00b60398199040205dc407802d028604f440a880700a30534120861a805b01cc0cc806f0022014401680d506fd071645c8050828b1fec08d816d1016008c0a28815026a04fc09d8809100a176c0408964828b05d4407817704c205144048131100e0534301414582ea203c0f782610ff605b440580230236020448981c51042208c0a081451009071619885ef1031067e0c28809026617820c2c0eb103d05e6235806f00e60664100819f02da203c40581f102f2076c0c287fa82f301cc0cc8179033e11ac0e2802d0ea907164118145838a051441287fb0102205408d80730e3e1c744bb880b004611740cc8201008a107c218843302ca203c280894d0b4220640f785e50a92152c198881b10420ab409e84470a2a201a0e2c145104a01cc40887fb102a0a140f4808111be202c011820f038607144078175111e22040dd8819083e114c2a5881a828b1fec040881500e60514408848f0aaa237c4a68317101505163fd8081028a201c09e85050a21144e46f880a8a23208419a8977092a202a0a2c50502361fec0a2881908420ccc2784145828e032c08081450e3e1c7441f80730331141603981f1101e05d40cc436d80ea177410381fd101e2034408816b0a22020c1b6872a85ab021427541db826a050c40488ab104106160ba816d040e0ff4008803500a20b5440c82e5104614d412a887501f6061429781da85ab0ff416a8754820f07c441281e51022041c28243a18402203a0c9c761073a14aa049c097032500d601a806d01260e84410813700ea08243c4848687430e84036802d01710e86412806d0b1603de26c881480db2034036882501ee175440c88230a260b944058875074101b6406882300da175440c870d01ee144c1728875113f09640ed406d901a01b440286c70ab5162e40982070b16227a386c0930e1a081440a819304d1144621185111049156e1178814820f10cc40c807700de01c408387fb0126027c40e8809102207940e282110ab60e743b0881e820f01dc01180490a02141c0838559102207942a34107903a041c1928329103210cc4124107903a008c20f88c7020e2062463c097101201dc219882503e2125402988050246123245fc81d064a0c9c24688188a0b02543fd80971012207403888bf101a1414463819a8a0b01dc04a87fb103a025c40480e1023e207c18b83df0a0a25341b385e5029e205414185a8918f1c7c38e8325064e206441f8820917f07b424a822f064e0ca440988151042209445ec28b098d140e06b8804835307940e2820f0a0606a23e8c907111e220440c841f05b91d661068077028e0264303804f100a1d641008807101a04740f3848d0f6b0c9c3514103849a050c08147af91c2202a303c0931012207404a804f103e038c1ef87730c0d1dc621188228bcb07bc49d453d884a208a13ac0930bbe1fec01185e4830b05d40b685ef0b26077a016c16d10161a1c0ba882302f20b9412a887503b61e2440b802d101e05943d781c3030a14f42a48275026a04c440a8771100d09d640e881f10120f7c13a86a48f5f05b40ba880b0d0e208c0bc82e504aa21d40ed81fb044217bc3da41db901e202c40881db038a1a22343c17502fe024c04a881103b605d440781c5103e207440483df0e3e1c7441f83e30d0d057609a815c8bcb021402445d585aa00d601a82e681ef03dc4094035806a227c409458d81160cf22a3c1c5042106ae0f881aa81df03bc4114047808e166216fc427066624dc4a8800b85be002c392451b811607d40a84477826e208220cc0870246092a1e0c3c1101e1ce42a3841908ee111c225881b073622d21e0c1430bba024c404811f06e10db603284230e72151c20c836d08960f0440d436d8a360ad6194881c8497108c0e8c1e7056a25c412388eb02ca05ac1b6880b0386203c23b81d10baa2314223824b0fa115ae21187ae878301a440e80ef103215ac2c683c110291636097812710420e6c403456b855622dc184830b088e0ce428d836d0b350f0640e80ef10320f044038125025214ee402848d86ee20821e0c42300d20e6c410812d100a02ac089880f0e72151c1ce83c10679118e40480990242147c40a437186ee2012134c22f10090016002881281df03bc13485e486b30a1440a426983d6022c077821108420c9416e858d126e0db42cc893b08c60d6419e826907820eb42f140ef88420c942aa8047926e0b72004c325103900160028809021603bc0558807024e08d440a4005823a048c09088071042205409c80d901e20ddc3fd8819000a24dc4a68046800b0dc41bc871f0e3a1554002848d101900161bb856b101e206409c80f10ff603640028825098e0a0c14582131021)))) (q (q (q (ReplayFast.packedGroup 6 0x202440b811f07be021406788250a5603e41ce839f10220224082409380a200144028067025a0c9c04987fb006a1a8c4044093800a2014033809b11f600142f04065800a09a2017c01503390016033809b002e1c7c38e80ab015a02bc403802f00ca001441281ff041608144088815101e0204120809310320ddc410810910361c6419684ee812700bc0028825041220340498205101e05ac033853d032d024e0178005104a082440680ab100e082c40a8205101e09040b581ff1022020403280670136005c2a08951127a242449d81ad021a0cac2238092800b04a42a0802f000a20440fd880d03f2203c0b581350e4a206209ac02f000a204405581fd102a02b445d814e825302ac403802f000a20440fe881503f2203c12081fb101a05ac03280670136005c49e8909035a0434223844b01270e3c184881a800b02bc05680150e3e1c74049880d000a206409a819c800b024c406808102521fec05680af00ce0054002819c825300bc038800f0389024e0408065005e019c0498821066a04a43fd8771006a202404089710ab214e44078203091e2052077c0ef103904a6032856b1045024e0a6808100ca019c49d837705be2062032c02f00e202ac403806700ca04a408e81271042202440a851f006a081c41287fb101a0ddc0a88818805f02ac4038193103200bc094848c805f00b403a81471012177c0ba8825012620441948077005e20540a0880d033e07420a3c175104a05340a3419f82ea20940a087711019051e0558807023a05044068175104a1dc40a0880d0156201c033802d00ea01dc0de8531032620640a3881b005e205405780ad0136005c38f871d0a72203c140823f021a0e3c18484550621064e0ba8825005a01d403b8141101a02ac4038067084e0ccc0c98809023a13da0c9c077006a05443fd414782ea2094197802d00ea01dc01788150156201c05680670136051c40c88bb0502208411f812909de1c620a3c175104a05044068427028d05d6016802f102a02ac05780ad0e3e1c740ba8193114e12a20c9c02d015602b4017881502ea064c40d807500ee201c033809b050209fc11f8283042e2044109855312121c641bc88208327114c3ae4175805e205405780ad0156005c38f871d11a6107c14a8819028e206c0ed8309072e1c420a3c02d00ea01dc0a0880d0156201c033832b09ee0474404803500061fea017c1930a6205d40bc80ab100e09840a0880d015e02b400a871f0e3a00bc20f82951032067c0a3880e833f049c033809b002e05ac12085390e7204341958541071e206c49e8309088e06b20c8c09f0ff5051e0a384510f3100be00b8175005e05e405588070282203405680af032211fc38f871d088e0de42548451033d00be0ba81790156201c03381270282203400b80ad015e064408b802f032614c4130809b002a1c7c38e88210376206c1c887190482203c0a38451088e12a417d82a106f620620ddc8070376076e1848305076a0b620ddc44708a6067e135880e83231c7c38e819110420cc41968819103604260848310832705e40558807024e019c45f81bc832320741928377103105d60ba817980a220720bac8250156201c0938141101a019c0a6893b126e05d436b881882eb0ddc0a7c4d91041053605680ab066a0ccc41088bb1031051e0e08729037504d621684350951001638e871f026a2094199841f000a13c2033c06703c6050600a8198826b10ac41a406783c60054016880d03ce07b4408880f00ce16140dd4067901a07b440781f3102a04d41268017001e1f5c0fa8825002a1c7c38e845100ce20841a7878b06f202ca033c80d03da203c0fa882508a6206c0f98815026a0934403823f03ce20443638809103a01ac033809b07b20e4438c87410a6504d640681e7102200b40f181f3102a01d40f6880f002a231410c82768213113c36840eb902608d440440b98ff60f54028804b064e0144296408987be014405c8821064e048c19b830b011222da05cc3df00a20bbc2c6833f06520c2c41287a1116e03ac22384530a4a0e64405880f00661c7c38e837502e202e40c8880d038605ac084410580a2206c186833a81d7051c106810508c603aa082c82302fe08341728875020a205428f8759113d04161ef8051050a123c2ab8367029e0dc2075c147041a1fec04c80eb0a3e0d6408240f9805a07fc04f4089871e0f1a042c3290109020e01681e303d6020a042c11f00a20f7c1c24083813e2042022c03500da2022016c02d101a2074022832701062082022c81d023601144048085102a04fc09d8143100a176c410806d019e14ac1ce8490810b20740288045101200b4406811b03e602140a08804810b00b4396406d81c6207a022c81d00a20114016880d023601b409a87fb0f922052028c08501120142022c04510322074016880d01f21fec01a880905ca208c40b881f08460f7c41280451032207408d814d02ea06f402983690b2a0cdc18588b7071e0f341e3882082eb011440c82ab005a20340f981ed102a203c09d81430eb5053640e802d101a046c039881b061a0a7419b85990b2e16542c181f700a60adc17c81ed03ce202c223880f102205bc0e581ba81f3067c07c4045903a0114402811b005a20340998809011204fc40a81f3028305043da8820808b207c016880d008a202409a855a808b) (ReplayFast.packedGroup 6 0x2c00ac0990005002e0008005100a0ad440e8825064e0024410880d102622f42ad400980122064193832910422094219804480030054002880500661fec00080d901c203aa000c0030046012c2808549000a20140928807002a002c4068047102201dc03880330ff600040168113101e1ebc0b481a88047002c406800300ee00cc3fd802f1225002e00a8005100a00cc3fd80251016204c005828d092a2022005c0330ff600b4012880b02ce000c03b8071002a002c280890b0046152402388110352203c0cb8005100a175c0ca8125100d008e0058501000601dc02880528017009440580330ff6008c0054025800a00cc3fd85e1000601dc0238811004a0a0c076804a804b011c4088015000a201400180330ff60124096811f104220242ef804b0a120e7401288190a36131c412402580060014402811f1012177c0968821024a201c01987fb00021c7c38e836f00ca009440b406580820a8c00d837502e1012e00180770066012c3fd4049808e2044002880500661cf43fd4047800a201400180971012047c03b80330e761fea00ac005100a205439680330ff60054017c023101605b40018071033100560028805102a04ac001807700a6140401987fb001700bc0014005800600cc3fd8005012e20240c28005001620343b484b30029002e40e800b1032207c1bb8821006602e2005c00b120e2074192853d05b90056005890700060014038871f0e3a1da420f871b06e6206445f82dc8017140401987fb000601dc000802d0091001600180330002204c0858098800701a440a804700ca00cc3fd802d0006201409688210a3e019c4124003903a01940018819000a00cc3fd8377103e20841ea80150b32002a034c047000601a440c404780ca0014023880d03ce020449d80330ff600540024069825604bc29d406786da208a032c81d028a2084023880d00ca09a440a83290a3e2092032c00310320ddc0424051800200b406c80cd0a05000e40e8005008e20340f380330ff60204192853d0005011e02382090f6e0012023c02d00e900164088005104500d622581aa800b001420f8035000a00b421188a31049001601987fb005a011c406850b101e05e439c890b0a020012023c02d0f1100d63b4880c800b012c06c80050bc100ce0168033104a011c0348047006620940168035041201d2023c067012a204440e805110320c9420f8065008e1632033c0511032208c036880d01120254408881d00ca019a044c06d00662094016803500d3228c4084035901a00b403a882300a220642128033104a00d440482050416203c40a80690e7101b6019845d10490146019882501f2204402880890b361564036860710090226028881d006a202430384910a750146016805100e901a64a88555091d014601a8809006620941058815024203e44088209101a078c040881d091e15440298327045e14ea019c823000201a420f84230842203440c8881101e207402883290112202c019816d00360a6c15182ab102e22c440d4089904601a421088190846203420f808900e21a1c0cd4089904601a420f881d06520144211880d1102203c0f88035101200b440f83df067a166c2ac87890a8e2042034c0691039020e0f5893a80d3207c034881900a20ccc01a8809008e1d82034c02d00d220343a38811012a1e22034c069104203dc19a8823006a20240168419102207f404f4069810600d4404808900d2048408e88150782201a044c823010600d4404808910220204049848f102a0ad41254093800215542a889510aca065c393881b02ca202c155803300350226016809f03fa20541178813100a03c4002406d806a2024000848f102a204c078895480cf079c19284250b1a166449b89510e95019601a880907be207a024c7510095011638f871d107e0672017c077009100560408001005a253402580d901ae1782005c08106790016000802d01ad000602288190012000400288088003011440c8015101a0004412800b1042200c40880350ff614f427a400582f2001440280670136047c0364001805e05e40228819000a2014016806510222074044880900020642044c02f00162084032868f102101960228819002a20342138179000a201403384f7023e202401a87fb0a362072017c015101a011440c8005100a00bc412822f102a07f4049402f81560056017841f000a20140a081fb102202040338207102a04ac49d8937008a0b7440c400b80ca20340028045077a002c40380b1002a1d0c0ce4065800a2014117881500ca2044044802d0e92204a044c005100a07f42ad406d80da23ea032c081000a201409680451032019c29e84f68017019440a800b005a00140808017001e0a043eb878680cb0224032880c8017002c41280890157203400288050416156a049c0ef1021002e0bc804510320ccc044880d084e0014402812500ce25c408b88f30b1e002a044c02f000a0114080808904120502044c4990f7610dc25180b2810b20741938820808b2074002880500ce024c41080450ff617840428069023e04ac0928809102a201c3638811020602244074025804a0144226833910360c2c2a740898ff6207c028804b0a0e14242ac839d0986084419e833908d20f6c1544085800a01143fd85e100a2201404d8516808b207c002880500ce026c01a82e5008a)) (q (ReplayFast.packedGroup 6 0x18b2000c077000a070c05180b3000a097c06587a90c960014040800104be1f1c26a85370b5a0aec28e82290882174c468825f0ca2226423280db0176184206dc46508be1e9436e86db03661c1a065c25f0166001426a88930f52192a059c08104be193c00280770386028e0518700812711e424140778102097431f825d000a01dc38083890c7501de1a2800104ba02041d284d50a3a224c31c864108ca0c7a002c08104ba001403b8093071218fa049c077000a000412e8081074a18fc31e84fb06860d742b982b1081a16440bf864107d6095203bc4d504ba001405a85ad0c750016040825f000a02d426a80770b5a193c1c4864a80ef0204000825f000a1f1c03b864d06860d742b98591097605fc20283eb0b9219442cf856d04a901de26a825f000a02d42d6864a804708dc07d400584c6008c3bf80b3097608cc37681230ba6036c19a8459124200142b1402384c6070c011854300f61cc427e85e7010e036c2b88529110615640f282108047000404080b509aa16b42bb80230cce0ef4131807701260efc1eb817f0afe1b6420480cb0dee228417a4023816a13542d6838906aa000404085770ce20f141e1802301c60d42011c2630ad215e42e485e70462158c25c874d03ce108c01140e389f215c42e0822711060fac202844902fe068c33a867904aa146415e82c70605028e131849f0452157427c85670ade15e4118824505120a1c0f3818b0146038c043842f019d020626984d501020f841de82db00f5027e13e81fd0f3902160428416810706bc0d0408184be000404086ff016a027c12f84d511a2020c449865081071194041409f8c9a0ea4041c51d0c9102060418080810b16240c482588107000412f808509c6020a042c4d3079613541f481590109022634685c4810b134c45240838c9a192c32b83610be1020626a84d307c101b63f486008003134c26a876b04be09744458001069a1354042806d0102027c041831f0fea03ca041c0890105027e040825f000202141a684d501ee0c7a040c25f010a193c2dc80ef0f2501b633d84d50cae0e3c03680810c8d0216445825f04ba000431284d5013e021407880f8813f19bc32b80770c8d021604283ab0f1d021631d864b010a027a07cc6cf0d9215ca036c06d0c8d03de28e87cc81e7147431c4081810201da078c03f04ca212a01fc64b0756193a000c00104ba00fc078885f0c7103c601f825f000203c442f864881e300fc12e84d5071e098c07883bd00db098c036876e81e3161c08083e7128e228431740a98792039201fc0f7038602a4078845f007e135412e858701e61902078c34d04ba13540e180ef0c8a03cc07882d8815303dc05481c3069a169c01fc3bd0ede179c2f485eb09f200fa07bc0a904be09741a686510c6e117c079854d0ca903ce08084d304da257c22b85eb0f0902a612f80010c92000432e8267038603bc1138409015203c61de876f0bd217ac01fc45b08b200fa054c001069a135412e858704de0f9c1c088a106fe12c43d080a908d6223433140ef84ce134c2ae84f9110e15e424284dc807f099c2d887310512230411480db010e079c217400180020c2c01f834d04ba1354269858704de0f9c1bf87a100ce1d92059c2650b99019e0e9848a8003000401fc3cd01dd000601f830b069a135412e84cd0b0e09bc1f388a1083602cc033825d07ce03bc09884ed08ca097c0eb823701f617ec41c8315000103be269873e8153134c0e682f280cf097426a858707ce22841a6841b04be09bc26680b30eee030c01884f305e100fe26a85b9069a071c01f83bd01dd00fe26a825f04ba134c2c380a907ce13cc01f837f05ca019c07f40ef88ca097412f85b9016a19043288265045213fc2ae40bd894a126c25084a702f610e205dc0bb017a006a066c465019903b6257889c80fb086c03e40eb876a0bf2074c3b907d1039e02c8780807f02fc061803f0b75039627287bc80c70eb4159838900c50386127879b0fad037605e82cd039d035e15d81c6819b0ebc3e04047895e011a05cc45f08ce1aca059c4ab09621c5425440b187f60ff40e040af858e105a056c7ad091502ae3f0886e814b0e0c052837c813f0d442f185730af20f5c1444093844e0d742b0855d07ae13fa041c2650ae612ec2e685d307a6020a044c4d505d602d42bd83dd11a10216132808109be17342f583dd010711643f3406d89fa179c2f584f90ae21164036822881030ef41e9858702021dd203bc26706a20d942f188d10ad215e422b83bf0b6201b63f380e70fdd01ae0c68995031d01a6079829280cf11b411b40658902135a029c2c704b1014619083b506120c6a022c4e50089012e23484650d8101262728890808f13942df40458982135a019c4790af900be23d8074805b185c30a402581ba009441780e90ffd009607280df0ff9008e4c487e7010e091c29c85ca802b021c475400b834a090a004c1b505250016043808280070c6c45a83b506410006005880d000a20140008003001225dc40581070741002601980090029002e409800103e620540f388110516000c038802d04fd00260008003012e20440f2880f03d620940f3880d00d600243e885008013000c04b8811000207a440a81e7101a09d43d74001800a000c000800b0bbe0c9c194800910422094406826910261fc440a400b8066) (ReplayFast.packedGroup 6 0x2bc00d404d859a0134177400f801601bc12e800e80df002c001874501360124035c7670916134412e8783023a01bc035801903621ec42d487da8137002c12e848b09a2000c0ec81b1023a0d2c02b80a48103004416681c110ce218c205844b0d5501ce0f3835a80df0d2c02b80bf00360aec07c405785d6035c05d4039826a1a6423086aa801f003c2c24035840206640b681d88047121c0058585042a107c3c181c3040206640bb801902ca095c182868d04f221b4435887310c60ca401a401784e203c2007c2e30172031a001c00b000601c4037821d0e7e1e0c276848709a209fc00780e700b607840ee8321063a05bc13882b910860c22007c00300e2002c037873f043a121c23f84c90252003c25982e302f5003e0c381990305000e00580010072020400780a3015a000c25a82390f0605d40a74003801600e404080d300021e0c00780a3096a000c112801702c216f40538022802f08940698073021e1cbc23f88a1090e11bc17a40038016000401c8081001e028c3c184b5046e034c06c8187033a026c20182790006058401180ff0eee038c3468847019e14a400b86cb06d6111200bc86f05ca105c1f588a1077a02ac433869d06a61072001c00b00021e0c13c84b5046e00e404080d301b2061c00780a3033a026c039811b08fe02cc2e88873108e2174211800310d20ccc34b4003896a002c0008783046e00e40c38081001e028c0ce827900e611fc05985d1002e000c030830500ae04dc0558624816709e4430886f10f6108c2864057801601cc0be800103be05fc13c84b5046e020406980d9030e06740e188a1082e0b9407e80b5087e015c3ef85d110520c3c066400380a60b1c24389830005028e0c381830f2208044bd85c28073002c051878300721e0c00082e30182049405980c7818e124c08040c789661cbc12b81b1110a0e1c09f813904a502ce0af84b504721a3413c814910a1028e0058001096a1e0c11b80c7007302b405181410976171c4438567007212d4059867c818f0b8c06080f501aa0d3c442837f002204dc06388968183161403a847d018102e617180f5094e02e2060c75508760ff410080f081730354397837e8017043400580ad89ca11c201ec4e5018202b4081400b80160434024803d00bd028e349806788861a5201ec59d059616dc1fc803d04b1017e077805f0886189a02fc6a902e61a2a028c34501ee0b84173403984ce1d342118230801701440b4800b021a05d40a080390cb2017c0bf818480bf096417a8179092e034c084405180a205a408680390146032c34940518cb215cc01fc61f08c218aa005c169021a00fc0a080390cb205ac1b2819108ae002c1c48690807f05a4086803f007219642b980cb00cd00e6028803900a500fe0b4803f017100e601c805e828305040a283570d4905a60868168814b12cc1718345014a16b205cc573019602e20c8c5d9110e12d42b986c911361d1c26e40f589660b8c07a403f819600fa077c0ef0c3d062e33483af0cb9002e00586ae819712ec2e9845901961d1c2b1400b8d8a002c36f40b981721ac437141898d1a236a092c2e3079604920c2c22708820d740b58364821b0fcc0864045808a18820c1c4b30e0504360c286190c4e18ac1d18183021a08b43104185830a1862024c2c508260d1c024418582e6189a0bdc79f020216bc15382d282bb09cc14c408f811e0772068c25d0fb6077410a827e815f043c068409f82ba076200ac4bb0ba6116406583350f2a158c091801480cf1fcc34284610d65014605782c707ee0142024c8b505cd01161d7861e800f1394256848b0772001c238876503a60112003c4e50916086c256870b0e6a019c1608049013e001a0bcc25910621c220bac1750d3a0e34302417587120e520a8c2cb02a105c63d580910e45042616782f50eca128c2c4847102e2134408483ce82e301cc3f587e282d71b0c1c486be80bf017c4c0872282d3139c238415d8f6207720a8c2c3082e128c1fc80f6829f057c0a48852813f131426484cb0f2e027c245831d03aa1faa0a6c3af0cbd052e09780a311361a4a0a3c14708860d5c1c6860a828f18241c686a4828b0e2434f414188860d5c1c486a0826b110c232869a8263056c2d9412f8f9e110c077869a825b1be4304412b843e00ea018c2cd05de00c40e74129899e122a092c1250fb9049e1dd812705d6071c15f80ba824f0eec1a4834b01760b4412840f183b203c40ee412589ca1d8c245412189ca039405680e8823f0aec05d411d859a14da08bc25d0ea501ee1368849077e179c03d87310dea15c40a58429110504461df8849022217142f384090dc103a627280e88227117c2084111877e1cca086c3ef05ed0336400850f105101a6066877880b31034203878c80ab153408885a70602093403481a10a3e016402a410b836a16940044109822209ea083c28f02b9018e2328062820b0edc1f04103876e16ca080c4a509361284253843d0de61eea07cc34b034d03de05d81ce81e70fa409b83e081e300e40c740ef875a189204cc159013103ae20081b305e5038e0718125023e04ac42640e381c60474093884481c71f1442040db895e1482065c4bb11121d32059c62d0147110c3144085857203aa040c085030e1c2201dc31d00760c6203bc46708ca1a12033c4d300ce1cd2002c0011116))) (q (q (ReplayFast.packedGroup 6 0x1a342e28289005e0f5c43f402f8972174c22c85c507b20a22013c4b90ba611642e484f9004e157c113817f080a00e42e083550da500b6000864d0c9e0efc04440278972174c22c85c90b3e13e4113805902fe00e401f401d8002002c014801306020ed41a685450b4e04f418e805b00ea00bc041401b84ce0442006c0290f8611ac00e852680031e0c014851d001a0004273801a80030034000802906020ed4273812b0915006e00084030126009c00d8172801b12e4018800d04be173c10d802c806300c4315400d806212e42e485ab08061d5c39b800c808b136c039839280330c04004801909460152018c013043612e42e485710dfa05fc03e849d0346090c30d40138806004a014c403005200c402284430016015c32f403180520114221800100061a6c23c877b031900a6232800302fe00a400084b9112a17241f785ab09f210541158031056202d42da866c808b000c01ec17f0df900e6157876d1311000e00180110c4d000e30f8003001600a6014844300ae18a2014c039008a00a4077403988ca25e201bc4e500f100ae1ff802a806b0e9c1a04031875e00c2001c783000500c62328350805b1dec2358112802f098423581168007000c00b80570001000e0088003002e00f402f40278d12110c34540178022004e25c85c909f21ee2001c011000619640318141008d000e25a8003047213a4026848b02ae13a407983e309aa050c274829702ae085a001c00302b60f8c1e5821702b60f8c1e5813109aa13a400982990b021d7a009c15b07c60f2c27482170026013c04c82e9006e1bea009c25b042e0572001c07f0562004400980030dca005c0a0804a802f009c3418061025a103c01640038026000c00087730f86087c018802e800712d411c82b10022020400b803512f21c4c0014035831625e200bc0390716183c01a860c802701fc0088013002e1b940a0805080c300e425c83890b921f543704017802e013610b8772802701fc158801100261b94025c4bb0b92167c2b9803900ee0132013c6e50ae612dc2e4859f00720d7c025846700c1004e06c801305060f440ad88ad0e0a1c843ab882710b620cc4278859061e009a040c7050022004c06282b1096e17242d5883b10ae20b42fd88a9016e0724207407f89ce004403c8081028201fa040c01109ce01e432c8047808e15ca03fc65900a325e401c807f07120144378407f88ca11a4319407987621daa039c46b02a501be1fa8721052501ae0db87f6807f1b541af86d2802300443b2803e80230044035865900dd01ae3b2806b0e6a139c239847f0f8501be034897880d71d94005404780ee011a034c7650001011e023868880c7189c312862100c6187a030c6b700d21aea02ec2670c61015e23c83fb0dcd014623284670d7101361af804b80961bba024c11504fe045409d88ae808f11a432e40398072119423386b480731af423486e8806b119c30940318796055c1f1402b85fe0a4a011c2d509d601e4415401b8c460e9c310400d8d4e18d2005c62b0002002c30e80d90972174c22c85c70ace221c2e484f90452099c2b1857f0e9a02742d8400b801a17fc006801b071619b400d838d001a19e406482b1076e147400588930cc21a043d1867e803b0ef4072400d80360004011801d005612e42e484f90dfa08a40bf800d0bf617d439a835507e217f2006c4b90b9213e4114800d0df9007601184b5003600042fc801d07460eec4bc84610be5008e00d8001004600c425c85c70ace157c06f85b080630e2c3254023804600ae00080298972172427c87930dfd008e00d838d0716199c00d838d0002008c44983a3077625e4230865a80470e3400e83a307761e9c4bc400d805212e42e483ef0e1e06042e080a1053e0034015401d8972172427c87930b59006e25a823b000221e200cc25d0215005e1e58154801f0924070400b876e0292001c14d0cd50006001851d0006000416581510022002c01082ee8017122c26888928003002c3c180010072003c00c820d015a005a00cc7830ee6121c097846b0311003e000800b0f0612d411b8003098a0974023801b042a08741a2803100c20074007818f03960064111825701a1003e030834504ba077c0d8800f00ae014413f816105760d8c3df80fa803b051c0a7401b8002002c001825d0916134403581e102e214da00bc0390d1a052a008c2cb04b1003e1a2825d01ba01840ef81b100a2047c00d400180161e0c25a823700061d1420f800f0d1a09e443687cb0002004423e80170902074c4c181cb12ee161406d83b31052218c42e811b060e01fc0f6886b064621da00bc86d038613b400b401190da1e0c24387b310e6085410e8983039625dc19480751052218c42e811b00fe07c42b581bf10020c2c189830f05ca1e8443e400180160004011847d00161e0c007827900061d1434684b5046e1f2c436841f095e00d410e848101b60ecc183886b002201840ef80bd016203b2008c86d00220074166804d0ff2219c046844d100100d60e1801790ca00d400b808b10ba0594039402380161e0c007827900061a3425a823710aa121c2c9805d0092002c3c1800f04f212d411b868d10da21cc1948487043a107c01180610b0a2174414811b03ea059c0b1405d842a21cc42a8745002202044bd87f910d610ec02e87a080370d2c0e782bb0fae) (ReplayFast.packedGroup 4 0x21c4431885d105221b40f6801f064e008a009c0250c0100161d8839b000a0f92007c40b04b21ab2006c08f013d001604b877c800300040058057001a00142218001001600a4033800f024219cc00d8676801f0ed41808019010a230c18e803b059201c42d480910fae13b40358048801b0014000800b0052110c223800d0242015c33986430ca601ec33b400d88860c0429f84130ca619ac0658389015219da002c0130002002c0148005095e0eec00a800f04c2005c009800d003a00140148001002a009c00584af0776003c13085c5077e1932013c0290002002c25783bb001e0984348801789c2083401e849c801f06d4015825d0982045c2ba811900ca003a00ac013001a007400280010386002c01484b90b8e221c00a80170e9a11ac075868d0b8a1c5c1df81270bed005e25c85c7110e000434688490c99005625c85d308b2000402e85c5111a0cd432782870512021c0f5812311d5001600e8001001a004c00580050066000425c85c7110e09740e18017004e171c44380150fa6199200ac5c7110e17242d1800100160e2400a83bf068600d42528044802b19cc3a6876f08ea0052013c4b90b9219c433b866707da0d0c2e040178016193432783bf09b6005c2e24005801a00740098005000209e42bb84b912f2174c22c802d004e)) (q (ReplayFast.packedGroup 3 0x2e1fa87650ee6105c01b81b900dd000e1f1800302aa13941f080e509aa0564005858500ea0814006400b82b2056c291877280071dcc00a84e501ca041400580130186000c106821b05de010c236806d047a1d3c41e800f106d00561f1877303fe1d8c110815700e9004e3b980e509ca0f8c08280c30016000c0ff87630fba0b94236807502ae04cc11e8012801713941f083b109aa041407283e30ee626043b1801700821c8400c802105da0a8c459846d03fe1df401081070fb206e428c80750236055c2f7823d002a002c367401982aa1dcc3b188a2802f1dcc27281ff07c60bbc010815b02aa1cfc46640159002) (q (ReplayFast.packedGroup 2 0x54400183890c4100160bf80530021000e00280030c49001600086268007000c00284e508e20f2c27288a509160254375400389ca000c24140058ee6001c004800507721304256829107ea139424488cc800f001c002400981d200161fa800b00120fd43b987ed001a001416b400d854a0c0a004c0090fc9) (ReplayFast.packedGroup 1 0x25f862d0002189c001800500d205fc1ae4005897a172427c8005044d000e001838d0bda))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17516 : (runProg 6 (evenMask 217) (s17516,get4 s17516 0) p17516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h36 h64 h69 h78 h84 h90 h91 h103 h104 h107 h108 h116 h118 h120 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4049 u14 14) u20 20) u78 78) u84 84)
  have u67 := (R (R (R (R Z4050 u14 14) u20 20) u78 78) u84 84)
  have u5 := (R (R (R (R Z4051 u14 14) u20 20) u78 78) u84 84)
  have u26 := (R (R (R (R (R Z4905 u14 14) u20 20) u78 78) u84 84) u90 90)
  have u27 := (R (R (R (R (R Z4906 u14 14) u20 20) u78 78) u84 84) u91 91)
  have u100 := (R (R (R (R (R Z4909 u14 14) u20 20) u36 36) u78 78) u84 84)
  have u63 := (R (R (R (R (R Z4920 u14 14) u20 20) u78 78) u84 84) u127 127)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s17516 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6839 u28 28),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1167 71),(R u121 Z2551 121),(R (R Z4749 u14 14) u78 78)⟩,⟨(R u7 Z339 7),(R (R Z1605 u91 91) u127 127),(R u120 Z2913 120),(R (R Z5047 u14 14) u78 78)⟩,⟨Z599,Z1905,Z3351,Z5964⟩,⟨(R u26 Z873 26),(R (R u107 Z2238 107) u108 108),Z3632,Z6328⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6898,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1229 u84 84),Z2619,(R (R (R (R Z4911 u14 14) u20 20) u78 78) u84 84)⟩,⟨(R u1 Z396 1),(R u1 Z1672 1),(R u121 Z2960 121),(R (R Z5152 u20 20) u84 84)⟩,⟨(R u7 Z713 7),(R (R Z1976 u104 104) u118 118),Z3417,Z6036⟩,⟨(R (R Z969 u67 67) u91 91),Z2346,Z3713,Z6416⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7173,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1461,Z2665,(R (R Z4973 u14 14) u78 78)⟩,⟨(R Z488 u78 78),Z1744,(R u126 (R u121 Z3155 121) 126),Z5286⟩,⟨(R u71 Z749 71),Z2083,Z3500,Z6192⟩,⟨(R Z1075 u69 69),(R u63 Z2411 63),Z3835,(R Z6488 u116 116)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),(R (R Z7593 u28 28) u108 108),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1553,(R u62 Z2780 62),(R (R Z5008 u14 14) u78 78)⟩,⟨Z551,(R u107 (R u100 Z1793 100) 107),(R u126 (R u120 Z3301 120) 126),Z5628⟩,⟨(R Z808 u78 78),(R Z2159 u58 58),Z3566,Z6260⟩,⟨(R Z1128 u118 118),(R (R Z2501 u104 104) u108 108),Z3879,Z6592⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6886,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1174 71),Z2573,(R (R Z4762 u20 20) u84 84)⟩,⟨(R u7 Z343 7),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R (R Z5067 u20 20) u84 84)⟩,⟨(R (R Z621 u5 5) u14 14),(R (R Z1923 u69 69) u103 103),Z3359,Z5980⟩,⟨Z909,Z2254,Z3645,Z6352⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6992 u28 28),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z2651,(R (R (R (R Z4916 u14 14) u20 20) u78 78) u84 84)⟩,⟨(R u65 Z422 65),(R u65 Z1695 65),(R u121 Z2964 121),(R (R Z5178 u20 20) u84 84)⟩,⟨(R u7 Z720 7),(R u7 Z1987 7),Z3428,Z6056⟩,⟨(R Z1044 u5 5),(R u62 Z2356 62),Z3757,(R Z6436 u108 108)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R Z7251 u28 28),(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,Z1479,Z2726,(R (R Z4980 u14 14) u78 78)⟩,⟨(R (R Z492 u78 78) u90 90),(R u100 Z1751 100),(R u126 Z3195 126),Z5514⟩,⟨Z777,(R u121 Z2117 121),Z3517,Z6208⟩,⟨Z1095,(R u107 Z2428 107),Z3859,Z6524⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z7734 u28 28),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u63 Z1563 63),(R u62 Z2792 62),(R (R Z5015 u14 14) u78 78)⟩,⟨Z561,(R (R (R u100 Z1866 100) u104 104) u108 108),(R u126 Z3306 126),Z5711⟩,⟨(R u1 Z817 1),(R Z2186 u108 108),Z3574,(R Z6276 u104 104)⟩,⟨(R u7 Z1137 7),(R (R Z2506 u104 104) u108 108),Z3883,Z6644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6890,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1205 u20 20) u56 56),(R Z2582 u58 58),Z4827⟩,⟨(R u71 Z363 71),Z1646,(R u121 Z2950 121),(R (R Z5120 u20 20) u84 84)⟩,⟨Z644,Z1931,Z3376,Z6004⟩,⟨(R Z915 u90 90),Z2310,Z3663,Z6376⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7085 u28 28),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z2657,(R (R Z4927 u14 14) u78 78)⟩,⟨(R u65 Z431 65),Z1712,(R u121 (R u107 Z3047 107) 121),Z5241⟩,⟨(R u71 Z733 71),(R u7 Z1995 7),Z3446,Z6092⟩,⟨Z1054,(R u126 Z2377 126),Z3799,(R Z6456 u28 28)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z7444 u28 28),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,Z1495,Z2758,(R (R Z4985 u14 14) u78 78)⟩,⟨Z520,Z1756,(R u126 Z3202 126),Z5534⟩,⟨(R Z784 u14 14),Z2136,Z3545,(R Z6228 u116 116)⟩,⟨Z1107,Z2454,Z3863,(R (R Z6552 u28 28) u104 104)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z7738 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u63 (R u27 Z1571 27) 63),(R u63 Z2839 63),(R (R Z5029 u14 14) u78 78)⟩,⟨Z580,Z1871,Z3322,Z5732⟩,⟨(R u65 Z845 65),(R u107 Z2228 107),Z3591,Z6292⟩,⟨(R u7 Z1145 7),(R u57 Z2518 57),(R (R Z4738 u14 14) u78 78),Z6672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6894,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1222,(R (R Z2608 u116 116) u118 118),(R (R (R (R Z4904 u14 14) u20 20) u78 78) u84 84)⟩,⟨(R Z386 u104 104),Z1656,(R u121 Z2956 121),(R (R Z5142 u20 20) u84 84)⟩,⟨(R Z651 u69 69),(R (R Z1971 u104 104) u118 118),Z3385,Z6020⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z2332,Z3691,Z6400⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7132 u28 28) u104 104),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z2661 u116 116),(R (R Z4968 u14 14) u78 78)⟩,⟨(R Z462 u14 14),(R u100 Z1739 100),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z5261⟩,⟨(R u71 Z742 71),(R (R Z2053 u36 36) u56 56),Z3471,Z6172⟩,⟨(R Z1070 u69 69),(R u126 Z2388 126),Z3824,Z6472⟩⟩,⟨⟨⟨Z286,(R Z7553 u108 108),Z286,Z286⟩,Z1499,(R Z2767 u118 118),(R (R Z5002 u14 14) u78 78)⟩,⟨Z546,(R (R Z1788 u3 3) u36 36),(R u63 Z3231 63),Z5562⟩,⟨Z802,Z2149,Z3550,Z6244⟩,⟨(R Z1124 u118 118),Z2463,Z3873,Z6576⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1601 u91 91) u127 127),(R u120 Z2852 120),(R (R Z5038 u14 14) u78 78)⟩,⟨(R Z594 u108 108),(R Z1894 u5 5),Z3333,Z5768⟩,⟨(R u65 Z853 65),(R u107 Z2234 107),Z3615,Z6308⟩,⟨(R u71 Z1158 71),(R u121 Z2542 121),(R (R Z4744 u14 14) u78 78),Z6708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6844 u28 28) u108 108),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1169 71),Z2560,(R (R Z4754 u20 20) u84 84)⟩,⟨(R u7 Z340 7),Z1606,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R (R Z5060 u20 20) u84 84)⟩,⟨Z615,(R (R Z1919 u69 69) u103 103),Z3353,Z5968⟩,⟨(R u26 Z882 26),(R (R u107 Z2239 107) u108 108),Z3635,(R Z6332 u104 104)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6899 u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1279 121),Z2620,(R (R (R (R Z4913 u14 14) u20 20) u78 78) u84 84)⟩,⟨(R u1 Z398 1),(R u65 Z1689 65),(R u121 Z2961 121),(R (R Z5165 u20 20) u84 84)⟩,⟨(R u7 Z714 7),(R u7 Z1981 7),Z3422,Z6040⟩,⟨Z1023,Z2348,Z3735,Z6424⟩⟩,⟨⟨⟨Z141,Z7179,Z141,Z141⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),Z2668,(R (R Z4974 u14 14) u78 78)⟩,⟨(R (R Z489 u78 78) u90 90),Z1746,(R u126 (R u121 Z3156 121) 126),Z5294⟩,⟨(R u71 Z751 71),(R u57 Z2089 57),Z3501,(R Z6196 u28 28)⟩,⟨Z1076,(R u63 Z2415 63),Z3837,Z6492⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),(R Z7643 u28 28),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u27 Z1554 27),(R u62 Z2781 62),(R (R Z5010 u14 14) u78 78)⟩,⟨Z553,(R u107 (R u100 Z1799 100) 107),(R u126 Z3302 126),Z5639⟩,⟨(R Z810 u78 78),Z2180,Z3568,Z6264⟩,⟨Z1129,(R (R Z2502 u104 104) u108 108),Z3880,Z6600⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6887,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1175 71),Z2576,(R (R Z4763 u20 20) u84 84)⟩,⟨(R u7 Z344 7),Z1637,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R (R Z5068 u20 20) u84 84)⟩,⟨(R (R Z623 u5 5) u14 14),Z1924,Z3372,Z5984⟩,⟨(R (R Z911 u84 84) u90 90),Z2258,Z3647,Z6356⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6996 u28 28) u104 104),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2652,(R (R (R (R Z4917 u14 14) u20 20) u78 78) u84 84)⟩,⟨(R u65 Z424 65),(R u65 Z1698 65),(R u126 (R u121 Z2992 121) 126),(R (R Z5179 u20 20) u84 84)⟩,⟨(R u7 Z722 7),(R u7 Z1990 7),Z3430,Z6068⟩,⟨(R Z1046 u5 5),(R u62 Z2360 62),Z3776,Z6440⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),(R (R Z7253 u28 28) u108 108),(R (R (R Z166 u3 3) u20 20) u36 36),(R (R (R Z166 u3 3) u20 20) u36 36)⟩,Z1484,Z2735,(R (R Z4981 u14 14) u78 78)⟩,⟨Z493,(R u100 Z1752 100),(R u126 Z3198 126),Z5516⟩,⟨Z778,(R u121 Z2119 121),Z3519,Z6212⟩,⟨Z1103,(R u107 Z2434 107),Z3860,(R Z6536 u28 28)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z7735 u28 28),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u27 Z1564 27),Z2825,(R (R Z5016 u14 14) u78 78)⟩,⟨Z564,(R (R (R u100 Z1867 100) u104 104) u116 116),Z3318,Z5713⟩,⟨(R u1 Z823 1),Z2187,Z3575,(R Z6280 u108 108)⟩,⟨(R u7 Z1139 7),Z2507,Z3886,Z6652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6891 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1207 u20 20) u56 56),(R Z2585 u58 58),Z4853⟩,⟨(R u71 Z365 71),Z1649,(R u121 Z2953 121),(R (R Z5121 u20 20) u84 84)⟩,⟨(R (R Z646 u69 69) u78 78),Z1937,Z3378,Z6008⟩,⟨(R (R Z916 u84 84) u90 90),(R Z2316 u61 61),Z3670,Z6380⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7091 u108 108),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z2658,(R (R Z4931 u14 14) u78 78)⟩,⟨Z436,Z1729,(R u121 (R u107 Z3058 107) 121),Z5243⟩,⟨(R u71 Z736 71),(R u7 Z1996 7),Z3449,Z6104⟩,⟨Z1056,(R u126 Z2380 126),Z3800,Z6460⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),(R (R Z7449 u28 28) u108 108),(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,Z1496,Z2761,(R (R Z4986 u14 14) u78 78)⟩,⟨(R u107 Z523 107),Z1763,(R u126 Z3203 126),Z5544⟩,⟨Z790,Z2138,Z3546,Z6232⟩,⟨Z1113,Z2458,Z3864,(R Z6560 u28 28)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z7740 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1581,(R u63 Z2840 63),(R (R Z5031 u14 14) u78 78)⟩,⟨Z583,Z1879,Z3323,Z5734⟩,⟨(R u65 Z847 65),(R u107 Z2230 107),Z3596,Z6296⟩,⟨(R u7 Z1146 7),(R u121 Z2535 121),(R (R Z4740 u14 14) u78 78),(R Z6680 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6895,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u120 Z1223 120),(R Z2611 u118 118),(R (R (R (R Z4907 u14 14) u20 20) u78 78) u84 84)⟩,⟨Z387,Z1659,(R u121 Z2957 121),(R (R Z5143 u20 20) u84 84)⟩,⟨Z705,(R (R Z1973 u104 104) u118 118),Z3386,Z6028⟩,⟨(R (R Z966 u67 67) u84 84),Z2336,Z3694,Z6404⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7133 u28 28) u108 108),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1445 u84 84) u91 91),(R Z2662 u116 116),(R (R Z4969 u14 14) u78 78)⟩,⟨Z470,(R u100 Z1740 100),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z5269⟩,⟨(R u71 Z745 71),(R Z2054 u56 56),Z3472,Z6176⟩,⟨(R Z1072 u69 69),(R u126 Z2391 126),Z3825,(R Z6476 u104 104)⟩⟩,⟨⟨⟨Z289,(R (R Z7557 u104 104) u108 108),Z289,Z289⟩,(R u126 Z1530 126),(R Z2769 u118 118),(R (R Z5005 u14 14) u78 78)⟩,⟨Z547,(R (R (R Z1789 u3 3) u36 36) u43 43),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z5603⟩,⟨Z803,Z2151,Z3551,Z6248⟩,⟨(R Z1125 u118 118),Z2465,Z3874,Z6580⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z7765 u28 28) u108 108),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1602 u91 91) u127 127),(R u120 Z2855 120),(R (R Z5040 u14 14) u78 78)⟩,⟨(R Z595 u108 108),(R Z1897 u5 5),Z3337,Z5769⟩,⟨(R u65 Z854 65),(R u107 Z2235 107),Z3616,(R Z6312 u28 28)⟩,⟨(R u71 Z1161 71),(R u121 Z2544 121),(R (R Z4745 u14 14) u78 78),Z6713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6884,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1171 71),Z2567,(R (R Z4758 u20 20) u84 84)⟩,⟨(R u7 Z341 7),Z1614,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R Z5062 u20 20) u84 84)⟩,⟨Z618,(R (R Z1920 u69 69) u103 103),Z3355,Z5972⟩,⟨(R Z887 u20 20),(R (R u107 Z2240 107) u108 108),Z3642,Z6340⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6900,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1280 121),Z2623,(R (R (R (R Z4914 u14 14) u20 20) u78 78) u84 84)⟩,⟨(R u65 Z415 65),(R u65 Z1692 65),(R u121 Z2962 121),(R (R Z5172 u20 20) u84 84)⟩,⟨(R u7 Z716 7),(R u7 Z1984 7),Z3425,Z6044⟩,⟨Z1032,(R u62 Z2351 62),Z3754,Z6428⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z7193,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R Z4975 u14 14) u78 78)⟩,⟨(R Z490 u90 90),(R u100 Z1749 100),(R u126 (R u121 Z3157 121) 126),Z5511⟩,⟨Z754,(R u121 (R u107 Z2112 107) 121),Z3505,Z6200⟩,⟨Z1077,(R u63 Z2417 63),Z3854,Z6500⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z7688 u28 28),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u63 Z1557 63),(R u62 Z2789 62),(R (R Z5013 u14 14) u78 78)⟩,⟨Z555,(R u100 Z1848 100),(R u126 (R u120 Z3304 120) 126),Z5709⟩,⟨Z811,(R Z2183 u108 108),Z3570,Z6268⟩,⟨(R u7 Z1132 7),(R Z2504 u104 104),Z3881,Z6632⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6888,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1182,Z2579,Z4773⟩,⟨(R u71 Z361 71),Z1638,(R u57 Z2945 57),(R (R Z5102 u20 20) u84 84)⟩,⟨(R Z625 u5 5),Z1925,Z3373,(R Z5992 u28 28)⟩,⟨(R (R Z912 u84 84) u90 90),Z2261,Z3649,(R Z6364 u28 28)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6997 u28 28) u108 108),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2655,(R (R (R (R Z4919 u14 14) u20 20) u78 78) u84 84)⟩,⟨(R u65 Z427 65),(R u65 Z1703 65),(R u126 (R u121 Z2996 121) 126),(R (R Z5181 u20 20) u84 84)⟩,⟨(R u7 Z723 7),(R u7 Z1992 7),Z3443,Z6076⟩,⟨(R Z1049 u5 5),(R u62 Z2362 62),Z3780,Z6448⟩⟩,⟨⟨⟨(R u100 Z182 100),Z7298,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1487,(R Z2741 u61 61),(R (R Z4983 u14 14) u78 78)⟩,⟨(R u27 Z499 27),(R u100 Z1753 100),(R u126 Z3199 126),Z5517⟩,⟨(R Z779 u14 14),(R u121 (R u107 Z2121 107) 121),Z3521,(R Z6216 u104 104)⟩,⟨Z1104,(R u107 Z2440 107),Z3861,(R Z6544 u28 28)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z7736 u28 28) u104 104),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u63 (R u27 Z1566 27) 63),(R u63 Z2836 63),(R (R Z5017 u14 14) u78 78)⟩,⟨Z577,(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),Z3319,Z5725⟩,⟨(R u65 Z840 65),(R Z2188 u108 108),Z3579,Z6284⟩,⟨(R u7 Z1141 7),(R u57 Z2509 57),(R (R (R (R Z4733 u14 14) u20 20) u78 78) u84 84),(R Z6656 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6892,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u120 Z1212 120),(R Z2586 u58 58),Z4863⟩,⟨(R u71 Z366 71),Z1652,(R u121 Z2954 121),(R (R Z5122 u20 20) u84 84)⟩,⟨(R (R Z649 u69 69) u78 78),Z1940,Z3382,(R Z6012 u104 104)⟩,⟨(R u27 Z935 27),(R Z2318 u61 61),Z3689,(R Z6384 u104 104)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7118 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1441 u84 84) u90 90) u91 91),Z2659,(R (R Z4933 u14 14) u78 78)⟩,⟨Z440,(R Z1734 u36 36),Z3071,Z5258⟩,⟨(R u71 Z739 71),(R u7 Z1997 7),Z3469,Z6120⟩,⟨Z1058,(R u126 Z2382 126),Z3806,Z6464⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z7522 u28 28),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1497,Z2764,(R (R Z4987 u14 14) u78 78)⟩,⟨(R u107 Z526 107),Z1765,(R u126 Z3209 126),Z5559⟩,⟨Z791,Z2140,Z3547,Z6236⟩,⟨Z1114,Z2459,Z3866,(R Z6568 u28 28)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z7760 u28 28) u104 104),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1582,(R u63 Z2843 63),(R (R Z5036 u14 14) u78 78)⟩,⟨Z584,Z1888,Z3326,Z5761⟩,⟨(R u65 Z849 65),(R u107 Z2232 107),Z3613,Z6300⟩,⟨(R u7 Z1148 7),(R u121 Z2538 121),(R (R Z4741 u14 14) u78 78),(R Z6688 u104 104)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6896 u104 104),Z35,Z35⟩,(R u120 Z1224 120),(R (R Z2612 u116 116) u118 118),(R (R (R (R Z4908 u14 14) u20 20) u78 78) u84 84)⟩,⟨(R u1 Z389 1),(R u1 Z1666 1),(R u121 Z2958 121),(R (R Z5150 u20 20) u84 84)⟩,⟨(R u7 Z707 7),(R (R Z1974 u104 104) u118 118),Z3388,Z6030⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z2342,Z3696,Z6408⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7135 u28 28) u116 116),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1446 u84 84) u90 90),(R Z2663 u116 116),(R (R Z4971 u14 14) u78 78)⟩,⟨Z481,(R u100 Z1741 100),(R (R (R Z3097 u28 28) u58 58) u64 64),Z5271⟩,⟨(R u71 Z746 71),(R (R Z2055 u36 36) u56 56),Z3488,Z6184⟩,⟨(R Z1073 u69 69),Z2401,Z3830,(R Z6480 u108 108)⟩⟩,⟨⟨⟨Z292,(R Z7588 u28 28),Z292,Z292⟩,(R u126 Z1535 126),(R Z2770 u118 118),(R (R Z5006 u14 14) u78 78)⟩,⟨Z548,(R (R (R Z1790 u3 3) u36 36) u43 43),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z5604⟩,⟨(R Z805 u78 78),Z2154,Z3563,Z6252⟩,⟨(R Z1126 u118 118),Z2467,Z3875,(R Z6584 u104 104)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z7770,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1603 u127 127),(R u120 Z2858 120),(R (R Z5042 u14 14) u78 78)⟩,⟨(R Z596 u108 108),Z1902,Z3339,Z5819⟩,⟨(R u65 Z856 65),(R (R u107 Z2236 107) u108 108),Z3619,Z6316⟩,⟨(R u71 Z1163 71),(R u121 Z2548 121),(R (R Z4746 u14 14) u78 78),(R Z6738 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6885,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1172 71),Z2572,(R (R Z4761 u20 20) u84 84)⟩,⟨(R u7 Z342 7),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R (R Z5066 u20 20) u84 84)⟩,⟨(R (R Z620 u5 5) u14 14),(R (R Z1921 u69 69) u103 103),Z3357,Z5976⟩,⟨Z897,(R u107 Z2241 107),Z3644,Z6348⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6955 u108 108),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2632,(R (R (R (R Z4915 u14 14) u20 20) u78 78) u84 84)⟩,⟨(R u65 Z418 65),(R u65 Z1694 65),(R u121 Z2963 121),(R (R Z5173 u20 20) u84 84)⟩,⟨(R u7 Z719 7),(R u7 Z1986 7),Z3427,Z6052⟩,⟨Z1038,(R u62 Z2354 62),Z3756,(R Z6432 u104 104)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R Z7248 u28 28),(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,Z1475,Z2719,(R (R Z4977 u14 14) u78 78)⟩,⟨(R (R Z491 u78 78) u90 90),(R u100 Z1750 100),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z5513⟩,⟨Z758,(R u121 Z2115 121),Z3506,Z6204⟩,⟨Z1079,(R Z2423 u43 43),Z3858,(R Z6516 u104 104)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z7733 u28 28),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u63 (R u27 Z1560 27) 63),(R u62 Z2790 62),(R (R Z5014 u14 14) u78 78)⟩,⟨Z557,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R u126 (R u120 Z3305 120) 126),Z5710⟩,⟨(R u1 Z814 1),(R Z2185 u108 108),Z3572,Z6272⟩,⟨(R u7 Z1135 7),(R (R Z2505 u104 104) u108 108),Z3882,(R Z6636 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6889,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1203 u20 20),(R Z2581 u58 58),Z4778⟩,⟨(R u71 Z362 71),Z1640,(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59) u61 61),(R (R Z5119 u20 20) u84 84)⟩,⟨Z637,Z1928,Z3375,Z5996⟩,⟨(R (R Z914 u84 84) u90 90),Z2295,Z3651,Z6368⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7043 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u27 Z1358 27),Z2656,(R (R Z4926 u14 14) u78 78)⟩,⟨(R u65 Z428 65),(R u65 Z1704 65),(R u126 (R u121 Z2997 121) 126),Z5237⟩,⟨(R u7 Z725 7),(R u7 Z1993 7),Z3445,(R Z6084 u104 104)⟩,⟨Z1053,(R u62 Z2365 62),Z3783,Z6452⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z7407 u108 108),(R u100 Z185 100),(R u100 Z185 100)⟩,Z1490,Z2757,(R (R Z4984 u14 14) u78 78)⟩,⟨(R (R Z515 u3 3) u43 43),(R u100 Z1754 100),(R u126 Z3200 126),Z5519⟩,⟨Z783,(R u121 (R u107 Z2125 107) 121),Z3525,Z6224⟩,⟨Z1105,(R (R Z2451 u103 103) u127 127),Z3862,(R Z6548 u28 28)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z7737 u28 28) u108 108),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u63 Z1568 63),Z2837,(R (R Z5019 u14 14) u78 78)⟩,⟨Z578,(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),Z3320,Z5726⟩,⟨(R u65 Z843 65),(R u107 Z2226 107),Z3589,(R Z6288 u116 116)⟩,⟨(R u7 Z1143 7),(R u57 Z2512 57),(R (R Z4734 u14 14) u78 78),Z6664⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6893,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u120 Z1217 120),(R (R Z2607 u116 116) u118 118),Z4884⟩,⟨(R u71 Z368 71),Z1655,(R u121 Z2955 121),(R (R Z5140 u20 20) u84 84)⟩,⟨(R (R Z650 u69 69) u78 78),Z1957,Z3384,(R Z6016 u108 108)⟩,⟨(R (R Z940 u3 3) u20 20),Z2323,Z3690,Z6392⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7129 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z2660 u116 116),(R (R Z4966 u14 14) u78 78)⟩,⟨(R u26 Z456 26),(R Z1735 u36 36),(R (R (R Z3092 u58 58) u59 59) u64 64),Z5260⟩,⟨(R u71 Z740 71),(R Z2052 u36 36),Z3470,Z6136⟩,⟨Z1067,(R u126 Z2386 126),Z3823,Z6468⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z7527 u28 28) u108 108),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1498,(R Z2766 u118 118),(R (R Z4989 u14 14) u78 78)⟩,⟨(R (R Z540 u67 67) u91 91),(R (R (R Z1787 u3 3) u36 36) u43 43),(R u126 (R Z3210 u118 118) 126),Z5561⟩,⟨Z794,Z2147,Z3548,Z6240⟩,⟨Z1116,Z2461,Z3868,Z6572⟩⟩,⟨⟨⟨Z334,(R (R Z7762 u28 28) u104 104),Z334,Z334⟩,(R Z1600 u91 91),(R Z2848 u56 56),(R (R Z5037 u14 14) u78 78)⟩,⟨Z589,(R Z1893 u5 5),Z3328,Z5762⟩,⟨(R u65 Z851 65),(R u107 Z2233 107),Z3614,Z6304⟩,⟨(R u7 Z1149 7),(R u121 Z2541 121),(R (R Z4743 u14 14) u78 78),(R Z6700 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6897 u108 108),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u120 Z1228 120),Z2613,(R (R (R (R Z4910 u14 14) u20 20) u78 78) u84 84)⟩,⟨(R u1 Z392 1),(R u1 Z1668 1),(R u121 Z2959 121),(R (R Z5151 u20 20) u84 84)⟩,⟨(R u7 Z710 7),(R Z1975 u118 118),Z3390,Z6032⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z2344,Z3708,(R Z6412 u28 28)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7158 u104 104),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1447,(R Z2664 u116 116),(R (R Z4972 u14 14) u78 78)⟩,⟨(R (R Z487 u78 78) u90 90),Z1743,(R (R Z3118 u108 108) u116 116),Z5273⟩,⟨(R u71 Z748 71),(R (R Z2056 u36 36) u56 56),Z3498,Z6188⟩,⟨(R Z1074 u69 69),(R u63 Z2404 63),Z3833,Z6484⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),(R Z7591 u28 28),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,(R u126 Z1541 126),(R u62 Z2777 62),(R (R Z5007 u14 14) u78 78)⟩,⟨Z550,(R (R Z1791 u3 3) u43 43),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z5613⟩,⟨(R Z807 u78 78),(R Z2157 u58 58),Z3564,(R Z6256 u28 28)⟩,⟨(R Z1127 u118 118),Z2472,Z3876,(R Z6588 u108 108)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z7787 u104 104) u108 108),(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1604 u91 91) u127 127),(R (R Z2877 u103 103) u127 127),(R (R Z5043 u14 14) u78 78)⟩,⟨(R Z597 u108 108),Z1903,Z3341,Z5956⟩,⟨Z864,(R (R u107 Z2237 107) u108 108),Z3620,Z6324⟩,⟨(R u71 Z1165 71),(R u121 Z2550 121),(R (R Z4747 u14 14) u78 78),(R Z6754 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17516 ok17516)
