import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s23515 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9371783744745506291740) (lf 155653) (lf 155653)) (node (lf 95119232770189) (lf 134701180911652) (lf 95119232770189) (lf 95119232770189)) (lf 13893198023) (lf 140204310388959)) (node (node (lf 647215) (lf 116560312827956) (lf 647215) (lf 647215)) (node (lf 1387172460461703188) (lf 999900281473581064) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 120410617757850) (lf 3309863)) (node (node (lf 981886983952629915) (lf 9371972915721065496640) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 5033730115) (lf 93463857414164) (lf 5033730115) (lf 5033730115)) (lf 135805726941351) (lf 3244383)) (node (node (lf 15235063971) (lf 139653412798566) (lf 15235063971) (lf 15235063971)) (node (lf 5436416071) (lf 909828290939273254) (lf 5436416071) (lf 5436416071)) (lf 140203773452463) (lf 105565599039546))) (node (node (node (lf 1409359877) (lf 8486484144393913319452) (lf 1409359877) (lf 1409359877)) (node (lf 7449468967) (lf 1103492971191943216) (lf 7449468967) (lf 7449468967)) (lf 1728595) (lf 3482023)) (node (node (lf 5435957257) (lf 8486529193584326639668) (lf 5435957257) (lf 5435957257)) (node (lf 1531963) (lf 675616911396077580) (lf 1531963) (lf 1531963)) (lf 1144037465621381278) (lf 3522869)) (node (node (lf 2214846491) (lf 8486529204579442917448) (lf 2214846491) (lf 2214846491)) (node (lf 55531042054213) (lf 972878684648833046) (lf 55531042054213) (lf 55531042054213)) (lf 7584129097) (lf 3457393)) (node (node (lf 11611185285) (lf 9150666049822886068324) (lf 11611185285) (lf 11611185285)) (node (lf 110514274869385) (lf 882802289357127728) (lf 110514274869385) (lf 110514274869385)) (lf 13651122103079349665842) (lf 125357748158536))) (node (node (node (lf 145136608681988) (lf 112161729380396) (lf 145136608681988) (lf 145136608681988)) (node (lf 62126769446929) (lf 1103500669249847366) (lf 62126769446929) (lf 62126769446929)) (lf 119311307530437) (lf 3211535)) (node (node (lf 10403111059) (lf 116560715481146) (lf 10403111059) (lf 10403111059)) (node (lf 4362592303) (lf 7010456379322219577356) (lf 4362592303) (lf 4362592303)) (lf 6913040483) (lf 3195205)) (node (node (lf 14966579355) (lf 9150611993433217990732) (lf 14966579355) (lf 14966579355)) (node (lf 125908377215173) (lf 747685504442744864) (lf 125908377215173) (lf 125908377215173)) (lf 1941733) (lf 3441021)) (node (node (lf 11879637129) (lf 1103500665089097736) (lf 11879637129) (lf 11879637129)) (node (lf 14698520779) (lf 111063023091786) (lf 14698520779) (lf 14698520779)) (lf 958517) (lf 1785946))) (node (node (node (lf 95118293082253) (lf 7084387492795500675124) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174817457) (lf 74772159561736) (lf 16174817457) (lf 16174817457)) (lf 136904298930377) (lf 3244315)) (node (node (lf 1294487) (lf 9371846814931498893376) (lf 1294487) (lf 1294487)) (node (lf 1581121) (lf 101164465651724) (lf 1581121) (lf 1581121)) (lf 1099008066820260036) (lf 3211601)) (node (node (lf 106113677893777) (lf 9150666041026793046100) (lf 106113677893777) (lf 106113677893777)) (node (lf 1468229558850871362) (lf 999887084515360800) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 13503521126143398363182) (lf 126454307012636)) (node (node (lf 102815948431523) (lf 16443179028) (lf 102815948431523) (lf 102815948431523)) (node (lf 129756131049668) (lf 8191327250706466537534) (lf 129756131049668) (lf 129756131049668)) (lf 2039929) (lf 131956831289446)))) (node (node (node (node (lf 548883) (lf 9371810766343270563868) (lf 548883) (lf 548883)) (node (lf 1062946280693907596) (lf 101166210785318) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 16040714439) (lf 140204243271902)) (node (node (lf 1695889) (lf 9150539922645040398388) (lf 1695889) (lf 1695889)) (node (lf 134152768102578) (lf 8191210127429340741640) (lf 134152768102578) (lf 134152768102578)) (lf 12913153249393756454942) (lf 3244331)) (node (node (lf 18143888236565) (lf 9372026958916594040896) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 108863999754260) (lf 13624713411) (lf 13624713411)) (lf 1108016365720846502) (lf 3375457)) (node (node (lf 12013887651) (lf 8486511200076538052698) (lf 12013887651) (lf 12013887651)) (node (lf 4899528713) (lf 1071957877524906022) (lf 4899528713) (lf 4899528713)) (lf 7584210993) (lf 112163071557696))) (node (node (node (lf 2483134469) (lf 8855464061865049227292) (lf 2483134469) (lf 2483134469)) (node (lf 12819243183) (lf 1103512762401538096) (lf 12819243183) (lf 12819243183)) (lf 14698586323) (lf 3211529)) (node (node (lf 9731940489) (lf 9371981916323250487348) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276715) (lf 747674506507747340) (lf 105015911276715) (lf 105015911276715)) (lf 53332690018337) (lf 3522871)) (node (node (lf 2080595991) (lf 9150620998433449492552) (lf 2080595991) (lf 2080595991)) (node (lf 97926681079912863791333380) (lf 7305631313796454940698) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1621361844068073544) (lf 3252619)) (node (node (lf 15369281669) (lf 9372026979807314968678) (lf 15369281669) (lf 15369281669)) (node (lf 110514207752328) (lf 8781623053369664536624) (lf 110514207752328) (lf 110514207752328)) (lf 2007219) (lf 1671244))) (node (node (node (lf 145140366835721) (lf 9150539918246993887276) (lf 145140366835721) (lf 145140366835721)) (node (lf 11216124835161333678096) (lf 134706147213392) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 134154915848388) (lf 3326223)) (node (node (lf 14161240211) (lf 139650460008506) (lf 14161240211) (lf 14161240211)) (node (lf 106115691405487) (lf 7231844329804901122060) (lf 106115691405487) (lf 106115691405487)) (lf 1876195) (lf 3211591)) (node (node (lf 1318945) (lf 9372026965513663807564) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 792721500716531744) (lf 117111747289221) (lf 117111747289221)) (lf 16175177933) (lf 3359103)) (node (node (lf 12416491657) (lf 1103472078054785036) (lf 12416491657) (lf 12416491657)) (node (lf 981897982156300482) (lf 999917876880851032) (lf 981897982156300482) (lf 981897982156300482)) (lf 2007221) (lf 1966192))) (node (node (node (lf 112710479093893) (lf 105565196386356) (lf 112710479093893) (lf 112710479093893)) (node (lf 434227) (lf 7305631303900850290696) (lf 434227) (lf 434227)) (lf 136354006204616) (lf 3178785)) (node (node (lf 10404368998033204142098) (lf 119859653066816) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 175926222913568) (lf 7305793435686459179020) (lf 175926222913568) (lf 175926222913568)) (lf 1892455) (lf 3342673)) (node (node (lf 864779649745649808) (lf 131956025983066) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 127007486173379) (lf 7969759141945038684196) (lf 127007486173379) (lf 127007486173379)) (lf 17114734831) (lf 105564659515436)) (node (node (lf 12550758563) (lf 16442327060) (lf 12550758563) (lf 12550758563)) (node (lf 129756131000460) (lf 909834882237677636) (lf 129756131000460) (lf 129756131000460)) (lf 136905708437688) (lf 139654083887216)))) (node (node (node (node (lf 1335429) (lf 8855355975473992138780) (lf 1335429) (lf 1335429)) (node (lf 3288719403) (lf 134701315129382) (lf 3288719403) (lf 3288719403)) (lf 62127843418185) (lf 3162371)) (node (node (lf 113261375897744) (lf 126455917625396) (lf 113261375897744) (lf 113261375897744)) (node (lf 1396180759832051750) (lf 7969876220142187741192) (lf 1396180759832051750) (lf 1396180759832051750)) (lf 140202833862875) (lf 3211569)) (node (node (lf 1279039888305635340) (lf 8855392028460266979400) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14161600707) (lf 107757508788244) (lf 14161600707) (lf 14161600707)) (lf 9076870067985174806694) (lf 3178857)) (node (node (lf 55528894275619) (lf 9372026973210245202010) (lf 55528894275619) (lf 55528894275619)) (node (lf 5973286981) (lf 7305703380186586021930) (lf 5973286981) (lf 5973286981)) (lf 132507192107185) (lf 125357211287616))) (node (node (node (lf 9463472261) (lf 8412526040109193527340) (lf 9463472261) (lf 9463472261)) (node (lf 16040452267) (lf 16443179088) (lf 16040452267) (lf 16040452267)) (lf 14698569875) (lf 3326217)) (node (node (lf 11879456905) (lf 8265006138411358617658) (lf 11879456905) (lf 11879456905)) (node (lf 104466155454634) (lf 855760899175251980) (lf 104466155454634) (lf 104466155454634)) (lf 1585320401457250336) (lf 3522875)) (node (node (lf 6375596055) (lf 116561923440716) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853827) (lf 101165405175834) (lf 117111478853827) (lf 117111478853827)) (lf 16040681643) (lf 3449251)) (node (node (lf 1324114368627269666) (lf 1103473177297993736) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 1663051) (lf 972881985465417790) (lf 1663051) (lf 1663051)) (lf 1859795) (lf 139651667968076))) (node (node (node (lf 109960827576452) (lf 139649520484396) (lf 109960827576452) (lf 109960827576452)) (node (lf 16174686383) (lf 6051162634893771505672) (lf 16174686383) (lf 16174686383)) (lf 66526426865737) (lf 3326229)) (node (node (lf 46732801187861) (lf 8486529196882861523002) (lf 46732801187861) (lf 46732801187861)) (node (lf 140200686117023) (lf 7969732107153134878732) (lf 140200686117023) (lf 140200686117023)) (lf 15504007331) (lf 3342663)) (node (node (lf 53330676293649) (lf 131955623329876) (lf 53330676293649) (lf 53330676293649)) (node (lf 7822338331541218279556) (lf 999900283084193824) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906480301) (lf 3506559)) (node (node (lf 101166211170440) (lf 1103490769752735756) (lf 101166211170440) (lf 101166211170440)) (node (lf 42336231399437) (lf 8191237178713918963774) (lf 42336231399437) (lf 42336231399437)) (lf 991351) (lf 125359358771296))) (node (node (node (lf 918820095555379332) (lf 8486367063997741006900) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12550840499) (lf 828753600028393480) (lf 12550840499) (lf 12550840499)) (lf 52232909840411) (lf 3326241)) (node (node (lf 102814874558611) (lf 8486484164185122619456) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288670369) (lf 855768595756695572) (lf 106115288670369) (lf 106115288670369)) (lf 7449927719) (lf 3178841)) (node (node (lf 1008911880453062800) (lf 131956428636256) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 126457663258823) (lf 7305793448880598712356) (lf 126457663258823) (lf 126457663258823)) (lf 132507192058031) (lf 126455380754476)) (node (node (lf 26941055131661) (lf 1103473178908606496) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 999907975236288582) (lf 6376005711) (lf 6376005711)) (lf 3113076) (lf 98966515908636)))) (node (node (node (node (lf 1597603) (lf 125354795368476) (lf 1597603) (lf 1597603)) (node (lf 3154468903) (lf 134702523875376) (lf 3154468903) (lf 3154468903)) (lf 101553901283135817486237712) (lf 3318163)) (node (node (lf 3288473613) (lf 8486484157588052852788) (lf 3288473613) (lf 3288473613)) (node (lf 136902151184565) (lf 8191246156226359771144) (lf 136902151184565) (lf 136902151184565)) (lf 140202699612319) (lf 3326257)) (node (node (lf 87971467575436) (lf 131954818023496) (lf 87971467575436) (lf 87971467575436)) (node (lf 8338874188302428700867) (lf 7010456384819777716246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8121098343) (lf 3162479)) (node (node (lf 11611185315) (lf 9372026976508780085344) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852041) (lf 855785096081817648) (lf 48933703852041) (lf 48933703852041)) (lf 16175186096) (lf 112163608428616))) (node (node (node (lf 13221601413) (lf 9371783753541599313964) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 1103490773510832196) (lf 1450033) (lf 1450033)) (lf 48933972254741) (lf 3260685)) (node (node (lf 1543675923) (lf 9150449853951027707962) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 76971182817292) (lf 1564735) (lf 1564735)) (lf 123709958062240) (lf 3440961)) (node (node (lf 12819112095) (lf 136353133035596) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182403) (lf 7305649331493499338784) (lf 125908377182403) (lf 125908377182403)) (lf 130857723052202) (lf 3219847)) (node (node (lf 11879637157) (lf 1103489669972656136) (lf 11879637157) (lf 11879637157)) (node (lf 120410416455883) (lf 107764488208452) (lf 120410416455883) (lf 120410416455883)) (lf 2007157) (lf 126458065109076))) (node (node (node (lf 9887797112474236461060) (lf 9150620983040286703660) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16174686381) (lf 720650709317615624) (lf 16174686381) (lf 16174686381)) (lf 12691900407449987481672) (lf 3277079)) (node (node (lf 152834129715218) (lf 9371981919621785370682) (lf 152834129715218) (lf 152834129715218)) (node (lf 1144019871287689390) (lf 7305703363693911605260) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 6778806309) (lf 3342667)) (node (node (lf 10625756967207516225552) (lf 8855464092651374805076) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412670172896167501956) (lf 7453376406470775062560) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 69826572574767) (lf 109961632350236)) (node (node (lf 10994520702001000833058) (lf 134701180551188) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 130305886871749) (lf 7969903271426765963326) (lf 130305886871749) (lf 130305886871749)) (lf 17114800375) (lf 126459138850916))) (node (node (node (lf 253969) (lf 8855337974269622157364) (lf 253969) (lf 253969)) (node (lf 12550824083) (lf 882806691161735176) (lf 12550824083) (lf 12550824083)) (lf 122610245001371) (lf 3162407)) (node (node (lf 120409073901723) (lf 8855446067257749012544) (lf 120409073901723) (lf 120409073901723)) (node (lf 869299194036617376) (lf 882793492458504212) (lf 869299194036617376) (lf 869299194036617376)) (lf 131407143526599) (lf 3359067)) (node (node (lf 2886000675) (lf 131956697071716) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 828759099599880230) (lf 48933166964805) (lf 48933166964805)) (lf 16040911023) (lf 126455917625396)) (node (node (lf 1351104630041640972) (lf 1103475378200330276) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 7449731147) (lf 69826438225983) (lf 8855247889082935050268))))) (node (node (node (node (node (lf 286725) (lf 105563585773596) (lf 286725) (lf 286725)) (node (lf 97318390243469) (lf 1103500666968145956) (lf 97318390243469) (lf 97318390243469)) (lf 14966972619) (lf 140204310388927)) (node (node (lf 1216014783430770704) (lf 8265096207105371308084) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1387172460461588500) (lf 7231979435594699227144) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 1826911) (lf 3326247)) (node (node (lf 981886983818403986) (lf 8855473088855513284672) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 5033746499) (lf 101166881308692) (lf 5033746499) (lf 5033746499)) (lf 131407143297191) (lf 3277151)) (node (node (lf 11476983971) (lf 136355548954736) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 101166210482214) (lf 44535120453641) (lf 44535120453641)) (lf 9372026984762097385646) (lf 1523770))) (node (node (node (lf 2483101701) (lf 8486511165991677591580) (lf 2483101701) (lf 2483101701)) (node (lf 7449600047) (lf 134701986218032) (lf 7449600047) (lf 7449600047)) (lf 6107603027) (lf 3547567)) (node (node (lf 3288604689) (lf 8855464075059188760628) (lf 3288604689) (lf 3288604689)) (node (lf 34638576050203) (lf 693631310173995020) (lf 34638576050203) (lf 34638576050203)) (lf 1144036915530023070) (lf 3359031)) (node (node (lf 2214846487) (lf 8855464086054305038408) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 999900282413105174) (lf 55531042086981) (lf 55531042086981)) (lf 8121000009) (lf 3482023)) (node (node (lf 15369347237) (lf 9372026978707803340900) (lf 15369347237) (lf 15369347237)) (node (lf 119310502125705) (lf 891809488611885104) (lf 119310502125705) (lf 119310502125705)) (lf 2023669) (lf 126457259802696))) (node (node (node (lf 1188989885118226436) (lf 116559775957036) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 11215908654132681342992) (lf 1103512763877933126) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1098997070630109380) (lf 3244303)) (node (node (lf 12013723795) (lf 8855392020763685584954) (lf 12013723795) (lf 12013723795)) (node (lf 8523358271) (lf 7231817308207136849932) (lf 8523358271) (lf 8523358271)) (lf 6913024067) (lf 3227973)) (node (node (lf 12819095703) (lf 8855473095452583051340) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853765) (lf 7305676353091263610912) (lf 117111478853765) (lf 117111478853765)) (lf 1941709) (lf 3473789)) (node (node (lf 12416508041) (lf 1103512759717183496) (lf 12416508041) (lf 12416508041)) (node (lf 13893198019) (lf 118759604551760) (lf 13893198019) (lf 13893198019)) (lf 2040053) (lf 1835104))) (node (node (node (lf 112710479126669) (lf 8486340042399976734772) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686353) (lf 5903651732698609958920) (lf 16174686353) (lf 16174686353)) (lf 1117015867454554312) (lf 3277083)) (node (node (lf 1269787) (lf 116561118134336) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 972878683977744396) (lf 35738356162593) (lf 35738356162593)) (lf 1099008066820260004) (lf 3244369)) (node (node (lf 123705863938193) (lf 9372026969911710318676) (lf 123705863938193) (lf 123705863938193)) (node (lf 113812943986883) (lf 1071944679627030560) (lf 113812943986883) (lf 113812943986883)) (lf 13503584177088541343790) (lf 131951865233436)) (node (node (lf 11611234467) (lf 134702925594644) (lf 11611234467) (lf 11611234467)) (node (lf 112713499443340) (lf 8781650082664010203198) (lf 112713499443340) (lf 112713499443340)) (lf 1693419988264583256) (lf 136354877866086)))) (node (node (node (node (lf 548899) (lf 8265042150715703230492) (lf 548899) (lf 548899)) (node (lf 1062944631225090188) (lf 134702523793446) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 16040845519) (lf 140204243271870)) (node (node (lf 1433759) (lf 119858847760436) (lf 1433759) (lf 1433759)) (node (lf 134152566751396) (lf 7305793433487435923464) (lf 134152566751396) (lf 134152566751396)) (lf 105785658228184424664121374) (lf 3309867)) (node (node (lf 18143888236557) (lf 9372062987713613070400) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 12348686356) (lf 14161584323) (lf 14161584323)) (lf 1071983720075411622) (lf 3408225)) (node (node (lf 15235113123) (lf 8855464095949909688410) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 7305766428382346068006) (lf 48933703852101) (lf 48933703852101)) (lf 62129856716849) (lf 116561118134336))) (node (node (node (lf 4630618117) (lf 8855473069064303984668) (lf 4630618117) (lf 4630618117)) (node (lf 16040468655) (lf 134702926594110) (lf 16040468655) (lf 16040468655)) (lf 14295916739) (lf 3227913)) (node (node (lf 10805715085) (lf 9150666023434607001652) (lf 10805715085) (lf 10805715085)) (node (lf 105015911276699) (lf 765688905285664780) (lf 105015911276699) (lf 105015911276699)) (lf 53332689952801) (lf 3359035)) (node (node (lf 4228112411) (lf 9371981927318366765128) (lf 4228112411) (lf 4228112411)) (node (lf 97926681115941660810297348) (lf 720660608143589402) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040960203) (lf 3375481)) (node (node (lf 8412526040113556504708) (lf 9372063008604333998182) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 972888033719779464) (lf 891817192172601406) (lf 972888033719779464) (lf 972888033719779464)) (lf 2023651) (lf 123158993305676))) (node (node (node (lf 9731907717) (lf 125355869110316) (lf 9731907717) (lf 9731907717)) (node (lf 11216124835161333661712) (lf 630578715964833800) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 1777753) (lf 3178773)) (node (node (lf 945853788618670227) (lf 8486484160886587736122) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 106115691405471) (lf 7305631306099873546252) (lf 106115691405471) (lf 106115691405471)) (lf 15369789635) (lf 3227975)) (node (node (lf 35736342749213) (lf 123159530176596) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907840311429) (lf 8781442900588476366880) (lf 125907840311429) (lf 125907840311429)) (lf 16175177901) (lf 3383707)) (node (node (lf 12416589961) (lf 1103475376589717516) (lf 12416589961) (lf 12416589961)) (node (lf 1679437) (lf 1071975470918910040) (lf 1679437) (lf 1679437)) (lf 2023543) (lf 2031736))) (node (node (node (lf 112711552835717) (lf 8043645206227906461748) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959857203) (lf 720650712538939400) (lf 3959857203) (lf 3959857203)) (lf 136354476007624) (lf 3211553)) (node (node (lf 10404369013426501156891) (lf 125357211287616) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115691389105) (lf 882782498147827724) (lf 106115691389105) (lf 106115691389105)) (lf 6913024071) (lf 3391829)) (node (node (lf 1008894837821505680) (lf 136354072559706) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 113263121064130) (lf 7305703376888051138596) (lf 113263121064130) (lf 113263121064130)) (lf 16175194319) (lf 116559775957036)) (node (node (lf 837765199746654370) (lf 1103478675795738646) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1695823) (lf 972885277557784644) (lf 1695823) (lf 1695823)) (lf 1121531563521802424) (lf 94568469331996)))) (node (node (node (node (lf 1597573) (lf 116558702215196) (lf 1597573) (lf 1597573)) (node (lf 3288719399) (lf 1103503965637296166) (lf 3288719399) (lf 3288719399)) (lf 62128917192781) (lf 3187075)) (node (node (lf 1187857) (lf 131953475846196) (lf 1187857) (lf 1187857)) (node (lf 1396180759832051734) (lf 8191237149027105013768) (lf 1396180759832051734) (lf 1396180759832051734)) (lf 140202833862863) (lf 3244337)) (node (node (lf 88521223397517) (lf 9150539933640156676168) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235342531) (lf 108857020432404) (lf 15235342531) (lf 15235342531)) (lf 7584145509) (lf 3228009)) (node (node (lf 55528894341157) (lf 8486529217773582450784) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166948361) (lf 7969786166841337839658) (lf 48933166948361) (lf 48933166948361)) (lf 16175186156) (lf 126456722931776))) (node (node (node (lf 11074084997) (lf 8486313016404165951532) (lf 11074084997) (lf 11074084997)) (node (lf 12819226791) (lf 134704671424600) (lf 12819226791) (lf 12819226791)) (lf 981901281160872082) (lf 3178765)) (node (node (lf 11879587985) (lf 8412580091001303466042) (lf 11879587985) (lf 11879587985)) (node (lf 104466155454618) (lf 882782497342128140) (lf 104466155454618) (lf 104466155454618)) (lf 1585320401054597152) (lf 3350935)) (node (node (lf 6375858207) (lf 123158993305676) (lf 6375858207) (lf 6375858207)) (node (lf 125907571876035) (lf 972878684917268506) (lf 125907571876035) (lf 125907571876035)) (lf 15235375275) (lf 3506553)) (node (node (lf 15503515811) (lf 1103475376321282056) (lf 15503515811) (lf 15503515811)) (node (lf 12175256455500821782594) (lf 999903583229689918) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 1859763) (lf 1736788))) (node (node (node (lf 1155085) (lf 8486529189186280128556) (lf 1155085) (lf 1155085)) (node (lf 132504104607919) (lf 6272523563778688778248) (lf 132504104607919) (lf 132504104607919)) (lf 66526963769417) (lf 3162391)) (node (node (lf 46732801122309) (lf 8855464078357723643962) (lf 46732801122309) (lf 46732801122309)) (node (lf 140200551866543) (lf 828753600296828940) (lf 140200551866543) (lf 140200551866543)) (lf 1859779) (lf 3162443)) (node (node (lf 10625612834976808796176) (lf 136353669906516) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8412634141899923931268) (lf 855771895499833376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1957999) (lf 3539327)) (node (node (lf 101166882275464) (lf 134699570298892) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535388872717) (lf 891817185193279550) (lf 44535388872717) (lf 44535388872717)) (lf 8523800679) (lf 126458870415456))) (node (node (node (lf 918828891648401540) (lf 8855301945472603127860) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12148170915) (lf 6494019600652427411464) (lf 12148170915) (lf 12148170915)) (lf 1558297154224275482) (lf 3178789)) (node (node (lf 120407060603027) (lf 8855419045659984740416) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115624272048) (lf 882790193923571732) (lf 106115624272048) (lf 106115624272048)) (lf 7986798663) (lf 3211609)) (node (node (lf 1335331) (lf 136354475212896) (lf 1335331) (lf 1335331)) (node (lf 126457663250626) (lf 882795692287361060) (lf 126457663250626) (lf 126457663250626)) (lf 140203907735759) (lf 116560312827956)) (node (node (lf 24741897609229) (lf 1103478676466827296) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 1071975465952673872) (lf 7449747535) (lf 7449747535)) (lf 2007277) (lf 8264952078723155656732)))) (node (node (node (node (lf 106663500726404) (lf 126454307012636) (lf 106663500726404) (lf 106663500726404)) (node (lf 4228243499) (lf 1103486374122078256) (lf 4228243499) (lf 4228243499)) (lf 101553901350691461298487312) (lf 3326211)) (node (node (lf 5435957261) (lf 8855419039062914973748) (lf 5435957261) (lf 5435957261)) (node (lf 16711622837) (lf 909801896888844296) (lf 16711622837) (lf 16711622837)) (lf 1144037465621479630) (lf 3375413)) (node (node (lf 10537353356) (lf 136352864600136) (lf 10537353356) (lf 10537353356)) (node (lf 1613893) (lf 7010483406417541988374) (lf 1613893) (lf 1613893)) (lf 7584145481) (lf 3285391)) (node (node (lf 12148056227) (lf 8855473108646722584676) (lf 12148056227) (lf 12148056227)) (node (lf 5436416009) (lf 101166881570864) (lf 5436416009) (lf 5436416009)) (lf 16175169712) (lf 116561655005256))) (node (node (node (lf 13221798021) (lf 8486367059599694495788) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622125) (lf 134703328395332) (lf 35737416622125) (lf 35737416622125)) (lf 12544308436063486623812) (lf 3293453)) (node (node (lf 1812111379) (lf 109963645616186) (lf 1812111379) (lf 1812111379)) (node (lf 4362592315) (lf 972854491231715340) (lf 4362592315) (lf 4362592315)) (lf 15101313184) (lf 3522881)) (node (node (lf 14966595743) (lf 139651667968076) (lf 14966595743) (lf 14966595743)) (node (lf 117111747322053) (lf 738678305187987488) (lf 117111747322053) (lf 117111747322053)) (lf 129757540335786) (lf 3375485)) (node (node (lf 12416508069) (lf 1103490769484300296) (lf 12416508069) (lf 12416508069)) (node (lf 13893214411) (lf 972885284000301124) (lf 13893214411) (lf 13893214411)) (lf 991349) (lf 131955623329876))) (node (node (node (lf 9887797121270329483268) (lf 9371981911925203976236) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 106114751766673) (lf 101164196724744) (lf 106114751766673) (lf 106114751766673)) (lf 123709622493385) (lf 3326231)) (node (node (lf 10604437650) (lf 9150666026733141884986) (lf 10604437650) (lf 10604437650)) (node (lf 1144019871287689374) (lf 7969786150348663422988) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 6778560549) (lf 3457357)) (node (node (lf 106113677910173) (lf 9150611997831264501844) (lf 106113677910173) (lf 106113677910173)) (node (lf 1468216364308684866) (lf 891800692518862880) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 69826438291535) (lf 116558702215196)) (node (node (lf 1342097980676988962) (lf 134701314785300) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 112713566560397) (lf 972881979022901310) (lf 112713566560397) (lf 112713566560397)) (lf 16712130791) (lf 131956697071716))) (node (node (node (lf 647185) (lf 112162266251316) (lf 647185) (lf 647185)) (node (lf 837768498751226002) (lf 891813890416492552) (lf 837768498751226002) (lf 837768498751226002)) (lf 122060489244874) (lf 3211559)) (node (node (lf 120409073868947) (lf 9371954901322555981888) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115221553312) (lf 891800691847462932) (lf 106115221553312) (lf 106115221553312)) (lf 131407143526567) (lf 3391835)) (node (node (lf 11208532131) (lf 136354743648356) (lf 11208532131) (lf 11208532131)) (node (lf 4899528773) (lf 855785095410728998) (lf 4899528773) (lf 4899528773)) (lf 17114718415) (lf 131953475846196)) (node (node (lf 1351106279510409228) (lf 1103478676735262756) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 6375989319) (lf 1720444884563640414) (lf 7084387479601361141788))))) (node (node (node (node (node (lf 548869) (lf 8043645193033766928412) (lf 548869) (lf 548869)) (node (lf 130304007577741) (lf 1103512761596231716) (lf 130304007577741) (lf 130304007577741)) (lf 16040714443) (lf 140204310257855)) (node (node (lf 1302673) (lf 8412670159695316156468) (lf 1302673) (lf 1302673)) (node (lf 101716973740197) (lf 7305766411889671651336) (lf 101716973740197) (lf 101716973740197)) (lf 69825498701915) (lf 3162411)) (node (node (lf 981886983952621714) (lf 9371981922920320254016) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 5570617411) (lf 104465953177620) (lf 5570617411) (lf 5570617411)) (lf 135805189808295) (lf 3318163)) (node (node (lf 12013854883) (lf 139654083887216) (lf 12013854883) (lf 12013854883)) (node (lf 5973286983) (lf 972878685722574886) (lf 5973286983) (lf 5973286983)) (lf 1974385) (lf 123157785346106))) (node (node (node (lf 4630585349) (lf 8855446047466539712540) (lf 4630585349) (lf 4630585349)) (node (lf 11879702699) (lf 1103500667773452336) (lf 11879702699) (lf 11879702699)) (lf 6107586627) (lf 3383707)) (node (node (lf 5436088337) (lf 8855473082258443518004) (lf 5436088337) (lf 5436088337)) (node (lf 1414164371814629418) (lf 720652908340871180) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1843297) (lf 3408183)) (node (node (lf 4228128799) (lf 9150611991234194735176) (lf 4228128799) (lf 4228128799)) (node (lf 46734412128261) (lf 7010483408616565243930) (lf 46734412128261) (lf 46734412128261)) (lf 8121098313) (lf 3359091)) (node (node (lf 12148056197) (lf 9372063007504822370404) (lf 12148056197) (lf 12148056197)) (node (lf 119310502109321) (lf 972874282441506864) (lf 119310502109321) (lf 119310502109321)) (lf 2007267) (lf 131954818023496))) (node (node (node (lf 1188989885118226436) (lf 8486457131592242069548) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 11216124826914795126800) (lf 134703731048522) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 134154915848402) (lf 3260687)) (node (node (lf 14161207443) (lf 123157785346106) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956063) (lf 7305604284502109274124) (lf 69823350956063) (lf 69823350956063)) (lf 6913024035) (lf 3342661)) (node (node (lf 14966579351) (lf 9150621000632472748108) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 765699902952259616) (lf 125907571875973) (lf 125907571875973)) (lf 1941677) (lf 3506557)) (node (node (lf 12416589989) (lf 76973665845260) (lf 12416589989) (lf 12416589989)) (node (lf 14698537163) (lf 122058139484240) (lf 14698537163) (lf 14698537163)) (lf 2007269) (lf 1867876))) (node (node (node (lf 112711552868493) (lf 8855274923874838855732) (lf 112711552868493) (lf 112711552868493)) (node (lf 132504104607889) (lf 7231817306008113594376) (lf 132504104607889) (lf 132504104607889)) (lf 123159866671304) (lf 3326235)) (node (node (lf 50031738724379) (lf 8486457142587358347328) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926223028272) (lf 7969849200743446724620) (lf 175926223028272) (lf 175926223028272)) (lf 1099004218327990436) (lf 3260753)) (node (node (lf 123708011454621) (lf 125358956118106) (lf 123708011454621) (lf 123708011454621)) (node (lf 127007083520195) (lf 828753601907441700) (lf 127007083520195) (lf 127007083520195)) (lf 110621361578709332299202606) (lf 136349911810076)) (node (node (lf 12550774955) (lf 134703328296980) (lf 12550774955) (lf 12550774955)) (node (lf 129756131049612) (lf 891820483728162884) (lf 129756131049612) (lf 129756131049612)) (lf 136905775325369) (lf 139653412798566)))) (node (node (node (node (lf 1161964990027153412) (lf 8486403079600620503068) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1062946280693858444) (lf 1103486373450989606) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 62128917192783) (lf 140204243140798)) (node (node (lf 1695903) (lf 123157382692916) (lf 1695903) (lf 1695903)) (node (lf 134152768102564) (lf 7453367386077380771848) (lf 134152768102564) (lf 134152768102564)) (lf 12913288357932668928030) (lf 3457325)) (node (node (lf 15944730714125) (lf 9150503904843137646664) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 118759604551700) (lf 15235326147) (lf 15235326147)) (lf 1108012517094375590) (lf 3490145)) (node (node (lf 8338730055520019054755) (lf 8855473103149164445786) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416069) (lf 8191210143922015158310) (lf 5436416069) (lf 5436416069)) (lf 7583965233) (lf 1572928))) (node (node (node (lf 4630683653) (lf 9371981903129110954012) (lf 4630683653) (lf 4630683653)) (node (lf 11745452199) (lf 134703329247300) (lf 11745452199) (lf 11745452199)) (lf 14295916691) (lf 3260681)) (node (node (lf 11879456909) (lf 9372026952319524274228) (lf 11879456909) (lf 11879456909)) (node (lf 105015911211163) (lf 792710503452540940) (lf 105015911211163) (lf 105015911211163)) (lf 53332287299617) (lf 3391803)) (node (node (lf 6375596059) (lf 9150666034429723279432) (lf 6375596059) (lf 6375596059)) (node (lf 97926681115943860034904068) (lf 828753601236353050) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 16040960171) (lf 3408249)) (node (node (lf 1368103) (lf 9372063014101892137072) (lf 1368103) (lf 1368103)) (node (lf 118760746303624) (lf 909831590682116158) (lf 118760746303624) (lf 118760746303624)) (lf 2023635) (lf 125358016593996))) (node (node (node (lf 13490004101) (lf 126455380754476) (lf 13490004101) (lf 13490004101)) (node (lf 132503030849709) (lf 5682227753418909384712) (lf 132503030849709) (lf 132503030849709)) (lf 53332287332425) (lf 3195157)) (node (node (lf 29139004465171) (lf 8486511182484352008250) (lf 29139004465171) (lf 29139004465171)) (node (lf 140200686117051) (lf 720652911562194956) (lf 140200686117051) (lf 140200686117051)) (lf 15369789603) (lf 3260743)) (node (node (lf 35736342732817) (lf 125358553464916) (lf 35736342732817) (lf 35736342732817)) (node (lf 125908377182341) (lf 101165807829024) (lf 125908377182341) (lf 125908377182341)) (lf 15906676941) (lf 3408255)) (node (node (lf 101166882275492) (lf 1103478675124649996) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535388921925) (lf 7305793463174249873470) (lf 44535388921925) (lf 44535388921925)) (lf 8523817079) (lf 2080894))) (node (node (node (lf 112711552966797) (lf 8265006135112823734324) (lf 112711552966797) (lf 112711552966797)) (node (lf 3557187603) (lf 6272631650169745866760) (lf 3557187603) (lf 3557187603)) (lf 1117015867454554312) (lf 3244321)) (node (node (lf 10404369013426501148690) (lf 131954281152576) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106115691389089) (lf 891789697402585100) (lf 106115691389089) (lf 106115691389089)) (lf 6913024039) (lf 3424597)) (node (node (lf 1008911880453079196) (lf 125359358771296) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1035941177416278210) (lf 7969786163542802956324) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 16175194287) (lf 1409068)) (node (node (lf 1417261) (lf 134702523662358) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 999906875724660804) (lf 5436465227) (lf 5436465227)) (lf 1121531563521802424) (lf 8855211860285916020764)))) (node (node (node (node (lf 1335443) (lf 8855392004271011168284) (lf 1335443) (lf 1335443)) (node (lf 4228259887) (lf 1103512761730449446) (lf 4228259887) (lf 4228259887)) (lf 62128917192777) (lf 3252619)) (node (node (lf 1140957193) (lf 136351522422836) (lf 1140957193) (lf 1140957193)) (node (lf 1396180759026647062) (lf 891787498379329544) (lf 1396180759026647062) (lf 1396180759026647062)) (lf 140202833862815) (lf 3260721)) (node (node (lf 87971467575436) (lf 123158724870216) (lf 87971467575436) (lf 87971467575436)) (node (lf 14161633475) (lf 111056043720724) (lf 14161633475) (lf 14161633475)) (lf 8121016421) (lf 3309929)) (node (node (lf 10773132750418740527108) (lf 8855464099248444571744) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4899512329) (lf 909820588586516522) (lf 4899512329) (lf 4899512329)) (lf 132507124990128) (lf 131954281152576))) (node (node (node (lf 13221568645) (lf 9150395803058917769260) (lf 13221568645) (lf 13221568645)) (node (lf 16040452263) (lf 134705074077790) (lf 16040452263) (lf 16040452263)) (lf 1744981) (lf 3195149)) (node (node (lf 792721505079361672) (lf 8486367067296275890234) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 104466155389082) (lf 891789696731086860) (lf 104466155389082) (lf 104466155389082)) (lf 123710025179297) (lf 3375425)) (node (node (lf 10805829787) (lf 126457528238156) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289283) (lf 882790194729222170) (lf 117111747289283) (lf 117111747289283)) (lf 130857723248842) (lf 3539321)) (node (node (lf 15503581351) (lf 1103478674856214536) (lf 15503581351) (lf 15503581351)) (node (lf 1486230763086635074) (lf 891820490707484740) (lf 1486230763086635074) (lf 1486230763086635074)) (lf 1728691) (lf 123159530176596))) (node (node (node (lf 42334217805837) (lf 9150611975841031946284) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953460909) (lf 6493884492663606050824) (lf 12953460909) (lf 12953460909)) (lf 1549291054346960968) (lf 3211543)) (node (node (lf 10182836931262867980292) (lf 9371972912422530613306) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 140200551866527) (lf 7305676342096147333132) (lf 140200551866527) (lf 140200551866527)) (lf 1859747) (lf 3195211)) (node (node (lf 10625756950164884652048) (lf 8855446078252865290324) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8412670170696942895236) (lf 7969849211738563002400) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 69826572574823) (lf 94568469331996)) (node (node (lf 101166882259080) (lf 134700240912404) (lf 101166882259080) (lf 101166882259080)) (node (lf 1495237412451287052) (lf 8191246185913173721150) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1040503) (lf 131956428636256))) (node (node (node (lf 918828892453732493) (lf 9371810779537410097204) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12148170899) (lf 765686708812726280) (lf 12148170899) (lf 12148170899)) (lf 1558295504352788506) (lf 3195173)) (node (node (lf 120409073885339) (lf 8412724209487914467392) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115624272032) (lf 891797393312530452) (lf 106115624272032) (lf 106115624272032)) (lf 6912794663) (lf 3227993)) (node (node (lf 2617548835) (lf 139653010145376) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 891802891542118436) (lf 1646665) (lf 1646665)) (lf 17114718439) (lf 1474612)) (node (node (lf 26941055082509) (lf 134702523744288) (lf 26941055082509) (lf 26941055082509)) (lf 5302214727) (lf 1999084) (lf 8412526031313100505116)))) (node (node (node (node (lf 1089541) (lf 131951865233436) (lf 1089541) (lf 1089541)) (node (lf 7449468971) (lf 1103489672657010736) (lf 7449468971) (lf 7449468971)) (lf 101553901350691461298454544) (lf 3416479)) (node (node (lf 2214731785) (lf 8412724202890844700724) (lf 2214731785) (lf 2214731785)) (node (lf 16711688377) (lf 972852292208951304) (lf 16711688377) (lf 16711688377)) (lf 1008928926708908190) (lf 3391797)) (node (node (lf 10738704524) (lf 8486511190180933402696) (lf 10738704524) (lf 10738704524)) (node (lf 46734412161093) (lf 828753600967917590) (lf 46734412161093) (lf 46734412161093)) (lf 8121016393) (lf 3309935)) (node (node (lf 15369281699) (lf 9150621013826612281444) (lf 15369281699) (lf 15369281699)) (node (lf 5973286921) (lf 1071957878195994672) (lf 5973286921) (lf 5973286921)) (lf 974931) (lf 1638472))) (node (node (node (lf 882795696314450053) (lf 8855301941074556616748) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 62126769446959) (lf 1103500669115629636) (lf 62126769446959) (lf 62126769446959)) (lf 12544308436063486623764) (lf 3326221)) (node (node (lf 5570207763) (lf 9371846811632964010042) (lf 5570207763) (lf 5570207763)) (node (lf 35738356244527) (lf 999876089398591500) (lf 35738356244527) (lf 35738356244527)) (lf 123709958062240) (lf 3547567)) (node (node (lf 10671579287) (lf 8486529206778466173004) (lf 10671579287) (lf 10671579287)) (node (lf 125907840344261) (lf 828753601639006240) (lf 125907840344261) (lf 125907840344261)) (lf 130857051963562) (lf 3391869)) (node (node (lf 11208532105) (lf 1103492968507588616) (lf 11208532105) (lf 11208532105)) (node (lf 120410282221763) (lf 108863999836230) (lf 120410282221763) (lf 120410282221763)) (lf 958565) (lf 136353669906516))) (node (node (node (lf 9887797121271134814221) (lf 9150666019036560490540) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 132503030833297) (lf 882780298318872584) (lf 132503030833297) (lf 132503030833297)) (lf 136904298930389) (lf 3162395)) (node (node (lf 10604437650) (lf 9372026955618059157562) (lf 10604437650) (lf 10604437650)) (node (lf 1144019871287591070) (lf 882806691430170636) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 125909316706469) (lf 3490125)) (node (node (lf 123705863954589) (lf 8855473099850629562452) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736546106405347394) (lf 8781541979780278698016) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 69826438291503) (lf 1277980)) (node (node (lf 1342104577880973346) (lf 134701583253524) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 130305886871693) (lf 999903577189777470) (lf 130305886871693) (lf 130305886871693)) (lf 17114783975) (lf 136354743648356))) (node (node (node (lf 385055) (lf 8412634130898297126964) (lf 385055) (lf 385055)) (node (lf 1482805) (lf 101164197216264) (lf 1482805) (lf 1482805)) (lf 122060489244826) (lf 3227943)) (node (node (lf 837756402579759250) (lf 8486529200181396406336) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1597507) (lf 101166210138132) (lf 1597507) (lf 1597507)) (lf 127008828350631) (lf 3162463)) (node (node (lf 11476967587) (lf 139653278580836) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 882806693175001126) (lf 40136939708425) (lf 40136939708425)) (lf 17114718383) (lf 136351522422836)) (node (node (lf 97318390292645) (lf 134702523777060) (lf 97318390292645) (lf 97318390292645)) (lf 7449731143) (lf 1720444884563640382) (lf 102265050841116))))) (node (node (node (node (node (lf 286739) (lf 8486367050803601473564) (lf 286739) (lf 286739)) (node (lf 1062946280693907620) (lf 1103478676869480486) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14966972615) (lf 140203773386943)) (node (node (lf 1433745) (lf 8486457135990288580660) (lf 1433745) (lf 1433745)) (node (lf 1098979476296319140) (lf 855758701360300040) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 69825498701855) (lf 3195179)) (node (node (lf 1286173) (lf 9150666030031676768320) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 107764488110100) (lf 13356277955) (lf 13356277955)) (lf 1108016365720846534) (lf 3342687)) (node (node (lf 15235080355) (lf 139654620758136) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 999900283486847014) (lf 48933166964745) (lf 48933166964745)) (lf 7584211025) (lf 131953878499386))) (node (node (node (lf 1409392645) (lf 8486529180390187106332) (lf 1409392645) (lf 1409392645)) (node (lf 11879702695) (lf 1103503966308384816) (lf 11879702695) (lf 11879702695)) (lf 6107586579) (lf 3178761)) (node (node (lf 5436219409) (lf 9150620987438333214772) (lf 5436219409) (lf 5436219409)) (node (lf 1414164371814629402) (lf 738667307118788620) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 53332690018385) (lf 3424567)) (node (node (lf 6375612447) (lf 8855473093253559795784) (lf 6375612447) (lf 6375612447)) (node (lf 97926090784102505085681668) (lf 7231844337501482516506) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1621357445350457416) (lf 3424627)) (node (node (lf 15369412773) (lf 9150666050922397696102) (lf 15369412773) (lf 15369412773)) (node (lf 118760746303684) (lf 1071953475720052784) (lf 118760746303684) (lf 118760746303684)) (lf 2007251) (lf 116561923440716))) (node (node (node (lf 145140366778372) (lf 8855392013067104190508) (lf 145140366778372) (lf 145140366778372)) (node (lf 91882494649641645491191824) (lf 134704670638160) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 134154714497220) (lf 3293455)) (node (node (lf 12013756563) (lf 125356808634426) (lf 12013756563) (lf 12013756563)) (node (lf 8523341883) (lf 7010483400919983849484) (lf 8523341883) (lf 8523341883)) (lf 15504023779) (lf 3162439)) (node (node (lf 14966841503) (lf 9150666036628746534988) (lf 14966841503) (lf 14966841503)) (node (lf 125908377247941) (lf 7305703374689027883040) (lf 125908377247941) (lf 125908377247941)) (lf 16175177957) (lf 3539325)) (node (node (lf 11879620745) (lf 134699569807372) (lf 11879620745) (lf 11879620745)) (node (lf 14698504387) (lf 130854232637520) (lf 14698504387) (lf 14698504387)) (lf 2007253) (lf 1884262))) (node (node (node (lf 95118293049477) (lf 9371783757939645825076) (lf 95118293049477) (lf 95118293049477)) (node (lf 8855301943827497320592) (lf 693629114774667272) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 136354476007636) (lf 3375389)) (node (node (lf 10404224882845128286226) (lf 8855392024062220468288) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 175926223028256) (lf 8191210129628363997196) (lf 175926223028256) (lf 175926223028256)) (lf 1099008066820014244) (lf 3293521)) (node (node (lf 123708011454609) (lf 126458467762266) (lf 123708011454609) (lf 123708011454609)) (node (lf 127007486189767) (lf 7305676355290286866468) (lf 127007486189767) (lf 127007486189767)) (lf 16175194343) (lf 139648446742556)) (node (node (lf 12550791339) (lf 134703462531092) (lf 12550791339) (lf 12550791339)) (node (lf 1062962225558880396) (lf 7969885260326791331908) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 136905708437720) (lf 136355548954736)))) (node (node (node (node (lf 1204357) (lf 8265060165114212745244) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 1103490771497566246) (lf 1433647) (lf 1433647)) (lf 53331750395977) (lf 140203706269886)) (node (node (lf 1695919) (lf 125356405981236) (lf 1695919) (lf 1695919)) (node (lf 4228177943) (lf 882780299124572168) (lf 4228177943) (lf 4228177943)) (lf 123710025195727) (lf 3178801)) (node (node (lf 18143888187405) (lf 8486457146985404858440) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 122058139484180) (lf 13624729795) (lf 13624729795)) (lf 1108016365720617126) (lf 3514795)) (node (node (lf 1351717) (lf 9371981937213971415130) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 8781505954281794551846) (lf 44535120437257) (lf 44535120437257)) (lf 1657386792661942320) (lf 123158187999296))) (node (node (node (lf 4630814725) (lf 9372026939125384740892) (lf 4630814725) (lf 4630814725)) (node (lf 12819226795) (lf 134703463465030) (lf 12819226795) (lf 12819226795)) (lf 14698569923) (lf 3293449)) (node (node (lf 10805715081) (lf 7379562422871689527354) (lf 10805715081) (lf 10805715081)) (node (lf 102816351084699) (lf 101164465160204) (lf 102816351084699) (lf 102816351084699)) (lf 1585320401457315872) (lf 3440955)) (node (node (lf 4228112407) (lf 9372026963314640552008) (lf 4228112407) (lf 4228112407)) (node (lf 112713432342723) (lf 765696604417376282) (lf 112713432342723) (lf 112713432342723)) (lf 16040878283) (lf 3424633)) (node (node (lf 6912598055) (lf 1103458883646619656) (lf 6912598055) (lf 6912598055)) (node (lf 118760746287240) (lf 104465953325118) (lf 118760746287240) (lf 118760746287240)) (lf 2023603) (lf 131955086458956))) (node (node (node (lf 13490069641) (lf 131952938975276) (lf 13490069641) (lf 13490069641)) (node (lf 12953460911) (lf 5903588682303826657288) (lf 12953460911) (lf 12953460911)) (lf 66526963769429) (lf 3227925)) (node (node (lf 46732801122323) (lf 9371954898024021098554) (lf 46732801122323) (lf 46732801122323)) (node (lf 140200686117039) (lf 7305649320498383061004) (lf 140200686117039) (lf 140200686117039)) (lf 1892579) (lf 3293511)) (node (node (lf 53330676293661) (lf 126458065109076) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670172896167502018) (lf 972878685319921696) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15906676909) (lf 3441023)) (node (node (lf 96768164659336) (lf 1103489670241091596) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388921869) (lf 882809985938522174) (lf 44535388921869) (lf 44535388921869)) (lf 8121147495) (lf 131956025983066))) (node (node (node (lf 774704907479523460) (lf 8412580087702768582708) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 483379) (lf 6493992579054663139336) (lf 483379) (lf 483379)) (lf 1794139) (lf 3277089)) (node (node (lf 102815008792731) (lf 139650862661696) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691323553) (lf 101165136265236) (lf 106115691323553) (lf 106115691323553)) (lf 7449927751) (lf 3490133)) (node (node (lf 1008911880453079184) (lf 126458870415456) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 126457260597442) (lf 8191210142822503530532) (lf 126457260597442) (lf 126457260597442)) (lf 140203907735783) (lf 123156845821996)) (node (node (lf 26941055131685) (lf 1103478676064174106) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 972886377069412422) (lf 5436465223) (lf 5436465223)) (lf 136905573990584) (lf 9150359765465805717532)))) (node (node (node (node (lf 1597587) (lf 123155772080156) (lf 1597587) (lf 1597587)) (node (lf 7449485359) (lf 1103478677137915946) (lf 7449485359) (lf 7449485359)) (lf 101553310987325458780586000) (lf 3260675)) (node (node (lf 2214731789) (lf 139650057355316) (lf 2214731789) (lf 2214731789)) (node (lf 12953526453) (lf 7969885227341442498568) (lf 12953526453) (lf 12953526453)) (lf 140202699612367) (lf 3309873)) (node (node (lf 10738704538) (lf 125357748158536) (lf 10738704538) (lf 10738704538)) (node (lf 15235375299) (lf 5903651740395191353366) (lf 15235375299) (lf 15235375299)) (lf 6913040457) (lf 3342697)) (node (node (lf 10773348923200854310916) (lf 9371981940512506298464) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973352521) (lf 999892582073499690) (lf 5973352521) (lf 5973352521)) (lf 132507124990128) (lf 139650862661696))) (node (node (node (lf 11074117765) (lf 7084387488397454164012) (lf 11074117765) (lf 11074117765)) (node (lf 16040583343) (lf 134706147819630) (lf 16040583343) (lf 16040583343)) (lf 48933972369429) (lf 3244301)) (node (node (lf 1204243) (lf 8855301948771138011194) (lf 1204243) (lf 1204243)) (node (lf 102816283967642) (lf 909804095509004300) (lf 102816283967642) (lf 102816283967642)) (lf 15101313240) (lf 3408193)) (node (node (lf 10805829783) (lf 131955086458956) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311491) (lf 999883785980477466) (lf 125907840311491) (lf 125907840311491)) (lf 130857723248810) (lf 3187075)) (node (node (lf 126455515504802) (lf 134702523547656) (lf 126455515504802) (lf 126455515504802)) (node (lf 1486237360290619458) (lf 909834889216999492) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 1108019663920054450) (lf 125358553464916))) (node (node (node (lf 9887652997286160605188) (lf 8855473077860397006892) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11879686289) (lf 693629111150739464) (lf 11879686289) (lf 11879686289)) (lf 1549304248956297288) (lf 3227927)) (node (node (lf 10182981046450943836164) (lf 8855473085556978401338) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 864796144299262110) (lf 7969759128750899150860) (lf 864796144299262110) (lf 864796144299262110)) (lf 1876069) (lf 3244363)) (node (node (lf 87046201075363972919820304) (lf 8486529211176512684116) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412670172895966150788) (lf 8191210140623480274976) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 62129856897071) (lf 105563585773596)) (node (node (lf 1400875) (lf 134700912082964) (lf 1400875) (lf 1400875)) (node (lf 1495239061920055308) (lf 8781541996272953114686) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 974951) (lf 139653010145376))) (node (node (node (lf 918828892453707908) (lf 8486403092794760036404) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12550824099) (lf 855785093397463048) (lf 12550824099) (lf 12550824099)) (lf 122610245066955) (lf 3227941)) (node (node (lf 120407194820755) (lf 8486511185782886891584) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115624206496) (lf 855771894291628052) (lf 106115624206496) (lf 106115624206496)) (lf 61029808136231) (lf 3342681)) (node (node (lf 2885984291) (lf 126459138850916) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 828755801064947750) (lf 44535120453701) (lf 44535120453701)) (lf 16040911055) (lf 125356405981236)) (node (node (lf 1351106279510458404) (lf 134700912476192) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 6375989323) (lf 2089087) (lf 8486313007608072929308)))) (node (node (node (node (lf 872488965) (lf 136349911810076) (lf 872488965) (lf 872488965)) (node (lf 4228243495) (lf 1103490772168654896) (lf 4228243495) (lf 4228243495)) (lf 101553901350691461164236816) (lf 3449251)) (node (node (lf 3288473609) (lf 8486511179185817124916) (lf 3288473609) (lf 3288473609)) (node (lf 136352328261812) (lf 999873890375827464) (lf 136352328261812) (lf 136352328261812)) (lf 1144037465621479582) (lf 3424565)) (node (node (lf 1302559) (lf 9150593976835685220424) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 101165136740374) (lf 55530505183301) (lf 55530505183301)) (lf 8121098341) (lf 3342703)) (node (node (lf 12148121765) (lf 9371981942711529554020) (lf 12148121765) (lf 12148121765)) (node (lf 119310502125765) (lf 7305793455477668479024) (lf 119310502125765) (lf 119310502125765)) (lf 679987) (lf 123158724870216))) (node (node (node (lf 1122313) (lf 9371810775139363586092) (lf 1122313) (lf 1122313)) (node (lf 62126769446957) (lf 134703462613062) (lf 62126769446957) (lf 62126769446957)) (lf 12544308434414017740820) (lf 3162383)) (node (node (lf 1812127763) (lf 112162668904506) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956091) (lf 1071933684510261260) (lf 69823350956091) (lf 69823350956091)) (lf 15101264032) (lf 3178821)) (node (node (lf 12819095707) (lf 8855464088253328293964) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342661) (lf 7305658338692754096160) (lf 112713432342661) (lf 112713432342661)) (lf 1974509) (lf 3416479)) (node (node (lf 12416589991) (lf 134699301863432) (lf 12416589991) (lf 12416589991)) (node (lf 13758980291) (lf 1071965575314260038) (lf 13758980291) (lf 13758980291)) (lf 958549) (lf 139652204838996))) (node (node (node (lf 112709673787525) (lf 9372026947921477763116) (lf 112709673787525) (lf 112709673787525)) (node (lf 12953460881) (lf 891787497707831304) (lf 12953460881) (lf 12953460881)) (lf 136903762026697) (lf 3195163)) (node (node (lf 1237138) (lf 9372062984415078187066) (lf 1237138) (lf 1237138)) (node (lf 1144019321196232862) (lf 909828289194442764) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 130307497435301) (lf 3178833)) (node (node (lf 123708011454623) (lf 9150621005030519259220) (lf 123708011454623) (lf 123708011454623)) (node (lf 1468229558850879559) (lf 909815091028377632) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 13503584177088541540398) (lf 125354795368476)) (node (node (lf 11745468587) (lf 134701985955860) (lf 11745468587) (lf 11745468587)) (node (lf 130305886822541) (lf 1071961172301447230) (lf 130305886822541) (lf 130305886822541)) (lf 139654621749478) (lf 139653278580836))) (node (node (node (lf 647199) (lf 8486421107193269551156) (lf 647199) (lf 647199)) (node (lf 1387172460461703204) (lf 972878683709308936) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 122060489179290) (lf 3260711)) (node (node (lf 981871590655615122) (lf 8855464081656258527296) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4765294659) (lf 101166478606356) (lf 4765294659) (lf 4765294659)) (lf 135805726941383) (lf 3211615)) (node (node (lf 12013838499) (lf 136354877866086) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852103) (lf 891813892429758502) (lf 48933703852103) (lf 48933703852103)) (lf 140203773452495) (lf 139650057355316)) (node (node (lf 97318390292621) (lf 1103490771363348516) (lf 97318390292621) (lf 97318390292621)) (lf 7449862223) (lf 1720444884563509310) (lf 8486340029205837201436))))))
set_option maxRecDepth 524288 in
private def p23515 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b4e39b87188d7b1cdc36946bb8d7a1aea358c6bd0d611a8635e86a08e1b1c3c38646ef8e1e1bba36ec70f0db91b6e39186da8d671acc38f47178d661c5a383c6b30e0d1bde35986f68dd31acc37446c58d661b12382c7050e391c5638287148e071c6c381466f8e3619ba360c7390d8119d639c86748be31d1c2f847438e8a17c230dc7430be1003630d800c8c2f185c00646118c220032657c09d195d1a36090868c993f04e464f45e78bb6179a2f6c5c30bd9138e2e284e28517172414544458b8e1112270c5c509c1139e2e284e689cb171427244498b8e1122221c5c70885111e2e3844685131724144428d8b920a32143c5c9050d17ae2e185ea99ef176c6234c2f861e30ba37ec0350df933d62a685f4995f32bc020468d81760424073468989a6006a343c7230d1919de34486770d0d33ce10a80a305c6090a678c13701c133be2a883e099db12d4675c13b094133a62b4860e99cf16b430646d98d661b6232ec7370cb919f604c81f50052015a33bc7290e7219dc33e8691032e06c4289824499cb005c1ab40db826e036a671c1370121191600c835681071914041493d879e24f2641cc8300b51fee16187fa99c309440484cdf8b16106266ec2e302a5336e36386268dab1ce436a4cd9844a024231fc0830c7e1cdc3138045000631b212ec25d01211b2e059816a8c87020c31f86430e6e1ca431386cb19a7334c1ad4cd7844e024266ac38f082d334e002804499a3007c02d4615813e0fd430a4ccf87da0c0c666c38306b9332e36f84188c9319240414cc9810618fc39b86270089331e2558c16998b18ac371461587121852661c63f010520fe41b82c7107d31b663681b0998318ac3494cbf813a012265ec023008132ee1718248997312ac20e4cb7820e055265ac6570cc11a2e382868a9967051406e46c38e521b0a368c6b30da1320e64180828c8319040414c7b8546020c63d80e6982f020c20e8c170c7d32c635c82e8995f32140a94cad812a015c0218cab8c5618da654c2bf05c91cfe3a686ad8e7e1ab264cc6e90d6618f262ec0ad0406326235cc72f0d711cf62f8872d0e7e1cf20c3c5c1030d1bee39f86fa8d573174355472f8e621cba323c64701051bae39f86ea8d6b0b9435a86aa994f09ac13fc5c104fd329609f82de994709bc16382a68c9b193439c86289913322417d4679815219e2650c14301b5327e17680af02d1061e13581868d0b1cdc3424c9d8e5219f2642c66d0c571ca4315418784fe061c153474b8e961aaa606c08d05bd1c963438c85048918d639c86348d1f1a3c12245a18b4217c46068724993718942ff4c658b76319264cc03700dd325e39c8686992b059417d4c838c7e1cdc3194681813207d41224679806201ba30cc0310235184e33c86810c26186431386cf1905324e32180828c2b020c31f86430c26185431386cb1907320c0224c918e521b2a647c6810e0a1b3a646c1790361322e0a180e0991304e416f4c878c6a321639c86908caf1ca432b46978c321a5a641c00506b9194e39b86529903008c04e8c7f808231ae0418c6b0c4d198e38d866298fb1cdc33c465f8e72197a363c7370d8d31ee32f87390c8131e6334815498ef02fc33fc0830c86185432b80d88cb3196438d867e98eb194c39b862698e719ac638c7390c9931be30c868098db1a0404186190c8d1a3e041868f18d71cdc31f4721810e0b7a310c6210e4131a631285fc98af101c25142db8e9a17f216cc2db01160b62354c5c70676110a311c6230d51061e62b86aa830b06140c385b698cf17642f4c5c3053a17a22f3c5c308be179a632c6251821316e03183e8982317342ff461d8c3a1cf4608469d8e7e1a723a4c08f094112c62f884b118b61cf2312c7490c4a1cee39d85f098c731343854c618b8617a235ac6250d69317e2ea85fe98bb189435a82e68ddb1ad4351c74b0d45187e376861f0e831d042f84c5b8e7e1c2a34fc69f05ce187c35c4c598e92315e3a5869a98ab0a04618c5f118621a7a629c14f18a30b9c627c6b7189b187439e85f08bc716ec2f147278e4e168237cc7310dd9199e37c874b0ccd312e2ec860a98931d2c37c4c478b86179a622c165097d0996398869e84a709941298090988716942fa4c41845e07aa213c423084e0c9c00686bf0e6e18424a3c54307820f824a2c5d505860a424a0c17f02fa0ada24fc30f093d24f649e89410a26147c4a24941928e14544a1493d928224fc28c893c987f30fc54e8381152d30fe1cb8385152930f612286790e6e1a3a61dc0850112127261cc089011a05aa61bc0af00a130d6002800107de0dfc1ad80d90d9a30ce38d865898631cc43a0418182fe06042db4c2f88020daa616c0af026e05a2615c5930b3630a61158c2788160242612c13b093917b62ed85ec98470fb420d4c21890a12c260fc0af026e05aa37ec0af074a01420b8c7370df905b60b8808502d917be23085ee983b170c2f74c1b8166099a60cc4170d8e305e39b86de982b08ac2c1449f88020f2224dc49f011a126a609c5f105ca1cf439f86b6982316ec2f84c0f8be21be4606c74b0e75302e0c181ea981317c434687230e85301e2818bf4980b17f4601c72b18031d2c3a44bff819203fa5fec971089e25425fdc5bb0ba2178a5fcc42b085a006a5fbc26f05760a925fac183045a06da0fbc23f03ed) (q (ReplayFast.packedGroup 6 0x398e1098c6c8c27184c0d84e618b6216d40c64e5f818e045a72ec2ff06f20d6a72dc175044206c272cc4171a17342c3714e57806202a402846d78d861b5a72ac40906d9394e046808902dd39462bb84cf0a0d393e1ed8e4d86120f22725c0bb021a03a2724c47101d9391e09886469c8b02ac089806e9c870c5c2db4af788f2127a3bbcaf70ac1199e3bb875f01a21eda088c667022139062ec8c469c7f15bc71ec5dd0c1138ee09c8dee9b87131c27046db89c6138401d8dc287af015430d86db07ad38e62a8806d04110cce1998345003533960078ce49c6f0b0c1734e35807201da397c5c10e5d38ce0cf828c9c630984717c53f0b3538b62ec8c609c57176c6304e2798c612ba6cec5bb1b39329e2f18e230e592f7e134828095ef1c1432347438b7617c2397cc31194d1bbe2dd844f0e861d04377872e958f0fd45ef4ac19582389c57b810d158d2b065608b24981f303c23942938526188c39a4e298b9217d2655c01f008632ac668461f8c3e10ea578c5690b2d2b06578810f1581389e084810b1561389601c80729c471704626418b8312062c2db4e2189ee0d7a70fc3f70e1d387610f813319251236253848c9c3702b40ff80729c3304fc15680fc9c2f174c2fe4e158166384e09c809087b30f642fa4e118166383e09d809097772eec1c78bc29c1b10241b84e0b844a07f4704c17d03d5381e09c822905de0b5a019c03300a1249e291851f124d248e28c851d0a2a248a702c3cf079a2aca39ec5bb0e7a2fea701c23f18251ae635c8bfa9c03174c64d4cdb99b60d6a6ffc0ab157137f61f783831bf7336c1af4df983de07626fbc01f079e01626fac503036d379e0148de69be7331420c4cbb997618da6f8ccab00ad34560168d149bdf08bc0484ded8a8614da326c393087219340214cb5817202fc551464d8c9a035a073c0b9021a04a40738cb501b137ae108817703de076a6f4c3fd09de0d726f3c3cf03ea016c64382449bcb162c1244de3827a378606080dc9b9310046e44ddf827e0ab411782d69bbb0ab46204205840a376e05680729bb30b1c6ebcbfb180617fa3a8c4af0e1b1c343a84dd5853a30726e9c19f050d374621486a89b9f08bc16e4dcd8852110a6e5c53f0be93726187836c9b8f16fc30d443d8b7e0d6630f843c869f0d3c00983589b8b00e41ed8dc386120d426e0c2690d4209fa36ec42908890f5636e83d48c3b18743968dae9b7f10a42234dbd834e0a32615c0b3096e04ec6154dbb84d20b0c1494db983ca0ada6dbc4c90a6916a62d485f49b6b0f0423d4db381ea11f26d8c4cd00351cce37787330bc536be2e685e29b5b098417d472f8e5e10f42ce85e289971334265801a84bb10a423d424d849a09726d5cda909751ae635c82e69b53058c0ae80909b4f169429b4da583ca14da6d1c1e5056136862b485929b3f172c6cec73d0bc5366e30282b29b331cbc2f14d979922324a6cac3f90e1d364e05580909b230c1c1cf836a9b1f00e40384d8d8c6a1b225efc303071236125d3cba7042a2f7a6c5c025013e0e540224d89899e14d26c3c02506fa36161ae8cdb99b6010a6c1c03100e1360606080da9aff04f406080fc87cf15441f34d4780ae351c0aa4caf85c604946574d7d813600ac1e9805a9a7b150469e4d7b81fa0404064847a8e4b07bc0bb87249abf04e40b74c2d9abe30b26bcc023008935de69d85828d1313543444d7588de127227cc4f909fe16da6b9c5c70be935c611482669adf0c4c18885b698f7086c63d45738ae618226b6c5ab18c135ae1f8870e9ad304e416b4d67803e0e3c1e980431acb32ac02c4d638a8614ea6b0c57b0c11357e12a86789abb022c0b44d5b812a007c0204d59828e0b5a151c2a30256039a165c2cb0121355e0a38c269aab12b420b4d5385fe0d6a6a8c56b0121353e01d83509a9b13a41b64d4b81ba005c1b54d4982aa01646a3c6350cd535163a383549a8706c4005835c9a5f102c6974d41842613c42c48560984f08dc6134d3f880e0dc269ec4c90a7534ee267850c9a7314fc29d4d378092331420b4d35990a0552699c3071a63101c1b54d2f8c0e345a696c65d01d134ae13582a49a530f4c02c4d278a9a0f92692c27f0d3a1adc1724d23895a0552690c0d90c2f30cc30b4d1f8902128a68ec26f054e1d2e3a5873a9a370c1c1b54d198b8617d261ec21309e2162461e81b098f31c3c63c4ccb8e1e332a68bc2370b05345621c80d69a2730c413f4d118a76132426a81aa9a1f0c1c1b94d0d8542039a0c0c1810355342e31580448e73027c1cc87389a1317242e1829e884f13d42138c8c9a0f13d4682c2ff06b9340e2a1859a9a0304a405f80d899ff10240484cfd86760f82392c2110e4a076a67dc5430be933e6303823705b9335600a80c3051206aa621cc4309c1333615082e105ad330e3158048997718ac0204cb9860e0d52647c291189a1a92640c54504111d1e186830b0b6d1d16096870e8e73162c1f984188e6f189c32980d88e631a8c34d46dd8dba1d0a213cc8f06b9109621284268e53048c640472781423352391c3f119711c7e10a8cba8e3b048c06c471b87de33322f7c5c30bdd0a062e0828085071704141443f8b7e10fa21ec5bf087910ee2df843a8e331cc439346a78e621a9a389c7290e251bd639486f48c9f1ca4327470f8e6e330a308c7370c21) (ReplayFast.packedGroup 6 0x112c2224e998b6210ac7a34cfd8a9233f2268c4d11d313e5e19a844688e7167c2394dd78b9a375a7cac19b034a006a7c9c3670a19217e79d885e8e3309a42ea87189f23326420b456f8ade164a7c7c45f1c813e36034811c9937120c64d47518ea217fa7c5c59d08e53e262098c629c070ae47014969890a25a27c3cecd18b23c0a7c2ce57039d3e0e24287c09f03100c24e4f7f803210ca7bec29b1c593dee2cd81c707513de66b783729eef16b46304c05980a178a7bac5dd0c153dce63886c89ee30a746d64f6f9eca3db601c811a9ed7063c6894f698b5e31826e7c2b71b9e0aca4a5c01912953d9e04484a09e87038c7a14e9983661432399c5d10e663a627b2c117023602ac0394f63802200641a84f61806a073a7afc1a909cd30c62a68069186125ce13485d105210ee61dc83e0929700542198f4c922b3d5c158444d922a11345ab8952922b252c48a89729117225c242888a9ebb3d4c1598139022d3d6e7ab82b296af114c3ce4b5396a62f742568b5696a712a42538b5296ab2d545ed84ab17c13d661348c549eaf09dc13c801a9eab0b3417a4f53822e046c055816e9ea3035c63981549e9f0b343064f4d8b8a09dc26685b69e9718942fd4f498b5a110462345478a8e3b627a3c50d0a123d16204836a9de315347784e6b9dda0b0c7354f438292045a7a0c5d1194d33d62e28cf4989f313c1744edb803609dc7564ec19db63b0279fc54d09c13cf62428c9a92cb12144b24c558b82315279dc1931a253ce624289729deb01a477a4f37872e0e441c28be49e6b16cc1584f33899a06742714f318076111a797c2c318253cb62a385929e570b741584d2585863492794c5490b253c9e2df8c4c9e4b0c8c30f4f2380760d52790c4230c3d3c7e2d185a50a0d3c762d785b30a0d344e13485c11a253b061668ec09e371c543674db1889e227a1a5c4e709c60d2c6d84f1984c20bca48ac4511229187e2df861e9e2f09846814f158326293e5278bfa9e27098c2cc428383260a0a788c239182533861318ce09e1f17643044f0d88c2311a785c03700ed3c2611c85989e0f113c6534f0583263c0e134827e9c870c547214dc19b8217c20fcc05503f10f5602a83d49e0300dc0384ed18586314221fced1087d3bfe0d182069d833b043064efd890a0b0c6324a4f84d2293a77dc14f0fa121e628f852310f13be604682dc86930d242234ef78b9a329a35cc2bb0d713bd61a483e89de700540824cb19962178a776c5d5058617f2126c24d0b2d1cfe39f8d2a8a2317742884317862e3bb2778c33d1b853bbe09e80c101fd3bb618484e09db70b3476d4eeb8ba615542fd4ee988ca3072773c5db0a0d3b9606887668eaf03443ab4bbb814e332a53fcbbb14fd3b8e045816e8ddf03443774ee180760fa21acc5c101a20d6234ec69d17f522262dd85bf1111385e2aa8e169dbf04d40484c3186960fa2141c5bf01a230c41414edd8346139a76dc5310c1d3b662e285f49daf1764306444d889a113c48d4ed5889a1e72769c2590b351cfe39f85fc9da3167c1404e59814239626ecc5d51bb1351e04b8d4698f704ac63d4d49812e3522669c0a119a537960538de49d9f02740aa448d87e212326fec0a11bf93a962a28ea49d0300a47404b2987122ca2724c12d1c9138861fe8e20924f14544934d29813634a270ac2291c29359e04d8d668e470294391471f81461c7a656c01f19590ece1f683b29d2b050474a4ea1815a3a82743c0271d0d37d611a8df49d9b0b0c62f4cf9828e33e26dec2971b79334604a8cd09b6f15046db4c0b845a302a0fccc0903f13b2e01b81aa9d9313dc3094ec781ea11fa762c40b04620242761c4071b213b062d782b09d7f116c25b4ebd8bb617a275dc5b30a193ae6264854109c53ade04f8612995f00846574eb584e20aca759c1ef19e5184e001861291a3147c28c88d09d631f6c3d783230f7530fe290851b0a4a2672589c4c70a0d24a661f83891625248e28985210a3e24a2490c925124624826f8c01f1be1309e0548c269b0702a46c14eaf885211f2756c5b70e8e134400d43b386020f341d94df1812a37c40204eab805e0e3426d83289d53150c26983bf0a693a9e0bd81b69d4b07941034ea3842a029c60bc58d182d3a860ff8e9f807201ba74ec2690b413a6e08980709d33108c21d4e978bf6300c2f14d49804e3522631cc6309653a5623c80fe9d27048c051867e9d23048c747c0b901b13a3609880d89d171b741a84e8987be17d273fc3951cfd3a1e087809700b135260878d489d0b16b42224e8395160e3454a4b2987022ca2740c1f500b539fe1cd8be49cfb1224383865a9cf7027c109870f0cfe189c00080409cf328fc1c78a389cef05e46364c8d8432323273ac6750d2136162a585f498ef15d4305469d8e5a1a745ef4b1387360e745f74a5f94be0e6c5894b2986f62a3a287c4c709c5142e28785ab0a152b165628b29021a2b2a562c10f02122b12531c3c10a6929660ba8e6294af04a463b4a4f8e5a1a7413f4a4d949a2964525810b14ad29365268a4f021a298a526c10f02122932001c00b00063612739c6c10c5136366c680589ce332f431381af0e1d34961348d249b0f0bfc6c34e6f99820912736c2c318be39ae1728e698d761d4a733c0f5022d3996263850c99a718b4366838319a514ce29885330a0d))) (q (ReplayFast.packedGroup 6 0x294e5628af494a3294c5378a5103de2952537c1f103e629ba847c1c30a193aee2d78ebaa11b07bc5564a73954e136c5594a6d82160552529ca5314da07d4539508b8bba41462679050869715341a550898032005c13d5029890240a423d4f5b83fe08a415b813f0121078614081e112290a0600d80fb1eb509b60cf8206819b09b40668280a10f07fc33c50858b861f9a841c0af0065228e2f9859a9143229445085191145420623c8c24a0ff028404f8a22a0fb335c284507b87b60d5a6c6c09b1fee0f3c6c650798b8a171c1848e4d06ae11e47b65077825e3a3a83ac0a10e3941ce1e78e58a0e300d465c50658b8a171c65c47d38896171483887d320ca41bc3ec85190fb51f4e22787d30a2a1f42838c5c50b8e253c28a894c8fa7113c3e9506f8a3e14543f0495f92b62584289895e8fbb144c3ee49578a32147c4ab506d92b214544ae50678b861f2c2e2906720d71f14834c51f0f91419e833844f089641943e150678b8e1eca832c5f31857166c61584bea0c71dd43ae80d10f653fc60168ff09dab3b543e650618a8a133c29b505f8a7e3682365c1350d95417614b8f18a0b7133c82cc5750a6d41562ba84cf20a9415e11c81cca0ab17742845053859a0bca828c5750a0d413e0d1854f09c52cce2058b32a09b15d4787504b87823b1a56bc14115ad41262e285f507be153c71250478956055a822c0a1013a2d22821c09f0422020a121c2431979410628f88269ea302e40918f508daf0c041da86d706513f660188fd88e67113c399503f858e09bc1524fe38a9e3f8a3b9c5bf0b821dca1f3c4cf07cd404e2b38d889f1713d48094ec9920a0b1c45a4e6998823f2c6db81aa9c6f0ff47644c49812a0112593c125014a192235acbf705761ad22fdc485180231247c585fa95f70b443064af99cd238da564c45d188d2b0e561810d02122b22561cac3021e2c9a57acaf515692bce579810b15f12bd657d810b15e91a560ab866f0d2940f600f8056a07702fc074418b831607aa81cc40308f2393281bc13f055a35ea81ac4031c9940ce0918e9c998311bc07f42439982090a58cc12516310a6614c8c1ca06313d4309502f86060fd41ae502d803e010a811c00f204540ae13782a6a053050407e5027828a0382812c6970e3d408e00b8352a0432ac4550901f851e2aa280ec019002e09ec3a3501b8d8a18f2691c5451a312036406852110552d560528d2296a72d4c5aa5019815e05ba80bc0e101be02140078050933b264c4ab844f13394056200830f06e5396e2788e5b0d061c5c29350139b2e0d747f6c00b18d91e5e3c6814f0eb91d9e3cb87d7029e1d9a6aac37f1aa9185e2a08fec852b185c14a5011892211f2737c09f1cde0112807c03b0c8a06aa806c3ed08310a561488295025e0362805c40307911dae3b7844f0ed51bfe24480e90cbe1bfa695c1d71a5540261e3847aa00f3af414e8bf50399401601d8fc68e6317543984eb784263ada66fc0a719bd400e053824508321ba434c5001804202ec084809d01d23f5c0214fff879a3aaa7fec1311d1d39761fd8e5c9ff70fbc72e4ff9845a02427fbc3f506060d6a7fac0bb024203a27f9c0c11d291936010864c9fe30bfc1bc8fef88720c9a7f6c4c90a6d37060c78dc09fd715a429b4fe9970a0a3c5d84fe7813e01126d9c4cf1b49366e2d785ad01ea366c6d94edd81a22f7a74ec09d02a632140214e8181a231526f2c26f05760a426d2c5451b492db610b8de487cf14fc5b6406d80da0f9a66dc54f1db9309e0a38c2699a702647404c338b823a7233bc2130ced1c761c7802500850006669838318661c74004800119b53f962ec8609046e3b5a7f1c1a30a1d16062ee85810c153f860da85089fbf138479983329fbb125425d4c5f82ce0b42599c22b1c210b4616882cf01212c3624884ba95c7121462f40e796422b8c59980e7161915c61e0848084a309442b885989fb709442b685989fb302a40394fd78cbe18a27eac5010b6d3f4e0b2811c9bfb3d5c6fe801a9dc7021c771490b826a041246fc8df12153ee600d80f11eb53bce0f782e497270ce4215844696db159c29b4b699de607aa56dc10502312b5e0a382b295a32b445c98adb03e62db2568cad103de07d456b4ad195a207c45b44c4f8b76313a079c0f31f713f46112822b0a6d3f3e11281ea9f9b00ec2704d29805634a27e5c27105113f2609f81049f8f0c2400d4f39811e07aa18ac315079125ae79c896a8d3f1a7c13f4f9b810a3e6a444c5c1111136ee2ea8dba91bf0aec46f43bd877a0f827e2cbb1179217e45e547319e061cc46dd4dfd81e23d72149c5cd052636ba45dc0231bf922e616188b8857f0afc45d4b5796ae1f0a7e1c381073629ea7e0c53b0ada07aa7dfc27304ea006a602c5cd18093a5e2e68e969f773eec7a948b9858e22e27decbf908893e0e03683e49dab3e0c3e149499daa1eca2efc5df0b6d24be497840f12913eee09d81169f7310c423e4fb78d0a19a27dac5c51f650b2e16482ca9f6715142fa4fb1880e0eb27d7c4510f653eb607784a2914b145428f88a49f5703d42404fa9810e021416e4fa7860e0dba7d2c1d3006607324d3c517134d3e8e14b8dac9f433e541434f9f85860b926ccc7411b3217344c24f9986463e627cec5db1e193e6e04484a28c4b0b0c3128e169f330c844864f419e82) (q (ReplayFast.packedGroup 6 0x61218aa904262ab455c9115154a0fbc052800121c1446612184f51551445e121901ea22b090c5548139221543868708a4aa223090c5549113157a0e7402486270c56194c70e91111561444e1218aa9221f05140a38aa122170a3c55851078736442a121d0bf04864416051809f1d672a943678a4a8487441408f8aaf038606ec5258aa7221e441c3178abd0d2e444c55882151c3e2adc1218aa1026e2a941718eb321fe2aac2988abe84872abc0e19113220e2af4882865304862a9409a8cb51d19444e88286532223047c0a1813f154232d406c51058c4e443c88250ff842e43fa887d0bf011a027c6c5804915660e741c4910d9576364455a510b87e23322884c65b0da20d7a883c1470276090c55251058abe292a85fd1031559090e8819105157e2ab45258ab105c6085404e90bf154e008c12181ef1556301c5fa8ab509d214c45638ab6a20b292c04e8ab122062ab42c4871f0d2642fc3158cbd154d440e0df8aaea1ff162412450ed957636445594d41812237bc119822915562aa46a08aac890f08841f584070802159455e8ab9156e0e6c05090cd090e107286ec0a1199142362818f1b88120dca160c41302b20b046094e758166338a72ac3ed06020ed2539c1c121862ab2367c4270abf070c5574427815e2aa42af8e7515761bf42138ab5074643fc61b80331556004c00e8aa714e605e472a44279cea2aec2138abd0dfa2acc2af8aa9015e13d41bd82ff07f60d743678c9118de1b8c6468aab04623c6c5508ce3080a2ae455b90e1155a029c810c58d20193c6e55484f51cea2aec37e8ab306f60bfc2138abd07f60d743678c6f191a2aac2af828f155e2ac40e481cb02722a9c8768aac9ceb2ae4881855f155202bc86e8ab5081243fc5558e750122338c09c90209ceb157c554822b155a029c2c690cf02f208645598aa714e600bc0f78f1b1cea065a72ace5509d2323433d8675155e065c0e5908c8abf157c881c6fd157600d4057805107422ae486e8ab48abf2aa455f8ab3220a157c55d8391219e440a2afcabf220a2acc554855f22060e3455c455f815e00cc1d18ab90abe2ad2882c58921c5440e5538a731cb544061ba839506da0c1c55950ff881202bc71d82311562338c86350ed846202bc55c90ed012143f61138aad046a2afc10780a707e6162c3bb4bbb8b162eea87dc2eb19f1333610881ef048633340ec50f98d8e301c5fa8ab509d20e241af4cc787e2331a87bc1470c0e14c468f50f5955e06ec55350f381620242878c125042a1c3a877c21b1925432603d807f07de0fb41f883f3156a2adc55e8abf202a2ccc8648aac884f02bc37e813b096a2acc80c90ef156a2ae417f83ef06ee157c2058091041e08c411a8aab084e2aa2877c3a31a7e3af423550ed82ea084c1f780a70816101455e8ab721da2a940938e6389ea398a876c3ef21b243b46488c93026204b45508d81154543b618190eb89ea0d7285dc131025a42ec55050e9815e37fc52590d921cf008c872c0a10089157e86e8abb0dfa2acc17f8abf2186161c55681c70abd437605790d907de43941818ab721ce437420290e909ea2aa411a8091023e04ec09c8abd1562129c75190e2a1d343641f7835ea1cb4394873cabf2186438a872d0d907de0d6c86ec0af21b20fbc3678c9118de1b8c87290e1155a437486f50e599221b8c86c83ef08162af425390df21c72ab4870c1cb155d437e053858d083943762538abd027602441078231046a2aac554817921b713d40d850d987060dfc1bb8a4b15761bf45594f1b83de09122afc4ef156629cc1bd8de91e36149a0fec5f7011208bc0fe82670af616142af8abea1af029c11083831c6d35062788c8d0d061acc6a090d587e62ae2869c58909e243461098776a19f072455750c989d204ec20385031552084c2bc8091157202bc525839b219a432455b50cd87da18fa865c3ed185e2ada864c9c70a5617d2863c28f1541431606e8aa0a187430c5b6858b042e029c277838107de0d7c3678c910e2a1c143718c930a52159420e82c5090e3192861c4ef07020fbc3498c9106bd43065568217014e0e0c71b8aa9117722ec85fc1bb155d22ee27788bb154d42f61f78ab8a177378c55150b98b0e2ae234ac2e3024a1a52764c06102390df61be8a9107062faa1bec37706fa2a723dac4530f6909b62a5825904d9240676482bb11b1235648082bb11a922ce16182c7116520fe1618ec8907320fc16182bb1071237e75381d4917322e446f48b1858e22c285bc09d02a51dfe3bf87be962b42dc58a83d1157142de1e983cd156d42d60508d0b201942ce1f784ad06fe10722b9c4930ae542c601d835699570254655507b807217142e3907aa15f0f3480690ad8dc242ae36a83b4a0f70c2483d500d879a4032322c5c50b8e00443224a4381420e64685841c941f283c27884f51485283e50a84ef141d326664c8418a0cb00e483250a987020e6c4dd50a786120d52852c21d0ac5428e07c8eb4a14300241ad4ee5856e04fc158477f9dca1dfa84fc0c701f9427646482bb11dd426e2cd80b1213300d40285097871a2fba610c1b7039d1c363868c20a12b16ec60950938b76389a259c4130965424611f8c4e9cff17346344b118b8e372a2cec59d1b392be657c8ecc95eb0e6c1ca8b10958b0a6c7154a6f871239fa52ac5c11825) (ReplayFast.packedGroup 6 0x111a31fc3ef1cc513ee1f783771a09060e556858d220a06dc0bd8183154e1c9455544f78736085c1f58bbb1992381400e830700350dce8818407155a0dcc1838ab3004a0c3c55b84fb15760e6427b44fb9d860e6c5599015004a2adc8818aad09ef163485a43f9a20a330a162c5450419096e0008ff9155618bc34b86270da6024466b823504662ab455f8ab1220a16241fc8d9521fe0b1485241fd83fa2ad485e8ab9196a13ec55481fd156a1b64550825b09ee2a940918a5689ef07f455a84fb1552436427b8abf18da2af45998aad0d9e292c27a8eb689ef2ae40fe8ab509f62aa427b8cb50db22a8412d873702462a943678e1e89f713ec1138aad220a1b645508233156204bc12d80b70cfd13ee31f8aa30192031c00a89c709f62ae45398a4b03fa22ec55a44fb89f62afa539c1fd14e62ad26cbc403210131b66368aa90db22a8409881fd156a440c5568aaf220a070c0dd8d9714962a9c0118f1a9b2f070c1c48a4a98db32d436c8aa1026207f455a825b14af13d439bcd971fda0d8231fc6d9154207f455a825b196a2ae41f78a5685d7089c0db42dd8c0e3e6a0fec6d915421cdc4e38eb303fa2aa416e8aa30252096c65a86470e0a140c55f84e92172158216ec0c701921aca0fecfd514963acc27486d91542005c14781fd15622abc03c8131024604a455e8aa51546101c1768ddf1556323463e86271c6d07f600b86d915420a3c558825b1d6613a439b8fd514963ffc0008aaf211a2ab41758ab90e060b7473b8aab18da18fc323817506ea1c1455381fd06d542367ea8a4b0e6e3acc274825b002e4414846840906d60dd431f508da20a1cdc8698abe9fff08a41178aad1556441473b4fd58abe3acc39b86d915421b3c552812315721c0c2748aaf039607245568a59154d1cde39b8a4b0db22a847ea8ab1051e157e2af8aa89fab1cdc52583eb00023f54048823721aa2afa7eac04f04862ae41f88abc8e6f1cdc03d83eb002e38da39bc0b700fe1b6439b8aa09d67005c75983729e4f009438190b508322adc1e58af69e37096c6644eb38db22a8412d80b707d6101c55e8ab902621c0c33f4d419a822afa724d103155138de024837506d5387e86c8e37149532d63818ab88db3000407046b389fa14142db425b802a271c107825b0d662afc0db86d91542030c06283b68db301f405b80d9041e005412d81b709d21b6455a80810cb61b448708ab88db3096c36c86b3157d1b6600b908c8d67096c10b90be89f706dc1dbc4fb1fa9096e55482191556087c558825b055a1acc1108abf00020edc55e860721ee10c425143b7955208645558221157e14c455b821f1562096c1568aa30542084c5568001041e1acc8798a4b1c2a2a9404080b7002e11c472486610cca18ac36c83b7000a0c0c55a8f4506ea109a12dcaa904262ab4000820f0d66087c558809104322aac00a8c4104b60b5a359caa9043e2ac410780010d660b7c1108abf080a2adc2048ab50606102c55e8ab904322aac10f8ab1010202dc15082ad154639243308c91070243aa359c2210af62afa341c127198d121e278822103621a0c37486b3090d31be00a8001218a13a463781b3155131be637822107e61c0c0b98c6c98df04c4091812f157a2a9455884071c292c561f9822319251236187840106ea12b42258001075e437c1f98abf1e3615e4027809086db084c3678aa50146102409183a3091a13a41b68dc91a7e0bf41838ab7157a2acc70f8e050d7e3aaa246c213014605d40d8867b18de1b042468abd07e2391a246c409185e3b0c1b58ab715660bf47ff4427813a010a16dc21d03b5090e698830f060e2acc55c83e3162a050e1c687988003090c525814306ea00048568ab48487050c55c8001156a02341cc838f21d906be1d18c2e8287090c5548ab902860fc48878abc82872ae438182431552047c2138aa51d662ac40a1813f028e2a8465a8abd095606bc55d867f01b2088432d86f70e0e115c22a848d1e4e173416d41af835e292c0008ab5074642b6046808521593ace55c8703035e292c2138aa504862aa408f821f010619bc88b8aa1028a2af42558eb302b144461d190ad86d6405e00980509d670b8c87141af884e2a9455c8703035e090c554811f138a444c31f8abd043e084c25580490c5a19bc6098158884f2ae438181af04862aa408f84270272292c558821f0c7d1c0e05080a51d6506be2748001156a2ae40d78a4b0d9e2a9438183a107462acc55d84ad00022ad480a8ab9156e2c541808d07a15a105a381c001156a02341b841af89d2000455a811f011a06bc683836d060e1c0a0d7c243035e2aa2683cd0722222aea683c001156a047c1cf870395660094664400184862aa40008aa102862ac410f8ab9026e2a940528d0714960e0c1f7861309ee2afc55c8001154204dc55280a507de04f4551811f04862aa40a18ab1043e1c3c36f8145157a12ac6838a4b0706105c1e58cc70b0a020c381808d011613a42c185f7091611bc2388ab7199239340128ab29a0f00045508d07202d38861bb8d529a0f2ae41f780011542047c1218aa9026e2a9405281431562087c0418703192632440a28abd011a022c1ba8cc70b0a341c55d848d06be38842fb84e90b062afa683c375074a341c55940019572445455280a507de047c88c800119263244870c38106bd)))) (q (q (ReplayFast.packedGroup 6 0x15140f2820a924f15a430544cb9fbe3ccc26583331ebd248e7818c591dd924862b38db28adb15b46a848bb815a074a3c0c4031c1d1ca624289708e071c0c3e5471d82823e02381c7c30db3113c3d946cf86fa0e3c54b4219843239da31fc5450a69185632780d68c2736bc1618735180a1aec2a98f0905c9157e0a384a0891b15140f2853a87f30f046b14373826a3f2c5b442c18aa23e0a12dc3f102661c3a121c2371c2508b6051848c8443427416182c70f0107f60528d6a838b24844938923125906c62c184050a7505e62a18d88800300045549103048605e40d840dd9c323b246ee4001955e000410f8ab104422afc06e8ab904262ab41218a4b02f22a94040807d012627140e28aa7004632f431686310cde1ba41cd90fb157a12ac39182c11cb107160008213038a2ab20bcc00101ba02cc55682111556085c55f8213155202041218a4b02f243e4313417981ba02cc5568179156a00041098aa921d243d20bcc00104222aac10b8abf0426301c554400181ba00040bc90c91bfd05e61218179036302d406e417980021b6455090d515722afc1f88179157a2aa455790fb221505e685e8ab50486292c1f883f3157a2afc2818372803b09c414540018db22a8400e825b01ba007430a86270d0a1b645508129154608b40d88aa902f22ab404980870486292c0fe80010abe2aac1fc90f48abf38640b08dde87f305dc666401d83622aa40bc8aad01ba024c1218a4b18fe007401280230abe2aca0d8c22d0db22a841218a4b0c262a9c55781b105da1ca455241b18486292c0008613154e05d406e8093010e08b41fc862718fa1a140bc8aad199a2aac0d886d91542377c73881291545184e11686d915420374049861307f2189c31f8aa502461c3a1fcc61507f118fe1768aae8c2705e4556822d0db22a8406e824314960fe40988123157a2a946ff86150c4e18c463e86e90c262ad486b8cf9157d184e06e86d91542048c5528dff02622af40948aa30112090c52581fd0c2618fc559858d1e4d18fe01d8307003605cc0d884e91a1d184e06e86d91542048c5528dff02622af41218a4b071e0e643098ab28c2b037436c8aa102462a946ff8131157a024c1218a4b0e3a012455990d907322ad4309cec315750fe60bc8aad0db22a841218e7b149505e636c8aa101ba02cc55281231572024c044824314961c3c63f8627004a01240bc8ab307064432116c6d915422ac480f90bf0db22a84558901f0db22a84558812f0486292c06e80930e1e189c1168ab307f20074011855f954e05ec06e80870486292c0fe81b709d2006c7e38307156e185455a43f98db22a84558812f0486292c06e809318fd08b61218a4b004a037404982430082292a0c1c4b51b2d05e61cc804881bb060c55a80dd02f2101c85d8abc82f3037436c8aa1025e2ac40008131157a355c6a040dd957208b40bc80dd1552084c1218a4b220a0fe45598025071e33221fcc22d03062ad40bc80dd1552084c882830707f2324a27bc375185d0fe60c18ab507f20dac1fc8ab9045a060c55a817901ba2aa48828409157e162c1b784e921a10fe61218a4b02f20dd41fc425b82462a92116cab9045a2af406e8aa90db2431c55883f31aae2afa116c3f11571060e55c817901ba2aa41098243149644141c183ef206103760bc82390486292c0c18235157e2ae406e90c11569037606e818302f22ae41168aab220a090c525839b061a06d45538dc904b503760c18235157e05e455c858b07e608b455582331562083c8828243149607f40008375061a2a9c0bd90c3156a13dc55e837309d20374550812f21f913de1218a4b03fa04cc883870f003a1b7c2af430d8046011431386851bd5096e0bd81790486292c0c1822d046a083c04781fd156e096c6c58ab30076006c186853c83072ae40bc8239000202440c18243149605e488281fd000218fc55a8503080e100455f8abd156e06cc06e861309ed18fe0bc90c30aee2afa309c1311541121e012838f216905e65568e4902f2000427884f5157e2ad41fec22b19fd05e63678abf00020ff45548179012208a455886d9218d0ff61fe86cf157e000466b8613156a06e45538cb5090d184e1f581fd080e0da41b38ab9157a184c00e8c6f0035184e1218a4b15720e6c2c3870321ca18bc31887150dd214a420e85e1094a129c2358aba87fb0ff472444878486292c1c4802307d637ea1fec6cf157e090c5258001044205e466c8aab196a323463e8627090e2ad41fe8612890f090c52591010c7d05e6110824314960fac65a8613156a101c2008ab9157a2adc2c3839b219a121c096813302f22a8c5588aab055a382c0ba8aa68c270e2430946cf8486292c000822b15720244381839b0812101455a8ab7199e1b44318863f84860124525455f80360c1c1878ab3156e0e34806448d842e324a121d0e31572157c0fe8001048643121b6c21307de0e0427a90df0dc6324464e8d428487084c88286cf154a048c1218ab507de0e047c542438c7e1b3c5528123220a090c55d83a321962abc86981c9157e0db455342438d9e2a9409182130b1a44141cb8cc7157a090c02783a111760fcc1f68abf156e355c2468ab1204a1b9a45dc213182d18fe3678aa50246433c3678aa5095a2aec2558abd094a441455381750c7e2ad4761840707460dac23287378622) (q (ReplayFast.packedGroup 6 0xc546fd8d608a03133c2ba853c81f7177463b405f8ae203ec6da83c10a7e0ab428085391aae017c1f24f3583ca3cd42464d2f9a5e0ab42b84d2f8a860f041fc8539099e34ba7afcdb5209616c44924f4f88161282492c3c107f240dc23f491392263e644924f3f8862402400d452f892216c42d5847b0a5e3c6a799c45d092212da793c5751b653c6e24886089e130b4c2be860a95e314fc5784ec19e9e16b4760847a9dff15d471e490b9216047277bc54d07d13bce15681009d93119c1d64eb78a8638a2759ceb305112da61388b689d6716d42224e85959211747424e9f8b8a15042fa4e7b817e39ea74dc3ef06b539f63718c911fed39ee23780e89cef16d42234e7380e604522a7c54f1ae52f5e0d38eb8971f2e3c27a8bd69ce30aec7798bf68e873c0c35087429cc7049c0aa4b219fd22c8272ac4470b6a0a22724c3411885144626785750a210ade0f482b69c6f10a45ff4e218b6e0abc0c54e1f85a21bea70cc5350a7608c40c54de58d4e379219ec33d1e7d384e0648f64899b13340bd84e299a30f3c6684ba98b0e16345d44cef9b0633bc33c488b91162232707c0550001381618383a101120daa6ffc37b212d36be0538dae9bf711dc20183149bcf0ac40824daf814a2d1a6d3d10901b115961f982170b161592640c3651e39241e2db8431886210bc00d48db920e0aec46d44a38c16128a601c3f30b161072592c0b305de099a58dc4bf027612da4d6cbfd130526664cc89ad115a1bbc4b14b1999923f5c02041e38a8a13540f18536962f2c5c0948123025e2c9258bcb17024204ac58d4b1796322c5a5f9cbf50a6d2e960f28c809003029c1c690208ff704fc155909e8efb1fec3be880096d30b34158449797f6300c776448f806a0d5a164cfcb05b108be26983c70a7901fe03f80af0272038c0b58169092e123c11782c90121123e1e2848e892f0b3c80885ad092d08be057813900fe05ac16f822f046e185c5d2853f16d11dee3b180d10ef52da63e28b690f912e9611b822f1b4e17d203fc0af01c601fc5558de704862e9423e85b11b5e14da5d2c0e3015e01fc6f38139012237ec80c82cf094126ae5f98589174926964d589ad0a2626926fdc0e300fe02bc6fd861902720f1c0b2849105b23d5c6e7485990b2217428988549bf7379c24085b1048614f26f3c3c508fe12046ab85b10a7901fe057807f078a11fc2408d570b62292c29a8daf8a8a18647b2448f891e11fa1dec60b16661832197c32f07790106010809d0081362e1088c929adf166c1f280ad1ad50a2e2da842b085a3e541454b5796ae1f2a6b5c3e51d3e0f826aec089011a05a26acc4051c9917fe2e984850bfd1bb615d86ed05cd1aae0a780e50d55321e0a081008d570aec3558b62917b334c6438680857f0afc45e46738aea3622308c6110ce6065a239c48508e532360728c8c9aa3075c1f34d438af23622651c2691d0111ce07284728ff71df43fd47bd8332068400d477d85760b1c404427b830a09ec35947658f7a1d94068877c991b1d2c6514b63857640aa5a5cb4b169216245b14b4b8b1a161c5a5489d913a1fd40a7886e8437087c10d8b7691ab1f543ca814f0ec522ce5fa81b7046a185a32cc8b311a90a9681582a51a0219646464ca1818632826a0c08d011e3d5c16b40978242025a5ddc4cf177534e609090009a1f0fec1af4d05814a42ca67fc123216d337e1f98cde99f30f3472a4cd78736439a62cc5a518b133561f78e20999f101c6764ccd813e4112624c01f189133260848ff4998f14fc7f54c438a82310a65ec53f202532d629f8fc098fb02646f347198b821c62639c09f158d31be0078cd4957b2af43e54737860e1cda636ce7d1d1d2f9661783e491bf237c0e94a958156363a536c0ab1d351c7623c871c812f025c53646cf83e240f21bec6cf06fa0e1c1bf8379151d1b3e3678be507260e2c54a4be597ca0e6454546cf8d9e2f9a62cc5ab0b66269a61fc6a70521305e12f816105f530462ed850f03763992604c3af1a1e0eb25f7c14f15f12bee22e8444932311746ea469581461a52367c6cf17dd20be2a782551dfd12664c880e5105d125e24b809109322bea24bc4971ac107ee02a8c0903f52eee2ba8d890a7a15146054b698a26148428f87c70f3a3e743e54abf8a7614d41188582957b3ebc3ce494992921f0a55dc0b302dd2ae68448d6e956f06b482b418d83d2063255ac233036d1bee37d860c8ddb1bb41484ab3859a1bec7a744e78a82139a558c5c1189a319477b86b709520b9a557c3ef08312ab6015832720360162555c3f90b6215c2129c25305ed14063448d38876f14041db818504f51a5634a871e9553097c17d4aa78232181c0a382370816128c07a82de954b048c0aa4aa38bba124c2bf86088df70bd41798b330c1511ce60882a78e9a1ab437d8473054d2a866b7836a8f7308cc6ac4779810e35721a5c01500323d8c1a583548ec31d843dc80d10ef101fe0578e3a80f7115437886f50d8e19b41ad807f00f60552470c2bb058e238254bc4db008e39cc1954a7396aa31cc68a464d81761932531c0370235295e7b48288934f35bc1b742858b92318414285b68bf712142fd8709095d266e29f854504cd07160e28c3f134e148c28e899a934f30fc4d389a09497150c53149a789ae30fc4d349c7803207ac1188ea8938b) (ReplayFast.packedGroup 6 0xdf4588818a8f573224179418b83163f0416f83070bbf3d843ce44439d760a220c5c28d0336110c800844303a6069462187ab14ae0df4732842d05be246c26785c906321acc282901f04e2062c29e4443888630bc810444384be093c0cd81a50f56295c1be85c9085a0b7c26983190886350c7e78271059a177a221c4d306320da4048844308d6057c7c584ba8f57067c5d447a38f461f5420887aa9c17057c17d4d43985e40da53fd03114e1246e6178a6f123526ae6178a6e8f5f30e417d47a3881e10543d7437d852e0a341be8297038e420c17d437d8b92372c53f829703aa26ac14b81a7034a066c0cf823106fa1e8c3d285130f4108c61a783550612150c75484d30a7608c4705437d852e29fc4d581a5033e39a46a1837c9cd330bc7068c590a7a39a41794d43833629fc14b903d08d126ae53f829703aa3af46de8297034a066c0cf8d431356246a6a1c4cf069e0d541848d429357067c0cd8ebd157a11a46de8a7f052e0df4617904503a60df42818a9113563ac2822c4cf052e350e2a18d631a86382e7e581ea94ff0a5c53f828c9a8b30bc7a2853c94ff09840d39041038a41041308297034e246c2348abd18ba069c4948c2f1a8a0d3c53f4d45899e069c0bc8d6307c613fc6a28e0aa0830a5c52b503f8b5e0a225dfd03f09e213d45df503f96fe13bc5c4503d9d7a400281bce0d0a7940c65bf902b87062e0a0d8c1b10a6d40963448536a04329bc3ce4a9197d60e6c548501f8a06383280dcbb316460a3c5c35013860e24a20b5c087011605aa804c021003e0002800c1d3156a0bca7fcc09d02b11ae617d86b905e53fb60dd8f4694f33fb41cd838d14f11e2e7fc8982806700cc1464335866a1e2a4b4c96912e13ffe69f8e0d1e1d3fe6290897a8fb3146c3ec496992d22612606c08f18193fd65df84f517113fb653e83951771315e75f83a71636315a7d7c2350c15385e1638e1699b70c6c66d4f9b898e3e6a3c5cfaf05111e1622787848eaf1d5c3c5477b8ef61eea7a8c0a51ea139ce0708de3010a04dc7394efb9a7e12ea3c8c75f1df61e427d7c5b51f5d300e0538c028d9f02543674d55814a35527eac0a51fa93bce09f8ef2964b08a45924f9788563e5a734c17d1cd13fae1f690ae952f008c54b4fe9881643da37fc12d0dfd19de0ba8676869700441a54fdf814643c20fec12703f93f5e05590489aab0fbc6aa4fd5824e411a7e1c40320f1204e40b844f10253cae06f827505111e9e7728f2a864336a408b431f86420c7c3d34fc1834a0a326a2c2710b9235140d2801c9f5f0d247df4fa3889612fc3814fa185aa0b4c0484f9da11e0ea2216c2970b6a10b42158fa0975309540ea49ab975226aa709ce130b6d234e46b851511a5160616985809f37177448349a3934614544d44ddb8406376a47fc8ff0a2a240a3e7cc8d0f9d3a0e741851920813a0e41585151051220e79d884e86570cac74188828657113c440400d801a1b141954f998a2a20fa2d4c96512d90ac62d482b0963311c458c4f95875a0ebc1b2835695af03e47ca847f0b6a2b5a7cac0f90901240638a8526907f20fc4804db1853e237a4b3c967090a25ba443cdb1110d3a9e13081d503a63a9c11982f29f17051c17a4f859caa0a241a1c34306623efa7b3c28d034a0b7e7df828884a7021c042808902c20b7c129491184d2174413fc5bb0be21a8413f84d9122216827a0c36709393a0e227888c84db152c136819f04b22fd47c2820c922310847a0490f921e14644884b298e76300476682c309523142537ca6f16523a0a7b0cfc314fa0e245de4ed382821282149c2c3052524fe18e893e9ccb021c0da8fa48b9f173c4484e519fb204726ecc22b03a536d630b8d3d0af60f226d2c06507c936262638e65060e3d1a218c43108f535be0d4819d003532a61c4838114c1326e227893287730ee42504c2b8b7631425fdc2591d491f463e8844f0f6d2be60428f6695c700e408e4aa98a7e245e2b3859291c30d0c22445498a9235ba3a5c3071e891cae2a48c2a8e4b00ec7b046ad82ce2aa21ebc41307ad0b2e1658914854f0b1c571848501ca0a9a0a8c2c715c612143a68af91cda3e1c35681510e4a2fda390d05d1f461ae609c872102d512e62e885bb1e790a4e628814905250a963a58b628527326c25c42919b6a245a145c28b088909be163826f0b9a178c149872d0e561ab435182a512e50866163826f0b9a125c5fd86b90e5a1cac39a8dd9024e1ab435186bb07fe40fc1488ca901460862457c5770af2024215fc2bf11c222ba6b4c5771ca210046c442bf85760afa23ac54b1da504460888474859b36941664bb79ad2183a56fc57b0c152b767c58adf079e0f3456e4adf976e0f4c56f4f8b95c22f041e88bb89f0708445bb490b9216046a7c0d01d06a53d560e881cd1d8302c40284eb5a1122a82166c2cd052e0dcc8298f552146097c0b54da586e62da62488ec086e70b3475a8b6904e20a5c8298f551ba6093c1b9492d815a01d248fc3230f31244e3448da4921b24b448689131f02247a6dac51f123135ee2488db499d317246e54cc78ad2124478d852f19d216b46638ddf2021187e6bd847e8b3b167430f491b9232245c28f891a9f03104c5f54f7f8a864162126c57304993da605681189ac309645784c77802a3dfa5ddd08b20aa127c5dd43158b5a))) (q (q (ReplayFast.packedGroup 6 0x67c2a2902517ea08841298bdd17c62dbc5c685870662396a118c49b02b60b647ec822104a62f545ee8bd117c62b9c277858707a6250a019c06d09a6066c7738077078e08c4127819f0065093e00b8fd9121508c600980170032056c175819f050a04147b2419b8612066c1d383091caa119a0cdce550f3a118c1e1406d80ee066c14582311ece0c1c03642319ece066c1458019062637d411882cd033e09640e64231833600646fa82310812093c1b28c1503a60e8c60e424f88120dc41838e5508ca17b2118c19b003237d4189801305161024118819f0a8a0df47aa423183360c44009801700ee0a2c1278365050e08c4039890a849f066c1838e5502b6093a145c30f1ecd01b60368f6709a6271c5d4419b9d6e066a143c47b0902102c769425f919e0aec47d419b94ae066a118c0870112160a0d2c5b50b660c647b3419b834a056c167828b04be110c11884e7009a18fc143819b034e180c1ab428789ce0b3c221825f1fb2172414385eb0b6a16bc2d985911c3118fe0ad82cf08860e9c118460389a60b32273c15b059e110c1d68231851611342a38231069e0f0a221c15b059e0a2c12f84e7075a3f6402782670bd6069c0de870302b60b64221829717b22f6c49e8ae48bd7056c14587030bd607346058ad084cf08ac13345eb85b220e45ec8bdb15ca0f3c42044e782b60b3c145844d04620f0c5eb834e859f11ac7c2846684bf069403b8f67061239540ad85c9059e0a1c0d38e4309ce004c739830908ca119c2ed825f0a563dea12fc40505b2160c0458235078e128412f82d90cb220fc289898089cf0e9c1e1879c859f0b3c2f584e68bfb0a5c5d845eb927e3d9a273cf67059e0c2472a815b12920f0c118c2d904610b3e2d78f6706123954167446d82de2b6a216c5d50bfa30fc3a743c39e6e37fc5f5838117cd0eae1878f1c86fb0d9455f43739056235c646898c868741b44b042eb83aa0bac0e843318936136c1298bd0858b302c2854077858a01dc2f78ce9051a069c16fd06b0f950b463f387dd0fc5098613089a48593150c1f441f792ba21140fb88e4858b295c7e582d102b60b1411082d905910b461628466859f318423342c98e062ec2162c28900ee0d0c73b42bf977e25fa14bc6591f3222e203bcfcb00ed0a16045829711bd01de14282890b5e17ac142807702b60b641108abd17610a1614682890b6a16bc2d9828508d201de75980770b92117414681a70f3a372c3c585230a4a25e2138c1a709cd097e1298bb2806700cc72b80b1058901de03b81a58a8a38a203bc28d034a01dc144810384e23efc4e3872080ef01dc774810284630afc5d84103851a06940cd807702b611b4226810305be134c7e582c9059a0f1c12f410380ee1134236828d034e06940cd82310f4a0a340d38077034a0b3c236837d02b600cc0de8fa90205093e7e582c90442093a167cc6f01bd01de5888076859b14fc65a853480ef0a340cd81a505be2fe47e581a5034e056c03b410396ae11ac5904077859a005c7cb807702050b3600b83aa84bf088412f429781160214133410384420b640b6810315821d643b185210ebd097e24d8ed517c1093e3ce846d089a1e8c5ed422f86e23ce46a1415b852e261c0d282df045e0a5c0ad86ad051216bc26980191c3e097c2bd83c30c7d056e117818b1efa0a5c4c3819b033e093c7c28f67182e119c0ad825f95661bec70f8c410f5d093e14b903f045e0b344c381a5034e067c0cd829703163df437d86b91882093c233828912361c847ca8c08849f067c0cd8297045e1bec62082cf034a062c2e482df085a0cc42698ba90b6e246c6df82d11776097c46f415b82b6366c1b9415b982e056c3018c410f560b420adcc1705ea0bcc12781c702b51ebe2bd87ab87862a72390c5b317523efa35cc04f038e1ebc70f42619346146428f899e84a725944b4422f9c620a5c117828d034a0a240c58dbd1f7e098412943ab878e40a2130c5b30b5e1ab41b285071d7622bc0dc8e0a84a71f1c54787c8845f0a5c7e5822f04c236b478c82530e4108be0c58297051209d44c3819f034a3efc2d98fcb03360eac6208c0d0f56345c11783ab052e3f2c606818b130e067c14481a51f7e066c62087ab1a2e16cc35c830f0a791ae614b8fcb0d720a5c0c58987051216bc63081c71d920d0c1d447ab86ca3c7475d857903721eaa1d5c2971e56062c14485af18c2261c0d28fbf1f0a119c63a83ab06c60bcc0e38c088757119c17981b9075531d61b28ebb037a0eb21d5c1c707560cc43818b20845f2ea41178fc91ec9311618483a897530efc6b1425384a630341218598953b134c29e4a91874a074a547c5130f89056e0ad809106c60eb24c0c9692035259654789670a2625944be496792ce2602547ca8f0a2625b2547c967132d261e14b828c92d725ac4c3493f86120e9a48dc5b30b5e15ec30484030a790df61be8334921b24fc4ac479f90aa148442e437da0260d5219ac79f073a0e441cb8a8e853331d47474205802e0d520c5c29706fa410414c818b0b920a5c2358165192a11a472a811d1f8217d419a820485330a642e48cfb121a246c0d3890d1d72246e145834e921b310c75b818b188a112455e8ce90f3e1e96148890c8f3f2a441c683951539062e14b818a8f331e943cc84130f3d062e0c5837d8066097c05782fa8317) (ReplayFast.packedGroup 6 0x9761e0854308520cec12e857102820ee20bdc4d702f50a4e0f28db30af21e9a0bdc01d02f50a2e22d860482f7136443d80cd07860a4c170817b051613520bdc29305c2147c06685150a5e229443c87f9029610fc456845b20aa0644470817b035514be55487f702961732149c29309b303341e1c18f0e850a4e28a851f052621cc55488708527147c7188892819b0074066414d8c52011a066ceb9019a0a4c0a685bb12da20640a78ed112fa314c62782bb0472231c7528af1109642444bc414d85260f0c0a6852f09b1063613b818c8a5f3ae406685d10a5e16ec4be853b12f214644bb819101f6380c425453b84d2331c29f856905d2329c740844b088a253226cceb9019a223a0a6c14d05250f0e0668eb910310ba62d88602852714bc75c80cd11d50a461d881d70a7509fe3a98eec83233c9c1e1414d8ba2367422585bb052503360c88291029a064400e84d505d224442978eb90a3e135413f82690ba217840668f3b09b2328c0a789990686211c82a8f27035a1bb446144d99e0e205213fc5d10a3e2094651827f12a90ba6297851f11d9064628a852f029a3ae4145819105d2064428a853f1e76417c48b85e10b76265c416885b18a62fec14b42e98a5e14fc79d82e90ade23ba174c9051ac220ea0c8c2690b76187462687411e763d6435286b70e9a099478184d903221c6421b82e905863e7c4a28eed18a2028c61e42e988963cec2e885150a7e245c2fb85e10b76239447b883b0dba2fec47882971e790a2e28a853f003a0a2c174856f11210ba600e88968517161430e88690516052c3f9414d85d20534148c51f126d053637d801d0ba214bc21f827f1d72148c148845b0a3e14bc27487f910e6052c45680fb097e0ae40a48c2a829716ec76882c31826052c0a685eb18ca085c1ff8776887f147c2e885bb1126033421f896304d203ec82a82b9035a323a21fcca30ec5033628f85bb0c3a31343a086a50d6e1d3413286f9087e239c40a8f9f1d9a36ec77680cd1da2085c1ff8e92887f0c8c21f84371866136478146fb803a3ae42f0851f11423a0c2e88ca3068609fe134827e85d32aa417485150a7e17343a78bfb0b2615a437d474f85d21454297853f0b760a142b4859b120a20fc78845cd8a7e00746d088a885d32aa428a852f0a7e164c2cd8553047217342dd861d189a3d2c22586b7090612f40a482e90f251c8675c82cc8df73cec42d431f8b763e2218ec7ad0f6e0c743d04103863e040a35cc58b200514be7188eb920d5135628f889289a71774297418d89aa063213dc4d31751056e0ad827a876f00741db4181803a0602341c0a50d051ab61808fea80bf017c6978f5e8cb30e5454b463f815a3d6a302cdcd18ad10c67e38430844f07441138c1a8c070c5429a45eb8b7639fa140c1e90501175e0f48dfc8b232a8c2ba85dd0ce63c6c726458381ca226a02ac055109115de0988c6c8a9729bc1d4879c8a5f133c7bf852e8a6f31dc0c2452f899e16dc77f8dfb0a0113be2ba8616849b152c30286070499139e2be857b012100de01b8dda849f177471e860b0a0e051c7a040338bae25fa00ec033049e056c7e5828d00390f0e2ba90611dfe3dd40ef83c282b7093c019815b06410b4684d81ce859f35c430742739f623022019c273006617246e58bd7059e3df4168446d882a104440744639b6a0c2469e444395862bcc000442f89b625ea0dbc1b7156a3eba139cce917ae09ca1e1c49505ad0eae09c860c86fb14dc29c84d307910d8e3d18798859f2f5c16743318a621662190c5dd0aea133c28485750bba3bfc3dc860a85132d8c1448bf686331e14460431391fe147c28c88fc85d7234446942df8ad23ca2167c24f059b417c835429b892214bc6bd892519cd0a360dd9054851716ec594425f84be0b0c458428983ae038c5554287890a2fba142c53f0b25093e674824e84eb16fc634424f97ae093a139c29b04a509c660d811c84db133c6f68c0b0a11093e019829b05bd08be5fa8c591a85069e2348334834b38342c9419fa14e0f92082c25d1da9040e3cd891f0f4100ce2e48dcb006501de1ca839b179d00ce7e5828900ee093c2d98f67002609cc2da8033051a067c0d3810502060f1c13685ef15f608bc1a781a484db093c14681a704a741ac1684105833e09d448581031eca01cc0428104849f3f2c1448f67158a056c12983650e6e093a129c28d1c6600cc03b815b1d7606e41468ebb037a3c7411a801304ea0b642748577020636a4190811d00e608840428105078e29dc5828bab17322eb40108c72849f2af423482d904422ec20cdc0f5085e0f1c240406d811e3be2019cfcb1ece01b403b803303363c4c00980170032056c754853f09a614d481283c7049e374c0cf825903be32040db81cc849f01cc0f5808b08d9066e019806d0a7e134c0cd85351ba60eac136419b8026005c00c853f204a3f3c2cb403380da3aa4036815b00ee00cc1458313049e0d8c0cd424f84a600cc189828b003201b4127425380660c4c03b828b00da056c1b4819a849f14d42a2822e8337004c00b80190a6a2a742a281eb010e022c0cd423189e213bc5c540338026005c00c806d00ee056c26980330a6a2a742a281eb010e022c047819b80e611b42508f3e806701b4269819b1dce00cc62283c709360dd418482710026005c0ad82d90462)) (q (ReplayFast.packedGroup 6 0x378c58e46058a622dda301cc4914e1163e7438afc82df0dcc0b744b18bb611a2065cd5d0ef23b7c67180ca894737bc76284a2846b0ae4306860b0906154c25882e30b1d06c611a8bf5036117f63d887e908261f5a2f5c47920150a1e2de82868baf06ec75c45a988820d5213dc27b0b51173600e88948b53007444745938bc20f0c14f4583984e2a9a2bcc5870831126e237849a8ae3150c6b54281850220d22b5cdb7093e2c4a2b3c18f156d154626385db1fd915266e18ec3182114ee2a08d188a7315a4796452f8706126226ac5ad188e110422f85ad1592394c2da85c7154205b408d81352032408225cc089011a0a0a24cd0090085125e409881e891b0fd464944758b5225f2239c01d053d11b60be801d0355116e75a836a887f0f4c60c84fa813302646c543e787da0f3439343c186ee2aba1dfc0a70d1e332c0f683cb1fb10eee32986c707f6428474643b9804a010c83a809d16810dce09c813b1dad0cee3eb82c30f1d0cc63cb87c280ef01dc543838d15050a9e1538aa0865f0e6c1c08a84840b003c102431f8452312a189c37106de022480b42c79a7e383430442c5802a003c0d542c196fe0fec5c342a7880e12ea152c80b08da209214bc44f063d0a4e33c892d1e160752145c1f317210a263ec87a0850f16fc2e08884850b3f1c1f242838a7e15b42c94281909203443f7427f9eda111a13dc8ab0a26229a136c34f14dd05ee64d893082f322bc284406b80d641a402f82591c720cc4160406ba0d2150c02f806b0a2a1cac7948fdb1b422aa422585530ad636ac2418e9710b63c542e6406b803a41a41e1854300be178426b806b1dea3e5c29185151fb6368413d879d02f20a7c13f84cf07ce159c0bd826d1c12302c2d681d107461aa213fc49b05b20a5c4b38bb284f73d5c2eb87a684c33314024406b8bc21c0c1e185e109ae41a416f8fdb0a2a09847298149003a0a7c02f84670ba201ac1f38567197a3c4c2cc87811c7608e47e28cb111dd09862f087030786178426b90690a460b7c28a801d053e16141e5805f020e119c2e88bc3169e178c05287350d7601ac26783e70ace32f478985991796292c1dd823919b20fcc24d841917921b9c37284ab0e0a19bc2b0811f02ae088c172406b84c201ac16c85fc84c3126c4b38bc884bb3e341aa421980d23b820d6c1ab02fa344207dc3bf003501ae07d85b100d505ee1628dec82a3101c204860e82973aa46f681e9003503ee1e08faa80d70f04525904b15ae3d3a032c48d1f71017e00e806b02f616f40a5815100be3704032405f82a2017c0a5851f043241540d6884f1e0a1a6c35180fb12e5086628a851f087d054602f84d48297135c02f83c30a3e01ac0bd85e102a208640a581e50a7609ec0c7825d04c21ef413c829284bb07b413482c31a4a1cc44918f870d3e048c10b83ff01461a3a0a5c51f10be145428f814b1e761fb210cc1510a3e017c28a87f9029622b20bccdd108b609720a8c05f00d6145428f83c302f621cc4818f3b107a079429d81510525017e0bd82df00be159c794817a80bf01ac28a83c302f605e410c805f04fe0a1414087e50a2a147c0a54281905a208477e882284ff22a43fb88990c26112c3958287113d017e2a183c100be0cbc4a38d6b067e021c7d48f5705021e9a10cc3c300d605e428a852302f624ac14582391a0505e628a817b10e23f6c79d883b03ca14ec297815184f614e2035c3c304fe01ac190906e80d709fc03585d10786147c0bd85bd02a20864267828302f20a24153849905490a9e28f85bd0f9d0a2628a851f029623720bcc4cf0f0e05e43f442838b7a22dc4848c8d058e23cc52583f90aa6075c39f42198786054413f806b0a2a147c0bd84d7062626a446b837304320a2422586af0dba099476e895c84ff01ac1e1817b05be054413f8567099e0f9c2cc8a4b03ae08e414186b511920a2e161909485073cec14188ef0b7a3234474428384b220da13fc3c302f6148c26b879d05be054403585150bc20a5c13f8283050a0a2c153898f0d56265a153c5150b7a323455889888517236446584b911990a16395828b08961a74309877e85070ee419d427f85be14542de88b5120a323447883c119fa2394141847510750546035851f078605ec3be8151103905e6144827f1495054628a851f02f20a140a8856707ce16640eb8239054e1ad43fe42a79012205c25c880482a320b441087ff100e054441142858a2a1cac554844b105a09bc3ff41798a2a0f0465e881a80d7147c1e1817b0fe217440bc82df114a21cc432806b20aa1abc0d68de482f305ec1e1851f0fe2224c26b81790a2a0a1415384730ace0f9c2cc81d7111608e435a8e6d10cd11ce2f08297115222644318473113d0a9e43a886110da0a9c43542858a2a1cac1428aa90896154c454849710e105e628a851f07821524452887300d622b40bc827f8d62154c13f4549878232f4448453984f21ef2035c87310ca0a242c18b6280cb150c0f289c500d6019413d8f57122a3b947d084e7077614e229dc1e51d4a271413d806b1eae2454036863e8a5f07943d3448d83d224521b9c51f0a2a16f41b989a8849f15d4267824e887f3cec42b43c39c6241a21dcc551078233ec2d385a508f6120452581411b4a15b207dc2b901f50cee1e0854885170cec145405f8782123479a85b100bd) (ReplayFast.packedGroup 6 0x2d669c8b2c8133010401f83b3167a3b0c5bf80b5015a2de427c8b1d02462e0c1f78093013218ac6c58b77031216d42b18b7b045a2e247f480c701b9158e01f83b3167a3b0c5bf80b5015a2de45c183ef1fbe189c07544f98082030c65943b387662df404480871c222de40428d9315a602bc538861d1706158c1e583cf17020c242f58b2d02fe13e4656417f8082021c0f681f503e22d945bb817f00763d5c0f545638c3a31243148635003e024c6558059021613e459643b38112021c0428d9315a602bc5388b8307662cb46b384f9821a2bf21d9c085010e02246c98ad317060f4c7088b79015e29c430e810b19550af623782bc821701042d985af0b6a021c50581ed03e2042a15ec3b31701042e7108b7681d729c404cc61d197d010603e84f90112010404382bd167a38445bc810b14e203ac5c2861d17063124655863103e21ba45bb8739171214c404c855987da2e0227cc0890082021c15e8b3d1c222de40858a71090618745c1809314120f2c1e783d317022df418485eb165a13e45c483f3042e162c62486270da61c3c2b185610256380227ccb83079e2e042958487941617d215ec10b14e2007c0758b85008218745c184ad084e18a431686350cde025c596848716fa163c1e583cf0579121e0858a71003e187421386290c6a2e0c1e9858e821702a40578ad3167a042c21fc10f15f9042e0548ad31706042c5be83d301d62e140578b3d095a02c45bc861d012634a431e86e90b1a107a085c10b1c0a2dfa085c0a915a602bc59e80b116f203ac5c280411706024c21f8b7d090e0f2c1e78b81061240d42f5846f165a042c09084f901d202dc05f8cb3163913e61f784ad0cca198c32e86e9010619a4682823d02ad121e5c180af167a03ac5c28d550dc218d40548ad3015e163c59e443f815e2cf40548ad317060f4c6aa86e319223fea075cb83012610fc5bf84f915a603ac05880af16f22cf42ac8b7d07a6163424383c08ab303ac1d2861d0f3903ae27c8ad3170610fc5bf83ef008202240438a71016a2cf47088b79013213e45388ad30c3a1a6c02084f915a62e0c1e98b7d0112021c21f8b7f016a2cf47088b790c3a1b8c075841319da2bc4548891881d72e0c21f8b7f07de187486f40b595a629c45c183ef0c3a024c0a48557016a18dc330866d0dc608e462486270ab22df40758417012e0f2c1e78565965a0af681c8b8081d72e0c1f780931412129461d846f0b1e0f3c5c08479165a042c090815301d61c3c15e8c128ab3312427fc6270d8e335227cc61d015202ac5388b3d197e2e0c020843f16fe02ac59e80ad16f20fbc30e80930112189c31786310da61a5c37484f9083a129438f8b7b0abe17dc3038b89177e159227cc0ad16f211de2c68b82887f10fc03ec07d15a510fe505808900823b0c5be861d1706024c1e9843f16f202cc27f84f9171211dc80a8f79170218048068585182913e61f9857888ef2df45c183d300a6010430e8093141613e423b8b8107da105c252857515f113fe59e84878dc218d42c74477859237ea21fc0411d862df45c183d300a6282c044861d0472163421f83a314e202d404c84b5184a121c1f98b811712405423b84f8887f34fc550891909fe166204cc61d1706024c624858d1be501060208b83170e12ac59e80af0166074a020cb8700822dfc03e8ad30ab22cf405780990d1e2e0204cc0af14e2007c21f8b8307e2187472c80b316f202bc5388b8307e21874049808507a614c45be8b770422026464b868b0c82391c0968b1d1bc22cb204cc1f10422076c6f5817316ca401434d8099025a04c459680c1163915665c183f10c3a024c09385590d06324c2ab8a71016216345bc4559887e2e0c1f8861d0ab229c40588b7904222ddc32486e3192214c47fb8b808ab3049c35445578c3a1a6a21fcb8307e21874049843f17020c0c1e78d06887f2e2431f8b79016229c40598b3d0c3a2e0c301843f0d3e1c8a21fc63f16f202cc59e812717060fc430e80930112155c2ac843f16fa1aac3718701082e122c1e5846f1c991aae30e8c911a1d180e59e8b830c3a07f431386028c7f2e0c1f8861d0126085c60186df0e1e1d14302c1310c2501f605680a903a501065c3863f00822e0403e8ad3015a181203ecb870c7e01045c0807d14e202c4302cb79042e08443028b8880fb01f4354cb8307e2187404986a916f202cc59e8afd021e34d462446a98c3a192434fc6e30d3718ac624404197060fc434d86e30dc218ac36a863500822de405680b315a62cf41e7858e808318745c1821504222dec5bb804115a61a7c5be8c491c0a29c234fc3b31a5211bc23881071de62cb2020c0a9015629c459e804115f91a6e30e8b830126105c1e78ad3015a437c5bc463f97062e1c1f8861d0c7e2b4c05680ab16f2437c59e869b17051a766f18b2c8d3707f436f46498c3a437c5c1463f97062e1c1f8861d012618fc58e81310e1e192436f8707082e0f2c1e78b81093e11bc244463f97062e1c1f8861d01260224043863f167a02bc73a8a7116f2007c02286310dd2437a347ca71003e2e0c1f8861d20e518fe5c18b8707e207f430e8b830126189c36f841707a60f3c5be8b81185e0e848168a708c3b2e0c04483750c3a2e141c5837f16fa346c5bf461d9706022430e838d1b222df230ecb8307022dfa309cb2d0c17))))) (q (q (q (ReplayFast.packedGroup 6 0x38ec70a82dc887f0eec305440d845608dc5bc8b7b07fb028c66e43b39cba3dcc68a407d805601f41d982bd806a0af21d9c07d060e12945c18afd14e2008405083b306d602341f5839b1a160efa1d9cb8314e2028457e8021094a00ac1ba839f0086189c31686310ca619bc37483b3077e0fac1f980911bb22e221dfc02b083a437c2c38b7907fa2e221d9c4a515fa04cc5c384bd1ffa04dc58e413395fa051409d8141163a2cf45968109154901f62528b8315fa2df41d9807d023e0efc5389075014218b4337813307e22e1c25a8141167a2cb4084815482672e0c53890750c621ba4252838f0e4e437c1e583d316f204cc56943bf811a00ac888407d87662df42528b8300fa12d45c383f106b629c41d184691c560c4a1adc02b071e41d405083b90c622e04374901506b6107203ec3b316fa2e0c57e8b3d00fa29c483a86270ca603847488b1c80fb0e8c617840d163a0efc6f1840700f910365be8b8317020f3405284a515fa048c6a48ad319de041c552866b0daa33e21f3d02716390efe1d18d4a877341d466283e687672bf45be8b8508721eca1adc587115e2e220abc3af02ad00960128426864b100c8058e4f07962b4c04d841685f3161c5c4422586ea0e8453880a104490b8e1e583db0ab2105a100c095189208043168b870cde398a16ecb770d9e2de206cc123154a036433442bd87420142130cc49012a3592123c20f012108b60238a7081b31b1c329835b00120362112c3cb07b62e041f68d368403029400f8c490c5218b431a866f00b237dc04b83cb0ac907ae05282608313330c5384157a0ea18c437483e702ad05fe17f86c919221b043718eab16ca071c5bc80a70b1a0f020abcc2f170104ce01b81d0824338540e9411999e22c72085ccf1167903f6115840519c503ae5fe8c1d1305037604d8c9900b102c606d8b1c805f0fcc1f88b8916662e1a006c02b079601cc0f6802f038e386c0068b6516ee0c8c19281770c2100be5bc81cd0b1a0efc1008f82801b071c70d8b6516ee00bc26d8177001902a65bc81cd0b1a0efc20c821504221b845bd8b770cbe05f41008d0d188102661e98aac80fb00ac06f800f00a20e8c5bf8b8307de02941ba8017002a01045be8b2d15fa02ec0848121170e12ac0758ad300fa322c5bd407d85723a8c63d8b7916ee08940ff90871f7207aa020c3a5006a3d540e38fa4805701f457e8b8300562e1c0208b3d09560fc430e8093004e043c0758b7d01323e4402c409981322e0c04483cb079e39345c0404180562e1c0208089010a021c6c980b315a62de457e80a90cc202c40f681f102162ddc596812d031207ac08680bb1a1902c60548637010a021c0448d9315a602bc538801f01322e0c0498d7d19a2016c5be8b8107963932054c085010e02246c98ad3015e155c5384099805601042da846f08fa02640838b8300562e1c1f88041010a031c3fd80fd16f60abc0998b7701622b4c05480ad015629c45bc8b3d208612ac171866f1ff102c60208099020e031c04280fd055e1fec5bd821b00562e1c09980b114e202bc06e40b1970600ac5c383f10c3a007c86e40998082187404c8ad301622cf40578a710232055c58e822d207605fc596422d8d3619820bfc0b316f202bc538861d021632b20abc0c301b504660158b87025a1812058cb8300562e1c1f880410956049c0588b7b19422c7424487010cae04567488afc81d70f4c7c88d28816300ac5c38127170612ac04c8ad3012605540158b87024e2e0c25583f10c3a024c334867102e21ba424584170bf20f3c5c48b810a62086c3874099970600ac5c383f10082024c05680ab16f22cf404c8ca116f60b8c10a8fd50cd21d1434e4099970600ac5c380ab167a12ac0548093163a2a94336862b01d500ae020861d1706024c1d98b3d09f202645be80b114e20ee401286270c5218b432e86350cde00ac59681151a523a740aa8ad3094a02b461d8b7908de0b8c0748b7b017e08b208ac11500f900ae04c8b7d0c3a0ecc0588a710772189c35e802b00822e0c04280c701fe3a5415e41158766037621f8b3c81630ecc59e80a915a610fc04c8b7d170602a456983d301622de4015804107662cf427c861d1a5218cc31e865d0dd2337c5c480dd19421fec16e8b1d1cf62cb206ec0b116f200ac1d98b3d16f60be4171880280570ecc01580dd0152046206ec02b165a041c04c8b7d00820ecc59e84f90c3a2e0c0498a71077200946b386270c5a3a74569865d0cde02b40aa8b79094a0b8c61d8b7b08de328407480bf163900ae083809916fa2e0c0158a711ace01f2015c10701322df402083b3167a13e430e8b83012602c40548b7915a600ac1e98d29021618e431d863d0cde1a5c3748cdf1712160c5bd82e3042a055c123840d1905026602083b3167a13e45c18093013229c405880a916f22b4c06e8b851d862dfc1f7843f02fe2bf408a80270216015c3198fdf0e1e2dec10b8aa7171105fe1d98b3d013229c40548ad301ba2e1421f83a50c3a1d6206ec09914e202a456983b3167a10fc04c8a7101ba2e0c1d98b3d008213e45aa866b0c6a12b404c8a7101522b4c0588b790126351c02c817f079e0c245c044f9824a048c5bd822d99422c7206ec0a915a6009c57e409987662cf45c1803f09f22c740918099170a12b4075862d0cde3b3c21f88bb15a5) (q (ReplayFast.packedGroup 6 0x4440898b3d024e01ec05281550cda19c432b86e91ffa2c7409e80c102ae2df41ed82dd0e46026401580f70121055e05284a7024e055433886e90cd20ec4015838b0e46026412381fc822303ac05a8ad307622e0c03f8b8515fa360c1ed8b7d089210e43ad40eb816a2b4c1d88b8300fe2e1425383f115fa041c6c183cb07b62df40168439071603ac20b86e30d861bd4196805f08b103ae5c18b85016a2b4c08383b100fe360c1ed8b7d07162bf401683cb0cf2129c1f880e3014a029c59e8b7901d607fc62e8b1d16ee2d940bb8577084a044203fca71014201fa07bc20f00623f6400d81ed03be05cc0f18b7703b63edc206407b89522bf417e8309061e2df45bf843906f201ea05acafd016a035459e40b595fa02d4065cb2d021a002205ac3b101ee02d45c3847914e22e140658b7f070e100c04a8b830012041c7f98c2502ae2c72065c3b101ee02d45c3813b00561e042018a71061e074459684790012041c5ff80ff0202003c06381e70596032a0e8c30f15fa043427b857881ef03dc2c18b7d0802014c57e8b8300120f4c083810d165a03ac58e81d1170e0b2457b41d181360fc424440f7970a2dfc5c1837f16fe2e1457e8b830012026c083810d165a03ac58e81571b2e2e1c25380f682af2bf450584a501ee2e1c23c8e95002e33ec80540f781720fbc09883bb1b4e1b7c378841d0a32115a075cff3096e307a06ecafd01ab043c00440b594e2025403fcb8517022bf4538802117060e6425383f10086290c31386c7013201fc5be8e5d02ae2dfa04ccb81080a0be203fcb851706129c538839907e22bf401080430c621ba420b83cb0c4e194c7fe8b1d0056393423786dd00fe02441078745165a030404c834f1ec6401475c409994e22e145c1839915fa008402186270ca63ff458e807f0c621ba425383f1077e0eb203fcafd026e04f405a8b3c80132bf404c800917062bf40138201170a0afc18482dd00fe29c41308c49079618a463880d7086a03540e8803b075a0d4206acafd004e2e0c0048201170a0afc16e807f14e231243148c7101aa09f406b84350c4e197465681ed04c20f2c1848401093e074480784dd03a615042378afd00563f44048811f1ade392c07b8b2c80ff002415f858300fd025e1848e8b093d01fe5c1800904022e1415f82dd15fa009c06e83cb012e035c32586510cba1bdc03f8b87094e115203fc30915fa17ac81a8b2d08de33247258b3d025601fc5bd40979706094410082bf00120c2406e83cb086a03ac2478afd170a10dc04b858d16f2071c75c409797062dfc1f7800904022e1415f82dd0612026c57e80270056282420e80970dc61b8459e8c910c9e325c1af8e9b01aa2efc27584f30016101429882430b422ddc5bd826b04360772075c435170a129420980ea81bb2e0c5bf83ef04022e1415f82dd01362bf4013802b00b2037431b863d19221ba420b8d55094e2cf45c3835f0f0216345df822b16f10b761bf84f716fd0afe1008b851706026c57e802717020f3c02c86370c9e035c1cb800915fa009c5c18b8517020f3c15f8a71006a10d40298d8d16fe0c1c1d083551a4e0d4215fc39904c108065c1809b15fa009c27c8a7104022e0465d8df6840313e4538844b00122e0c04d8afd004e014c2ab8b7f14fe14bc13086270c5218c4329865d18e21ba406b8201167a0afc16e8b871d1a046216ec09b00a6155c5bf852f0c621ba41f78309096a0c9438e82dc857f2cf42ab8b7f089600ac2098559170e424c2018ced0276139c2888e2d057d08065c18afd00120c6c25e8201170e129438e8f2119922cb227cc56300132e0c5be838d17062df46b38a7115fa13e45c28009086a163c5bf83a300fa11922c7cd290c6e16166488cd48acb2bf404cc0b90176184a004cd290c6e193c04d80270132002406b44f99a5218dc327809b08723454004809884a32e0c04d8afd004e13e45c2825116fa0e2c21c8d29013218dc004861484a313e45c2858517062bf4013825117020f3c1f6839701b909462b2830709f22e142c28b8315fa009c27b8251170e129c1f880dd14860f2c538849f006a0e8474542518aca13dc27c8b851706094459e84ad040229c42c1c3a1185d09462b284f7060e00ac3c0857914e20e841288dc88af32bf40138c4904c20f2c24f85eb05bb11bc16e8b2c8acb13e45c285851706026c57e802700a62dfc1bf83ef01ba0f2c1e78b810612025c59e85650bd637ec81a8b2d088a11bc2bc8a7105ba14ba2bcc3090a8e123a2b2cb8316fe0fbc5c2837f0b0a2e1c253841d0dbe0eec08c409787de2bf4013837f01ba0f3c5c083cb013612b468286e50cde055404b8127165a17ac5c344f989f216145c1809b15fa009c029856516fe0e8c6178b81079e0fb402c863d0dd2106c2bc86fd1d862cf42558b868af30e8c61783e30f5115962c28b8315fa009c1f7856516fa0f4c1bb80dc8acb13e42b1c02b008113e62c28b8301362bf40138a711ace2df427c8c4904c2189c31883cb079e19743748b810aae2dfc1f7841d094a15645c3871d206a2cb42378cc905ba2cf22acc7230776046459e4557873e30ba27ccb83073629c225ecafd021e12ac100448995fa00ac05c81310cfe3a3c10786551dbe18d47438b3c85bb2bf408680bb0c4e18a432e863501d22bf4086802b025a04ac5c38b7b0806) (ReplayFast.packedGroup 6 0xe44003c007171200dc5bd812500162e145c38afd005600945388021013a109c03c862d043619bc7628133095a2e0a012cafd170e001c5c4802b006e2dec012803104363b140a08b2d021202ec0a28b1d024a002c5c28b83095a29cc06c8b7d00e22dfa018cb87000e2e24205803716f604940058b8515fa00ac323869701ba2b4c018807b020e04240378b2d03da0504048822b19e62de203dc1250e1e19a45aa8b82800f001c06e8ad2801b0e145bf400780162e1c003800d170501e66358426800f001c5be803716f6088c0058b851706049401580a5095a2c9c63c86e900eb041c1718d8e80e30e84699400780162e141c8800b170a00dc5bd8007004b02945c1400780122e040928223004a29c41808afd087200b464986411b2a193c3618c970cd20c9c1e583d115a600c46c18fd9020e07b41fe8d1516f2001c70d82db16ed00961c9809d18d60092020c0bb165900de0058b85170e00245c08afd00562e0c06e80a5095a2b4c6ab8b89008229c401083b90732109c5218b7d0c4e18c42c580390d0a1ba45bc82e300e6386c01b81ed16ee2d940bb82da8083002c5c28b8300562e1c6ab8b89001a0294256804116fe00245c083030b0e37a464886e31a0901060158d571712051c0048b81080e0244107822916f2300c2c586e70d5a1c145be8561060e0e846a6400d970a0dd41c5837f16fa34cc5bf400b801a2e1c0058b7f00820dec5be4041970e00ac006800b16fe01048158a70801b2e1c3ce800d06ea00245c0800b16fe0c0c1fa8afd00560e945c18a71014a008402181890c4e1984363835d177e355c5bd81251fbe43bc5bb8ec5028205145968b1d02121a3435a9032801b002c5be837516fe00341d4402f805616342c38b7918522e22006c00917022e0c1e68afd005a0fd473e800d16ca136c36b400d80122e0440081c716f1002e0048b811d862df41808b8307da0f3400583a314e241d431386bd0769002e761840706d60c44005844700f9002e69f8e2b08d5002657e800d167a002406a8ad2801301e40068b3d00122df457e802b17060294005808d07d61004201840516fe2e1c03a8b8906ee049c2558155020e04246c18071165a29c400790751b0e07ac07f86270e4611bc0b885550915002e03d8b83001a2cf40058afd005e01fc5bf849f185e2bdc23783a3165a34e4538407f941601fc5388fb31fb101fe5c1800916fa13fc83a407b801a2cf45c180a500122df457e802b170e0fc409384ab00ea05540ac810702120b846c18071165a29c4009838f20ea0f24313846f02e2122c2fb807b087e2dfa03dcb8300122df46df807d06b604fc07c825f16f501d60048b7d001619b4315907514e201d40d78b7e80eb00245be85850cd900be0048b7d06ea0ddc6178b7e801b00245be802b1706003453880a120ea189c03a8b7f080200bc04887811dbe04e45c38b2d16f60fc43a28223043614c45c4402f9706003403a8b7f080233c458e800916fa29c483a862b01162e0c53880a1005604845bd812f03a600bc66c90ef16ed01d608c83ef001601d40048b7d001a29c483a86270ca618ac050802b1d1a2e1c25a871d0f022cb41078129192501d657e80b7017202c2006c07515a600245be800b005600c4028837507462dfc17f83ef001a05fc2b2835d177e1014121807b16f6194c03f8b79014e163410a900303da391433c8b2d020e04ac054407f805603f45998b1d1d1a2e1a03dc2ff15fa00b435f86df1d560ca45b28513038e0f040538b78801b002c015807515a600c402883a316fe0fbc0048b7d05fe0dd457e83cb14da2cb405d800d025a04a41f38b8680eb2bf4065800b1b022c740c18b8702622bf405c800916fa00b40158b83013601d41f88b7f080230bc76f83750746083c635822c80eb0ddc1f78e8d0cb61b446a9400980162bf403a8ad30aae2dfc5c180090136043c0868b3d165a1bf45388a7f0932189c6c08b1d0776060c5c3407580560f6c04c400b816a2b4c03f803100f6002c5be83db0742025a005c0eb020e002c5968075170e04b457e80bb170a345432586531ffa2c745c18a73021503ae05a8ad300fe00c403a8b8700162cb45c28afd005601c41ed8b8316fa0e2c253843908aa129c1f8838b006200ac03883cb15fa02ec37986f10dea31c432986e31a2a3ff420b8109163a029c59e8c2d16f101ee05a8ad300fe00c45c28afd00562dfc075807107960f6c5c1807b16f903ae03a8b87170a2dfc1608afd00162cb405d80b515a6041c1d98b7d07b62e0c25386ff08de35645df850b0f8d01fe03a8b87076201fc5c1407580ea02d4569807987ba121a03ac40315fa002c59680bb016a2b4c5c2802b01d62df407b807500e63f64083801314e2345432683c90c9601e42378d2c81ef282c7d940eb816a2b4c015809994163ecc712407b9fe21afc3638ffa801702d45698b8500562e0c03d8b87080611e40a080911c9e083c5be838b0016041c74a8101001e031c038806f1b460f2c0f68d5704522e245bc83f30d71002e5c18b85016a2b4c03d8b87080611e47278b7d07162bf421c802d028200ac0488099163a02e468a864b0ca21a1436386c51ff62dfc24f83cb064e002c0758c8702262cf42568f5081d7083c15081e703ba2dda04cc07b170e0304659407b970602d45698b8507622bf4253807f01d6))) (q (ReplayFast.packedGroup 6 0x12ca088c34312ae257a086c49507563f72085c22b063d04061b9901881ff1d543b4814f0edd03f620985bf1b8e304c310823481f308440bb8df881ef170452a872f0be208e40c786b11a56081a058c4c701610306626874d0d6e1d0435382c31e5e0b9c12080c081d70c6c399401f803e0982074c12507f9026e04d8df681bb0c2c2d440338ba200ca06cc51504dd035e282815a81ab125412640cb8b8a3e6a060c2691dda3b34689894507fe02de0938a58816b095441781a3200d00be2ed85411ad200ba058c5db1b121392052c1f905220f52005c00b09223bfa005c00b1619026604c880d104d026628b851b1051002e04c8cc700160294248860f0c1a16b4808813509cd029600584910c1a16b48088de30c1e11ec29890151dae007405880a50132024c0b180af053e177c1ba8ebf01522c2c57f8b0314b62bbc5878b0907e20844098864281531d9402f8666801702c405284910016021c0b184b7015e02a479984611ffe1e7414d826c805700746d8400b82720264248800b048608dc20280b705ad002e09c82b90162029405a823305a6124404c8f0f003a0a7c0e984911e1e007404c829f1e3616b480880e308f640540e6800b031e25fc015818705d502d62488f1b0b5a404404c80b50121029604c80b3014a381c09c8e1501823c6c6cd8168818304e404c8491080a02de7638168814b02cc248860d0c1e16b4115847b080a0292058c0990922151c05880b31f6a099c16740b181321244058847f08f616b43068ddf1a7902c624880b10132183c78d85ad2022377c30b40b5811e357407a8bb681631244202857d1b520a6c264852b014a12dc05780a91e66118436d40a9803a02646d840a589223b7c1218ce7202102662488099161a057c62f8167012215f4307409f8a32147448c4099961a02342488b6902ca0f1430f409789ce244a03fce230e1501f622f87cb00fa2c443e4407d8a3e39243e2407b88c2375203cc3890f3901d67e684e2806f0b643ce8221006d01c6178847280df1d940004043871a2972020ce57023900de1978bd307122a1a018c5410b22310a017c4c709c2364460840198032004c0d5402b914209ea012c09f061900367b58eb8801700342788ff48013021c115907c800f001c59e8025079600ac5be800b00622e0c0048b81079e2b4c54a830700720034538837515fa008405080430c5231c40838a6d165a02ec06b84351fae0d5a012c00d14e200c41ba8afd00422e0c05080430c621ba40048b8107da00945c28007167a105c20c84a7170e04ec017402b80620dd457e800d14e200840a68afd004a2e1421c800d14e200245c08301006200841ba865916ca001c59e802b0d8231c419383cb07a22b4c78081070226010468a402580620034538800b00122e041cf8b8316fa41d4012862680632e0c0068a71005b0e6c3ce400d801600ac15e800d170a2e0c0048b8115fa2df4016830107160f3421c83270d7e009635e8cf8801b2e0c0058007167a00241d186fd1cae2df456e83e30285002e0038b3d19e2002c0048b8116fe0c0c1fa800d21561952006c00917022dfc58e800b001a0c0c1fa836115fa02e40158e8d20ee2e1c5bd8d57177d00360048b8106060fd485586c880172c745c183cb15fa02e40048b8116fe0c0c0038b3d00560f3c1e68ad316fa00e454a8e2514da041c5968129001602840538a7116f21bf40ff8203170a2ddc5b28c3502ee3482005c12915fa02e45bf8007167a00245c0800b0caa195c32f848d01d2083c2388b870276364c2058b89042e08745bc81ff16ed002e0948e8f15f9001e0158007024e2e0c06e80a509562b4c0068b7d004a0f2c6c7810702aa19b403880dd15a600345be802b004a0f2c01c807300160c1c1a98fe31f4d00960038b83095602940048b8107ee049c57e80251926190463c8657192e041c0848b2d00e200345be83070062045458e403180560374569800d16fa00e403781ed01823bbc6bf801b03c20a84156817303b22dda012c00d16fa002c0128b1d006e01c43a58b89042e00c45bc4071801603745698b7f00e2395c53f407180122e041818c911d362e0a01bc0dd15a600345be8039000e2e0c25580a5024e120c0048b8115fa00ac33686e302aa05646118107021208f40378b2d16f207fc10180c11dde10c4730847a804b0374569800d16fa001c5c184ab014a049c504802516f2045432b866d02aa05640838ea10436304a018c0dd15a600345be8039141608745bb8e891c35009657e80b9000e2e0c25580a500122e041fb847708361b8c32b8e8c801b03745698007170612ac0048b8107ee049c1e683b914e20e3418d80a5082e1b943378155020e33ba005c007170612ac052800917020fdc57e8375004a2dfc0058b7d005a0c041e683b9082e29c437183a30d863fbc5c2400b804a2dfc1ba80dd15a6001c5c184ab024e2bf401583a114e2002c112800c804b0dd406e8ad3000e2e0c25580a5024e00245c0802b060600c45be8025170a3a6c3668c910cde1b8c03a8b54806300245c08303000e2e0c25580a507ee0f3420b86e319223a6a012c37501ba2b4c0038b8309560294093802b074a062433686e300ea0552006c1071b1d002e0108427190a3b3a003c0091702001c1f68b82800f002c5c2800706ea2e1c0128b7d1a660032012c00b170a) (q (ReplayFast.packedGroup 6 0x170c4b5806b08e901d62e285c30b8e17cc2e48074801316942d1808f001101d6054812c80d30e6c51d4067989a17c43a680b680c716f42f886a1189a1d3435285d3098230cc7768bdf058636ec6288f2f017a15742ad8e928067170431280c0806332a452f4011802200cc031803100ce417c0344067806600c4008805f00c6019c16f809680cf00740b380330022018c018905f00be019c442889310fa227414b40678bc2019a034c05f132a14644c940679d061bbc08840339d72063c39e817f006607a400880cf0992252c1fc819d019900ce2f080310a72132406785410b8a018c01986171a7a15ec03a84e1062e0c6c7ab85d10b6e241c2108db502a611342f1872d0dd610ec0d140339d72063c00e80630a72019c01885e1089a293c06a85190065019e2e8801103ca17840188541099216ec75c818f09c20cf418d8d9d0ed605dc052849680c7033c16685751b6e018c6178b1280c713bc2a0857502ce143c7788dc302fa15ac1a280cb06650046018806b02d2004475c402b84ee0ada008c02b0022060c030801d1282298c0d58067002e018a033c183002225040188a6302ce3ee416a8f5280c70cdc034402b802200c482f8183019e0074390818f12820b342e284c90a8206a4031802b002e132c03383072116027c069852501a9019e62182cc8057033c018818300c21c840088941059a171426481a900c63c242a082a102ce17847dc8d6f1eae0b542db80c5062a0ba433984e700ce3f64056802a80cf11cc233870301cd018e0cd8f57120d0046031801103523ae2008c011030603bc07a803120be16ec06780670f3a313439680d91dfe12741b3905081b301ac2e8817b0bc5004603180130022060c07780f101ea00c482f806102ce17840758c31021a00d419f825d025e052c0f382d301b1052e009833f04ba00d460d847303a904be0b3857d0aea306c610410d81d603bc0b3810d1f19036606c8dec81d7150c10c40d98b66379a031c18301e2417c2dd801d0d12018c0c780d9029615d467d85c5025d0366031818301e203d406780d91ade310c2e28747055e118a04fc03120be1f0448c85191886027c075891c81b300c4035905f0306018400e846d035609dc0ac809680c7060c07a803100d6417c75c806300ce1e7412780978ba205ec6ce406780d614944c5899512b22434399406382ce417c0c180611d7203c434480ef0bc2052c2be857509ce018c13881c5009e00aa030c1e50a8a01841058ba504ae068404b406180c2019c04bc0d901e203bc04b4183806201ac0c181698ba205a20c1ceb90e7a063c0bfc031003a0c64397832a82f717840bd899d0a3226520bdc5e1089e0442086c113203200f206aca4f1125034e22887b4806300c4069803101aa147c00e88831125035674f87c4806300c406785730016059c2b489270a7e0434304837d092a377c25181631ed2165a018c05f0f8a33d406a84d902f600742a3889309921504066818f0b76310c28c8031063620cc43f80a50fed05ee02f80cd031e00740b385bb106221bc3fa887d03f608e411f8af11125035606780d3124e15a406a860881a73ed40b385e10322094a067c0d3019e00742ee817b0a8e224c28c800c82f7034c06785dd003a417c45040d382fe033e0c1817b001600742ec88890bba172c3e0800d084630cc1348f590e76130c26284ed01a6033c3518294830717644a9818902f6060c2a3800b003a176444485dd02ce06bc75c818f1886118c0eb87410c36099434381f70a323c0c44941af8306151c2d585dd03470cf404fc90f013e14944ae4189830616ac82741838bba176482f811082f7060c0bd801d0bb222246cf41838bb21f2a0bfc5d90b9905ee2ec870282ef05ec49c41738a6e06da07bc0f71b6d05c6765800082cf059c2a08ed902cd05a63e88d9c82cf0f0c3e2415f8e1a17fa0adc00d04622e3a019c88d0b9e367422988871c9221da006c01d11220034691800d12fe00cc65390671f6502de7768ecd07fe0b0c13486bb0d42188c17282e71e06251405180b6801b00344bb801d11223cec426400d803a003444840cb864209e406540b1838602c2092cc550b3e10f2041c125042a03a4337808282b3416c2f984d282af01b42af413f827e050476b41558ae60436681810d19c1054e2648c43067a39320a7c1f103ea2d9a0a6c14d03e607d450b414d93f207c44fd4123872a1e7205cc12301723a4433f86550cae18d433680570476054a0a1c143173a16345e341438b0e16245cd413d80d6017c2528cb68273145c3ce4127824e1e7207dc3df023903de80a8bbe81b336e40f28279056a0b5404b406b87861e3403580fb01b22c4428f884e81b301ac2e3851f1b0a1f22035c06b01f6145428f80f702f621042a28935126e00742b7892110f624ec06c88be81ef147c28a813901f604f44608951108614fc15d801d01ee220209ec1390bc216ec191813d0be21674358844f135a2fdc6a8896e827b0c8c18c859c827304e419185e1027a167422789ad124225ba09ec0fb0ed6167209cc0fb129e2544490884281f7007479d851f0a2a224c554889080d3150c1f083e900d203ea099cb97168a2c045978a7516322e52097c5f10d423c0c450412d93c217d2094cc2f07c5049e4948fa70669048639b836a823338541de411580a200d4223407f80fe) (ReplayFast.packedGroup 6 0xb84176805703da016c506821504921a4c315804500bb00844ed405b8b8a172410982490d2618ac6bc8045004227644f182c5051e036c4ea4057801241fc12586930c56011401089db13c60a3c67889d480ab170c239803b8012000c0e940238076171c2dc8023089642140088d988047008c01283af0f3900ee00f858d137d008e4df801f0b1a007c011803b00aa26bc02b80031362084c4df80a7004a17142e382450d221a6431a86e900b6066402e83cb079e339480289bc80bb00242f98055004a26fc00f80a7004626bc01d8057000626c410982450d2218d434c86e900b608248018cdf07da270c29889bc80b7170c2e488930b8a171c807884710ba0f2c02e86ef083d015e2e281ed03e211b44d9405580aa26fc83d89bd07da008c00f80031362084c05380250b8a171c2c69003048a0f2c34990b119220c1c4dd84f5205d015683d8023007617142f985c903da06b2012c0030012073c1ba85c50b8e009402a89b9137e3c8c18383811375015605980258736009405b8a3a804b0e6c1ba80d50b8a171c00180090e4a32e2011c00300e900162e385c5069e17cc002401f8012288c4da839b0012288c4da8003140e41fc2e285c30b8e17244ef8025015200244e680230c5218d431585c50b8e041c08d8df11ace007c04d81ed143a0f2c51083090c8a3f0c8588a27029a0fc470e8ddd143500960048a23136a000c503907f0012277c2e285c30b8e1724054800913be008c31386530c5600944f58d011d2227bc08989f2804b378c083800913be19744f78117017602ac09b8c8b1436087c095825b05462c545138a171d8a28a2011c0090046011401089de8047002483a8a1d0b8a171c2f9837507060d3c50f8005a0ca2f92001c0a50006002400281bb1431000e0018009000a26d4511839b09d227ec66b862f03aa1c540734003801200144da8a2307361e7405084e90b86171c2f985871452140c50f83a9075a0fbc22580250376000c4fd8cd70046189c3148ac70d8e18d433a8a210e3641ec18289cd041a14c404f8197032a016c02b851f06b20152012c0091432001627480c5000a16242c68a490a0628c451f83890f3a0ea4004907f0be606ec06980231af22b1c3148a450c6a41ec4e9820d19a619f41e581070049001606284e901960dd4035821700be06ec073800920fe13a438887170d8e18c40228d79000a034c502871b0a0627fa02fc06b042e13a406280cb06ea06d4518805f146e1c4438b85030d8e18c451790e5000a1c6a035c4e9018a032c1ba81b3036a1724449800920fe171406680d3012e075402f87130e2e1a4c318824521ca31240f6802102e1017e1ba84e90b46170c2e385f30a4e14a4008805f00d635a40838da9094a36ac4fa8fa309061a546eb87e8812f0dd4004907f0b86025c073c5290a4e03662e48592812f1c4c34980970491034e50081bb146103360118fe71cde18bc0c98900819717142e3879d016e0e241cd8a3f147632e4281834f20ca00ec52483cb13a6280410b88bc818b26fc2c687c8817b16942e385f3002206c45f94025819a17142d185c30b8e172401281f50502216429989dc813f00240a689cd139207bc4e540758012073a029c9e709ea276a004c0090b86171c062809f0f3a01d402984091a3603644dc409f80a6002403a8f4500263b0203ac0cb018a00242e285a50b46170c28681c504b2027c4dd8a3f038e02f403a409f801203143ce8381013e26fa065c0c50195014e0628053019707040df89b680a7032c00485c50b8617cc02981a50389014e065805300121e742e285c3038a283c12c897f0a46214a065cf1f0be616940048c2f0a69031606580090be630bc06980c517c9034e2e285c700120d3c06940cb8b8e00243ce85c3073a0e242348a4080a700243ce85c50b4a168c2e385c903da014c00c81c71e4606e47a3836f019503661c884691381034e004879d0b86171c55e8469072a28f2065c0cb1cf226ea065c37b071226e2029c0d300a6027e0e58a3080a7034c029809f00121e7406589bf01ab0e2451f40d380a6027c0f680090f3a02f485480cb80121e742e185c720ca069a05ec0090be63f6405e8c2f018b41941f040bd839628bc00480ad87021e7204fc0090f3a17142e385f313a6027c4e7834f17ca0f944e8830907060d5401a89ae813f0024034c38d0f39014e02980090f3a17142e385f3013e01d45f2834f015a02dc03489b8816f0e54059c38d137d02b62e285c7001217cc029809f00ea2f941a7879d0b86072c5168391071a11a452340758f3a17142e385f3147e0e341cd8a3900ea26ea04fc0090f3a0e2402980090f3a17142e385f306f60e0451d89bf00eb0d3c102834b006a0a12004c0750011025e170847280eb170c3e580718b9217142c987c4801301c42e183750b8a27d4004811f00ea26dc04e87cb197e18b4337813d0f8901d62d285a30382001c03a8a2f09ea143400640758b86171c1d18fa31465002600485c50b86094c1318282801301c42e189f506ea171c00489b7013a1f2c024862d01c2174403a866f13da041c55286d91b39002600485a50b4607047c990f280e301c404b809e814b17142e18252812f168c2d3808d027604d408c8a3508fa01d40ae8096813f16942f98fd10b8602cc2e285a3012212e46b4825280e3170c03840978b8a)))) (q (q (ReplayFast.packedGroup 6 0x1e7207ec3850f3903ee1bd879c81eb10543ce40f388de10ca075c47d0f81039e23f87c081bb12043e040db878e1f0206cc0f50f81035e000810081ab00040b7409b801e026a069c4d70205033606680d315aa07bc56c40d3829e0a2a067c44708c9016e02d81b6819b2d9c56781f116d50316207879c808b01143e540bd808a1d92052c0451129028e07987c0812f10a43e040459d3e01143e240838146020a048cdbf0f8101de23d87c080af3abc3e04045804641a2005cdd50f3a059402280410015012e6338cec808731342f8872f0d6e1ac473840319cce1f0200cc23f01f9002e25d845d06ea000453c8a6f003a17946178d31080e0c440218775014a0284005877f003201dc161829d0ead00660a387fb1a3d002e7d58fad022d000672084610f3a002c0188a6f0016310c0048e4108c20004018804b1a7e124c698801d185e006405e850080970004018800b1c8211843ce8a6f1a7e38b40df90548063000424984950062042c8794031806239042308e2d000234fc0e1905480633904230879d0016395c71681c9006200243b6403180620e340628381019900c6018837b17422dcc0fa8aea80632bb45d181f516e9002e72084610016117429d834e801700240058087006215c402b80311c8211843ce80090a860fa41f08679135500c60058e4108c2000425a84930f3a00c40208a6f1a7e160405d40319c82000425a80fb00a5002e7208001096a124c24a8091001600c407d8d188063150c62d400b9c82007422e800b08c2000424a8493012217640aa85430f3a012c01889ab07c100c676180310cce14843bd404b9cae012c0cf83e88017390400084610f3a11742a3854d00163b0c7168549012e072475c4097803a00c43bd851b0ec1002e2a68e41000211843ce80091dee370c33c8d3f14dd00060008c43000238b472085d90a8e183400484bb164a1bf42eb81cf09be014a000ce411fca1764306845d08c238b400085731c7e3ffc0aa834f0a9636ac06940018bb21834720846108ba002400580cf09762c9437e8097209a000204bc725039e037404b40cf9e1e035425d8163019d035672085d908c2035482682c681ab38b42ec860d0a96034e64f84ba819f0dcc27340cd96e207d457440cb94ca11c4546409981321e72062c381173d02f62ec80bb00e20aa40e78c071895010e57a804314c102ee2ec801d014102de230879d002634c453740b38a421e72000c00102e502a60008f80814f000455c40a580020a9a050c00108b5027e00089a681370004709409780020602040c0011c4101d600080d680e30004550406f80020eda035c0010d65018e000901c80bf000476d405d80023ab202dc0010309015e00083d880ab00042db4053800217d2028c0011e620602022c0010bea059407d403b8a82133445940058b820012012c51b0f39008e0008dca803f000467d401188221e72004c0011f65001603180668007033c55940018006001400080090b86171c2f985970046112c38184b71636013c00885c5074e101c048801f04a50046001800500020e8478f80090be616543e487c7141e070c0a14005800a000400185a50b4600440e18508800b1e740118005070a28ba002c79d004600141c88a2c8047000400485f30b2a000400185c50b4a168c2e18023004a28cc0e1850904a50096000800307463c7c05240238b86171c2348001000617142d285a30b86071428481c31465007e00085a50b463f82008c001001217cc2cb85c50b860712000c003002207240008003003e00242f9859b074a0e8c00885c50b4a168c2e18022803f007c00880090b8a16942d185c30be6166c012850d04a500960e18002803f0094000801f00060e8401d8051001217cc2cd85c30b8e10e4022896113f616345004051801217cc2cd801f143a28ec2c69084808b17142e185c70872136c4ad403b801217cc2cd85c50b8628945018a47147a163426d89a0804b170c00f85c5004a279421789d8804b000c00881c30002007c2d285a30b860e84286805312fd0006012879d003e004400180090b8a170c2e385f30b92072472b8041041a1d9403789d913be07d40e1800105a21e7a012c01f0022000c2e285c30b8e172405781c900a2395c01a80010eca186409a856d115e0712000c5f3001208342e285c313b2277c4f2800109b607d442a40239f3a094a00fc0710023170c2e3801108ce28cc2e185c70e05004600185c50b8e28c4008879d071a0e045169071145d00461ba8009143228c40538011094a000c2e285c30b1a007c1d183a5145e28b41f7836d083a001c37181bd192227f427d84db09d202f44d0401f80122864518858d0022000c2e185f3097e2c6c51984b7015e3b146ab82f314560ac446d88af0fa5000e00180118012228a001c03b0006008c00f8025008a16342e285c30b8e17244fb858901521f2c083801101b23e8c6578c050fbd0116001801f0b1a27a2012c0450076170c2e389e9004a119c3818a46808b000c2c6801e804b17142e185c70b9211cc0b280a88007002400181d300aa0024011907f004a007c00180570426342417082490d2618ac0228021197e275a02bc00920fe284468489f100120b8417b805d008a18bc31886970dd209245b6872301022854509841d1aae181c2528af880ab0024011907f004a007c001803b00aa) (q (ReplayFast.packedGroup 6 0x11205cc00311c502de00182d88163000c47a409b800605b204ac0030f11024600187948117000c3c74083800623e2036c45d008901663948984809f33dc0224047805207d433d8c9d0cea1a4c0cb80b30d01009e02281c9016100860018d5e800f011400180270bde38b409c8021009e001c7298ee302da3b7c67580eb0b6a3d740234007808e011400380270bde38b409c80d900b1011e02280031c5a04ba003c045000e009c2f78e2d02720372003c04500062d340238021004e17bc7168139003a1dd42af84a1175e047c0a0814516622c7c05f8221054203b432e828f0cd2001c13481c1173603a40848c54808f000c02280270bde38b409c806d175e0cec1108047166203643cb404780060114716806d175e2c2c04680e1163e0fac010810901060a3c5cd81c1000d00860228003004e17bc716813902a2117c00e87750042055c5d78221008e05b45a68b0b0ece0b0c3ab404795f2036404581168043011401385ef1c5a04e453e8bc500b2028c06f8b0b163e00840988299008d01660228003004e17bc0b683311699009e0138bc300b203f45de405980b202441898a7c812301640138bc302023e9c5dc4059808a17b4013c01d1616009c83180591772024401380fb02462ef453e8e572106025409480c2812b01146b684e480b302440138b0b0dfa29f401080450dfa29f40838e2d02aa333c183805915c23714089809a80b3000c04a8d5b1be218a40f6863500b20f2c1a78d4f0a8e089c0ea4091804e024408880b7097634fc5de8041028502de01380b71615024623280278006011422e812b020a009c04885df0272395c06b8b4d023a024e0018330804f01140958105177a11745858e2d028604e472b803521321bf47608ae101262be45a68b9b004e043c5e2805707f6378c05c8b1e8273054c0a64105808a30bc22e8d3f1ffe04145e2409b8136039a097c2d904422eba05ac0f5125d0276699814e8057000c015407b9f1e011203bc0030f19012e00e877480273a14022400b9a3630bc1b58013062230dc09780768007011414e807b02720034547804502ce012c00580030eba03442f485ab016a0cf43b682931c1e1ea2025c04b0f6501fe22180fb14a50126716804480070114633804500f602740248003003e05240b38dd5089601fc49d409d8092000c0b289748093000c0b287c3008a38ac03d80490006059400f81611baa112c2ea809d0906121406c80dd9eee03aa04ec149095e1d4438482b918023bac0458bc5082624d2045c08b0936036415985b501b901ee71887c8809301147158e3102ce00343e685c1189a1d343c18e170f91000e005811705f60954022816b01b2012c0018de300f6007c08382e11ca2126c0a98a8116a22c8c04e8049190a33fa0b5c2f505f608a40228e2d1949059e7188045003a224c75e800d003a144c74f888e82733af4022400b808a012c6ea800b08c9012e022829d009501d6022854700e9012e0228d23009504ae71580448097012c0958e31109d04ae022804b1baa117c75e80250ee1012e0258f17008a05bc02583471baa117c75e80e581ca1f6c09c87e081cb02cc144404b808a375422f816702de26440b98c390dfa012c633812b06c61d74022816f1baa1bf40b3899102d63af463088df0b5e0bbc36582b300ae1e0c0a980e5166d04ae0228ebd025505ce0228dd508be062c3ba85c102ce05bc18d89911ee21d743e487c307ae1ea20b7c04502de17a2097cc2f06d6032c00b812e82d3054c0b44167808a0a740b340db805a01a40568a8a819705c406581730246036c533417397d211c459a40cb805a01a4065417182d200b40348a9282cf01140b38c6102df16b4223416997da048c54f4167808a0a740228dd508be38ac60b909902b33e9c2ef4155828605520a9c1530f9905560168bbc82a712143e14151983a01120a7cc2f0215022e0458780829b126c5e2408b81161d22021c5c10085052e68e8f4318a103ce06480f2828f35d456f849a828701e40568a7c827b16cc2d7850908123aea099c0d901d504be09a8cc081b72a6c2388a9e81a72d845af8471165502f606c809704fe03647b2402b81b2025c06e802b04fe036c6fe409b81362f02052c0d901cd002e05e801d00163d6405240c381a60c7205ec07b1d7a0a74005807380e62c1c7d38b09015a2c2a039c0691615002e718800b003a030c05e8ebd0ec201cc012877a816f00748314073803a002c061807b0179002e0b284bb008a00247e9829d1baa01ec60b800b1cae01cc71280b681ff03fc5ad807914d503fe056802d14d1030e4c8804481372f142388b3080eb01d47a484c70bb60d1c19c834d06823f8c71a80551fc6176c6c48f57181606cc00d80c3018e3af40b68e2b0aa2070c0df809b06d630bc7a28d3307d635040a88b1701fe29440168ccd201231fc099821d174d03fe0b680ff10722d2c56087ec813705b409780cd0fd501d67f18f49098e176c02a809b06720d347ab8ebd0bb60ce41a0836b1b12394c72f80748137176c1a38339069a134400d809b018e3dba04dc4c70bb6026a066ca5100f2033209dca8900f22f5209bc79101662352097ca4d00f2294a096c01d000a1dd2095c29d1d4d046e04b8444822311a42588c60821b04ec6ba410b812e01da023c375008d01261ba804882070dfc3ce41018726) (ReplayFast.packedGroup 6 0x16200dc00b088a01b404d4015809a02bc008c1150017001c2d685b50212050c06f807d0016002404d809f021e03bc0a0854a8017006c04b85ad0286005424d80df00fa042400f8b1102d201140b88485001600444b8401b8b5a037c03e8e57023a006c2d680df00fa00f474c80171c5e16c4084800f09ca026200dc01b011a16b406f807d0212005404b81430b6a01c472b801d08421dd403f85c101c6054c607401b8b5a037c03e8e57023a38dc00a85b5020a001a00ac5ad01be01f408485b120be00dc00a8e57001e00f4272850d0076047471b801a807716d4003813f05aa0aca01bc5ad01be01f42da815500e601c200ac5ad01be01f40849020800f01dc003854f00961e0c021876c800f001c00a80372116001c03980ba806f0054003905f01c9008604980fe803701fc04c401580f6001a009c01517e200b454c4007816e004c25280070012055c0978ceb009a0dc43e680210036121402b8135028200da010c0090baa129409783710292046c242800d0ea22f54081815e803704ec5ea86fd01f62f42003c00700fa004c252801b0936046a00dc00700fa004c05b815716a5001e0138013094a001c24d8af9012e006c84c80ce8037009c0178007006e00740538d30800f009c01780b7000e16c42da84410856055c00d803d1e8e027c0104007809e00ec0ab801d004e00bc00980b700a6005c01e80070a16008401e80352132021c04480a91a0635da029c05301fd00ee013802f003a004c25280b7185e042c050808902ae033c84c803b02a62f7201dc4a502a600ea027c027005e007402780a706dd013e0138013016e111c02780ff02ae014e02984ab0275014e5e98079150d013e01780b7002e426401e8087011238bc6bb80c48027004c3e1404d80fa009a01fc06d097d009e22285ad01bd002e0058932800f009c003403d8386001a017c0dd000d005e0e58006801f0724003400b890a24ea004c02f0186002404d8143023e005c00380c3009e002404d811f029e12d40059021038634ea004c009001d0086010806901f62f4a010cbcf015a2f3200dc01b00d2048c543401b979e00b4541400f800e013c061800f023e12d400d816302ba050c26788af0172008428381c3036a30bc6d4853d014a0da406580f301010086267801d018622bc05c85071816029c6a2401b801e030c08f8143005e005e00f834e802b02b403c8a9e801f007c007804f025e1194004801702ca005405e4017800e003c02784651552133c097816f003a00bc06180170142141c6bb81c320421104811806e802f0524027844b005e05bc097800f1552119400b8009029a133c06180bd0036038c09a811302da05040288081088e364428385530bf60334428401b809e003c2328d73025e33ac01084cf05660ad42da852d04fe03f461b803e802f2aa44ba801701060b0c05980b0802f007444685c118a201da00ac16b1aea3bfa007c009003e013c03e812f003a00bc061801b001e0b14672801501ae04642a581cf09fa031a00ac017001e005400e802f009e01f4143812f089605240108ceb1f72028c01e81531c4d00f600e807d050e0584045401b809e00bc0a4805300360e7c29f801d00fa0a1c22584e92116018a00dc00700360134027802f02922aa403280d5051a02ac01e4065803a01f4143844b09d2018e033801d011d006e0298f650a7e013c09a814102ce038c03e801d005e112c06184e900360c6c1cf83572116018c04a80d8803700bc027807d003a0a1c22584e902920ea41b2801b036641540e78021031e0194060806780ce318a063c0c71ec902567908094805f001c017804e818322340b08187118902e606184cf02f1022e628808a812b02e43ba87730f7e03043dd408f811622343ea80330fad01ce2bf840702010126000814701d900fe6178d910196039a01dc02d1511001e03b812b001a01243e680730a8e00740038893007e154c01d80f6807f09a41618e6b1246159c2164007811e001c0398547007e00944b8408f80e6151c3e4808f0b821892047c01d00e6054403e85d30a8e224c4408555058609d2039c0730f8a04b403b400781ea001a039c0490f99019e1438067082617f404a80c10ee9019e4498985050e019c03b403f81920544036801d007e418c0a880e100e500fe01f813101920544070803f011e177c0708efa811f00fc0a8800702c6032407080db06e208bc0478fa5028a014a01fc15101c203241898e57023a058c0038069007d03260a8806d01c2044201fc03f02a2038405680c88263054403680e102220562041c2c3010503265da909914f500860988020818f03240638054818b055c0ad40b5854a031407a8810808b02d44ba4003800604da000c001008902ee05d8044827f04fc022416f80063b8a06bc00301ae0112017c02f008900de001803682db011400184d481ab011400180d482d70dcc022416780062aea0b2c00306410586001825e82af000c11041559ffe01120a7c0031ab905360018c1a828b000c4cd4143959201120a0c003203104e60018dfc8263000c7d4412f8006394a094c0031f75047e7868044821f000c7ae41099e920112083c0031ea504160018dce82033c3c02240fd9dce0112076ced7008903ae720804481d3179c02240e188c2011206fcc47008903762f280448187176c02240bf8bb2))) (q (q (ReplayFast.packedGroup 4 0x1c00d808d01d20034004800b01e2005c09e82ab007a01240a38447023a00e402f83690025006e00780c302860034003801b004203c4077801705560122010c009022d006e00481170016111c00780c301be03a400380f1002e16cc0a1800d09363644286803d0025005e00780c30012002c2238ae300b9003e004803f0036005c0108093003601340078e57004a0dc4004802916762d245ad8acd007a009a014c01b009a003c72b802506e2002400382a1015a2b2c59c8b471b5e00a40fa858d007a2cfc33b821302ea03e463e8c3d16862d642988b5c804f2d041098175008e436a012c04d0036002c04481148043006c0038021006a009403e8fbd001e00f40c640258036002402040218016111a00dc00700360134010802f004a027c6178fa706de383469f80cb055e2a72009c15300250096012804d0042152c00480ff005e002c003834d17263d340498139000d00960268b1101c900860268126803700840859015003601f41d6401b8042042c80a801a80430034010807d04e5008669f80148037003400ac0090041003601580068013002c003801b004e01b4004813301b204a2004c0070036009c036800b025e00bc6b980150012003408c805b039e01842a08050801b009c03e806d002a00240978371021a004c588800d004a) (ReplayFast.packedGroup 3 0x336c3b64007800603ac22587c50f66108c79287a88007003c0748003011a0484003800d001e030c0a180e90029001e0018085001e03a40084003801e030c0058003000e0d247cb8f57099e0152001c00f01d2030c0058007088e004c18380031b120d347ab806a8007003c06180df01d2002c22380131a36022484c800d1b1e02747618c2f1622050c00490231982005c00180d2802f003400780c3028603a400480b5005a2932009c00b088e2c4400780e90012006c8118017002603fa00dc00f0186050c03a4017801e030c005803500ba003c01e8eba8027003400780c3028603a4001400d8012045c00780c30286)) (q (ReplayFast.packedGroup 2 0x3a7c00087cd003a1dd4001803300ed000e000801d0eea1fa43ed800501210006075844b003a1dd40008009024a03443ae400180ee000c00380010f0600743b982bb02950006000803101b205ac0834007803e001a004c0030f65001e3e48077000e00043e140078006001c075844b017e1ecc3d480191e42) (ReplayFast.packedGroup 0 0x46))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23515 : (runProg 6 (evenMask 217) (s23515,get4 s23515 0) p23515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h52 h54 h61 h64 h74 h76 h84 h91 h94 h104 h107 h110 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4013 u12 12) u43 43) u76 76) u107 107)
  have u67 := (R (R (R (R Z4014 u12 12) u43 43) u76 76) u107 107)
  have u5 := (R (R (R (R Z4015 u12 12) u43 43) u76 76) u107 107)
  have u69 := (R (R (R (R Z4016 u12 12) u43 43) u76 76) u107 107)
  have u27 := (R (R (R (R (R Z4804 u12 12) u43 43) u76 76) u91 91) u107 107)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23515 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4978,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1108,(R Z6382 u104 104),Z1108,Z1108⟩,(R u71 Z2016 71),Z3254⟩,⟨⟨(R u7 Z316 7),(R (R Z5373 u43 43) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6845 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R (R Z2346 u110 110) u125 125),Z3505⟩,⟨⟨(R Z649 u69 69),Z5642,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u1 Z1666 1),(R (R Z7113 u74 74) u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2657,Z3753⟩,⟨⟨(R u65 Z847 65),(R (R Z5810 u43 43) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u52 Z1824 52),(R Z7591 u28 28),(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z2869,(R (R Z4813 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5031,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1148 7),Z6510,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2083,Z3335⟩,⟨⟨(R u7 Z341 7),Z5403,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1447,(R Z6884 u74 74),Z1447,Z1447⟩,(R Z2452 u107 107),Z3570⟩,⟨⟨(R u7 Z707 7),Z5693,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1726,(R Z7253 u28 28),Z1726,Z1726⟩,(R u52 Z2678 52),Z3829⟩,⟨⟨(R u84 Z902 84),Z5860,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1848,(R Z7707 u104 104),Z1848,Z1848⟩,(R (R u57 Z2948 57) u61 61),(R (R Z4843 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R (R Z5259 u43 43) u107 107),(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨Z1202,Z6638,Z1202,Z1202⟩,Z2164,Z3384⟩,⟨⟨(R u65 Z424 65),(R (R Z5542 u43 43) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u27 Z1558 27),Z6923,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u57 Z2509 57),Z3633⟩,⟨⟨(R u71 Z746 71),Z5741,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1752,(R Z7418 u104 104),Z1752,Z1752⟩,(R u126 (R u117 Z2803 117) 126),Z3876⟩,⟨⟨(R u84 Z1002 84),Z6014,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u117 Z1905 117),(R (R Z7754 u28 28) u104 104),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u62 (R u57 Z2972 57) 62),(R (R (R (R Z4868 u12 12) u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨Z287,Z5327,Z287,Z287⟩,⟨(R u84 Z1226 84),(R (R Z6743 u74 74) u104 104),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2285,Z3445⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),Z5597,(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨Z1606,(R (R Z6996 u28 28) u104 104),Z1606,Z1606⟩,(R Z2607 u116 116),Z3690⟩,⟨⟨Z798,Z5786,Z798,Z798⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z7480 u104 104),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,(R Z2848 u53 53),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z1054,(R (R Z6130 u28 28) u74 74),Z1054,Z1054⟩,⟨(R (R Z1971 u104 104) u110 110),Z7791,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,Z3071,(R (R Z4895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4990,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1126 u94 94),(R Z6409 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u71 Z2022 71),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z322 71),Z5380,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1337 u74 74) u94 94),Z6853,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,(R Z2423 u43 43),Z3521⟩,⟨⟨Z653,Z5651,Z653,Z653⟩,⟨(R u65 Z1692 65),(R (R Z7130 u28 28) u74 74),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2661 u116 116),Z3758⟩,⟨⟨(R u65 Z854 65),Z5818,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 Z1828 52),(R Z7596 u28 28),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u52 Z2885 52),(R (R Z4827 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5044,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1163 71),Z6530,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 Z2115 121),Z3352⟩,⟨⟨(R u71 Z361 71),Z5411,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1484,(R Z6888 u74 74),Z1484,Z1484⟩,Z2461,Z3579⟩,⟨⟨(R u7 Z716 7),Z5700,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1735,Z7300,Z1735,Z1735⟩,(R u52 (R Z2691 u20 20) 52),Z3854⟩,⟨⟨(R u84 Z906 84),Z5867,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z7729,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u121 Z2953 121),(R (R (R (R Z4850 u12 12) u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),Z5275,(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨(R Z1207 u20 20),(R Z6686 u104 104),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R Z2188 u74 74) u110 110),Z3390⟩,⟨⟨(R u65 Z431 65),(R (R Z5558 u43 43) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1581,Z6938,Z1581,Z1581⟩,(R u121 (R u117 Z2538 117) 121),Z3644⟩,⟨⟨Z758,Z5751,Z758,Z758⟩,⟨Z1756,(R Z7439 u104 104),Z1756,Z1756⟩,(R u126 Z2812 126),Z3880⟩,⟨⟨(R u84 Z1010 84),Z6046,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1919 u69 69),(R Z7763 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u126 (R u121 Z2998 121) 126),(R (R (R (R Z4873 u12 12) u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨Z291,(R (R Z5343 u43 43) u107 107),Z291,Z291⟩,⟨(R u57 (R u27 Z1239 27) 57),Z6786,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,(R (R Z2292 u76 76) u107 107),Z3469⟩,⟨⟨(R Z621 u5 5),(R (R Z5617 u43 43) u107 107),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7009,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2613,Z3696⟩,⟨⟨(R Z805 u76 76),(R (R Z5793 u43 43) u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1803,Z7508,Z1803,Z1803⟩,(R u117 Z2853 117),(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R u117 Z1067 117),(R (R Z6150 u74 74) u104 104),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z7803 u104 104),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R (R Z3119 u116 116) u128 128),(R (R Z4902 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5009,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1132 7),(R Z6430 u104 104),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2042,Z3317⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5385 u43 43) u107 107),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R u27 Z1363 27) u28 28),Z6859,(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,Z2430,Z3546⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5669,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R (R Z7147 u74 74) u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2665,Z3793⟩,⟨⟨Z873,Z5836,Z873,Z873⟩,⟨(R u52 Z1832 52),Z7636,(R u52 Z1832 52),(R u52 Z1832 52)⟩,Z2908,(R (R Z4832 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5202,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1171 71),(R (R Z6550 u28 28) u104 104),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2128 121),Z3359⟩,⟨⟨(R u71 Z366 71),Z5514,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6892 u74 74),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2478 u46 46) u64 64),Z3596⟩,⟨⟨(R u7 Z723 7),(R (R Z5708 u43 43) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1740,(R (R Z7357 u28 28) u104 104),Z1740,Z1740⟩,(R u117 Z2761 117),Z3861⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z5978,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1871,(R Z7737 u28 28),Z1871,Z1871⟩,(R u121 Z2961 121),(R (R Z4858 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z5284 u43 43) u107 107),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u84 Z1215 84),Z6717,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2256,Z3420⟩,⟨⟨Z459,Z5572,Z459,Z459⟩,⟨Z1589,Z6955,Z1589,Z1589⟩,(R u121 Z2548 121),Z3651⟩,⟨⟨Z778,(R (R Z5758 u43 43) u107 107),Z778,Z778⟩,⟨Z1760,(R Z7450 u28 28),Z1760,Z1760⟩,(R u126 Z2818 126),Z3885⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z6074,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1931,Z7773,Z1931,Z1931⟩,(R u57 (R u27 Z3022 27) 57),(R (R Z4883 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5347,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u121 Z1268 121),(R Z6808 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2310,Z3475⟩,⟨⟨Z631,Z5627,Z631,Z631⟩,⟨Z1649,(R Z7059 u74 74),Z1649,Z1649⟩,(R u52 Z2620 52),Z3725⟩,⟨⟨(R Z810 u76 76),(R (R Z5799 u43 43) u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1816 u67 67) u107 107),Z7539,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,Z2858,(R (R Z4779 u12 12) u76 76)⟩,⟨⟨Z1079,Z6298,Z1079,Z1079⟩,⟨(R u7 Z1986 7),(R Z7824 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R Z4943 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5023 u43 43) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1141 7),(R Z6494 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2053,Z3326⟩,⟨⟨(R u7 Z337 7),Z5392,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1433,Z6866,Z1433,Z1433⟩,Z2443,Z3551⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5677 u43 43) u107 107),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1706,Z7179,Z1706,Z1706⟩,(R u52 Z2671 52),Z3818⟩,⟨⟨(R u84 Z891 84),Z5851,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1836,(R Z7688 u28 28),Z1836,Z1836⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z4838 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5234,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,Z6602,Z1182,Z1182⟩,Z2151,Z3376⟩,⟨⟨(R u1 Z389 1),Z5519,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,(R (R Z6896 u74 74) u104 104),Z1553,Z1553⟩,(R (R Z2503 u110 110) u128 128),Z3616⟩,⟨⟨(R u71 Z739 71),(R (R Z5723 u43 43) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1746,Z7404,Z1746,Z1746⟩,(R (R u117 Z2769 117) u125 125),Z3868⟩,⟨⟨(R u84 Z997 84),Z5998,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1899,(R (R Z7743 u28 28) u104 104),Z1899,Z1899⟩,Z2965,(R (R Z4863 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5305,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u84 Z1221 84),(R Z6733 u74 74),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R Z2268 u12 12),Z3427⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),Z5580,(R (R (R Z515 u3 3) u12 12) u43 43),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,⟨(R Z1601 u91 91),Z6985,(R Z1601 u91 91),(R Z1601 u91 91)⟩,(R u52 Z2564 52),Z3670⟩,⟨⟨(R Z783 u12 12),Z5776,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1764,Z7468,Z1764,Z1764⟩,Z2834,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R Z1044 u5 5),(R Z6114 u74 74),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z1956,Z7783,Z1956,Z1956⟩,(R u121 Z3045 121),(R (R Z4889 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5360,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1280 121),(R Z6840 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2336,Z3498⟩,⟨⟨Z641,Z5635,Z641,Z641⟩,⟨(R Z1657 u128 128),(R Z7074 u74 74),(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2651,Z3733⟩,⟨⟨(R u1 Z823 1),(R (R Z5804 u43 43) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,(R Z7578 u28 28),Z1820,Z1820⟩,(R u117 Z2864 117),(R (R Z4794 u12 12) u76 76)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z6354,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u7 Z1993 7),Z3231,Z4949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4982 u43 43) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1114,Z6386,Z1114,Z1114⟩,(R u71 Z2018 71),Z3255⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5375,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6848,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2401,Z3506⟩,⟨⟨(R Z650 u69 69),Z5644,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u1 Z1672 1),(R (R Z7118 u28 28) u74 74),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2658,Z3754⟩,⟨⟨(R u65 Z849 65),(R (R Z5814 u43 43) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,(R (R Z7592 u28 28) u104 104),Z1825,Z1825⟩,Z2876,(R (R (R (R Z4817 u12 12) u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5037,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1149 7),(R Z6514 u104 104),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u57 Z2089 57),Z3339⟩,⟨⟨(R u7 Z342 7),Z5405,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1461,(R Z6885 u74 74),Z1461,Z1461⟩,(R Z2453 u107 107),Z3572⟩,⟨⟨(R u7 Z710 7),Z5695,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,(R Z7254 u28 28),Z1729,Z1729⟩,(R u52 Z2680 52),Z3830⟩,⟨⟨(R u84 Z903 84),Z5861,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1853,(R Z7713 u104 104),Z1853,Z1853⟩,(R u121 Z2949 121),(R (R Z4844 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z5268 u43 43) u107 107),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R Z1203 u20 20),Z6650,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R Z2183 u110 110),Z3385⟩,⟨⟨(R u65 Z427 65),Z5548,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u27 Z1560 27),Z6924,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u57 Z2521 57),Z3635⟩,⟨⟨(R u71 Z748 71),Z5744,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1753,Z7427,Z1753,Z1753⟩,(R u126 (R u117 Z2806 117) 126),Z3877⟩,⟨⟨(R u84 Z1004 84),Z6026,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u117 Z1909 117),(R (R Z7759 u28 28) u104 104),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u126 (R u121 Z2992 121) 126),(R (R (R (R Z4869 u12 12) u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨Z288,Z5335,Z288,Z288⟩,⟨(R u84 Z1227 84),Z6764,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R Z2289 u107 107),Z3446⟩,⟨⟨Z599,(R (R Z5608 u43 43) u107 107),Z599,Z599⟩,⟨Z1614,(R Z6997 u28 28),Z1614,Z1614⟩,(R Z2608 u116 116),Z3691⟩,⟨⟨Z799,Z5787,Z799,Z799⟩,⟨Z1792,(R Z7482 u104 104),Z1792,Z1792⟩,(R Z2849 u53 53),(R (R Z4748 u12 12) u76 76)⟩,⟨⟨(R u117 Z1056 117),(R Z6134 u74 74),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z1972 u104 104) u110 110),Z7795,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4896 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4995,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1127 u94 94),(R Z6410 u28 28),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u71 Z2023 71),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z330 71),(R (R Z5382 u43 43) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1339 u74 74) u94 94),Z6856,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,Z2425,Z3524⟩,⟨⟨Z654,Z5652,Z654,Z654⟩,⟨(R u65 Z1694 65),(R (R (R Z7132 u28 28) u74 74) u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2662 u116 116),Z3759⟩,⟨⟨(R u65 Z856 65),Z5825,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,Z7598,Z1829,Z1829⟩,Z2888,(R (R Z4828 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5048,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1165 71),(R Z6534 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2117 121),Z3353⟩,⟨⟨(R u71 Z362 71),Z5415,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1485,(R Z6889 u74 74),Z1485,Z1485⟩,Z2463,Z3589⟩,⟨⟨(R u7 Z719 7),Z5701,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1736,(R Z7302 u104 104),Z1736,Z1736⟩,(R u117 Z2748 117),Z3858⟩,⟨⟨Z915,Z5868,Z915,Z915⟩,⟨(R Z1868 u116 116),(R Z7734 u28 28),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u121 Z2955 121),(R (R Z4852 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5279 u43 43) u107 107),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1208 u20 20),(R Z6713 u74 74),(R Z1208 u20 20),(R Z1208 u20 20)⟩,Z2242,Z3412⟩,⟨⟨(R Z436 u74 74),Z5561,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1582,Z6939,Z1582,Z1582⟩,(R u121 Z2541 121),Z3645⟩,⟨⟨Z761,(R (R Z5754 u43 43) u107 107),Z761,Z761⟩,⟨Z1757,Z7443,Z1757,Z1757⟩,(R u126 Z2813 126),Z3881⟩,⟨⟨(R u84 Z1013 84),Z6054,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1924,(R Z7765 u28 28),Z1924,Z1924⟩,Z3018,(R (R (R (R Z4874 u12 12) u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨Z292,Z5344,Z292,Z292⟩,⟨(R u57 Z1242 57),(R Z6788 u104 104),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2293 u76 76) u107 107),Z3470⟩,⟨⟨(R Z623 u5 5),(R (R Z5619 u43 43) u107 107),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1637,(R Z7011 u104 104),Z1637,Z1637⟩,(R u52 Z2616 52),Z3708⟩,⟨⟨(R Z806 u76 76),(R (R Z5794 u43 43) u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1813 u67 67) u107 107),Z7515,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u117 Z2854 117),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R Z1070 u69 69),Z6190,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1977,(R Z7808 u104 104),Z1977,Z1977⟩,(R Z3120 u128 128),(R (R Z4928 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5012 u43 43) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1135 7),Z6438,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2044,Z3318⟩,⟨⟨Z334,(R (R Z5387 u43 43) u107 107),Z334,Z334⟩,⟨(R (R u27 Z1364 27) u28 28),Z6860,(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,Z2435,Z3547⟩,⟨⟨Z680,Z5670,Z680,Z680⟩,⟨(R u65 Z1701 65),(R (R Z7153 u74 74) u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u52 Z2667 52),Z3795⟩,⟨⟨Z882,Z5838,Z882,Z882⟩,⟨Z1833,Z7639,Z1833,Z1833⟩,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R Z4833 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5203,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1172 71),(R Z6554 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2131 u107 107),Z3372⟩,⟨⟨(R u71 Z368 71),Z5515,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6893 u74 74),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2480 u46 46) u64 64),Z3613⟩,⟨⟨(R u7 Z725 7),(R (R Z5718 u43 43) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1741,(R Z7358 u28 28),Z1741,Z1741⟩,(R u117 Z2764 117),Z3863⟩,⟨⟨(R u84 Z947 84),Z5982,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1893 u5 5),(R Z7738 u28 28),(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R u121 Z2962 121),(R (R (R (R Z4859 u12 12) u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨Z247,Z5298,Z247,Z247⟩,⟨Z1217,Z6719,Z1217,Z1217⟩,Z2259,Z3422⟩,⟨⟨Z460,Z5574,Z460,Z460⟩,⟨Z1594,(R Z6961 u28 28),Z1594,Z1594⟩,(R u121 (R u117 Z2550 117) 121),Z3661⟩,⟨⟨(R Z779 u12 12),(R (R Z5759 u43 43) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1761,(R Z7456 u104 104),Z1761,Z1761⟩,Z2825,Z3886⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z6082 u104 104),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1937,(R Z7777 u104 104),Z1937,Z1937⟩,(R u57 Z3029 57),(R (R Z4884 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5349,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u121 Z1270 121),Z6818,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2318 u46 46) u61 61),Z3488⟩,⟨⟨Z632,Z5629,Z632,Z632⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z7060 u74 74),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u52 Z2621 52),Z3726⟩,⟨⟨Z811,(R (R Z5800 u43 43) u107 107),Z811,Z811⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7541 u104 104),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,Z2859,(R (R Z4789 u12 12) u76 76)⟩,⟨⟨Z1082,Z6306,Z1082,Z1082⟩,⟨(R u7 Z1987 7),(R Z7845 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3204 126),Z4945⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5024 u43 43) u107 107),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1143 7),Z6498,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2054,Z3327⟩,⟨⟨(R u7 Z338 7),Z5394,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1435 84),(R Z6869 u104 104),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2448 u107 107),Z3563⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R (R Z5678 u43 43) u107 107),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1712,Z7193,Z1712,Z1712⟩,(R u52 Z2672 52),Z3823⟩,⟨⟨(R u84 Z892 84),Z5854,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u52 Z1837 52),(R (R Z7692 u28 28) u104 104),(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z4839 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5242,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1184,(R Z6610 u104 104),Z1184,Z1184⟩,(R Z2157 u46 46),Z3378⟩,⟨⟨(R u1 Z392 1),(R (R Z5523 u43 43) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u27 Z1554 27),(R Z6897 u74 74),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R (R (R Z2504 u104 104) u110 110) u128 128),Z3619⟩,⟨⟨(R u71 Z740 71),(R (R Z5724 u43 43) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1749,(R Z7406 u104 104),Z1749,Z1749⟩,(R (R u117 Z2770 117) u125 125),Z3873⟩,⟨⟨(R u84 Z998 84),Z6002,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u117 Z1900 117),(R Z7744 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4865 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5306,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1222,(R (R Z6738 u28 28) u74 74),Z1222,Z1222⟩,Z2279,Z3430⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),Z5584,(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨(R Z1602 u91 91),Z6988,(R Z1602 u91 91),(R Z1602 u91 91)⟩,(R u52 Z2576 52),Z3675⟩,⟨⟨Z787,Z5777,Z787,Z787⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z7469 u104 104),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,Z2842,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R (R Z1046 u5 5) u53 53),(R Z6118 u74 74),(R (R Z1046 u5 5) u53 53),(R (R Z1046 u5 5) u53 53)⟩,⟨Z1957,(R Z7787 u104 104),Z1957,Z1957⟩,(R u121 Z3046 121),(R (R Z4891 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5364 u43 43) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1282 u91 91),(R Z6841 u28 28),(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R (R Z2342 u110 110) u125 125),Z3500⟩,⟨⟨Z644,Z5637,Z644,Z644⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z7075 u74 74),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2652,Z3735⟩,⟨⟨(R u65 Z840 65),(R (R Z5805 u43 43) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 Z1821 52),(R Z7588 u28 28),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u117 Z2865 117),(R (R Z4796 u12 12) u76 76)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z6358,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u7 Z1995 7),(R (R Z3232 u61 61) u64 64),Z4966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4983,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1118,Z6398,Z1118,Z1118⟩,(R u71 Z2019 71),Z3256⟩,⟨⟨(R u71 Z320 71),Z5376,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1316,Z6849,Z1316,Z1316⟩,Z2404,Z3517⟩,⟨⟨(R Z651 u69 69),Z5646,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u1 Z1674 1),(R (R Z7128 u28 28) u74 74),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2659,Z3756⟩,⟨⟨(R u65 Z851 65),(R (R Z5815 u43 43) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u52 Z1826 52),(R Z7593 u28 28),(R u52 Z1826 52),(R u52 Z1826 52)⟩,Z2878,(R (R Z4819 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5039,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1158 71),Z6518,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u57 Z2100 57),Z3341⟩,⟨⟨(R u7 Z343 7),Z5409,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6886 u74 74),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2454,Z3574⟩,⟨⟨(R u7 Z713 7),Z5696,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1730,Z7298,Z1730,Z1730⟩,(R u52 Z2683 52),Z3833⟩,⟨⟨(R u84 Z904 84),Z5862,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1859,(R Z7723 u104 104),Z1859,Z1859⟩,(R u121 Z2951 121),(R (R Z4846 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z5272,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R Z1205 u20 20),(R Z6654 u104 104),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R Z2185 u74 74) u110 110),Z3386⟩,⟨⟨(R u65 Z428 65),(R (R Z5552 u43 43) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1563,Z6925,Z1563,Z1563⟩,(R u57 Z2522 57),Z3641⟩,⟨⟨(R u71 Z749 71),Z5745,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1754,(R Z7429 u104 104),Z1754,Z1754⟩,(R u126 (R u117 Z2807 117) 126),Z3878⟩,⟨⟨(R u84 Z1007 84),(R Z6029 u74 74),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u117 Z1911 117),(R (R Z7760 u28 28) u104 104),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u126 (R u121 Z2996 121) 126),(R (R (R (R Z4870 u12 12) u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨Z289,Z5337,Z289,Z289⟩,⟨Z1228,Z6771,Z1228,Z1228⟩,(R (R Z2290 u76 76) u107 107),Z3449⟩,⟨⟨Z609,Z5612,Z609,Z609⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7005,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2610 u116 116),Z3692⟩,⟨⟨Z800,(R (R Z5790 u43 43) u107 107),Z800,Z800⟩,⟨Z1794,(R Z7491 u28 28),Z1794,Z1794⟩,Z2850,(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R u117 Z1058 117),(R Z6138 u74 74),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z7798 u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z3107,(R (R Z4897 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4997,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1128 u94 94),Z6414,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2038,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z331 71),(R (R Z5383 u43 43) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1340 u74 74) u94 94),Z6857,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,(R Z2426 u43 43),Z3531⟩,⟨⟨Z657,Z5661,Z657,Z657⟩,⟨(R u65 Z1695 65),(R (R Z7133 u28 28) u74 74),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2663 u116 116),Z3762⟩,⟨⟨Z859,Z5829,Z859,Z859⟩,⟨(R u52 Z1830 52),Z7602,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u52 Z2897 52),(R (R (R (R Z4829 u12 12) u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5050,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1167 71),(R Z6538 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2119 121),Z3355⟩,⟨⟨(R u71 Z363 71),Z5416,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1487,(R Z6890 u74 74),Z1487,Z1487⟩,Z2472,Z3591⟩,⟨⟨(R u7 Z720 7),Z5705,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1738,(R Z7322 u28 28),Z1738,Z1738⟩,(R u117 Z2749 117),Z3859⟩,⟨⟨Z917,Z5872,Z917,Z917⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z7735 u28 28),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R u121 Z2956 121),(R (R Z4853 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5280 u43 43) u107 107),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1212,Z6715,Z1212,Z1212⟩,Z2253,Z3413⟩,⟨⟨Z446,Z5567,Z446,Z446⟩,⟨Z1583,(R Z6941 u104 104),Z1583,Z1583⟩,(R u121 Z2542 121),Z3647⟩,⟨⟨Z772,(R (R Z5755 u43 43) u107 107),Z772,Z772⟩,⟨Z1758,(R (R Z7448 u28 28) u104 104),Z1758,Z1758⟩,(R u126 Z2815 126),Z3882⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z6058,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1925,Z7769,Z1925,Z1925⟩,(R u57 Z3019 57),(R (R (R (R Z4875 u12 12) u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨Z293,Z5345,Z293,Z293⟩,⟨(R u57 Z1245 57),Z6794,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R Z2294 u76 76),Z3471⟩,⟨⟨(R Z625 u5 5),(R (R Z5622 u43 43) u107 107),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1638,(R Z7017 u104 104),Z1638,Z1638⟩,(R u52 Z2617 52),Z3710⟩,⟨⟨(R Z807 u76 76),(R (R Z5796 u43 43) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1814 u67 67),Z7518,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u117 Z2855 117),(R (R (R (R Z4775 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨Z1076,(R Z6194 u28 28),Z1076,Z1076⟩,⟨(R u7 Z1981 7),(R Z7809 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z3121 u116 116),Z4934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5018,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1137 7),Z6446,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2047,Z3322⟩,⟨⟨(R u7 Z335 7),(R (R Z5388 u43 43) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u27 Z1365 27) u28 28),(R Z6864 u104 104),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,Z2437,Z3548⟩,⟨⟨(R (R Z700 u74 74) u110 110),(R (R Z5673 u43 43) u107 107),(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨(R u65 Z1703 65),(R (R Z7158 u74 74) u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u52 Z2668 52),Z3799⟩,⟨⟨(R Z885 u20 20),Z5840,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u52 Z1834 52),(R Z7673 u104 104),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R (R Z2926 u116 116) u128 128),(R (R Z4835 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5206,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1174 71),(R Z6558 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2136,Z3373⟩,⟨⟨(R Z386 u104 104),Z5516,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6894 u74 74),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2487,Z3614⟩,⟨⟨(R u71 Z733 71),(R (R Z5720 u43 43) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1743,(R Z7372 u104 104),Z1743,Z1743⟩,(R (R u117 Z2766 117) u125 125),Z3864⟩,⟨⟨(R u84 Z950 84),Z5986,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1894 u5 5) u53 53),(R Z7741 u28 28),(R (R Z1894 u5 5) u53 53),(R (R Z1894 u5 5) u53 53)⟩,(R u121 Z2963 121),(R (R Z4861 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,Z5301,Z267,Z267⟩,⟨(R u84 Z1219 84),Z6720,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R Z2264 u12 12) u43 43),Z3424⟩,⟨⟨(R Z461 u12 12),Z5576,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1595,Z6975,Z1595,Z1595⟩,(R u121 (R u117 Z2551 117) 121),Z3663⟩,⟨⟨(R Z780 u12 12),Z5771,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1762,Z7457,Z1762,Z1762⟩,Z2830,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z6102 u74 74),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7779,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 (R u27 Z3031 27) 57),(R (R Z4886 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5351,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u121 Z1271 121),(R Z6824 u104 104),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2320 u46 46) u61 61),Z3489⟩,⟨⟨Z635,Z5632,Z635,Z635⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z7061 u74 74),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u52 Z2623 52),Z3727⟩,⟨⟨(R u1 Z814 1),(R (R Z5801 u43 43) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R Z7547 u104 104),Z1818,Z1818⟩,(R u117 Z2862 117),(R (R (R (R Z4790 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨Z1088,(R Z6310 u28 28),Z1088,Z1088⟩,(R u7 Z1990 7),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z4946⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5026 u43 43) u107 107),Z35,Z35⟩,⟨(R u7 Z1145 7),Z6502,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2055,Z3331⟩,⟨⟨(R u7 Z339 7),Z5397,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1438 84),(R Z6874 u104 104),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R Z2449 u107 107),Z3564⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z5688,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨Z1723,(R Z7217 u28 28),Z1723,Z1723⟩,(R u52 Z2674 52),Z3824⟩,⟨⟨(R u84 Z894 84),Z5855,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u52 Z1838 52),(R Z7696 u28 28),(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u57 Z2940 57),(R (R (R (R Z4840 u12 12) u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z5244,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1191,Z6614,Z1191,Z1191⟩,(R Z2159 u46 46),Z3380⟩,⟨⟨(R u1 Z396 1),Z5531,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1555,(R Z6898 u74 74),Z1555,Z1555⟩,(R (R Z2505 u104 104) u128 128),Z3620⟩,⟨⟨(R u71 Z742 71),Z5738,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1750,(R Z7413 u28 28),Z1750,Z1750⟩,(R (R u117 Z2771 117) u125 125),Z3874⟩,⟨⟨(R u84 Z999 84),Z6006,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1902,(R (R Z7749 u28 28) u104 104),Z1902,Z1902⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4866 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z271 u5 5),Z5310,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1224,(R Z6740 u74 74),Z1224,Z1224⟩,Z2280,Z3441⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z5585,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R Z1604 u91 91),(R Z6993 u28 28),(R Z1604 u91 91),(R Z1604 u91 91)⟩,Z2596,Z3677⟩,⟨⟨Z788,Z5780,Z788,Z788⟩,⟨(R Z1788 u3 3),Z7473,(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2843,(R (R (R (R Z4742 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R (R Z1049 u5 5) u53 53),(R Z6122 u74 74),(R (R Z1049 u5 5) u53 53),(R (R Z1049 u5 5) u53 53)⟩,⟨Z1960,(R Z7788 u104 104),Z1960,Z1960⟩,(R u121 Z3055 121),(R (R Z4892 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5367,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1288,(R (R Z6843 u28 28) u104 104),Z1288,Z1288⟩,(R (R Z2344 u110 110) u125 125),Z3501⟩,⟨⟨(R Z646 u69 69),Z5638,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1659,(R (R Z7097 u28 28) u74 74),Z1659,Z1659⟩,Z2655,Z3750⟩,⟨⟨(R u65 Z843 65),(R (R Z5806 u43 43) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,(R Z7589 u28 28),Z1822,Z1822⟩,(R u117 Z2866 117),(R (R Z4797 u12 12) u76 76)⟩,⟨⟨Z1103,(R Z6362 u28 28),Z1103,Z1103⟩,(R u7 Z1996 7),(R (R Z3233 u61 61) u64 64),(R (R Z4970 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4986,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1124 u94 94),Z6406,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u71 Z2021 71),Z3257⟩,⟨⟨(R u71 Z321 71),Z5377,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1336 u94 94),(R Z6851 u104 104),(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2411,Z3519⟩,⟨⟨Z652,Z5650,Z652,Z652⟩,⟨(R u65 Z1689 65),(R (R Z7129 u28 28) u74 74),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2660 u116 116),Z3757⟩,⟨⟨(R u65 Z853 65),(R (R Z5816 u43 43) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,(R Z7594 u28 28),Z1827,Z1827⟩,(R u52 Z2884 52),(R (R Z4823 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5042,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1161 71),Z6522,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u57 Z2102 57),Z3351⟩,⟨⟨(R u7 Z344 7),Z5410,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6887 u74 74),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2459,Z3575⟩,⟨⟨(R u7 Z714 7),Z5699,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1734,Z7299,Z1734,Z1734⟩,(R u52 (R Z2689 u20 20) 52),Z3837⟩,⟨⟨(R u84 Z905 84),Z5866,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z7726 u104 104),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R u121 Z2952 121),(R (R Z4849 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),Z5274,(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨Z1206,(R Z6674 u104 104),Z1206,Z1206⟩,(R (R Z2187 u74 74) u110 110),Z3388⟩,⟨⟨(R u65 Z430 65),(R (R Z5553 u43 43) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u27 Z1566 27),Z6937,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u121 Z2535 121),Z3642⟩,⟨⟨(R u71 Z751 71),Z5750,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1755,Z7437,Z1755,Z1755⟩,(R u126 Z2809 126),Z3879⟩,⟨⟨(R u84 Z1008 84),(R Z6030 u74 74),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u117 Z1914 117),(R (R Z7762 u28 28) u104 104),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u126 (R u121 Z2997 121) 126),(R (R (R (R Z4871 u12 12) u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨Z290,Z5339,Z290,Z290⟩,⟨Z1232,(R Z6774 u104 104),Z1232,Z1232⟩,(R (R Z2291 u76 76) u107 107),Z3451⟩,⟨⟨(R Z620 u5 5),Z5614,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7006,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2612 u116 116),Z3694⟩,⟨⟨Z804,(R (R Z5791 u43 43) u107 107),Z804,Z804⟩,⟨Z1797,Z7505,Z1797,Z1797⟩,(R u117 Z2852 117),(R (R Z4750 u12 12) u76 76)⟩,⟨⟨(R u117 Z1064 117),(R Z6142 u74 74),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1975 u110 110),Z7799,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R (R Z3118 u116 116) u128 128),(R (R Z4901 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5005,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,Z6422,Z1129,Z1129⟩,Z2041,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z332 71),(R (R Z5384 u43 43) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u27 Z1358 27),(R Z6858 u104 104),(R u27 Z1358 27),(R u27 Z1358 27)⟩,Z2429,Z3545⟩,⟨⟨Z663,Z5667,Z663,Z663⟩,⟨(R u65 Z1698 65),(R (R Z7134 u28 28) u74 74),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2664 u116 116),Z3763⟩,⟨⟨Z864,Z5831,Z864,Z864⟩,⟨Z1831,Z7604,Z1831,Z1831⟩,(R (R Z2902 u54 54) u64 64),(R (R Z4831 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5055,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1169 71),(R Z6542 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2126 121),Z3357⟩,⟨⟨(R u71 Z365 71),Z5509,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1490,(R (R Z6891 u28 28) u74 74),Z1490,Z1490⟩,(R (R Z2477 u46 46) u64 64),Z3593⟩,⟨⟨(R u7 Z722 7),Z5706,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1739,(R Z7338 u104 104),Z1739,Z1739⟩,(R u117 Z2757 117),Z3860⟩,⟨⟨(R u27 Z935 27),Z5954,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z7736 u28 28) u104 104),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R u121 Z2957 121),(R (R Z4856 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z5282 u43 43) u107 107),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1213 84),Z6716,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2254,Z3415⟩,⟨⟨Z450,Z5571,Z450,Z450⟩,⟨Z1588,Z6952,Z1588,Z1588⟩,(R u121 (R u117 Z2544 117) 121),Z3649⟩,⟨⟨Z774,(R (R Z5756 u43 43) u107 107),Z774,Z774⟩,⟨Z1759,(R Z7449 u28 28),Z1759,Z1759⟩,(R u126 Z2816 126),Z3883⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z6070,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1928,(R Z7771 u104 104),Z1928,Z1928⟩,(R u57 Z3020 57),(R (R Z4880 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5346,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6795,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,Z2295,Z3472⟩,⟨⟨Z628,(R (R Z5624 u43 43) u107 107),Z628,Z628⟩,⟨Z1640,(R (R Z7043 u28 28) u74 74),Z1640,Z1640⟩,(R u52 Z2619 52),Z3713⟩,⟨⟨(R Z809 u76 76),(R (R Z5797 u43 43) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R Z1815 u67 67) u107 107),Z7536,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,Z2856,(R (R Z4777 u12 12) u76 76)⟩,⟨⟨Z1077,Z6250,Z1077,Z1077⟩,⟨(R u7 Z1984 7),(R Z7823 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3123 u116 116) u128 128),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5022 u43 43) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1139 7),Z6450,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2052,Z3323⟩,⟨⟨(R u7 Z336 7),(R (R Z5389 u43 43) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1431 84),Z6865,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2441,Z3550⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R (R Z5674 u43 43) u107 107),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R u65 Z1704 65),Z7173,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u52 Z2669 52),Z3800⟩,⟨⟨(R Z887 u20 20),Z5846,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u52 Z1835 52),(R Z7679 u104 104),(R u52 Z1835 52),(R u52 Z1835 52)⟩,(R (R Z2928 u104 104) u128 128),(R (R Z4837 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5222,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1175 71),(R Z6566 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2140,Z3375⟩,⟨⟨Z387,Z5518,Z387,Z387⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6895 u74 74),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),Z3615⟩,⟨⟨(R u71 Z736 71),(R (R Z5722 u43 43) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1744,(R Z7389 u104 104),Z1744,Z1744⟩,(R (R u117 Z2767 117) u125 125),Z3866⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z5990 u28 28),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R (R Z1897 u5 5) u53 53),(R Z7742 u28 28),(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4862 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5304,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u84 Z1220 84),(R Z6732 u74 74),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R (R Z2267 u12 12) u43 43),Z3425⟩,⟨⟨(R Z462 u12 12),Z5578,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1600 u91 91),Z6978,(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2560,Z3665⟩,⟨⟨Z782,Z5774,Z782,Z782⟩,⟨Z1763,Z7458,Z1763,Z1763⟩,Z2832,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨Z1023,(R Z6110 u74 74),Z1023,Z1023⟩,⟨(R (R Z1950 u46 46) u54 54),Z7781,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 (R u27 Z3033 27) 57),(R (R Z4888 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5358,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 Z1279 121),(R Z6839 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2332,Z3491⟩,⟨⟨Z638,Z5633,Z638,Z638⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z7073 u74 74),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2632,Z3732⟩,⟨⟨(R u1 Z817 1),(R (R Z5802 u43 43) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,(R Z7568 u28 28),Z1819,Z1819⟩,(R u117 Z2863 117),(R (R Z4793 u12 12) u76 76)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z6330 u104 104),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u7 Z1992 7),Z3211,Z4947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5027 u43 43) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1146 7),Z6506,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2056,Z3333⟩,⟨⟨(R u7 Z340 7),Z5398,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z6875 u104 104),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,(R Z2450 u107 107),Z3566⟩,⟨⟨Z705,Z5691,Z705,Z705⟩,⟨Z1724,(R (R Z7252 u28 28) u104 104),Z1724,Z1724⟩,(R u52 Z2677 52),Z3825⟩,⟨⟨(R u84 Z901 84),Z5856,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1846,Z7705,Z1846,Z1846⟩,(R u57 Z2947 57),(R (R Z4842 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z5246,Z141,Z141⟩,⟨Z1197,(R Z6634 u104 104),Z1197,Z1197⟩,(R Z2161 u46 46),Z3382⟩,⟨⟨(R u1 Z398 1),(R (R Z5533 u43 43) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1557,(R Z6900 u74 74),Z1557,Z1557⟩,(R (R (R Z2506 u104 104) u110 110) u128 128),Z3632⟩,⟨⟨(R u71 Z745 71),Z5740,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1751,Z7416,Z1751,Z1751⟩,(R u126 (R u117 Z2800 117) 126),Z3875⟩,⟨⟨(R u84 Z1001 84),(R Z6010 u104 104),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u117 Z1903 117),(R Z7753 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4867 u12 12) u76 76)⟩⟩,⟨⟨⟨Z286,Z5311,Z286,Z286⟩,⟨(R u84 Z1225 84),(R Z6741 u74 74),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2282,Z3443⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),Z5586,(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R Z1605 u91 91),(R Z6995 u28 28),(R Z1605 u91 91),(R Z1605 u91 91)⟩,Z2605,Z3689⟩,⟨⟨Z794,Z5781,Z794,Z794⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z7474 u104 104),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,(R Z2847 u53 53),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u117 Z1053 117),(R Z6126 u74 74),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1969,(R Z7790 u104 104),Z1969,Z1969⟩,(R (R Z3069 u91 91) u107 107),(R (R Z4893 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5368,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6844 u28 28),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R (R Z2345 u110 110) u125 125),Z3503⟩,⟨⟨(R Z647 u69 69),Z5640,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u1 Z1663 1),(R (R Z7108 u28 28) u74 74),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2656,Z3752⟩,⟨⟨(R u65 Z845 65),(R (R Z5809 u43 43) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1823,(R Z7590 u28 28),Z1823,Z1823⟩,Z2868,(R (R Z4798 u12 12) u76 76)⟩,⟨⟨Z1105,Z6374,Z1105,Z1105⟩,(R u7 Z1997 7),(R (R Z3234 u61 61) u64 64),Z4974⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23515 ok23515)
