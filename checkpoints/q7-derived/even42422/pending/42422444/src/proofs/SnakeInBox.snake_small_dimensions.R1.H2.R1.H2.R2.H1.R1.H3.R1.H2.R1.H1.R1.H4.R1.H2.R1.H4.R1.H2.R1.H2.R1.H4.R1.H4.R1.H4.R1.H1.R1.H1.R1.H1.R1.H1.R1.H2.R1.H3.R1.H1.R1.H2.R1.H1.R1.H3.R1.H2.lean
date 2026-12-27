import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s19669 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109964048269376) (lf 155653) (lf 155653)) (node (lf 34638576050203) (lf 1130494775062216712) (lf 34638576050203) (lf 34638576050203)) (node (lf 6912794663) (lf 7969885260326791331908) (lf 6912794663) (lf 6912794663)) (lf 3285391)) (node (node (lf 94568470126724) (lf 8043681230626878980140) (lf 94568470126724) (lf 94568470126724)) (node (lf 98531217785703672605851654) (lf 114357061681178) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 974947) (lf 126450682773515)) (node (node (lf 103914386137229) (lf 918834387998048310) (lf 103914386137229) (lf 103914386137229)) (node (lf 42336231399437) (lf 7305577260705321746440) (lf 42336231399437) (lf 42336231399437)) (lf 1720444884832141374) (lf 1008911876090232856)) (node (node (lf 26941055082509) (lf 9150503904843137646664) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287234073) (lf 114354578259990) (lf 53332287234073) (lf 53332287234073)) (lf 3178801) (lf 864776897476165660))) (node (node (node (lf 1409359877) (lf 136352864600136) (lf 1409359877) (lf 1409359877)) (node (lf 11732696719620923932718) (lf 1130494775330652172) (lf 11732696719620923932718) (lf 11732696719620923932718)) (lf 61030211084363) (lf 3416479)) (node (node (lf 5436088337) (lf 109955995090996) (lf 5436088337) (lf 5436088337)) (node (lf 5973286983) (lf 1130494776941264932) (lf 5973286983) (lf 5973286983)) (lf 1728691) (lf 1008926169741606923)) (node (node (lf 2617548835) (lf 1035927978309894198) (lf 2617548835) (lf 2617548835)) (node (lf 1062963875027697804) (lf 936823494652723208) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3211529) (lf 136347495612440)) (node (node (lf 8707709976289488486540) (lf 8486529206778466173004) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 104576584816600607743361050) (lf 972885277557686294) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3506491) (lf 8412724189696705167388))) (node (node (node (lf 11074183301) (lf 123159932829786) (lf 11074183301) (lf 11074183301)) (node (lf 6644392003) (lf 1130500273425743892) (lf 6644392003) (lf 6644392003)) (lf 893029) (lf 119852807421963)) (node (node (lf 47830433718291) (lf 1026940568519524404) (lf 47830433718291) (lf 47830433718291)) (node (lf 119311039013063) (lf 1130517866820010022) (lf 119311039013063) (lf 119311039013063)) (lf 16712130791) (lf 10469212184)) (node (node (lf 55528894341157) (lf 1117004865827602490) (lf 55528894341157) (lf 55528894341157)) (node (lf 123159329734856) (lf 7969885227341442498568) (lf 123159329734856) (lf 123159329734856)) (lf 3195157) (lf 105563585773596)) (node (node (lf 1450156) (lf 1008926170412744794) (lf 1450156) (lf 1450156)) (node (lf 1585320401323098144) (lf 114361557975072) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3195211) (lf 136350985551916))) (node (node (node (lf 13422895236) (lf 136354877866086) (lf 13422895236) (lf 13422895236)) (node (lf 125907840311491) (lf 138001997414422) (lf 125907840311491) (lf 125907840311491)) (lf 8523735119) (lf 94563771711499)) (node (node (lf 32437539397651) (lf 100062672142390) (lf 32437539397651) (lf 32437539397651)) (node (lf 50032947060803) (lf 114357061681214) (lf 50032947060803) (lf 50032947060803)) (lf 1007707) (lf 1032216)) (node (node (lf 15436529831) (lf 8412634137495366893632) (lf 15436529831) (lf 15436529831)) (node (lf 14497235092) (lf 936830091722489876) (lf 14497235092) (lf 14497235092)) (lf 3178785) (lf 819740897981153308)) (node (node (lf 11437512784544503578662) (lf 1117019159479009382) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15369789603) (lf 909828290939273254) (lf 15369789603) (lf 15369789603)) (lf 3391835) (lf 119858981978166)))) (node (node (node (node (lf 548883) (lf 125357211287616) (lf 548883) (lf 548883)) (node (lf 11585104749883086422042) (lf 137997836599304) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 127008761233574) (lf 3424627)) (node (node (lf 918828892453707908) (lf 918828889097732140) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 126457260597442) (lf 137999849668640) (lf 126457260597442) (lf 126457260597442)) (lf 811091) (lf 105560230330379)) (node (node (lf 103364630315148) (lf 100064014549046) (lf 103364630315148) (lf 103364630315148)) (node (lf 100344237589254090412032012) (lf 792708304429301768) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 17248821441) (lf 918844280247222296)) (node (node (lf 97318390292645) (lf 1008916274808094792) (lf 97318390292645) (lf 97318390292645)) (node (lf 12691900403601495359512) (lf 972868784883023894) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3391797) (lf 8043681221830785957916))) (node (node (node (lf 2483134469) (lf 123158993305676) (lf 2483134469) (lf 2483134469)) (node (lf 175926223028272) (lf 137998105034764) (lf 175926223028272) (lf 175926223028272)) (lf 61030076801067) (lf 3539325)) (node (node (lf 3422740499) (lf 109956934729780) (lf 3422740499) (lf 3422740499)) (node (lf 5436416069) (lf 1130512369127571492) (lf 5436416069) (lf 5436416069)) (lf 958517) (lf 119855223881739)) (node (node (lf 3422904355) (lf 900825483422728250) (lf 3422904355) (lf 3422904355)) (node (lf 5436465223) (lf 7969786148149640167432) (lf 5436465223) (lf 5436465223)) (lf 3178765) (lf 119853881704472)) (node (node (lf 3288719399) (lf 1117004865827848268) (lf 3288719399) (lf 3288719399)) (node (lf 6510321755) (lf 118754638495766) (lf 6510321755) (lf 6510321755)) (lf 3350935) (lf 1035913683316555804))) (node (node (node (lf 73735) (lf 136354072559706) (lf 73735) (lf 73735)) (node (lf 14161600707) (lf 1130514567077117972) (lf 14161600707) (lf 14161600707)) (lf 7315693613) (lf 85765799510027)) (node (node (lf 10256777044238822162438) (lf 1117015860944044084) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 114912455598217) (lf 1130511270018580522) (lf 114912455598217) (lf 114912455598217)) (lf 1693419988264583256) (lf 12214255640)) (node (node (lf 94569074278532) (lf 1117012562409111610) (lf 94569074278532) (lf 94569074278532)) (node (lf 15034097864) (lf 972854491231731724) (lf 15034097864) (lf 15034097864)) (lf 3277079) (lf 119857237147676)) (node (node (lf 3959857203) (lf 1035947768177016922) (lf 3959857203) (lf 3959857203)) (node (lf 15101272273) (lf 936856480001851424) (lf 15101272273) (lf 15101272273)) (lf 3211601) (lf 704564))) (node (node (node (lf 106507) (lf 16644030584) (lf 106507) (lf 106507)) (node (lf 15369576645) (lf 118755510910998) (lf 15369576645) (lf 15369576645)) (lf 69826438324303) (lf 105557411659787)) (node (node (lf 10404368996933625331722) (lf 8043645207327418089526) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 99739700883462732043010058) (lf 138001863524420) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 893021) (lf 5771788312)) (node (node (lf 90067113590792198824411146) (lf 8265123235300205346880) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48934106488855) (lf 972878684514615316) (lf 48934106488855) (lf 48934106488855)) (lf 3227941) (lf 8264961085922410414108)) (node (node (lf 101167352135846) (lf 137999850315814) (lf 101167352135846) (lf 101167352135846)) (node (lf 6778560549) (lf 101166881423408) (lf 6778560549) (lf 6778560549)) (lf 3539291) (lf 12214681654)))) (node (node (node (node (lf 1335429) (lf 12885934144) (lf 1335429) (lf 1335429)) (node (lf 105565801250972) (lf 1130517864806744072) (lf 105565801250972) (lf 105565801250972)) (lf 843877) (lf 3408249)) (node (node (lf 1140957193) (lf 8265123224305089069100) (lf 1140957193) (lf 1140957193)) (node (lf 1646665) (lf 138001863180320) (lf 1646665) (lf 1646665)) (lf 2023651) (lf 981896874993221643)) (node (node (lf 53328528777233) (lf 981884782781349942) (lf 53328528777233) (lf 53328528777233)) (node (lf 114912724082885) (lf 891787497707847688) (lf 114912724082885) (lf 114912724082885)) (lf 3227907) (lf 981896874993221656)) (node (node (lf 130303739125901) (lf 1117002666804592712) (lf 130303739125901) (lf 130303739125901)) (node (lf 136904298930377) (lf 12348538902) (lf 136904298930377) (lf 136904298930377)) (lf 3522869) (lf 8486421093999130017820))) (node (node (node (lf 4630814725) (lf 136353133035596) (lf 4630814725) (lf 4630814725)) (node (lf 106115490054320) (lf 1130517865075179532) (lf 106115490054320) (lf 106115490054320)) (lf 109412288176133265261609002) (lf 3441023)) (node (node (lf 29138736029715) (lf 1026932871938015284) (lf 29138736029715) (lf 29138736029715)) (node (lf 4899512329) (lf 1130500274633703462) (lf 4899512329) (lf 4899512329)) (lf 8121147479) (lf 123153758814219)) (node (node (lf 12013838499) (lf 1116998268757737530) (lf 12013838499) (lf 12013838499)) (node (lf 7449731143) (lf 936849886690279432) (lf 7449731143) (lf 7449731143)) (lf 3293453) (lf 1035953265466703896)) (node (node (lf 7449468971) (lf 1117015860944044118) (lf 7449468971) (lf 7449468971)) (node (lf 6510321693) (lf 101166210138144) (lf 6510321693) (lf 6510321693)) (lf 3522881) (lf 100067101294636))) (node (node (node (lf 1122313) (lf 15033253984) (lf 1122313) (lf 1122313)) (node (lf 1613893) (lf 8254652438) (lf 1613893) (lf 1613893)) (lf 15906480301) (lf 425995)) (node (node (lf 18143619768329) (lf 125352782102580) (lf 18143619768329) (lf 18143619768329)) (node (lf 7969930299079227113608) (lf 138000118693930) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 140754200477912) (lf 13690830872)) (node (node (lf 125355869642884) (lf 126450951569466) (lf 125355869642884) (lf 125355869642884)) (node (lf 1794259) (lf 828753600296828940) (lf 1794259) (lf 1794259)) (lf 3522841) (lf 10469851164)) (node (node (lf 100067571941522) (lf 1026943867457142880) (lf 100067571941522) (lf 100067571941522)) (node (lf 140752589619408) (lf 828753601907441700) (lf 140752589619408) (lf 140752589619408)) (lf 3408215) (lf 15435874356))) (node (node (node (lf 1155085) (lf 9150404810258172526636) (lf 1155085) (lf 1155085)) (node (lf 13758931077) (lf 137999715434522) (lf 13758931077) (lf 13758931077)) (lf 909361) (lf 126450682724363)) (node (node (lf 18143888236565) (lf 864791192469504054) (lf 18143888236565) (lf 18143888236565)) (node (lf 119860459299010) (lf 1130517869235929162) (lf 119860459299010) (lf 119860459299010)) (lf 2056381) (lf 864791188308672536)) (node (node (lf 11544125602) (lf 8486529200181396406336) (lf 11544125602) (lf 11544125602)) (node (lf 1777753) (lf 7969885233938512265236) (lf 1777753) (lf 1777753)) (lf 3309863) (lf 9150404801462079504412)) (node (node (lf 136902151184567) (lf 138002668888144) (lf 136902151184567) (lf 136902151184567)) (node (lf 129757741858980) (lf 118759604551742) (lf 129757741858980) (lf 129757741858980)) (lf 3490145) (lf 13422362682)))) (node (node (node (node (lf 1597603) (lf 123158724870216) (lf 1597603) (lf 1597603)) (node (lf 69823350956087) (lf 137998104707084) (lf 69823350956087) (lf 69823350956087)) (lf 843849) (lf 3187075)) (node (node (lf 2214731785) (lf 1116987273641803820) (lf 2214731785) (lf 2214731785)) (node (lf 40136939708425) (lf 138002668584992) (lf 40136939708425) (lf 40136939708425)) (lf 2056403) (lf 112158642372619)) (node (node (lf 10625756950164750401552) (lf 1026920777712959542) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 114912724033677) (lf 101164196823048) (lf 114912724033677) (lf 114912724033677)) (lf 3482023) (lf 1117004865827602456)) (node (node (lf 130303739076749) (lf 981896877409255500) (lf 130303739076749) (lf 130303739076749)) (node (lf 50033349713947) (lf 118759604551702) (lf 50033349713947) (lf 50033349713947)) (lf 3359035) (lf 1116978477548617756))) (node (node (node (lf 13221568645) (lf 15301640278) (lf 13221568645) (lf 13221568645)) (node (lf 1597507) (lf 137998641659924) (lf 1597507) (lf 1597507)) (lf 893035) (lf 94560952975371)) (node (node (lf 10182728842672787832836) (lf 123151745466420) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 5973286921) (lf 137999849865254) (lf 5973286921) (lf 5973286921)) (lf 8523800631) (lf 126452293746699)) (node (node (lf 15235080355) (lf 109959619084346) (lf 15235080355) (lf 15235080355)) (node (lf 6510223437) (lf 7305793433487435923464) (lf 6510223437) (lf 6510223437)) (lf 3244303) (lf 136347898544152)) (node (node (lf 1450033) (lf 126452293746774) (lf 1450033) (lf 1450033)) (node (lf 1843297) (lf 96764405612576) (lf 1843297) (lf 1843297)) (lf 3162439) (lf 119858310889516))) (node (node (node (lf 9740205143286557491204) (lf 15301689444) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 112713432342723) (lf 138000118136854) (lf 112713432342723) (lf 112713432342723)) (lf 7449960527) (lf 15033171979)) (node (node (lf 48930482233365) (lf 900819985864540214) (lf 48930482233365) (lf 48930482233365)) (node (lf 972891882211803272) (lf 138000521347120) (lf 972891882211803272) (lf 972891882211803272)) (lf 140754200232120) (lf 15301640216)) (node (node (lf 127005875298467) (lf 136347898544186) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564352149) (lf 936830091722407956) (lf 14564352149) (lf 14564352149)) (lf 3375389) (lf 981870486713958428)) (node (node (lf 1499191) (lf 1035953267077333092) (lf 1499191) (lf 1499191)) (node (lf 6913024035) (lf 828759099599880230) (lf 6913024035) (lf 6913024035)) (lf 3178841) (lf 12214288438))) (node (node (node (lf 81000834017446539126980612) (lf 94566456180780) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 47833655337027) (lf 16844832794) (lf 47833655337027) (lf 47833655337027)) (lf 663601) (lf 105557411708939)) (node (node (lf 10477894764999764770828) (lf 8265060179407863906358) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14631395522) (lf 138002668830800) (lf 14631395522) (lf 14631395522)) (lf 140754267504828) (lf 105557411708952)) (node (node (lf 1417261) (lf 1116998269160849472) (lf 1417261) (lf 1417261)) (node (lf 66526426882121) (lf 96760244731926) (lf 66526426882121) (lf 66526426882121)) (lf 3375405) (lf 981870486714007580)) (node (node (lf 16644513974) (lf 137997836271624) (lf 16644513974) (lf 16644513974)) (node (lf 1892455) (lf 108864000081990) (lf 1892455) (lf 1892455)) (lf 3391851) (lf 15435874362))))) (node (node (node (node (node (lf 286725) (lf 12885606464) (lf 286725) (lf 286725)) (node (lf 11585104751532957909034) (lf 1130496974085505032) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 61029808136231) (lf 7969930296323065118788) (lf 61029808136231) (lf 61029808136231)) (lf 3457393)) (node (node (lf 112160656171140) (lf 8265042159511796252716) (lf 112160656171140) (lf 112160656171140)) (node (lf 98531217821735768226848774) (lf 138002668584986) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 974931) (lf 7114014731)) (node (node (lf 10537304204) (lf 1026920777310191670) (lf 10537304204) (lf 10537304204)) (node (lf 44535388872717) (lf 7674512142180183867400) (lf 44535388872717) (lf 44535388872717)) (lf 14093884496544902529086) (lf 105560230330392)) (node (node (lf 11068532859376786292772) (lf 918844283602698312) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 66526963769369) (lf 118753161642006) (lf 66526963769369) (lf 66526963769369)) (lf 3244337) (lf 9150449837458353291292))) (node (node (node (lf 2483101701) (lf 13422805064) (lf 2483101701) (lf 2483101701)) (node (lf 11732696719070832541742) (lf 1130496974353940492) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 61030211084331) (lf 3441021)) (node (node (lf 1543675923) (lf 119852807700532) (lf 1543675923) (lf 1543675923)) (node (lf 48933166964745) (lf 1130496975964553252) (lf 48933166964745) (lf 48933166964745)) (lf 1126035161941164210) (lf 1026940568519524363)) (node (node (lf 2885984291) (lf 1116992771199942710) (lf 2885984291) (lf 2885984291)) (node (lf 1062962225558880396) (lf 972852292208558088) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3227913) (lf 1008926169741606936)) (node (node (lf 8707709974640019669132) (lf 1026932872340865100) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12765696388194831515674) (lf 972886377069330454) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3522875) (lf 9150593952646429409308))) (node (node (node (lf 13221666949) (lf 125358956118106) (lf 13221666949) (lf 13221666949)) (node (lf 13356277955) (lf 137998641905684) (lf 13356277955) (lf 13356277955)) (lf 893005) (lf 8455913483)) (node (node (lf 47832447000599) (lf 1117012562409111604) (lf 47832447000599) (lf 47832447000599)) (node (lf 114912455614601) (lf 137999850258470) (lf 114912455614601) (lf 114912455614601)) (lf 16712130743) (lf 1116978477548142616)) (node (node (lf 10773348923200854310916) (lf 136347495612474) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 123159329734856) (lf 7969903241739952013320) (lf 123159329734856) (lf 123159329734856)) (lf 3227925) (lf 109961632350236)) (node (node (lf 1573041) (lf 1008926171754922074) (lf 1573041) (lf 1573041)) (node (lf 1585320401323032608) (lf 12348932128) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3457357) (lf 12214255668))) (node (node (node (lf 13422895236) (lf 15436071014) (lf 13422895236) (lf 13422895236)) (node (lf 15369543875) (lf 138002265882646) (lf 15369543875) (lf 15369543875)) (lf 8523735087) (lf 981879282806915083)) (node (node (lf 50029725442067) (lf 1116992771199549494) (lf 50029725442067) (lf 50029725442067)) (node (lf 58829979623499) (lf 138002668585022) (lf 58829979623499) (lf 58829979623499)) (lf 1007675) (lf 981879282806915096)) (node (node (lf 1400875) (lf 918839884214009920) (lf 1400875) (lf 1400875)) (node (lf 118761350267028) (lf 972858889278324756) (lf 118761350267028) (lf 118761350267028)) (lf 3211553) (lf 7084369465202851627036)) (node (node (lf 11437512784544503578646) (lf 1117019159881777254) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504007363) (lf 936849888703545382) (lf 15504007363) (lf 15504007363)) (lf 3440987) (lf 123157516910646)))) (node (node (node (node (lf 548899) (lf 126456722931776) (lf 548899) (lf 548899)) (node (lf 12953559213) (lf 1130511267736879112) (lf 12953559213) (lf 12953559213)) (lf 1108012517094375590) (lf 3506547)) (node (node (lf 385041) (lf 9150503889449974857772) (lf 385041) (lf 385041)) (node (lf 126457260597442) (lf 138000118136864) (lf 126457260597442) (lf 126457260597442)) (lf 679987) (lf 105561572507659)) (node (node (lf 103364630315148) (lf 8265123229802647207990) (lf 103364630315148) (lf 103364630315148)) (node (lf 100344827939109294114947084) (lf 101164196741128) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 141303889002688) (lf 109956934729752)) (node (node (lf 97318390292621) (lf 9150593976835685220424) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101272265) (lf 972870983906312214) (lf 15101272265) (lf 15101272265)) (lf 3424565) (lf 900805694495195164))) (node (node (node (lf 4630618117) (lf 125358016593996) (lf 4630618117) (lf 4630618117)) (node (lf 175926223028256) (lf 1130511268005314572) (lf 175926223028256) (lf 175926223028256)) (lf 61030076604459) (lf 3359103)) (node (node (lf 12013707411) (lf 1008916274136809524) (lf 12013707411) (lf 12013707411)) (node (lf 44535120437257) (lf 1130514568150859812) (lf 44535120437257) (lf 44535120437257)) (lf 2023543) (lf 1026943867054456839)) (node (node (lf 6644129827) (lf 981890277923356730) (lf 6644129827) (lf 6644129827)) (node (lf 7449747535) (lf 101164197068808) (lf 7449747535) (lf 7449747535)) (lf 3195149) (lf 1117012562409111576)) (node (node (lf 4228259887) (lf 1117004866230616140) (lf 4228259887) (lf 4228259887)) (node (lf 6241869901) (lf 12348293146) (lf 6241869901) (lf 6241869901)) (lf 3375425) (lf 1116978477548781596))) (node (node (node (lf 188423) (lf 14630764634) (lf 188423) (lf 188423)) (node (lf 15235342531) (lf 1130522263658627092) (lf 15235342531) (lf 15235342531)) (lf 7315497005) (lf 981870486713761803)) (node (node (lf 18143619768341) (lf 1035953265466703924) (lf 18143619768341) (lf 18143619768341)) (node (lf 119310502109321) (lf 1130512369530224682) (lf 119310502109321) (lf 119310502109321)) (lf 141303956299961) (lf 475160)) (node (node (lf 125355869642914) (lf 119855223881786) (lf 125355869642914) (lf 125355869642914)) (node (lf 1728595) (lf 747674506507796492) (lf 1728595) (lf 1728595)) (lf 3293463) (lf 123155772080156)) (node (node (lf 3959873587) (lf 1117012562409242714) (lf 3959873587) (lf 3959873587)) (node (lf 17248821465) (lf 936857579513495584) (lf 17248821465) (lf 17248821465)) (lf 3244369) (lf 14630469684))) (node (node (node (lf 221195) (lf 900814488306352172) (lf 221195) (lf 221195)) (node (lf 13490495621) (lf 138003205521430) (lf 13490495621) (lf 13490495621)) (lf 909421) (lf 109955995041803)) (node (node (lf 10404369013426366930954) (lf 8486367065097252634678) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 99740291179273090748661770) (lf 1130514570432561222) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1711434936395595868) (lf 123151745187864)) (node (node (lf 90068884478223274941366282) (lf 9150566950839874437184) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 47834326425623) (lf 7674728321559367811092) (lf 47834326425623) (lf 47834326425623)) (lf 3211559) (lf 8412535038512355262492)) (node (node (lf 135252279746738) (lf 138000118751274) (lf 135252279746738) (lf 135252279746738)) (node (lf 107598678076771388835266596) (lf 972878686393663536) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3318163) (lf 136351656640566)))) (node (node (node (node (lf 1597573) (lf 112163608428616) (lf 1597573) (lf 1597573)) (node (lf 35738356244535) (lf 1130522262853320712) (lf 35738356244535) (lf 35738356244535)) (lf 8121016421) (lf 3424633)) (node (node (lf 2214731789) (lf 9150593961442522431532) (lf 2214731789) (lf 2214731789)) (node (lf 44535120453701) (lf 138001997414432) (lf 44535120453701) (lf 44535120453701)) (lf 2023635) (lf 1026932871938015239)) (node (node (lf 53330676293661) (lf 8412724203990356328502) (lf 53330676293661) (lf 53330676293661)) (node (lf 114912724082829) (lf 936823494652641288) (lf 114912724082829) (lf 114912724082829)) (lf 3293443) (lf 1008918473160097816)) (node (node (lf 97318390243469) (lf 109959619362888) (lf 97318390243469) (lf 97318390243469)) (node (lf 136354476007624) (lf 107764488110102) (lf 136354476007624) (lf 136354476007624)) (lf 3359031) (lf 918820093004709916))) (node (node (node (lf 9463472261) (lf 13691240524) (lf 9463472261) (lf 9463472261)) (node (lf 140750441906360) (lf 137998105427980) (lf 140750441906360) (lf 140750441906360)) (lf 109412288176133265261412394) (lf 3506559)) (node (node (lf 29139004497941) (lf 1117004865827602484) (lf 29139004497941) (lf 29139004497941)) (node (lf 5973352521) (lf 101166210785318) (lf 5973352521) (lf 5973352521)) (lf 8121147447) (lf 125351439925259)) (node (node (lf 15235063971) (lf 105561572507706) (lf 15235063971) (lf 15235063971)) (node (lf 1712209) (lf 972878683709308936) (lf 1712209) (lf 1712209)) (lf 3326221) (lf 125351439925272)) (node (node (lf 4228243495) (lf 125351439925334) (lf 4228243495) (lf 4228243495)) (node (lf 6241755165) (lf 101166478606368) (lf 6241755165) (lf 6241755165)) (lf 3547567) (lf 109962706092076))) (node (node (node (lf 9739988966106397196292) (lf 136354475212896) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 55530505183301) (lf 16844587030) (lf 55530505183301) (lf 55530505183301)) (lf 130307430383788) (lf 475147)) (node (node (lf 48930482233367) (lf 136347495776308) (lf 48930482233367) (lf 48930482233367)) (node (lf 936859236700815496) (lf 138000520953904) (lf 936859236700815496) (lf 936859236700815496)) (lf 140754200477880) (lf 704536)) (node (node (lf 1368103) (lf 126452293746746) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 7969885229540465754124) (lf 1728707) (lf 1728707)) (lf 3162395) (lf 136349911810076)) (node (node (lf 1387172460461703204) (lf 9150612004428334268512) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6913040483) (lf 7969759141945038684196) (lf 6913040483) (lf 6913040483)) (lf 3424599) (lf 868404))) (node (node (node (lf 42334217805837) (lf 864785690750566444) (lf 42334217805837) (lf 42334217805837)) (node (lf 15369543813) (lf 137999849668634) (lf 15369543813) (lf 15369543813)) (lf 7449747505) (lf 136347495333899)) (node (node (lf 18143888236557) (lf 900819988146356278) (lf 18143888236557) (lf 18143888236557)) (node (lf 13691871426) (lf 138002266177610) (lf 13691871426) (lf 13691871426)) (lf 2105581) (lf 918834384642424856)) (node (node (lf 1409195) (lf 1026926275271098432) (lf 1409195) (lf 1409195)) (node (lf 53332287348809) (lf 7969930269934786052116) (lf 53332287348809) (lf 53332287348809)) (lf 3195179) (lf 819740902544556060)) (node (node (lf 12886417590) (lf 16845283438) (lf 12886417590) (lf 12886417590)) (node (lf 125909249589412) (lf 12348932158) (lf 125909249589412) (lf 125909249589412)) (lf 3514795) (lf 704570)))) (node (node (node (node (lf 106663500726404) (lf 125357748158536) (lf 106663500726404) (lf 106663500726404)) (node (lf 34638576148527) (lf 137998104739852) (lf 34638576148527) (lf 34638576148527)) (lf 991333) (lf 3219847)) (node (node (lf 3288473609) (lf 1116987274044571692) (lf 3288473609) (lf 3288473609)) (node (lf 48933703852103) (lf 118755510911008) (lf 48933703852103) (lf 48933703852103)) (lf 2056371) (lf 123151745466379)) (node (node (lf 10625756967207516209168) (lf 9150611981338590085174) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 130306155323533) (lf 74770951700488) (lf 130306155323533) (lf 130306155323533)) (lf 3547567) (lf 119852807929880)) (node (node (lf 6936768500368374268044) (lf 8412724216084984234060) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12765696388745191374922) (lf 12348932118) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3391803) (lf 8265123215508996046876))) (node (node (node (lf 10000375941) (lf 15435874390) (lf 10000375941) (lf 10000375941)) (node (lf 4765294659) (lf 1130493676355878932) (lf 4765294659) (lf 4765294659)) (lf 7315742821) (lf 3892510731)) (node (node (lf 10537312403) (lf 125351037157428) (lf 10537312403) (lf 10537312403)) (node (lf 114912455614661) (lf 1130511269750145062) (lf 114912455614661) (lf 114912455614661)) (lf 7986798679) (lf 136347495776267)) (node (node (lf 8338730055520019054755) (lf 981896874993221690) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6510223433) (lf 7674728314962298044424) (lf 6510223433) (lf 6510223433)) (lf 3260687) (lf 94568469331996)) (node (node (lf 4362477613) (lf 136347898544214) (lf 4362477613) (lf 4362477613)) (node (lf 53332555735073) (lf 12348538912) (lf 53332555735073) (lf 53332555735073)) (lf 3211591) (lf 125355869110316))) (node (node (node (lf 9740205143287027277830) (lf 136354743648356) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 13490495683) (lf 138000520839190) (lf 13490495683) (lf 13490495683)) (lf 7449960495) (lf 1032203)) (node (node (lf 48929945329673) (lf 918834384642457654) (lf 48929945329673) (lf 48929945329673)) (node (lf 1663051) (lf 138001863180350) (lf 1663051) (lf 1663051)) (lf 2056315) (lf 15435874328)) (node (node (lf 12215181474) (lf 7527172407557188288576) (lf 12215181474) (lf 12215181474)) (node (lf 14161584277) (lf 972858889278242836) (lf 14161584277) (lf 14161584277)) (lf 3440925) (lf 1008892084880834588)) (node (node (lf 34638307680279) (lf 1117018059967381604) (lf 34638307680279) (lf 34638307680279)) (node (lf 7181459523) (lf 101166210334758) (lf 7181459523) (lf 7181459523)) (lf 3277145) (lf 109963377180726))) (node (node (node (lf 112710479093893) (lf 8043645201829859950636) (lf 112710479093893) (lf 112710479093893)) (node (lf 47834058006599) (lf 138001863180314) (lf 47834058006599) (lf 47834058006599)) (lf 1657385143260282928) (lf 109955995090955)) (node (node (lf 10478164982626875818004) (lf 8412634131997808754742) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1679437) (lf 666607513118081032) (lf 1679437) (lf 1679437)) (lf 69826975227967) (lf 136347495383064)) (node (node (lf 26941055131685) (lf 8043699260418551283784) (lf 26941055131685) (lf 26941055131685)) (node (lf 48934106505241) (lf 12348293142) (lf 48934106505241) (lf 48934106505241)) (lf 3440941) (lf 85769020981276)) (node (node (lf 136352328261814) (lf 137997836304392) (lf 136352328261814) (lf 136352328261814)) (node (lf 6913024039) (lf 972891881070067792) (lf 6913024039) (lf 6913024039)) (lf 3441003) (lf 868410))))) (node (node (node (node (node (lf 548869) (lf 119859653066816) (lf 548869) (lf 548869)) (node (lf 11585104751532957909018) (lf 1130500272620437512) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 135255434215622) (lf 7969930297422576746566) (lf 135255434215622) (lf 135255434215622)) (lf 3482023)) (node (node (lf 112161729912964) (lf 900814490588217388) (lf 112161729912964) (lf 112161729912964)) (node (lf 127007083520195) (lf 16845226010) (lf 127007083520195) (lf 127007083520195)) (lf 974899) (lf 136347495383051)) (node (node (lf 12617752724) (lf 1035927976699150390) (lf 12617752724) (lf 12617752724)) (node (lf 51132458639373) (lf 7969660047360073564168) (lf 51132458639373) (lf 51132458639373)) (lf 17249018081) (lf 1116998268757737496)) (node (node (lf 11068532859376786292748) (lf 1008916274136924232) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 66526426767385) (lf 972867685371379734) (lf 66526426767385) (lf 66526426767385)) (lf 3260721) (lf 864776898818342940))) (node (node (node (lf 4630585349) (lf 13690912844) (lf 4630585349) (lf 4630585349)) (node (lf 1581121) (lf 792710508083281932) (lf 1581121) (lf 1581121)) (lf 59930564976683) (lf 3473789)) (node (node (lf 1812111379) (lf 136347495383092) (lf 1812111379) (lf 1812111379)) (node (lf 4899528713) (lf 1130500274499485732) (lf 4899528713) (lf 4899528713)) (lf 991349) (lf 119853881704459)) (node (node (lf 2886000675) (lf 100064014712886) (lf 2886000675) (lf 2886000675)) (node (lf 1062963875027648652) (lf 828753600028393480) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3260681) (lf 1026940568519524376)) (node (node (lf 8707709976289488437388) (lf 9150611993433217990732) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569931) (lf 972888576092618774) (lf 14698569931) (lf 14698569931)) (lf 3244351) (lf 1026906484061798428))) (node (node (node (lf 13221798021) (lf 126458467762266) (lf 13221798021) (lf 13221798021)) (node (lf 13624713411) (lf 1130511268542185492) (lf 13624713411) (lf 13624713411)) (lf 892973) (lf 10469212167)) (node (node (lf 10256632912558071889926) (lf 119855223881780) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 119310502125705) (lf 1130500274902138922) (lf 119310502125705) (lf 119310502125705)) (lf 16577781943) (lf 11543085080)) (node (node (lf 125905692565667) (lf 1008926169741606970) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027423944) (lf 7969930263337716285448) (lf 14027423944) (lf 14027423944)) (lf 3162391) (lf 112160655638556)) (node (node (lf 12886352044) (lf 1026940568922259546) (lf 12886352044) (lf 12886352044)) (node (lf 1585320401054597152) (lf 118753161887776) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3490125) (lf 13422362676))) (node (node (node (lf 1638537) (lf 16643981418) (lf 1638537) (lf 1638537)) (node (lf 13758963909) (lf 114357061681174) (lf 13758963909) (lf 13758963909)) (lf 69826438324327) (lf 94566456066059)) (node (node (lf 50031738724379) (lf 100064014319670) (lf 50031738724379) (lf 50031738724379)) (node (lf 58829979639883) (lf 138003205521470) (lf 58829979639883) (lf 58829979639883)) (lf 2056411) (lf 1116987273641295896)) (node (node (lf 58827831877675) (lf 9150503900445091135552) (lf 58827831877675) (lf 58827831877675)) (node (lf 14094467220) (lf 7969732111551181389844) (lf 14094467220) (lf 14094467220)) (lf 3244321) (lf 7527091322972686172188)) (node (node (lf 11437512780695877238806) (lf 136347898544234) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15504007331) (lf 972878685722574886) (lf 15504007331) (lf 15504007331)) (lf 3473755) (lf 125356540198966)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12885770304) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953559197) (lf 1130512367248523272) (lf 12953559197) (lf 12953559197)) (lf 135255433986214) (lf 3252619)) (node (node (lf 647215) (lf 981879282807259180) (lf 647215) (lf 647215)) (node (lf 15436677319) (lf 138000520839200) (lf 15436677319) (lf 15436677319)) (lf 111830139851395718072385586) (lf 981894675969933323)) (node (node (lf 35736342732825) (lf 8412697182392592056374) (lf 35736342732825) (lf 35736342732825)) (node (lf 100344827939107644646129676) (lf 74770951618568) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 3162371) (lf 1008916274136809496)) (node (node (lf 130304007577771) (lf 1035937872572366920) (lf 130304007577771) (lf 130304007577771)) (node (lf 16711950553) (lf 101166881308694) (lf 16711950553) (lf 16711950553)) (lf 3473717) (lf 900805695837372444))) (node (node (node (lf 2483200005) (lf 126457528238156) (lf 2483200005) (lf 2483200005)) (node (lf 175926222913568) (lf 1130512367516958732) (lf 175926222913568) (lf 175926222913568)) (lf 58830516477995) (lf 3383707)) (node (node (lf 14161191059) (lf 109959619084340) (lf 14161191059) (lf 14161191059)) (node (lf 5973286981) (lf 137999716040740) (lf 5973286981) (lf 5973286981)) (lf 8523817079) (lf 1026943867054456843)) (node (node (lf 11208532131) (lf 1035933474257109050) (lf 11208532131) (lf 11208532131)) (node (lf 5302214727) (lf 882806691161735176) (lf 5302214727) (lf 5302214727)) (lf 3244301) (lf 1026943867054456856)) (node (node (lf 3154468903) (lf 1026940568519524438) (lf 3154468903) (lf 3154468903)) (node (lf 6241869853) (lf 101166210138138) (lf 6241869853) (lf 6241869853)) (lf 3408193) (lf 1116978477951549468))) (node (node (node (lf 319495) (lf 125359358771296) (lf 319495) (lf 319495)) (node (lf 14161633475) (lf 137998642298900) (lf 14161633475) (lf 14161633475)) (lf 15906676941) (lf 85770362912779)) (node (node (lf 13745439023113) (lf 125351439925300) (lf 13745439023113) (lf 13745439023113)) (node (lf 119311039013001) (lf 1130514568553513002) (lf 119311039013001) (lf 119311039013001)) (lf 136905775325369) (lf 12885426200)) (node (node (lf 1026915284114751620) (lf 1117015860944044090) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107619411) (lf 765688905285713932) (lf 6107619411) (lf 6107619411)) (lf 3326231) (lf 125354795368476)) (node (node (lf 12282388643) (lf 119855224012890) (lf 12282388643) (lf 12282388643)) (node (lf 17248821457) (lf 972891874627551264) (lf 17248821457) (lf 17248821457)) (lf 3342673) (lf 15033172020))) (node (node (node (lf 352267) (lf 1116987273641361452) (lf 352267) (lf 352267)) (node (lf 125907571875973) (lf 16845226006) (lf 125907571875973) (lf 125907571875973)) (lf 7449976913) (lf 5771788299)) (node (node (lf 10404369013426299748362) (lf 864791191127326774) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 99740291233317385788735498) (lf 1130517868967493702) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2105595) (lf 125351036878872)) (node (node (lf 90068884532267570048622602) (lf 981890280339488832) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12618104419557713788998) (lf 7969876226739257507860) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3227943) (lf 8486322014807327686684)) (node (node (lf 135252279746726) (lf 138000521404464) (lf 135252279746726) (lf 135252279746726)) (node (lf 130307497435301) (lf 7969930285327948841008) (lf 130307497435301) (lf 130307497435301)) (lf 3375457) (lf 12214845494)))) (node (node (node (node (lf 1335443) (lf 13422477384) (lf 1335443) (lf 1335443)) (node (lf 35738356244527) (lf 137997836992520) (lf 35738356244527) (lf 35738356244527)) (lf 6913040457) (lf 3449251)) (node (node (lf 3288473613) (lf 1026915280154820652) (lf 3288473613) (lf 3288473613)) (node (lf 48933166964805) (lf 138002265882656) (lf 48933166964805) (lf 48933166964805)) (lf 2023603) (lf 1026932871938015243)) (node (node (lf 53330676293657) (lf 8486511180285328752694) (lf 53330676293657) (lf 53330676293657)) (node (lf 112713566560397) (lf 972852292208476168) (lf 112713566560397) (lf 112713566560397)) (lf 3318163) (lf 1026932871938015256)) (node (node (lf 130304007577765) (lf 1026932871938097228) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794139) (lf 108863999754262) (lf 1794139) (lf 1794139)) (lf 3424567) (lf 9150503880653881835548))) (node (node (node (lf 10000343173) (lf 14630469718) (lf 10000343173) (lf 10000343173)) (node (lf 140750441906352) (lf 137998641578004) (lf 140750441906352) (lf 140750441906352)) (lf 109412288167125515646877738) (lf 3539327)) (node (node (lf 29138736029701) (lf 112158642372660) (lf 29138736029701) (lf 29138736029701)) (node (lf 48933703852041) (lf 101166210834470) (lf 48933703852041) (lf 48933703852041)) (lf 8523800679) (lf 125352782102539)) (node (node (lf 11476983971) (lf 918844280247222330) (lf 11476983971) (lf 11476983971)) (node (lf 53331750395977) (lf 101164197462024) (lf 53331750395977) (lf 53331750395977)) (lf 3162383) (lf 1117018059967332376)) (node (node (lf 7449468967) (lf 1117018059967332438) (lf 7449468967) (lf 7449468967)) (node (lf 1843419) (lf 936845484885409824) (lf 1843419) (lf 1843419)) (lf 3178821) (lf 112161729380396))) (node (node (node (lf 79791760533807327459983364) (lf 15033417824) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11953832472922519257092) (lf 137999715434518) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 7449960551) (lf 12885426187)) (node (node (lf 48929945346057) (lf 136347898544180) (lf 48929945346057) (lf 48929945346057)) (node (lf 972888033719779464) (lf 1130512369932877872) (lf 972888033719779464) (lf 972888033719779464)) (lf 1153058410315055288) (lf 14630469656)) (node (node (lf 10846928735012479320070) (lf 136347495776314) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1728659) (lf 81366008119316) (lf 1728659) (lf 1728659)) (lf 3195163) (lf 9150359765465805717532)) (node (node (lf 1387172460461703188) (lf 1117015860944126048) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 7181475939) (lf 828759099465662500) (lf 7181475939) (lf 7181475939)) (lf 3490135) (lf 16643981364))) (node (node (node (lf 80999653353768227677749252) (lf 900814488306401324) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8412634141899923931268) (lf 138000118136858) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 893009) (lf 8456142859)) (node (node (lf 15944730714125) (lf 900819989488533558) (lf 15944730714125) (lf 15944730714125)) (node (lf 14631403723) (lf 1130522267685158992) (lf 14631403723) (lf 14631403723)) (lf 2105533) (lf 1026920777309929496)) (node (node (lf 11544125602) (lf 1035933475868033088) (lf 11544125602) (lf 11544125602)) (node (lf 66526963769431) (lf 114354578210838) (lf 66526963769431) (lf 66526963769431)) (lf 3244331) (lf 864776894657544220)) (node (node (lf 136352328261814) (lf 1130480481410842632) (lf 136352328261814) (lf 136352328261814)) (node (lf 1062975421309026468) (lf 936856486981271620) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3457381) (lf 14630469690)))) (node (node (node (node (lf 1089541) (lf 126457259802696) (lf 1089541) (lf 1089541)) (node (lf 69823216705591) (lf 137998104789004) (lf 69823216705591) (lf 69823216705591)) (lf 827465) (lf 3375485)) (node (node (lf 5435957257) (lf 1026920777309929524) (lf 5435957257) (lf 5435957257)) (node (lf 5436416071) (lf 138003205521440) (lf 5436416071) (lf 5436416071)) (lf 1859795) (lf 7114244107)) (node (node (lf 10625756967207516176400) (lf 1026920779055136822) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 130305886822541) (lf 882780298318970888) (lf 130305886822541) (lf 130305886822541)) (lf 3383707) (lf 123151745466392)) (node (node (lf 8707709976289488486564) (lf 9150593979034708475980) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12765696388745191374874) (lf 118753161887766) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3440955) (lf 8412697168098940895260))) (node (node (node (lf 11074117765) (lf 868438) (lf 11074117765) (lf 11074117765)) (node (lf 5033730115) (lf 1130494775867523092) (lf 5033730115) (lf 5033730115)) (lf 7315742797) (lf 105557411430411)) (node (node (lf 10537312389) (lf 136347495612468) (lf 10537312389) (lf 10537312389)) (node (lf 119310502125765) (lf 1130512369261789222) (lf 119310502125765) (lf 119310502125765)) (lf 7986798647) (lf 8456585227)) (node (node (lf 1351717) (lf 1008918473160097850) (lf 1351717) (lf 1351717)) (node (lf 101553310987325458780586000) (lf 7969876220142187741192) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3293455) (lf 10469408796)) (node (node (lf 11215908654132681342992) (lf 8412724223781565628506) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287299617) (lf 107764488110112) (lf 53332287299617) (lf 53332287299617)) (lf 3227975) (lf 126455380754476))) (node (node (node (lf 1122436) (lf 15301853284) (lf 1122436) (lf 1122436)) (node (lf 125907571876035) (lf 16844832790) (lf 125907571876035) (lf 125907571876035)) (lf 8523735143) (lf 94561490010123)) (node (node (lf 48930482233353) (lf 981884780365168694) (lf 48930482233353) (lf 48930482233353)) (node (lf 50033081294923) (lf 138001997414462) (lf 50033081294923) (lf 50033081294923)) (lf 1040507) (lf 868376)) (node (node (lf 15436406946) (lf 900825485704495168) (lf 15436406946) (lf 15436406946)) (node (lf 14564237461) (lf 101165002129428) (lf 14564237461) (lf 14564237461)) (lf 3490077) (lf 1026906483658752028)) (node (node (lf 34638307581975) (lf 125352782151780) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504023779) (lf 882806693175001126) (lf 15504023779) (lf 15504023779)) (lf 3342681) (lf 112162400469046))) (node (node (node (lf 112711552835717) (lf 9150449846254446313516) (lf 112711552835717) (lf 112711552835717)) (node (lf 56630687899719) (lf 138001997414426) (lf 56630687899719) (lf 56630687899719)) (lf 974965) (lf 5771837451)) (node (node (lf 10478164982626875817996) (lf 8486421108292781178934) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 44535388921925) (lf 666607513789169672) (lf 44535388921925) (lf 44535388921925)) (lf 1720444884832141422) (lf 8456192024)) (node (node (lf 26941055131661) (lf 8486421118188385828936) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426882073) (lf 4161011734) (lf 66526426882073) (lf 66526426882073)) (lf 3457325) (lf 1116978477548388380)) (node (node (lf 16644571321) (lf 137997836353544) (lf 16644571321) (lf 16644571321)) (node (lf 7449927751) (lf 108859033698366) (lf 7449927751) (lf 7449927751)) (lf 3457387) (lf 16643981370))))) (node (node (node (node (node (lf 286739) (lf 123158187999296) (lf 286739) (lf 286739)) (node (lf 11585104751532957843482) (lf 138001058430984) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 135255434215590) (lf 3359091)) (node (node (lf 112161730035853) (lf 8043699245025388494892) (lf 112161730035853) (lf 112161730035853)) (node (lf 13423403202) (lf 137999715434528) (lf 13423403202) (lf 13423403202)) (lf 1007667) (lf 8456192011)) (node (node (lf 12617752716) (lf 1116992771199778870) (lf 12617752716) (lf 12617752716)) (node (lf 100344827939109294114947140) (lf 74768938352648) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 17249018049) (lf 105561572507672)) (node (node (lf 11068532857727317475340) (lf 1117002666804428872) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12691792317210438467608) (lf 101166210138134) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3375413) (lf 7527172387765978988572))) (node (node (node (lf 1409392645) (lf 119860458373196) (lf 1409392645) (lf 1409392645)) (node (lf 35738356162593) (lf 1130500272888872972) (lf 35738356162593) (lf 35738356162593)) (lf 61030076801099) (lf 3506557)) (node (node (lf 1812127763) (lf 918844280247222324) (lf 1812127763) (lf 1812127763)) (node (lf 48933703852101) (lf 137999715647524) (lf 48933703852101) (lf 48933703852101)) (lf 958565) (lf 1117012562409111563)) (node (node (lf 6644097059) (lf 1116992771602710582) (lf 6644097059) (lf 6644097059)) (node (lf 5436465227) (lf 828759097586614280) (lf 5436465227) (lf 5436465227)) (lf 3293449) (lf 1035947767908483096)) (node (node (lf 3288719403) (lf 1035940071595622476) (lf 3288719403) (lf 3288719403)) (node (lf 137453652033738) (lf 972891874627551254) (lf 137453652033738) (lf 137453652033738)) (lf 3277119) (lf 9150611967044938924060))) (node (node (node (lf 7231862348606289805445) (lf 14630600794) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 13624729795) (lf 1130512368053829652) (lf 13624729795) (lf 13624729795)) (lf 7315693645) (lf 10469212171)) (node (node (lf 10256777027746147745798) (lf 1026943867054456884) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 119311039013061) (lf 138000118300714) (lf 119311039013061) (lf 119311039013061)) (lf 2039929) (lf 426008)) (node (node (lf 125905692565637) (lf 119853881704506) (lf 125905692565637) (lf 125905692565637)) (node (lf 15034097868) (lf 936825693675896844) (lf 15034097868) (lf 15034097868)) (lf 3227927) (lf 10469687324)) (node (node (lf 3691421747) (lf 9150612001129799385178) (lf 3691421747) (lf 3691421747)) (node (lf 12986944727638820388896) (lf 891820483057057824) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3178833) (lf 13690830900))) (node (node (node (lf 13422895236) (lf 1032298) (lf 13422895236) (lf 13422895236)) (node (lf 125907840344261) (lf 138002668584982) (lf 125907840344261) (lf 125907840344261)) (lf 61030076833871) (lf 3892740107)) (node (node (lf 10404224881745549475850) (lf 7379562420672666271798) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 58829979607107) (lf 16845226046) (lf 58829979607107) (lf 58829979607107)) (lf 1007709) (lf 109955995041816)) (node (node (lf 32438747488291) (lf 981890277923536960) (lf 32438747488291) (lf 32438747488291)) (node (lf 14497120404) (lf 828753600833699860) (lf 14497120404) (lf 14497120404)) (lf 3277089) (lf 8043600157037493141532)) (node (node (lf 135802102669479) (lf 16845283360) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876069) (lf 101166210727974) (lf 1876069) (lf 1876069)) (lf 3490139) (lf 126456051843126)))) (node (node (node (node (lf 1204357) (lf 136352327729216) (lf 1204357) (lf 1204357)) (node (lf 12684992669) (lf 1130514566271811592) (lf 12684992669) (lf 12684992669)) (lf 1108012517094375590) (lf 3375481)) (node (node (lf 9961593105863934033926) (lf 1116987273641639980) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 15436669122) (lf 16844832800) (lf 15436669122) (lf 15436669122)) (lf 2056439) (lf 109958276907019)) (node (node (lf 53328528777241) (lf 8486484158687564480566) (lf 53328528777241) (lf 53328528777241)) (node (lf 100344827939109294114897932) (lf 882780298318888968) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 3195139) (lf 1117002666804314136)) (node (node (lf 95119232770189) (lf 1035937873914544200) (lf 95119232770189) (lf 95119232770189)) (node (lf 16711885001) (lf 972874282441244694) (lf 16711885001) (lf 16711885001)) (lf 3506485) (lf 8412634117704157593628))) (node (node (node (lf 4630683653) (lf 13691076684) (lf 4630683653) (lf 4630683653)) (node (lf 141300197695665) (lf 1130514566540247052) (lf 141300197695665) (lf 141300197695665)) (lf 109412288176133265261609034) (lf 3408255)) (node (node (lf 1220629) (lf 1008918473160097844) (lf 1220629) (lf 1220629)) (node (lf 48933166948361) (lf 1130496976098770982) (lf 48933166948361) (lf 48933166948361)) (lf 8121147495) (lf 123152416636939)) (node (node (lf 11476967587) (lf 105560230330426) (lf 11476967587) (lf 11476967587)) (node (lf 7449731147) (lf 891813890416492552) (lf 7449731147) (lf 7449731147)) (lf 3260685) (lf 1117015860944044056)) (node (node (lf 4228243499) (lf 1026943867054456918) (lf 4228243499) (lf 4228243499)) (node (lf 6510321741) (lf 909820588183601178) (lf 6510321741) (lf 6510321741)) (lf 3440961) (lf 11543150636))) (node (node (node (lf 581639) (lf 126458870415456) (lf 581639) (lf 581639)) (node (lf 8338874188302428700867) (lf 16844537878) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15906676909) (lf 11543085067)) (node (node (lf 48929945346069) (lf 1117018059967332404) (lf 48929945346069) (lf 48929945346069)) (node (lf 972891882211819716) (lf 1130517867088445482) (lf 972891882211819716) (lf 972891882211819716)) (lf 141303956054201) (lf 13422362648)) (node (node (lf 125355399856260) (lf 1117018059967332410) (lf 125355399856260) (lf 125355399856260)) (node (lf 5839151171) (lf 76973196132364) (lf 5839151171) (lf 5839151171)) (lf 3408153) (lf 126454307012636)) (node (node (lf 12282388627) (lf 8486529217773582450784) (lf 12282388627) (lf 12282388627)) (node (lf 141302345441489) (lf 114356591919136) (lf 141302345441489) (lf 141302345441489)) (lf 3359063) (lf 15301640244))) (node (node (node (lf 614411) (lf 8043600165833586163756) (lf 614411) (lf 614411)) (node (lf 15369609413) (lf 16844587034) (lf 15369609413) (lf 15369609413)) (lf 909393) (lf 119852807651339)) (node (node (lf 1286173) (lf 9150449851752004452406) (lf 1286173) (lf 1286173)) (node (lf 120410282221763) (lf 138001997742150) (lf 120410282221763) (lf 120410282221763)) (lf 2056429) (lf 100059450884120)) (node (node (lf 90068884532267569981440010) (lf 9150593972437638709312) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12618104419557713788950) (lf 7674737328758622568468) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3260711) (lf 819740901202378780)) (node (node (lf 135252212596902) (lf 138002266234954) (lf 135252212596902) (lf 135252212596902)) (node (lf 129757741859012) (lf 108863999754302) (lf 129757741859012) (lf 129757741859012)) (lf 3408225) (lf 12885426234)))) (node (node (node (node (lf 1597587) (lf 119860189937736) (lf 1597587) (lf 1597587)) (node (lf 69823350956091) (lf 1130484879725854732) (lf 69823350956091) (lf 69823350956091)) (lf 991335) (lf 3539321)) (node (node (lf 5435957261) (lf 9150611975841031946284) (lf 5435957261) (lf 5435957261)) (node (lf 4899528773) (lf 114357061681184) (lf 4899528773) (lf 4899528773)) (lf 2056419) (lf 112157300195339)) (node (node (lf 10625612834976674545680) (lf 9150593966940080570422) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 130305886871693) (lf 792708304429383688) (lf 130305886871693) (lf 130305886871693)) (lf 3449251) (lf 1035940071326973976)) (node (node (lf 130304007577741) (lf 1117004865827684428) (lf 130304007577741) (lf 130304007577741)) (node (lf 51133398212635) (lf 114361557975062) (lf 51133398212635) (lf 51133398212635)) (lf 3522871) (lf 1026906483659030556))) (node (node (node (lf 11074084997) (lf 15033172054) (lf 11074084997) (lf 11074084997)) (node (lf 140750441873584) (lf 137998641610772) (lf 140750441873584) (lf 140750441873584)) (lf 1941613) (lf 196619)) (node (node (lf 83417800140907063963435012) (lf 119852807929908) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 5436416009) (lf 138001058676774) (lf 5436416009) (lf 5436416009)) (lf 8523800663) (lf 126450951569419)) (node (node (lf 12013854883) (lf 1008916274136809530) (lf 12013854883) (lf 12013854883)) (node (lf 5436448841) (lf 972852292208803848) (lf 5436448841) (lf 5436448841)) (lf 3211535) (lf 136347495776280)) (node (node (lf 7449600047) (lf 1117019159478976598) (lf 7449600047) (lf 7449600047)) (node (lf 1835226) (lf 972874282441244704) (lf 1835226) (lf 1835226)) (lf 3195205) (lf 11543429164))) (node (node (node (lf 9740205138888510980100) (lf 126459138850916) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97926681079912863791333380) (lf 137999849668630) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8523735147) (lf 13690830859)) (node (node (lf 18143619751945) (lf 864791188308705334) (lf 18143619751945) (lf 18143619751945)) (node (lf 972891882211819656) (lf 1130514568956166192) (lf 972891882211819656) (lf 972891882211819656)) (lf 136905708208312) (lf 15033171992)) (node (node (lf 10847144907794593103878) (lf 8456585274) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698569923) (lf 101165002047508) (lf 14698569923) (lf 14698569923)) (lf 3244315) (lf 918820090991247388)) (node (node (lf 1387172460461588500) (lf 1117015861346893920) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 7181492323) (lf 828755801064947750) (lf 7181492323) (lf 7181492323)) (lf 3539287) (lf 1032244))) (node (node (node (lf 81000833945388945089052676) (lf 1116987273641410604) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1630279) (lf 138000520839194) (lf 1630279) (lf 1630279)) (lf 892977) (lf 100059450884107)) (node (node (lf 18143888187405) (lf 8043699250522946633782) (lf 18143888187405) (lf 18143888187405)) (node (lf 119860459299010) (lf 114357061926992) (lf 119860459299010) (lf 119860459299010)) (lf 1941693) (lf 100064014286872)) (node (node (lf 1400994) (lf 105561572851776) (lf 1400994) (lf 1400994)) (node (lf 53332287348761) (lf 118753161592854) (lf 53332287348761) (lf 53332287348761)) (lf 3309867) (lf 918820090991296540)) (node (node (lf 136352328261814) (lf 74775045259272) (lf 136352328261814) (lf 136352328261814)) (node (lf 129757741613220) (lf 936857586492899398) (lf 129757741613220) (lf 129757741613220)) (lf 3359083) (lf 15033172026)))) (node (node (node (node (lf 872488965) (lf 13422641224) (lf 872488965) (lf 872488965)) (node (lf 11732417495893935570990) (lf 1130493675819008012) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 991305) (lf 3391869)) (node (node (lf 3288604689) (lf 1116992771199516724) (lf 3288604689) (lf 3288604689)) (node (lf 44535120453641) (lf 16845226016) (lf 44535120453641) (lf 44535120453641)) (lf 1859763) (lf 8456421387)) (node (node (lf 1335331) (lf 1035927976967716918) (lf 1335331) (lf 1335331)) (node (lf 1062963875027697860) (lf 891787497707929608) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3178761) (lf 125351037157400)) (node (node (lf 8707655931444491223180) (lf 1008918475173527628) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12765696388745191309338) (lf 936856480001851414) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3473723) (lf 9150566931048665137180))) (node (node (node (lf 13221601413) (lf 16643981398) (lf 13221601413) (lf 13221601413)) (node (lf 5033746499) (lf 1130496974890811412) (lf 5033746499) (lf 5033746499)) (lf 7315742765) (lf 5771558923)) (node (node (lf 85771907383428) (lf 8456421428) (lf 85771907383428) (lf 85771907383428)) (node (lf 110514274869385) (lf 1130514568285077542) (lf 110514274869385) (lf 110514274869385)) (lf 7986667575) (lf 136347898544139)) (node (node (lf 55528894275619) (lf 112157300195386) (lf 55528894275619) (lf 55528894275619)) (node (lf 123709085556937) (lf 7674737322161552801800) (lf 123709085556937) (lf 123709085556937)) (lf 3326223) (lf 100066027552796)) (node (node (lf 12886352044) (lf 8486511200076538052698) (lf 12886352044) (lf 12886352044)) (node (lf 1585320401323098192) (lf 108863999754272) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3260743) (lf 11543593004))) (node (node (node (lf 13422895236) (lf 15435907174) (lf 13422895236) (lf 13422895236)) (node (lf 13758931139) (lf 138001863180310) (lf 13758931139) (lf 13758931139)) (lf 7449927727) (lf 94561892663307)) (node (node (lf 10330573015638421454868) (lf 1035927976698921014) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 58829174317131) (lf 138002265882686) (lf 58829174317131) (lf 58829174317131)) (lf 1007723) (lf 16643981336)) (node (node (lf 126456052375714) (lf 900825487046672448) (lf 126456052375714) (lf 126456052375714)) (node (lf 14497235140) (lf 882786895388737556) (lf 14497235140) (lf 14497235140)) (lf 3522845) (lf 1116978477548339228)) (node (node (lf 65425170161687) (lf 1117018060370149476) (lf 65425170161687) (lf 65425170161687)) (node (lf 15369789635) (lf 891813892429758502) (lf 15369789635) (lf 15369789635)) (lf 3359067) (lf 12214517814))) (node (node (node (lf 112711552966797) (lf 900814489246040108) (lf 112711552966797) (lf 112711552966797)) (node (lf 98530627489893313900199942) (lf 138002265882650) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1007735) (lf 119852807700491)) (node (node (lf 10478164980977407000588) (lf 9150503894947532996662) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 44535388921869) (lf 828743704423596040) (lf 44535388921869) (lf 44535388921869)) (lf 14093884496544902529086) (lf 918839882200645656)) (node (node (lf 24741897609229) (lf 918844282260521032) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769417) (lf 107756703186966) (lf 66526963769417) (lf 66526963769417)) (lf 3522861) (lf 8043645193033766928412)) (node (node (lf 34638576115739) (lf 1130493675550572552) (lf 34638576115739) (lf 34638576115739)) (node (lf 7449927719) (lf 7674737355146901635140) (lf 7449927719) (lf 7449927719)) (lf 3539307) (lf 1032250))))))
set_option maxRecDepth 524288 in
private def p19669 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3342513c01f154906b655d81ad038629da0d6cabb035a034404c804919fa151430c851f0386289c00f80529577034404c81a900012a960798074842b08542788107035b01240688abb19fa151430c851f01a20264024800100a606a40d681b500462a940c58ad09577034404c8001035206b453b818b14e90856278810701de034404c804909ca29cc03580a719fa15142a485470c321804306851f0a76155c07380e9042a2afc61f82f519060c5455e8ac115760a7c0128054842b01ac24d848f03de2ae4492821505ca023a687c1af034e2b4a686c049004a0ac402a4cad836e2b4264acc95154531d60ec8c74990f0fe40ae4c7d844a070a2a5cc7d02aa32b45454001809200042f5857102aa001c0018c8680030124293854b000124462728911042e2372685ca95187e2a4a684c22502f206fa683cad303ba296a651cca30aad3236492892e991700340478c8b0a1d2a965528c8d158906266838a84825f04bc0c44d0784022b42682c2f915ad062e0c581729a0732845614cbb9976023a2a0c537011d02de0108049013203c402a8541016d3406562820115a533c6678822c831306240ba4a9d9992045a406ca9d1019333e0208cce948308040734a3b809202446804a17803e008451d8a17197e2902680c07500aa33fe663852c99fb029c0624cfb87520d341ce4ce599ca023a67cc217045133de13483ee8b3718842cd4cf58092026408b80c519461592299c5cd0b5214ca679c243050d15de2bb85eb0a6132fe0c98cbe99e314042d74cef826a05da676c3b9076d33ae2bb800d0bd6144a674c4eb0c22188430f4ce784de0fd2672c6010a752a7654e8a5301ba27e254ec0d501a627f2406ca6b153a034450946138c5e178631085e08a03185430944c98ff6219c27884ed0a02085c10e880d0fd208cc0f888650fa61b7425284ad039233940ea85910b66185c2648371070a207c62d841b10b1339636e84f1015e02cc082875099ab17542f986328a031fec43384db107a12dc280862f0c42166c66a4ce3895207240ea4ce185f22b7a66ec177158d2496112892519ba255a66fc92f124b2494109821d12ed2496492821711d9337610c88e099b712dc2804cd98392074a66bcadf065e2b9a66ac20503921f4a2a0c5410c361482669ca75085629fa668c1a703522aba667c12d029128de6678a37142e03c450d4a3781ee03cc51b4ccf947229bc07a8a1c998705ac0478c8b0ae505f60be8cc3144533362728c3f15da298400f80d100a5332e2728acd187e2b2a0c0c01f00ed05f60c0817d154533262b28cc78c1a148a506c4e5141e30fc5064ca189ca0cbc1988abf187e2af2064c04b011e328406445998c5a1662576c4e5187e0bd4516831315d9331622e8976998705ec50f4cc1957e100c575452b8c3614aa60dc48d09d6306c303451d8a3a140265fc03d010132f6079808f00ee32ee29a86190a5132e64a9845712a132de2788033006a042265ac32f06622baa659c539011d32c630685bc995f01340278abc995b047c0bb4c8389ca320a655c4e5065e0cc456b8c3f15a932a62a380c4994f029c64f400180a600040624ca5806a017264fcc9f011d328e30685469023203422b88109943151c3068538993f14ec61a80c4993b10ac5314c9b80d601b453a4c99807a052264bc6190a893256025802301320344649c05318f7023c63d851e95d3048c036831906262ba45798031047a0032648c61b0aa9323e0d28c8d825e05da2dcc6190b71322e30d85369913158408c4c87818a014c2a286190a3d321630d854099070c4c17a45158a2a15c2640c03300b931fe31785f98c4217e20a8c571011e145429e414b829600440a84c7d824a05522c0c1bd011e160463dc6190a69293607780f101e629345198c798076020263bcaef187e2bca63acaad0c0704b40ad45198a32180a639c243051531c60098019029118ae01c8c2a89ff13fc28ec62b0a3a187630e84ea98b712642cbc26906bd146e28d85968273316c2cc4137826e04e42514c6f871e1342636c3b1021e0f02635c0e501f51626310858898d30d44633c26506bd0db625d827d06d931761a88360878713ac1e18c5d0c3d3196261850703e21352098c1310035318e25c850098c304541154c5f8b56164e316859298bb18842f7458b89ba140228bc58b0456145c2d74c5b8c5a161a62cc1d5026713ac099858a98af12942644c558186078a304c6090919177e2ef862d0ab1314e31685de98a3145c2ca81e2989f12342f186150c11173e31685ce8ab7156c626c6150b15312e25f83771893030c1b74c47892e3082622c44d04de0c7a621c38d0a0a1342620c24705e130fe12382f8987730ec5a2829d168130f628284d898770acc1508b3e987302fc00a814e986f082c27c4c358c021522099c6150c4504c60988133094530ce26084d698630b2c02f4c2f872213621e6c3cd09f130a61228c28985b0b0c1444c2b8592017a614c31105e1309e1618286984b13ac114861f0c4216b2611c20f09f1308610684f8983f0eac27082e3087a30761cd84eb0bbe306e316861c983313ac2be86050c49305e22884f8982b0ea41ce4c138c5a18aa608c4a509620df42644c0f894a12cc2644c0d86a60d5400d445b88b2116c0474c0b87523026270834d07350c1e22183af060d301e19b833b1339) (ReplayFast.packedGroup 6 0x29ec012829900a9088e67e81d902b5077e13b800119de0cc4194845b150a2b4457c8c8315ce28cc1008a9f14da03cc0bdc0d1035904ae66385ca825305ec569817b025232ac56c4129800233bc0bd8ac5035e29dc10089ed1936012427284db011e14dc30d85550ae617040ef8ad5187e2b5c0058ad90856255c4a3816f02da0bac27d8397073204ac094844b1835002e0d782010012002c07682e702dd077e0008cef193605ec56281af0092023c29c860d0b7a139415281df050208e411f8d0483bf0ff456c417b88b22a7c024800108b233bc0aa8a8f193614c4545842b11da023c29c860d0b7a077c0bd8a6e83bf23b402484e508ca2a5461f82f9152608e4122828105322a420bdc20108b200046778c9b0092023c29d86010b4e088c0ec8cef09e213bc3018a87033a05ec43c41db83be076c60d453189922a2c10087fa8a4f00046778ac7193601242728023024600340b582390856338222cc459044e11c45734459800213b427882350a4e33bc0aa84ef0a6211645428ad1036a0674096800119de0624542804902b6076410f8a6d0b4a0344053860d195111660008cef1936012422c4531800233bc64d804915ce11662c0845908c225da293c1bb0a4e2044573452783761fbc0dd800119de20440c4446781a233d222dccb515de0cb457942218a6a023a0dac227040221ca0aacd0f03562b1a0a8c151036a06dc55c4151958606cc573412582a2055a000c00114ae2974529849b091e07bc11089250a8a29b40928a4f00d606cc04c804902aa15c42f5853d0a4e023c172832b0662333453141558366055410982190ffd08860008a57024a293c0358a5d0366294c04c849b091e07bc02484e50442055c22d8a5b14da100c5308c3f14c60cbc04785350a6e186430d85290ae6152452c8201085605ba22dc125149e01ac52e84f109da06e411a8cdf14da119c4884125823e04940bb8a58844301240008a5d149e294c04c806b0936123c0f784f109da15c42f5853d044208d466f845b14d908860008a530132293c0358a5714ba06cc02485710bd614f4047856d0c1a16942ba85310a9229640928201044205bc2348a6c8a93293c0358a53013205cc0c58179144e2862000c0490936123c0008583101a23a40d981dd03de29bc55d80910a92152c50e856d0316183454585a503792aee0ee81b314de01ac024854b0ae217ac29e808f147b2a7c476c4e5065e0cc4685454983ba29bc27884ed046a06a42a488ec922306d4024809b011e14e4306856d02ae115466248e980022a3a406c001151e160c000849b091e07740f78911124a1524537456f8fda085c3ec454983ba06cc024805111d2203467e85490c0215bc2a5496d82f205a2474c06b09ca25b454988e91a2a2a62474c049013a0ca4474496d80d601242728c3f152a0edc17283c915320274474c08f0a7218342b6854a8b0b0b041a4458380022a222a2c4e51222084c10c894a83531394474896d043a24aa0c7c17918f1016e0248cd08003016c0688099009206a40c78abb000229e456980a719fa33d42a280ef01e618640c08a290a3e015465f8023154d00060c780d1035202640d98000842b115c490418f8352016c0688099009229cc55c80a719fa328467a8547144203bc078860d147a169463c818f155e06bc0dec201043d06a624d848f03de016c0688099009206a45398ab9194228842c280ef01e228f463c818f042a29cc55c8aaf040213c4276823519be24cc22b8ac2831f05e4024818b031e2ac455081ab004606f40298cc70b0516166508a2114e6016c0688099022e06b42b3821b04021804557858502e6062c0bc81bd15613286539806b00b6034404c80f3022e06b42b382010c022abc297817302f2007c03a421580d6062c65f8aaf154206bc1008123035a03c451e8c7902f205a42b98ac30c3632842a041ad814e01ac68180e68353344c0ee8a7900d62b9404c8049030233745718d1b003a007c011802514522a9c56d8081010632fc0bc83151a0e2b7c0d483270b01016e0688099009206b410a81dd14f201ac689818115ca33745718d1b003a007c011802514522a9c56d8083197e0c546838adf03520c9c63d805a9a3729e4053806b01a2026402484e509da015428f86190a1a003411c82f9076e2b7c1e8823d047e2b6c56e8d19857a0a1a66ec18114f2029c03580d1013201242728d1900aa147c30c850d001a08e417c83b715be0ee466e4d19803a007c0128a291a2e2b6a66eca7900d6026402480550a3e148c30c860d0a1a15940068119047a346c56d4ae5823e049466e418189ca0a4468c8ae303022b6c1578ae51a2b0f241db418194f2029c03580d10132012468a80c70a8a186429485611a3604641dc834305f60c640c08a289a3703c40798a43145200ec68bc3190105345627283b707922b941b48cf315b9344e0ee8a79014e034404c804909ca03bc68a81190aca183429185471a26031c14883b71a322b8c1e48ae506d20abc68b4d1985220a7c1558d1795ba33cc56d4d1589ca33b2689c0d11a230264024805a9a0713942aa861b0ac62a966768118842b06b40688ab90426086437e41ad844a034404c8049042a06b4539806b19fa15142a486190c02147c29d8d03011e2a945508cd18046014a552c0990092014c00e801f144232fc0408ab1031e)) (q (ReplayFast.packedGroup 6 0x76461f800b014e03b41008a8f15be060406882ed000a0152005ca5d14c6002c17641d995ba08040ef41b1800203840d68cef010e06c20b4ca9f15ce2934100817901da001c0b4416d8a7e023a001c0e10002139400181ad02da07640468c3f19ae080410f817b1479087e536832f14c50236070800119de326c5498a61011a034468141d999de021a0d6c1ad035e149a0d6ccef05ce2b1a0b6c00301c200046778c9b0092139404785370c3615542b9808d187e038c0b680e7000e029c0b78c9d14d905b600180e30a6a18642b084e504020daa071c5390c1a151c29a86190ac2000467781ad158d02365308acb15ba029c5204003800628f40008cef01c2021c04680e301ca03bc0948c9b009203c4079816d06560cbc5768a63149228bc57580d1197e31e455581790046048c0b485750c1a1444291800d00aa08e4148828682db03cc04680e301ca063c5268a33064e0b9416e817903262be449f816d155a2ba42ba811d8c1a1442043cccb065e2b42001c00119de000c173854a8007039407780e1025200046778c9b0092139404785350a6e14e430c861b0c1a147c2b085550ae617042a381b103be30fc0018a9f151e2a54005842b05d605b417d807302f2021c50e400381c60eb407280ef01c204a40008cef1936012427284db01e203cc10f80d10b0633f41a681d9076e0ee408e82230006108c214842b15be27bc0ed400381a200046778c9b009205bc492800303020152111c1d909b627cc573818f124a10b421281da843f28d450c8cbf0bd5077e0778a9301e203cc5238a2d197e31e42d28aa8836300046778c9b0092023c29c860d0a8e14d430c856102522b1c5458a5908b232fc64a418f89ca31da070c00119de326c02481df01c22a1453a821f0362023a070c18f000233bc27280e10446251c5638ae704ee10ac56f422381c2063c1118a8f02f62972111c0e304450386070818f03be00046778c9b00920fe4047854b958e149e0d88ae687f3063c27285350c3215841b5ca8f14ba03445524277800233bc64d81df0092063c5738ac70362023c27282f904ee091456d40e181c2088e077818f03be04a40008cef193601245638ae7151e06c407880f3011e290c5148537197e31e430d8aa702f2143c2b98526831f077c0008cef19360124173808f031e087e0ef800109ca152417c8277048a29ea0c7c00119de326c0ef804905ce023c29c860d0a8e14d430c8561031e06b40c7800119de326c0ef804905ce023c29b861b0ae61554094820101ce001c0b48179038106b60d68a8a831f00046778c9b03be0124173808f0a6e186c2b98555025203bc0c7821f146e088c100854b01da001c0528169148a05e401f808084472a2c0788a3e843f063c0778223000233bc64d81df00920b9c047853b0c02169c29b861b0ae61554094836b0402087c07685710012001c2b6816902f202041fc829f14610dae0778223000233bc64d81df00920b9c04785350c32171c28f8129159e2a2c14f80f3144632fc01d808315460bec011833d021e01520c7c0ef000233bc64d81df00920b9c047853b0c02169c29b861b0ae604a40dc80e5043e15c41b580030046285c5518a1f031e05a21b5c223000233bc64d81df00920b9c04785350c32147c3ff83b906d616f454c8a5314720a7c06680548b7b0eb4071800119de326c0ef804905ce023c29c860d0a8e03c43f78a35069a20321b5c2230ffe0ee40008cef19360b9c0ef8049011e14dc30d857301ca04a429c860d0a7618042d3821f0ae20eb407180ef0a8e14d430c85c70ada17ac2de836b101a2a6450e829f01060bec19e480d844600046778c9b03be0124173808f0a7218342a385350c32158428f84db01a233f402a811d03b20a7c4928af9159e27c4211842903b51ffe27283b68fdf03c42c18a348b7b00046778c9b0bd6160c50e8a8b0b7a2a1a2f5ca59143229542decc790b4b048c4b6458380920344063457181e62a2c543812302fe05a22b6c00119de0b9c0ef81291936010c01d8a230a9628aa10fc00119de0b9c096821e844700046778c9b03be0124173808f0a7218342a385350c32158411185490ada2a2c22c81ad0a6a186428f8129000233bc02480ef01e232fc51f8aa30076008c68b8ac90532015a2b6c2230a9200046778c9b03be0124173808f0a6e186c2b982010ae205a40bc856c8ae3088c2a48201000233bc64d81df00920b9c047853b0c02169c094811f19de0b9c10fc15b03b231f410f456d838204a21fcc00119de326c0ef804905ce023c29d86010b4e14e430685bd02520a041fc8161037e0764112821e8a970124047853b0c02169c29c860d0b7a14dc30d8573053208ec14083f902ba058408f81d902d2342410f4549800233bc29ec4c919a62a12176c42b05d914c60ff8c1a835b00046778a75009206b222cc00119de2a2c53a8049144603cc0d6ca5901a233f40d68213022d0b9e0d78cac8447077c0008cef1936012427282f505f20c4464182fb04462b4456481b704ee023a111c2390032088a13bc5390c1a16f411c801900920a646438280844700046778c9b03be01240d7808f0a6a18642da82231522009414c8254844706bc0ef800119de326c024822314be286452780251979088e0008cef1936077c02481af011e14e430685470a6a186428f80d10446) (ReplayFast.packedGroup 6 0x15bc08f412582f2126c24781ef03520e5c1cc80c900d6136c0928227013e337c1728151084e108409489e914ae076c08f4151958604a60268580824b126c24781ef03520e6455889ed15b2341c08f8925183e049422b88e4824b06a4072821705c201fc480411f83520e5c1cc84db023e337a046c49b091e07bc27684f1046a0324092808d15122a2c54f8a5303ba04a2046c1a9072e0e6403584db044e027c66f82e503be012c047853b0c02169c0a8842b084e10844f58aaf03ba023446b88f1096e14c20a8cac315a207740de4125843e3404646411f884e108446b81ff11e1017e1dc8033023603bc041833f00bd0476079877f0eea1e1411c878081c713c42778c8f02e502560008a15140627f4215820101c5022e1618060810f01ac2728ac514462a2c0798095044e046c3c0877f0ace0b946724079810e29e453f8a7300de01340d9853d150a04bc0c5817302ee0cbc5388a1b02f20044014808b00f2024c537408b800227ec18082ff14f630ac54140878002125c247806b010e022c5048ab9009a2b940a88ae719ae0474563818102ee00642038c2d07fe2b8c04b8124823b022c66b8ae702a22ae45728adf00022824043842b151e04741618277009a0004504806b1452024c04785370c3615cc030816b006e05fc553411d8116021c55c8adf15ce10ac2478a8f19ae0544572804d00022824035849709de088c04785370c3615cc0b58179023a00cc042831f080e090c15f8288823b2b8c56f84f109de28a4190810705fe03cc3c9408b810e000424d8497091e022c5078abf15e607bc53181dd023a2b340bb8019080e30b4175411d95e60804472845711c1022e0a8808709e2126c24b848f03de022c097818b02ee041c00c811d031201ac00084e5140227e450a89fd13fe27d402681dd065e00a407980930ede32f41718766823b022c0bb801902e605e40c5812f091e021c035849709320b742038289058a0afc1af408b8936123c0f7808702d2022c16182770936123c0f7816909e2041c08e8201023e10ac3bd8ca5146d047e5618a9f146629b40ee80f30ec1047627284db15a227ac5578a2314b22a2c0ee80f30ece1d843b782390ee5022e0b48497091e0474203811f040205bc24b848f080e13bc5618a6d03ba237c045831f08320afc46c4189880e30b208fc0011902280a08ec4f109de0c84083811f0402022c0c481dd15822a2408e8a208313294c533811d1431047e5678a8b155e288c52c82ff01e607743b2411d81e60bfc3bb408b89ca238446e82e311b5021e0358caf08b605440438adf15722b9c56e8ae5047e2974053808b08562b1c0c0812f154e00a4006850f0c3614dc0478093151d022e2478ab915ce2b7420180011412125c20784f1035a254407287a9194a0412043c48f092e103c24d8087157e2bcc6608214810f05442478497081e116c657806b09e2126c0f78189010e058c097818b02e605dc0838179023e022c0ec8abd14ae2a240c78aa1047e029c07980290126003408e807483b307745308a531432100c04981248117022c0ec83fd157907661ff808b89ca237c48780e50ed9021e2478497081e07640438abd155e0804215808a8313123c24b840f09e213945618a6d15de077420088df121e0624072818b020e1db210ac1ef14c6077410a891e810f0774043820114b107660ec8129840204a20b4c001140608040b442eb88de2bc216ec001142a0cbc500804d05b90b9e1a68c1e83ff07fc27d8c1a85c31dcc3b082170ec5047608e852c85bb00045008a1113fe27d40d9802905fe025c03cccbb00f1021e0ee8a6114da077c0434169800228044fc8169142909de019806083b32b444f584e5092e123c26d8acb081e076446f890f1242247c11cc1ff07320e5c27d84270842306a0b7c42b02dd088e57180a1151d019e01c806683bf077c536421f95ae2b142158ad882ab343c0aa8ac483bf10ac52c41d995a2100c55741b18b72147a0d6cab915ce139424b848f081e2b7420189c8835315140d44005800a2b420d5c61b0b81063e557818b14410606514818b158d05ee27282f882df32e422e895682d30774094c42b11c103b6100842b0ff503ae155833c81c7089c497408d80d60232002c005159d038608f8124819306ac0d98ab0811b029c0ee80c881170ff44a8408788062542005c427183500162398ac48007023c29c8cc700ad00060018091013a000450d8a8319061522000c0030132024450e809d1532320c54a800119de2a2c54f842b09ca2a3c0028201047a251c54882e1063224fa002c0030132024450e809d1532320c54a800119de2a2c54f842b01362a340458c9b151e080452980a7000a2a1c0968193193100160248023024633ac0b7400389ca03840018a7d187e1522001c003000233bc64d804909ca06b4002808d187e002c04385550c3614dc047821f19ae08044a5894702f611a454f408781d203ac053820114b9002e00080e1035a33bc64d8049010e038c0474005800603840008cef1936012427280ef036200140058c3f043e335c05382011296251c07684690aae2a7c0c7860d01e6034419382df0a22151c5198cfd15f224ec5748c7480172bbc549845b065603cc576400581de06c400080e1035a000c0948cef19360124272808f0a6a14dc30c861b0a3e15542b985c102d2))) (q (q (ReplayFast.packedGroup 6 0x2f7a3b7c44f0edb0f7467b47678a0e134a0eecb8d17b207745f444d5871a13523b1c5f307811d8619f83d08d73075435bc3f90c2e315a340c44f09f119c61c5835e847308e42c6462d838e02cc0ea4629838e0752313cc4d031504ce099818a8c4b18442c4818a8c470b8c1cd4621897e315228cc2dd0b3d11ee0ec851908f5187e27181da8c27138c30941e38966078a30dcc510c61078e0f18c570a36185a30cc1c918b110b621686308c2b00fc0424613887e059430e859904051836096815c8c17021410780828c1312d422c428387aa0a0a303c4a50c0b33a46074601837630922fec3d307ae24622fbc613073917d615a82ab174117ce19781de8be306a429045eb85da18cc2f282dd08ae0fac24084688b5f31342d745e780fe042a2eec7d50bb7106c3e745d5982611a22e9c32f0c65173628384f88b8f115c22c45c584ca0d9a2e1c4410c39170624e83ee8b7b0b742bf455f8d7201bc03686b70afe17fc210855e8b6f0d441af45b3871a31722d8c48f09a116a60e383f903a5169e21d85568aff10e42bf45a586a20d92103c217040d168e24c83648b2b0d441378364886710fc30e82370865164613483668b07071c10c81e28863076416e84308b0316746268ce28aff115c219457d8bde0efa2bbc46f08d115d62568c568ae702f41b2457187c20f7c00d4551876215422afc06b00da157a2b7c1bb030915b61c585968ad30b740ec456783fe11fc62b455f8d0219c42aec1c90411154e03780690aa5155e037806d0a9515566748c568aa70ce4185455180d601a408980fc8a970f542184549801e05222a3c2431a31151601f80828363009414c8281036201522a1c033010514fe22883228a7b0b34032424b84960924251419f832e067a29dc42d0bc60e6a29cc2c500c114de00a80be8a6b33fc03b4531847609fa014c17f0051149e0e482028a470c0c03b451d84423222289c3e9028514460638ca301d1143e121828e8a1b06b42c3450384760a020cfc31b0109066e0cf84f7033513f622081da85d7099c2268c4707dd06d617581b482d70c6404240298052048c03a857702d513ee2968425017113c60ff8423045513ae0ef832f077d07b617281de83d307a424a81ec89b7137428e40eb813a03aa05bc0a5016d13260348a3a8937010461c448d8082052221ac4dd18c5015e024805680b3012402c405580920152219c4df086510c626f8434885f137c21843eb89be10ba1d1c4e107450e7e270839e873713841cd4283894e0faa0b5c06d02d503a603580e88503013c140407580d201d213fc04f04fd055e0278282809b01340ab40c78096031a174c06f05d101de0348076860f0ce418341d5895207520ebc4a903ad074e25481d288d3137427e420389c6080a1d0c4e107410e76270839c88b7138460a420989c60822103c4e3040d0816271820488b31374281442d8c2a1822215c6150ba510a630a859483b718840ed44278c1a15a2212c60d0a85088630c8220831f18640c744238b6616c2210c5b30b450fe62d98590874f16cc2bf43978b66157a1b5c5b30aa10cbe2f985f085db17cc2f342eb8be61752172c5f30b890b862f9855c85bb18142fe42c38c0a170a11cc6050be906b631681ac846f18b42fb42318b521772113c5a90b99088e30085da843f18042b341a98c3606a210ac61b0b6d07fe31484ea83bf189c27541db8c3e13aa0ecc62509d506f631184ea836b182c24641ad8c0e1232006c513001906a6287800c831f143400640538132012402940c5809603120c5c4a919b106262708cfa8303137466d417d898231ba0bac4e5074d05be16d800482d300045064155848e0a1a0a8c001142905360008a128253000450841258002283a08fc0011415047600089f881db113427c40e787be093a029ca9d00a5032603580a501e2039a04ac6050af9023e228831e811b00ec05f408b846e13d411840878c32154a03cc001140d001603c8cef000a14f202fc39109a10016046811f09da13c4046823500f233bc0028ad7152a2b341138201126624bc22b8af2800b13b4278808d046a01e404a800500be0804064808b00f2023427684f1046a0254002805f0402032404380950402032467784f109ca125c2778c2b00c20fbc047819d010a038619f83b6811f04b40a7408789e233bc27781a10402125c2478c2b080a0fbc043816f09e213bc0d08ad9153e05f40da4087825a053202fc4ed09e208d46778155158a2b44545822700be0b0c13b8a8b13d613c427284db020e0474511405f99de2b145458227013e0cbc64d84e51596013c04785350c321584043805f076d021e02784f109ca041c6768086800b01e404684ed09e208d404a8cef000a080402e80c989ca13bc01a8033196e00e451b83230ef21dec1718776812b33bc00080951409023606480790002023450440c981920004507808d00f1032603c808d000228540008cef01da280a046c4f1006e33bc27781c11902068a01bc03700b901e60468a73009a29fc037807914f2032453b84c914de089c04f853d150a0cbc2c0817908aa03840ba408d811a01e408fcae708e22b4a071c03700c1023603c84f10936123c2768235011a2afc56b8af3152a089c0f78a6319be077422b88f0811b13b42788079046a126c24781ef011a05cc07181251512279c54f8a5303ba) (ReplayFast.packedGroup 6 0x2252543c4e109be2712542c41d0f6516be2d781d48a9f16242a745df8bbe0faa215c34d08560622541c24b051d29fe08a86e28f2f1e5c1df4a47948e302a35ec4a50d7929f60dd880488f706ec23d439d98a60e7253dc25d07dd287e22b8a1e94f3137426f89e494ef071c38849cd87ba0fca2b3c4df1461155626f89cc890f159c1fc81d3090e12142aa4a75897211624c2c34d189522e61c9835e8dd70d7c27985c08dd31ba4375837d11711ba61c183750dd11c2e20f87c4870b030c5d2437f87060dd41bf870a86f30de41be838513090de638683790e39061e1d781868e2312a462c4617875e0ea438845678c2e159a47bc3af075223da539c2f9064529c619c83af09d529be1378a6d848a0bca533c2e3060d298e26f84a909d515f62be8c0a94c3012c6534a5f896e115c2344a35870228d2524c4391491222621c888894bb0dd451589328bab175430e48119022116252dc60f1826296622b89328ef302bc3bc4a5782b2101a50dc44d1435295650f82191021294e22b84b908d1293e48583ab11f12446488862e949b1134137877a939b137427089cc946312cc5184a49888a22622f1c10f0ec517462c485d08857178c2158c4a9113110c2228888948f10ac2f148cd89c2307244ac4450882225223fc8cd08fe121c35c4a4584de290e22683ee81f7043c07d4a198166043450c4a41862a0d9a4cfc4c507ca128a466c4a5119918162528605123926664cf83a9075e266251fc1c70d71270e2528554933f267c1d589c293370ea43a448cd946206f424288cc919323241d8875e8eb71d6c1d783b10f1d22be0578c5c8eb7266c1d987a08eaf1d5c45783b30eb51d5e1d783b10ead28f61a8804500820d922d4c4a90b5128ee22481da9473071c25e81ac946f204450f4a35822a17ca492c925181d27ae4f581fe8b5316a40ff4a33822613c250cc219143128c62548554924b071c4924a2f86220d7c1a9835105f110362068c56945b12dc26d4a2b8ba60efa514c20b0b99289e25284a7119d199625886648afb17842be4a238a0a13e2510ccf118ad152e21d854a943f12e410c8458943b02bc084461989c612a430c4a1b84ce1dea50cc5170c5128561ee8a1490e712d44394a1786e2319250ac4c1080917ee2fd8c4d03ad103620686108abb304c20741398aba04e40c54a1384fa2dc2508c26707e927e621c81de92ef25dc60749c9828e0fd2466cc4d03a9182622e86088ef304f40eb4569888207fa136c26d09be10e42b44431894e137c21d83d508611af626e84ad0aa91a3e22089da8ccb0dd42aa4657888210e4466464f87661de22f5c2a513910c1e22b83068aaf10e42f54523812e148a1d1c34d07450e7e1d4839e8aa7110c2a940b781ae02da264c01f099105c619381708867009c4fc428388760a0a136c43904d9103e10c8434874f141461741d980d613940378a7f187e29f40368a7519de29cc5428497091e0762186c3a9075e1a42185c06b00da15720ecc403081e157a0c2c1850ca1061e19c83be830b06140c384a9086e01ac0378069074e076430e82c318a6154c186839f0d5e0944352830b0b6d0e9e26e86bc861706141c5838d0d1e107c35d4185886e061c0c2806f00da0c2c2ab857f0cca113c35a430b886e137c2548568830b137c254806f00da10cc037806900da30640c2847303b20b0c1854187895210dc037806d030e113434b84df0ad215fc34c4187830e12a421b86b309be15a4037806d0afe1ad20c3c1870c9e114432b4187886e01b40348141030e15ec62683a70952074c24381fe941f12dc234414f802a003c0a7412d825a057a506c439088611044d14a07897612c425b89e2931f1074503498d931a263c22a8992931b117422b898c9417105c40e496d98760a944b64a099036281e20f885a940b0eb46354a0387ca006a0b8c23d05fa0ba209ac13502e11cee39d874d02821cf2184c3af0611050e2968427028517ce2f983c694030f3c27c49ff86220d124fecc5d185127ee0dd822c93f303dc049807693eb13444f9c49306c127c61f789ef893a0d924f6c45d043218224f5c3f903ad27a62588c5693cf0a841568b3893930ac415c8c00824b05bc09246b78d6e338a4bbc6110b1218a24b6c2b7057230124a8c3dd07e110362c481d688131034248840892970d7449fcb9301a22ef2499c4ad08d124be228807f064907de10681f6924b1844488c58903a513ee27d80769203145c6714215804a015412b82150a4123c61d484da91db11043b14767898607c43b348e98a0e13420d8c23b036108e611c81d284ab08ec290821504a9239626084d091c3032c58548db91b6034406b8b5691b72d740668b7a91af2c4c0658b0290f317542f6487388ba11a2408c229101b108c31a45e7841e179a3cbc79718951fbe06880d716b11ea622783f68f2f173c2f647938f2e0dd43d045e5807230c21b1c013003230341b145df85ba179211bc2370b0d03f62ef80fc8913142461b42d5851e0b52031c03500c5120e1c78c66860f10e4183848909061e161f58c7f08d10c1e21c85eb060d1e060838105007602123bdc3dd07dd1de62258073061f0764161830e860f0ea41cd41ed875e07b4183426d88aa0f5c1f541a1841e114403f81a084bb0974136801a8eef08641154775807e0222099c4a902651dce5928bdd0532)) (q (ReplayFast.packedGroup 6 0x280a104cc63041111ce0dc82348397030c0e5422d88e608b2576c38f18d1072e10e81cb15d904ee0ac813a988f06ec406c4b7042e33e4406858a873b0eb4072839c980b02bc0824b9b87ba2b8a558c37d15610dae1b585d696832d0460249e188ae11744f049e393c611544f24b2b988e2caa59acbc31736034459a4c6380da330a2a7c0c30a9d178e1d885e298bf2ec45c380d1164930f61c68c3c83c3317c0f04625843a21da2bac6250ae927a61ba89e898b3085c0c0405381a2014a569c0d715a52a26133892c8497092c143495f88ae2a2228cc213043a257a217c42f0a32080a62ac03b0105153e05980df0a9e18a240ec81d0822106440d481d903a107442b4c25895230925abc20f02092c2e00b8013017d2bfe449833911152b6e19f832481b72b6c57f8b5701b62c2a57fc0d5019e2bfa628c509189708341194b4185320aac5a04c4988a20d12613c44f07e925e624985968a23029c288495382ca25d237cc39317d11bde1c983608643114419046ef8dde1bdc10c821d0df108d610682348a7300d429c4921862a1852475c3c9069100e601c805c8a070ca414985028a63026406e805481370a4c298405b8136016a46fc2c102a9000e04e8002848f091c61342bf857e019a14cc299167a0a7c601429985260a645a2470791d6254c10989208dfb23ac10c821711bd1bde37786fd0e0d1bbe37786f6885310a44bc4b5581aa036c06e8b54927f24fc59646f181462b7a377c6ef0de11d063a08c48900f08742e94741900e04540878740900f201c086874a98931b5c36681130d810dfe10c837e951f137c33245df875e2a3a23fc0b308fd170613485c10ce116461c58590887b0b8c21e85df073512562288c22880b125424f84048c0311143004a33876228ca623cbbb01a22e422d7c1c90b5d30ee22784889873087426d4c3781e604620e8c019002e07424f7c26f13de2b8a617c4df087a0ecc0ed4c2d86ae05d24e4c44f04e62722615c3e1028a2b8a614cad514e5307626f84391385306e1d881da98331cbc19c871889ff115c27f4c158632151251dc09d147513fe25c84dd043a13fa607c4e31849302e01d801b017602225f9c44f07e12fa6137835e89f3139427c4033806602125dec03d01092e3e021835e92eb08740e582028c470d34311492d889a0fda127c2ef049d23ae4ba892d043a23aa02bc09100ad05b6050816c96132c2442d841110c12ca642d87d502821f02584c41b082e215a0f3c02300a905760ae80dd01a22e3a0aecb0901a62ca209bc16102ba079c09b4b99814e031a055c0ab017d045e068811697270c445364b8d84ea005c05f4b7186d20e1a5b4c01f00a92d8e41680730f792d76123828e96670dc4492442d885a162a591c4571266294c48b4b05981a0d7a57cc313068d15de2f7862f0aee0efa417c439088620ba30dc4b90c3610d2001c04900052b4e01080a501e202640748ad300a92bce196823f04fd2bc615d8cf28d6f12c435b4aef815e1692576c4b70c3606020f6c44303d92bae4068ac488072fcc2018bee95d303940c446b9838e1ae2573c1c904091ae61c186b8822f026408b8cc900a917c62f8805695cb113c4f783f48a7f01fc29f4a8988762a22571c44d19cd154e1d78552940f113c503494589ba2512513c4a9144d23b625388ec95bf012c64f4a3b8556009402a4a05894e28ea2e9c3bf0ba6162a2adca050ab6338a35cc0b30d7116be2d78ac495bb10e422189a895b72da459980cd17312b6610b8810958317ac5608b3c95af072410b851695ab0f7c13183ee95a7324429044b5895a12d2377c2170ddd102e262840a958f0bdc0024a0787c205141f84979958e25e2257ca07095d2b461d787c691c31f2c17187c6830705940c148db91b62c644708afe846f08dc2174549839215224abc26f0649251627184df12ad15f61d4857c927b098c1a98364927724ec4a283ab127924ee1d483af12752b3e0b185268a93085c10245238056148a00ac0150a912b36122801a95972b245b18b0501a22d6a564c8d3162a035c5c148d38196033459142f191a621b20bdc17b0009093612682f08a2f145c0e944b5940e12d22c1c4b90b052b1e4ac8213124d2b1610b822a95870bbc18f4ac1852e2d02477c493080d23662628abf094510a621488ee86ff085c46c437986fe0de2469c8a502ca234a55fc1cd157d05ae01f816a957f073c00d48ef926208744774abd981a006c05d8360864301fc19046fd84261bf2214c219042e238a056c4290c6102ae05580ad09452aae2568aaa9577085c30449b9875628b2257c4af13712ae619d833912f526de6348265067e0be6633835307a213cc17c831e84bf0d4c12f835e896b12d44db4ab181862e62557c4c5080d2ab61a68c48873b0e7430e4aab896e12e44834aa98982017e282805e8bef12dc1a685f708d11d8628283910ec12a9e396837d135d2a961ba8aa387061c7a550c1c7154228c2332c4a50cc92a861b88361015e1c42501c3e314050a0e12f8364847308e41414a9f84a20d9a44cc4490876226254ec11509e12a661938c8a8a6714cc19e4a95873a161a51bc21908ae28da2e8c1d50ba20dba549c4b7069a17dc2c54a9190520eac4204a8f867217ca546c1db10f316b44fd43c186ee12dc22b887907812a2e25b85d495130f5421748958872) (q (ReplayFast.packedGroup 6 0x96c4f144778dfa1c1a21ac9af18221cb2209c4130e3d10361d7871482930e0c1d78716801f003c0a443a18d7a1812114c22907620ecc47c42298eca0ebc3b44213954a21320f1c74f076620b2022c4b109662412020c041008904de13781368083010420f84c703c628241ee844f140e003c5f98ad5027a2af43858b330fad078e20f840d149a204c020840d03c6107c1ee8a07139230343ba870b0fae2004550843510cd078e01b841f0082103422783dd17e6084c09e870b03c61f5a109c4c7091207e4071807883c728a44924041910a107c01b822908ee084c02081c70742078a114c229083e1e244428509098e28245268477102e0dc41a283d088ef1b9c45688a903962282114c41f098e282452684af0a322214114847709661c3c1c98c57147e1adc30880af02ca166c62e89751331010620f804106fa20523c4c41f098e282452684af0f1a107c2638a09149a12bc3c588850f120d4449d837111de29bc0ba493b8966296c62b48ef87ba27341b3835f199e23ba257c41f0eea1294257861d1826208c52c881e910b107c3eb478d8f1a0ecc4c148138e860ecc4094817841a25dc49280af027a042c30a89cc8c9f1eec42c874d1056137c32747d7806e1f6a257c439088a2212206c4c714110fbe1ee8ad5166e0fba130c26114850fc61ee840687db04f424f4159876215da09bc44d13e224b405d8a5482630ebc54541098872110c4d34037910600dc08480450b2209a41c5867106a6329416a4109910600dc09b844f0262164413489cd199e0422098c883026e113c22683dd098a0fc463883ed002a04c41a58351094a107c40f8817183e204a09bc88307ba131456a800f07de101c55f826f02b224dc5638a9482130f745574041883e1b3a01bc041006e04da020c041008a220c206837104d2127c16a80190211127e1f9849d06bd10360208137095e127c2068883008201141348365092612840f7440d815e04f4020840d0aeb105c3e8449f8082183409b425d84ba290a09bc8830082011413483f3093e124412e81ef07e6125c24e813684bb124424f81ea8213005c0098c71089e0972022c41f1415010644183dd008a2de413483f3006e0b641b8888307ba13142038b79110609a402282d3050a0f741f9813d0eda13dc27784371436056446c803d008228f408487d70eae26642ba893a90cf10e443347d7890e1af43eb4b7991060f745bc844f140e0fbc56a826f152a13945634b7986f2131c1c9888307ba13141f880e318e205342038159199e2a541b343f187ba13141f889cd09de09cc1318a5711b104c61f784ef02612cde2038159152b0f7413988d8808b220c022844f0eda0f7422783ef04de0d02022c883008a286c1a34045868211344a883dd148601145bc8148801f003c13983f787ee295656a83ef093a125c248813084bb09742b883ee945320541ba881887ef0fdc1f882730ae1262610b8a2c92ff096c55e497b86a205d249cc4c503d524de27283510945236660688d8926b09ac16c803506cd24a664082d291eb1274501836091cf2e5c0688b30915f2e3c1b0413182620d92441c41b110515ce135857291570d341d68a94914f0eb4631488390ba20e436c8c110c1e304c441440b82b2102a441ca5910b121fe05d801a8aef12942bb45df8886177a2bbc57710fe076a440c665107121fe23a846b14b91e2645588a70f111e2e4bf83b30f1511de4c483af12fd10d623b846b14a9081610e843501ca08143174875841e01fc083461b8186186a28cc937075e24d21bfc5090469084e10988e70426146449442139272084c1bf88f490d72e7459b80d117890e8636780c3102903f607e83a08d6f21ac441887f10ea0ea435b88af1101153e08783770a9d2406606836091570eb41d9897a914f0eac3c3454b82ca152a2e8c4bf0ba108a645583af114d07460e8824a83430434059890082c708a40b181b90341264e2288a288eeb137c26e8992811302243ba803b06c9225e23882288f6706ec3d9470f8e1e225a5bcc159155d022e0fc808a8ba3030c0e385d0962f2c5c5bc80d5176d27ce621838d13e531be2278c22878b04541e241a5841e01fc22881a493e3113413789f098d7099c52146eb84d20e3c37584d094c3124c1c785969413298420d8a0894c3263c41043a580d62982126c3a50499318e0728a92895b12c42564ac387160d9a4f1cc0d06c927863e081bb101d16a626e85a8930f0964561470f86f2262c1bb870e913327844f1489786f21c844c383811361122e44c8897087e276a22dc355017d08ae5f4849d15c507860f0822a840b166c2f082050916116a49cc37f12712f3e314855d8aba161a57dc0d315f52a560728a9519c525364a683b10ef92ee60898ac4976b2ee45da8471179d2ee623c846f177129ee24f81cf14f530de03e80be985b110421c8732980303c45624909843a10d2256c4b3095a24225ffcaab097e249a177c2ef1859060e21f81828c470eac31149b7871626da04dc32901352da60488b6880af007c02b44af898e12ba556c2cd00c5121e254848688f7111423d48d3896e2ab2067c0cf11a512be25684ae933f07344cf4131808204c25a0c093186d09d601f8245062a09d214ccb4105320a8c14d829516752d065a08bff055e0a9c59f4bff97fe0ad459c4b4196823002501c0bd0176) (ReplayFast.packedGroup 6 0x11fe4c08339131511d638483390e1911ae19d83370e2510f621e8b2486f30de4387442d8dae1b4436a8a670dc10de61bc842c87fb0ff41ff840117f10ff65ef83fd17cd10f65ef829f17c510d660182b71679103620682b705522cb2216c42d07020dcc390442d8e5e0dec4d8441793ae043c3d6440d96620ac45fa408193de09bc226893d14e600f44f18c2b01010fb61a883e3808a09140ba43db8e960eb442042ef85de2afa1d0c5491802338a1cecb5d063d0c3e128830e870723dc5274121869a04821b7c44f0a16308a1abcb5d05a10d3e09e80af13dd0c9613785b6834705dc0d142f993de2b8c05dc0bd017615c2141c0af0ded099e2588bfe84c314241e8425987be0982127c3530505084e0248c9283c7137421641d3809217c20d4c44d185104ce1d5843c824312a451c410989c604ca03dc44108722462023c01300fa010c539404585e625ea020c07b008d003e084800f0082220c20b82f9006e09a41c585c10b6e127c3e186c9089a1f7c3f0813d0fba0df41d58486801f220c0848417006e003c09b81210352245447e891f008a0ebc60e41a98242220c0078137008209a420b82f9021200dc4e6813d0f861f8c3ee83af090d0486441804104d2105c17c8109006e0dc4374849f0b6e04f43f087e307520e82084c9450352042420b841b0082074c109812104ca078c39686ed075225dc577872483c7010420d8417021206a40e9812104ca12cc1098c570c1e173c26381e30752093c12c80af12ee177212cc0c309660d941a5836e849f22ec35e89ac8243084c090840d0e5904862598c570c1e12940f183af132a268c45886950d2604820f1c4b318ae183c25288c70d561ab44e889af0243071c4928977005a02c409041d38212003c25981d31386283444a8657041e01fc50e897683a706a4084841b00821ba40e9870b154e0e0c61641d3821206a420d8a0d094a076c30884350cca2a8a0d4c0410716042420d8037098e1b640fc8ab1107104862c980c30c42079409081b3009a15ac0d483db069e06b20a4c3e3050a09641ab824e8213105c02082f904ce042413489cd027a052426f84e707421f4a0a4c041021209a450d841705f2099c0a483710dd216dc0e98a910706185a0a4c041082e0be4133810904d2273409e8a1b124a181c56887cc8213010420b82f904ce00dc42781090aea09a409b83ed0292078a17cc43910be286c41742678082099c1ee838b04d216444bc876f093e333c20342cf8f8e0eac3e54267882e010401b84c7071607e436d8ab1107508a627984f50339078e4bb8925015e04f41b2849d07e502ae1a6839c801f078c2ba81e30212003c02084c70bba0f741c5859118b625e449a80aa83c704240078041098e0e2c16781e3021201041c5800f126a099c20d82290c9d099e1c5826518d20be20f1c041006e131c20b81e31612217c3f3826909be10e40e941e388360424020838b001e24d401b82290db2099c41c832506fa078a192c76b0dea12b423f42cf961216441348b0b051e0b3a133ca0d0d6e2252114c38b0b220f7462d89790155078e4a28a30821304243e9843909be010400781e3064a1d5c3e686650f91078e2ed8109882e003c02080370452099c19281e3021215da114c267008209a41ee83f3027a286c3b7888904520e860208269006e11ac3f183a110a111ae243837507061b4a133c0370082106c35c860508d61ae423a879304cd11ae20d843908d6274223ac76508ea1c2c1b88c69150d11d623f87650ace1cca235c41b087211d423587688c0b00dc020841b0d72283442c884d09be2202192c269143611346228605064908a6134803714362734114813d124a0dc42db87168d731b9c3ad457784d20fb63f3885f0743137c0e942678f4a159c3b5400f8aee01041f6826714860f84544844d0742003a1f6c57700821ae41f687178dfa1d141d587488dfb0ecc1d688268d730e84444857700820fb42aa804104d2129430e8c1318a61ae40e987d314b222d445f862311891ae601b87df0fc21f7431187e883a712940e943ed84d20d44338834683a707fc51881c707f20dc41f681d28aef0e841998041006e22544a2841b0aee0cfc35c86e78dce1d741d888c68dcf1c5c13286e70b8a31a405789770dfa1e4a373c71706e21b9c4bb872d01661e8238bc91307621daa35cc6b90e2e1c2e51883710e3e29da35cc91d1226246438589028aef106c2bb864f8e9a0ecc41545778742106c4a28895006e129430e8c130aee1f4c44e8a5311a115de1a38041094a0e8420d8895128a18746098333006e193c53b80af0aee2b0a327c91d14b224622bbc2510c9d0e8602085770e0e0e822bbc3a100820cfc252841b10b21d34415885d185e115c3178932895b240c1be86f4874301041d08037095a1dbc2ba8037082e1f9c427874f0d721b6a1d0c41b042600dc2bb804104ca106c19983a10dce21321d0c037095a251420d83a1183a11ac4e8876993ba29744d9457788360ccc3ad85770e2d1d964898919151e240a2bbc41b0eb6283401b8945095a28c448e89130aee240a38fc0af0b891c5e3e988c711762344385c45714b91c1e22785c08dfb0ec41d689bc8dcf0ea41d8879d0eba1dac35ec5a5015e25da35bc26508a2319c2e28c6906a60d5461b8a728c0b2d74494451984ca0c92257c0bf0036))))) (q (q (q (ReplayFast.packedGroup 6 0x159466380771a21024617d83150ae20cf203bcbe3056a01da015c02b175901de1ae8be480572ec408b8b25003e02440158bdd00e208c407783b90b862d0408385650ac613d4663852b16d201dc14882fb068a0f442a3843c822f2ec40f48be3046200ac5ee81170afa2f9407783b90b860afc5ef829b065200265c3811906d200242b041e9805618ac5ee4117812e18ac5f1402b8056024c5d8402b81de08c41dc802b17ca045c556853900c62f8c5ef8291065214ca08bc0ef0772170c5928bb1023215946638d0c80572e1c13f836917be08c401580ef0772170c08b80770a5e087c08c8bb0822f314401580ef0b862acc55a830306020c145f18be1048e05545928bb1052207a426481170dde180213fc02b01de170c19885bf0a5e09fc03b8bdf05f60c045f08c41072a14445d643318b8618c213fc23b052a09fc1988be6818f2da4048853480b32c942e18058801316e464b827f0012031a373c2fb060631545a8454d80c62c92118c23108df11bc5f1438982aa2f8212ac05d164908c61a3825504622f7c57885e6846309545f285c30dce2f7414a8bad170e029c1b480c70a9a08c400783888dcf0c445f0825517ca2e1c15083690b862bcc2df8631986a189e5cc8bac84ab0bec1ae8bdd155a2c9412a8bb08bdb0da45c345e78b6e0eda209c4130e41095604c8349004a170c14882c100aa09545ef45c38b862ec2237c46f17cd170e2e18b25170e032c6528b668b87014462f4533860614cc291457d8596018a2bdc00f0dbd15c61938be08a6f0d745ee44e995e22f7225ec4a70b85120603f84510dcd10be25e821908ba2042101c45709d2080c2178421090214da0c1c1830c4e15ea175c50705d514de31a85c68a031ba431744f99826297a12cc25902f5135619d857c892f142c24a41a5895230940ff81b907f2179c3bc81a482c7179c0578ce30b0e16242cc85ad02c6149a1a7cce3069e062a247c4b9043a23c21fbc26f089a0fdc00a875c878b213441c83c50e9a123c36c849718d9123e426848f10710f1641c83c5092f17b460984d4878b20e41e284d510b620e442686310a0227a21e2c84d10720f144158187091f0ddc36c43c5909a20e442e848f10360dcc24b850710120cec26a8633065e0f1436c44d594be216224bc45109f1123e57688430db20ddc26a4407801e10a21b6c37b06d90f1e5158a0e851b0a44146416f8ae621fa0b4c10f07620f1a008c0110a6d056e0ad82a5053a2c820adcbcb056e2c7a0a8c00f1131049604c809d170101862b88a4280330e541db401382a2004c0308017003204940b78acd02d20a5c08f41518026018400c8497091e056c0a884071319180e1ee84c10c06101a3ebcaeb18b1156e059810f0ab508de21f8165046e338a3e3c78b10110e8621183f908420e823d2c1f3098607f2312c62510e11e8610e89168a0708742e944a59012045442642578a06104412b42358a0e08d2144c28909491e3e3c7829705622c7a3cec44d14211e4e09e810883a3074414346e5895227aa305c6e502ca1bea0ccc03d0c162ef40cc83cc81b30c9c17e80ea819f2b2c5aa8793019e0364583479396aa2bec57e45498a9221aa3c7cbc7054a2c723c6c7e3018620da05ecb61164203345c04041817a01023c5c1bb0f751e2636281bb0d991dae13e807316a513e610784f9076d0f861c78c64828b113c1f0814507e91da624e89c918191d9627289928bc70ddc2f1476399aa21ca0e7c4c3039d1d76137892c8eb712a43e747578dbe214c3a98607107d1c1642983b10ea51356132892f0a7e0ccc38241cf8a0a13520e6c4a1039a073c45783610dd602fa396c7d302821efa392c41d0d9d1c7e26e87628deb1bd4362424f9616093a38ac8930dca043c3aa44b5896a162a389c4570e1f12dc271470d88ae138a29dc34d0a751c2e12f8abd04e202f41b3470989ba13aa382c2db0af9010613880408def275c1d789aa8deb050436346ed88ae1f4a375c97f1609116e633845b0b891ba62c486c28dcf099456d4053804a014a361cc0519c51af619f838b07a10f6e1ed83b113351ae662a81a28d5b071c26e87108d570d844578b8d06bd1a561378b0482770f9409d469394c21baa12ec26f04b9056625b81588d1f073c49c4665888629c229dc4e10a750eb625b8c3881fb0eb407e45d3896e174a32bc1cd14f5193e0e381c90fb104ce1a681328c2f1c543c78607132918460a087bc8177127405d83648277073409d460f984e02ec572404596160112303c37718d918164dd87991286081448345f586721b420dac4bf036917c62f88a90810302bc040459587aa0f5c42b41b5836a2612040c595010117c61d483af104d17ae22284431115176e23881828bab1eac1d889d48b830f540d6459388721a3a2bbc7550762224a2bac7a70762274a23ac7ef11ad11ae235847486af0d5c18f456b822a04343d144c7898e15ac08a87a28ad71c1426387828acf1b0c1d8872e881333bc20445498a9203740698b0c8a932c6c06a8b7c89cf1cdc22b8738886b10d436144e389ba175223fcc0708fd131e087810d12dd12c62218441134912b62148b2a886b1cbc08987048573223c4498871113612fc2e942b3886a0ae415682b31675129656085eb13cd127e19d8337105110b621686dc890f2e9c2fa8b14886b10d415482b11689) (ReplayFast.packedGroup 6 0xf7c1fa403b90ee226c10b887c80631f0c3d881410fc900be37a86d8805705941018612804f0ccc16d8c44804b0094504803703ea00dc0e2841b10121f943e384b30db220e41be8beb14420e2c2524025838a052c4f08b2903fa2f52010c7d30952187c3fd401788522eea004cbb1004a2f84004832d064e2f7c5f1803109d100265f38bdb002e2f940128be100de00245b381b700622f740108b51004e024c017802b00ee012402a402b80422d44017803117ba005c5f28af105422f7a010c03117ba005c55b8021052200ac5f1816b182a0c6401f402197b606dc00b8be5004a2f84037800916ce00ec59280490042026402acc7b0a6100ee0188bdd17b606dc00b8be5156e0afc5ef804f00762f8c0b58c1506320b2401fc20f18920f341a1403b804a2f8403785c301420ef40b6851d044e03bc04885448063005c0048a9e80572f9414882a705362f746798bde802f00ac0188017007600bc02c843c807700c447540178b8600245b38017164a008404c80550a3e021c64b802517c200ac5ef832d009e01bc5c380a3018a08845d68bdb0436032200bc0170062019a017c00916ce03dc01d4017805e00c400b8348805f00945f0802b17be0cb411f803117ba005c017803f0502013c0378be30142150422f8be6802f2f74018802517c200ac5ef832d00122d9c2e183b907922f8c05082fd002e0cf459285c90a5610cc02cc27716a100fe018802517c200ac5ef823f065a16ec65885cb005e0ee41e48be301420bf419e402f835600945f0802f17c60d0c17d801905d100be0d5802e806300c4148802517c200ac5ef823f065a00245b385c3058e0b2c5f18b250142008402a851f0b720ff41404031804a2f840158bdf065a170c5ee846f059a2c9404c83fd036100be00c8170805700945f0806f00122d9c2e1854717ba00bc11e802b17c6028419382fd00620a441628b251476085428f83e9010e2f4423c8bad17b204bc05280c90426074c0b38bd6806b05d41db4031850e0924004854706c900ae1e48584804b00245b38085176200945a880f70076237c0128b51176200245b380f7007600c45ee802f010a170c01582fb0a7a2c943b980c6804b00945ef8bb1010a00245b3815505220b145d68b2515a60e5461f402580122d9c5d88bad00d600941898be305f600c45ee803517b606dc5f3403585260ca411d804f014200bc1108cb30b6a32c412b4025806a2f8c5d8808500122d9c01f802517be31040aa8395058a2eb45698b24804b00240128b250a862d5c0194025806a2f8c194803117ba08ec027803f176202840048b67005e0b6c2e18ab3156a28ec0d8851f0b72021c04d84bb004a0eec5d6806b014a03c405b80e90192063c604834d03920f6462740258b8600d45f1803117ba28ec292821f17620284012403f80622f74148829302aa2f7a01ac02b010900c60048b67006a2d4402d8031010900d6042800916ce170c18a803f010603bc0468b25004200d414882c700b22f8a01ac03f062a020c30a8085156e09d4637803517c60f3c1a14035862a00fc041800916ce0234592802101de021401a8bdf0b860a7c02cc09d00aa14846428058811b00fc6188085801202145a88a41049a00241b04085801202144fe8366810b00245b3805b807603d45d6403b80122d9c01d805b010a023417d8a6c811b2f8c04b800916ce009c2e184fa810b2f8c04b800916ce009c2e18be105fe13ea02dcbe300122d9c01385c317ba148c296842500b302e40048b67007702945d64035857a0552018c31100570f241a3402580122d9c2e18bb1175a03c408c4017947604ac06c4009810a2f7c01d8bdd001208c41dc85c3006a005c5d68031194a2c94012802b17c60164292821f050e0cfc62a8bb116822d42015cca5164a00ec5ee805b005500c601d8bdd00620ab45f2403580762f740188be5006a0a44157854c806b00245d6808d164a00d405f408d976200ec5ee803117ca002411883b90b8603ac292821f168202345a840eb804a14c2042c03b17ba00c45f282310772170c14a8b8706d22dc42ec8c970c4d00ee0428be300762f7c0188be50c562c94151808517c618ac5928009182a2d4401d8bdf0b862da4292822300622f9411883b90b862dc45c3408580762f7c0188be505360ca411883b90b8617b440a8387074e09a42ec85b90826055a02dc32b17cd00ee1218287057611ba018c5370462016c018803b194a2c9401583270711016e1e48be2807732945928bdf00762f8c194802b0a6d00ee1e4823080630e2c118402b801208c41dc85c30dce28ec09580ea801308c41dc85c301de00ac5a8803b176200245ee803117c6028408c8565198e28ec12a403180562d440808231156e00c418d83cc806300245ee802b16a22ec4080803b01de08c455b80850062067c1e6403182f20ee42e18ab717b2027c08c8565084e06641e68bd1032200c45eb81230a2500260158b511762040401d80ef04620024578805b00ef18ac592405b97be0ee42e18ab7013204642b28cc700ee2f440f3805b05462f645f2819f140101de18c8ab7033100265d880ef04620ee42e18be3014204642b28cc700ee0024592843d1a2100265f1807717be0ca45d882310772170c07780a10afa2f9414d800880ef01dc15f8b2480ef2ec411883b90b8603bc5f180a10232)) (q (ReplayFast.packedGroup 6 0x20641d84111071012e3a08bb4800701ac0258ba7162a2e941938002809701ac02580d1014e2d145a1823d153101ee5bf8b1d019a2d7a010c45100fe097c5394007876212dc26e83b900420bec2218339010201ec23084630146199430e81df075a0f0c1bb859905c20b94088855305f60d1c17d80c516ea012c3788adf01fe001c05480730411031607780f101e60e945ac8c55168d028e01082fb08860ce403d846308c20ee41a380a3021e0444570821d15020e9453240a38772008417d834706722a5a03dc3b1096e0ee403d408188ae01ee271834715ed008603d8021010203142c981630c5e297c4ed80a3139501ee0108081076212dc03d843908ae297c271862f094e12a42f08ae9118101ee0108081076203ec22089c501ca2ba41028a930bee178403d821708da17bc4b98a17077d03ee26e87d301f612a42f140fb8e521ccc051c4a70155008605183b1096e137401084a70882055c26d84e30bde085c22b860701f61c0a010c081018a00844ed8a5f0c660cbc30387348043020405183b115da206c19d8373010a0efc2e985ef042e25cc3b288950041058e06283b109ba17840ab8ae9138d020604086930146020450d80c510c221cc319832f0c0e18bc2f08ae90e56009c192408181460ec40b1833b06e602141df85ef0b1203bc3e9808119c5058e0b18217043a03140b6862f14be25744798767132105b60518589069e0ec4074810f07821f4a0b5cae701e2338a0b1c16b0301028e0b680a302c505b60b683b101de13740c3818f121218bc3198157065e185a0c7c3b109ba063c1bb810f11da1d9c47d418f8ece1bca0c3c3b109ba061c62c896102ae17bc30386fe830f0ec426e862f0c6a055c2118bb912c105c61b9870882c705b41d880ef02e2058c4ad833b06e602144b1416382c60f743b3860319da0fb41f941718d2605b606283b10e3226a40b3c10f0781031626e80c482c7058c0b3897d10e605ae319832f0c0e03a20b3c16307620cec20c8373010a269a0b1c79108321e1a0acc3770f2d055e25384fc82670e4428284d10f4a1362098c1f100f104be2548c25021207fc0dc813d08422b3c0ce412b843a29d208cc7ed0fba1f843f385fd0fd21194099411781d60ed408b882d10660464349841110550466416882701d20244412834d0ec60db208bc3b50756212c1678835108e115c25b83ab08d218bc2c48c4313e6130c05786290fc103d61a883e30b6d03a62bd80f501d21b6408b86d1075e104420e86d70db62aa40484117822e03a436c89b70209045e2bd80f501d21b6436b83a90daa2bb439240f582560dc407486d9022e15ec20886db098203d408c84d0822f03a436c812f01d204ac1b886d9022e1b4422384a708221b6c26088f502b21b3437081570d92107407a81310121056607486d908221b6c260812b06e223a2098c1cd126e10b2095c57b01d21b6408b86d1088e129c37081310255055e26e81db0c5e103a098c0e90db2130420886da825703d409586d6825f106c36f412b8bea1c2208cc6d70d82141c08c41178af603ec36686c701d21b6425386e109ba045c365821702c61b041d08568822f1b8408b86d70d8e03a436c86c5005e11242d4809b0d91045e07d81170d82046637084dd0d9a03a436c84a7088228cc10b86ca822f03a436c84410dc203ec36680e90d96137436382170212069401740fb81d21b6407d86c5005e112408b86c681f7003c36f80fb0d8203a436c84a70eca1b5436e843b0d9602ac36940fb8d8e03a436c86dd087603ec017811782121b2a07dc0e90db203ec36b8481020b107404840fb81d21b6436e843b094e003c36f87670eca1b2437086d5091e1b2a07ac41d00be0242074c57b01d21a4c04884190db603ae2608c4281d31b5c37084dd01d215ec34980910d8e12a420c86db07ba291433286d081d315ec34980910dae0dcc36940d98f9e10543e840c987ca102a063c4e1036903161ba81588157138405540bf898a0fba05cc4dd026102de222856e814b02cc1d880fa8123208c05280910f8a205425b87f1103e115c280846881231fc4052820d1002083c40a80911019004e2728013158d029605284a90f89029605b8819017220043a181131046205425b83b10eea02940ff83c309c6108c11640b78d9e208c05c88010e8602dc3ed8a190f8902de04d80b6817302e43e28743016e0e343678819102a02cc30385ef0b12338c3f840b9816e31943ed87c50e861b3c31685871826208c529881e816f003c41040a58872207a051c1130fad028610685cc813b02bc4f9409b8986310a04bc5570c45024e26083f081231ecc400408d92861bec06188e2810f003c430408588ae0f1a041ca47130901de16e854a804f003c1c780270e320e2c1b886c718321cbc39b8443075e298a013c027001e0e3c03b81370e6901de1c7802704ca003c390873707aa110439c84e7096e297c3c2862f05b617e429f860b12bd009e007838f07161c842b380270e6a1104253873909ce1c3a013c00f071e0e2c2b3872f0e420dc403b872b09c20d3436384a90cca1c6401384390e6d009e27088cd004e13aa03bc00f071e0e2c2b38077065e1b1c254873709be27e203bc351001e0e3c1c585670e5e0dc436384a9030e05d438c82db14362184136873680b708340824059963e01560658b10807f) (q (ReplayFast.packedGroup 6 0x2bc325804d13de1a942d386a2809b01bc0348691061a0cd4184818504a2168c6104049808a1a8434d806b00de1f343fb830b0b420bb41d14045808e194c022865100d601bc036830b027216742cf813d189a0b0c16e8ce30aa602bc024857f0b4e1a644f786b4809304f434b876513de1cb4359404580de01b43e686b1008a1aba023c06f00da1afc33986bb0d0a011618585bd0b3d00e623a80bc805311440234023881a024200fc4c70869007638881c90ff9003655582671375000e040850718ca03a4001800d06ee0dec048869302fa031400e801f18d21af43e680290fc5007e04080e9001a007c283837b012205f43e8869308221f3a00fcc650102141c074800d06f602440be801d0d260314001801f038e008c02280b30c52161c01c8857108a217c270834d0b8100e604080e9001a0dec04886930a0e05f4208884310b2165401c40458e2e071c3a6874f0e8a1d243a883d305c614ea01cc4e1024100a60e3874b1082213c42680b30c5213841a683d30a19008e0228c5c803f03d4632808101d20034283837b012205f43498118801b000c07480810a0e319400f820b004602bc5858029008a00341a584990d020bdc06280390ba21f843ee82e70fd100e63e180c7070900360118507000600440408c6501d200e40be815f001a1f0c3e880c30099003601180390d26141c0be800d003e082c01480450dfa020463280af141a155453b81188073008c00f8507041600a402280af001a03a40408c65007201243f187c30fc21f7425484e10cc90126024854f0c5221042c385cf11a62152024c0c30f961f34087898506d6037a01cc02300c60534283801f041600a40018c3b0d5500a660b8499029a120c0314023801a03a404080230a0e00a40be8c650fce141c04080e9001a1f0c0598039009100a66328507010203a400687c3016600e43f2801f0416292c60b87dd0122094c5b68067019d007e00680e90102141c632801f00521f0c05981110073239434987e70122056450940298102003400f80e90047030c5ad8b83019e03dc6408b48803f003400180e90102141c63280111616123401c802901862e1400f809111ca008a00fc011091a03a40618b85161600e40be8057003e1f4202bc0e9018600440be815f009b2e241ff8ba880533194283808101d2003400180111616123401c87e5009a05f4014404d98ca000c283808101d200340088b0b091a00e43f28091082a23943f3403991ca1a4c11580910516302c01c87dd0f621dac3f34039818603ec5b18b48801b000c07480810a0e319439f80c3001a004401c848d170a1cec47286930e9e03ec0484039800602040748c650e7e030c0068a6b015e1cf4283820b182e011401c8748808b000c0224039869a1742006c0030e7a12a4632873f038e02040748c5d0e9200e405a80b1001a27cc3a5400d818612fc3238645130a029c04185d70482146c31081e50366049c006851507f6013201cc0e90e7e030c5ad40038a0e27d465280af0072319404080e900060dec048850702fa0ddc08e8c21086e015c3e887e7109e071c3b0811700ba1c4202bc081015e03a4001837b01221a4c1bb80570822213202eca5101ba27da02bc0570a0e00e4040811d184210dc074800306f602443498761022e10443e786ad10b9015e04080e900060dec048869318ca012620887e480730204074800306f60244283817d0d26319406180318fca00a620887e6800703a4040850718ca000c472869300ca024401480c308321f9a014cb15051a0a945d1401d897612fc3f3400380060074415850708221344260882c804703ec06c801f8c22215a00ec235038208d401c8b8314d603bc0bc801d003e2e140148031162a008c04c8197031a2d245c580750246050a014c031007229ac11a801f170a00740bc8b83173a29a406280ef044a2c5402480990046065c0c68b49171601a403a81af005214b4294852f198e088410f805705be046c12981ec804700e453580a0803f141c0ca8c20803b007402e8b150046007c5c28193169100e604080e90186000c632803904c20d141da8aa9023100e6062808101d2030c63280030fba1e340608225067200e454d85de807303bc2338031068e2d12018c039194a0d9a001c50701fe16c424a80c5029608342e68c65010203a40858111128a05cc01884bf01862e145c580030f5e1eec3df864f0c520f542c381ad0696120c542400382462e0c074817f1692329418d831d062e152458a848716ee2e840d781250046000a018c14b0fd21f643d8803102ca2f4a085c0af15923204085411182962d6c5b280c3006103fe106850701da0bac07f408181021a4c41c850702fa104441d4081810208342838091022205a4076849917d104460488081041a1f242838111083a20e447286811076016c3db883d08aa0f5c05782370fe5020628388e510761f2463287df0e8e03a405986290b1e0cbc0b18837010205b620c809082d3107441c4081955202020b1c163102a05f4040c6930101058e1c0833b02d105661458c7306c5055e4b68c7305650446632801281ff01940a640fb818609f41bd828d174503ce1e2885c81e30d340ac40e586ee174a066c7a51885031e47087d2818b129c3ad40a984de2822038c4eb06e2042c1b38071061d029e21580830732031a051c41b10c1) (ReplayFast.packedGroup 6 0x29416d832300fa12bc0648b088137126c2d283b6811f1144132876f0f5231ac32b84910c1a07ba00dc265013a114428c8c8100360d5c04a82d28037006c04e84510a32099404d808e814b13841cd8c53006e12f43d388cf13a6156c4a7409b9902026a00dc4c514360274228851900fa13941a88aed130e0bbc4cf801b029e02940fe868e814b082c60b81eb03de08bc6778228813b099404e84e50b4a0d4457689b7014a286c0a4899f02de01de4a283510b4a00dc0ba82db112a02bc59480ad0ffa075c00e858d0aee175403b8574815b1f4c46782f1119210c2052c0ad04ca02742d280bd014a1e7405d8c78817b02745768b08815b0fdc0a5409d936e0eda04dcc3f05a5025613282c1073901a61ea8ce30b1a02540a080688083010450188d88127146419182cd145d020e07b809080eb130c269406f879600d2009c013100a0edc02e80fc80271f2c04d80bd010601bc1dc8013109612a40498075013a29340dd8445042e0e0c60740938136020c074806f022a212c07e81c7097208640f0861b02a6024c4d6409d813602f446e409b802601bc074884b022a050456b87f48107020c2088844810703a403781151096020c0e382190eee186c2d58c130c1220ea041c0bd01fa01d4487869302d901be07e806f017a020c03a890b0d2614141c6809111ca026a041c013109603f405680830aba02743144083810626fa056c84b002602b40dd8a37138102b607580fc81371064487406f9082004c0a083e702f2089404d814b00de07140f98bd480eb02f44864013802621040748115109620d43eb87f48027004c056809100ea107405e40ad81fa004c07d807580ea03f411281f3074d01d6082884b01d2271448680ad1359004e11280fd01b20f9c05e80750a0a044463788750266004a088c0e907ce02f4425886f038e21bc10c861b1119042e10b812e817b02f404dc09b01f902f605e884300eb01d442080d910ea212c08980911572209c22183af09ba12a451a81710e3501d607e810b1122212c26e84a9044a036437180750702177c09b8886817b02f442181110122044e34980fc8223111442580d9022212a4420833b02e220d2088c1370be102f607e8225017901262b9804881ff0cdc04840d981d2003c06c40fb8986017a06cc0d91186212c07d896b0f3e02cc08685af1291036607d80bd1096044406c80fb12561dfc003896681b3044406c875901fe228a06cc1110e9204644258113022e10dc21c89470fae072410b80d90342145c09e89ad12a21c9a08bc4a909ba044c1d881168233044c1d884a90882212c2aa811781ce1fd2088c7cd01f61fdc4b4879b1096085c0d0872282171a4c04840fb81f6042c01b884882171d9c07d40ff916e001c42540fb81f603f6007884881f7000c1c688350f96210407d80e901661d2207dc0e90e92153c30385ef0b12338c46e40f98b0e162460985ad112e116207bc419083e218207ac401010d028e20880a281df256422b895481cf085c27840df8392078a06ec1bb15b1036655d83a10c69030e2808aba815b030c50f80ad0b05027e61587690df100ce04f8032819b127c04840c787260d0423f837917f50306074805580aa024205ec0cd187900fe131803e80ab00e40ad82b7053a015458040b786a6039a05ac2591875029e071806707e902962268956806700cc64540a1801e007a04cc271181902060ae8b1680eb21ec53f889080df29f43dc4057888a044c02b406d8416141c119406b8f56115c3d640698bb608da02bcc1b10f1011e459875f00e621b2022c5fb07d500ce007806d00661934022868b008e1aa4035806f00d21a7c1a680fd021a190a023c06d0d0e00cc036864d00da011c03a86b10b6602bc02b407580da01d42a885590b320c2c036867480eb0114345406d813201bc036857f0bfe1084019806b00ea081c040864880eb011403a408180de01b42bf85ff08420e5c0358069040e199c074810d01010266022806b00da1a0c3448207042e108434e86350301020605980f8809b0f543c2404987161baa019c0330d0a00cc0268048806701140198080810706ec21740818caa01ac03686530cb6081c10b859b0b5a1964630863680af015c33a40758cf20c2c334403380d601bc0368033041e0764511807503222ebc0ec8505092a0ed417a4075841e041a019c1d9008a020404180330d26114a019c0830102288c1c88aa90132040401980cf00ea1b1a04cc55f00d601a40368b4d026a2d2c1ff8b4e81071d84040c06b00d201b404086690cba199c05b85790b32081c33a4081871a020c040867b0a0a1064472855e810701ac03786610cbe0c2c02b85a1015e0bb42d983a30cc50206034806d0616167c04a80b70ca901d6034806d0c7a18e431d830b0b3e025405b4045808a011c02ec38d000501362cf82dd00da1afc037857f0d7501261858672808b0114024804d0d7e0114024804d0d4e01ac037839f0d7601bc2ab404d80d6013402e80750c7e06242f48421061618ea03ac05d07520614037806b073e01ac2f4839708420294185800301020e3c03a881481030a4433e807580de020c33b85070c923084032813080bb000c1b8806f071e19b426a866a80af1604185404d8c8219bc001850700d601b41c7868d0cfe0c2c09c859d0b3e168409e8c4d05860b741708ce3014a)))) (q (q (ReplayFast.packedGroup 6 0x35e0a7809b01fa254c0a640cf8072111409080e11156026a065c0d903a901ee07f813280b301645e581a3164101660d581a5163d00e628480af00ba15ec06783c9036e01641b284930932128412581b90072032c03d81a9035a2c7a065c0d701962c3c0d68b10837306dc057805906ca127402e80e307e6282202cc1b700ce02bc0db8cf30a1201742bd80cf079200e40d281ab00b1033e1b383d10c56033a0dbc0af0a122b0c1c580c907a105de22b806881b7098c13482871429032606d803101921304621817681b7032401884c118860d22064c0c904d609cc50440c9819209bc134834481932e4c018800f020a0aec16382c90af606dc48080c901b506de0078105002a0d6c0098069013a045c04b801a82ef00541a340db83f2036a073c177022103160ba83c6806300c4043816d006209a45844031806206e400180c5094e04142088441002a202c431882d109e03a426e83af022a039c3fc40c5837200c40db801504d2070400a884d141a20ac42e80c508ba02e441c41c180060ccc4d089cf13b225c422183af09ba1cc4465811509520f0a0dbc031036d06e6018838f036f0d04137881c836702bc07cc04d06c100c60d98269006203e43e784110fa103e6584805f095603e44f980af00ba06dc0dc85870c5106e602e8c1310ba27b440441b792e22f3c4ec40f993e602bc02e841101f100c60d982691612017c26180308367020c02e8c4313e612ac26180af036606d60b687e6836705b407cc7d11016218c314821901f106c61d483ab0259024613c8090835f09ec04841ad852602420d5c29d012106a61558090834b0adc04841a3854a02420d0c2a10121067e1548090833b0a5c048419b856202420ccc33b0121065e1bd809082eb0dcc048401382ea004a0cac3b50025059e272801281cb0ec40b340b784c602da04bc2e3012d0376072857a8057037410b847d090a00aa0c9c339026506461c9870a831f0ebc08c418d81ee049c1d9809c81ef0054048898f002a024452680f683131e3c048415782ae024206cc1c9038e0362020c2d50081061e09981410f69061603e8117015a0eb400d417f875e0eb20bec0150122107409b800f801e216a00fc00f003d0086007802082f7003c20b40ef801e03ba0bcc00f0c09031e00780c6808f003c023400d801e003200ec00f00390236007808c8077003c01d4177801e18920b8c00f0ded05be007847e82d3003c2b54165801e17aa0b1c00f0961057e00782b882bb003c57f415b801e29e20acc00f1491054e0078592829f003c483414d801e250a0a4c00f1361050e00788bc8273003c4984135801e23fa099c00f116504c60078996825f003c4b2412d801e2672093c00f0ea5049600787948247003c3d14121801e1d5208ec00f1149046e007889e8233003c4294117801e21a2089c00f11250446007889a821f003c48b4107801e26aa080c00f12b103f600789ba81f7003c4eb40f5801e249a075c00f12810386007887681b3003c47140bd801e235205dc00f0f0502d6007877c815b003c3fe40a5801e1eb204ec00f1061026e007888e812b003c4364093801e1f02047c00f0ebd022e00787d480ff003c407407d801e1faa03cc00f0f3101de007877080df003c03580b50b2501ae0078adc80d3003c43240618952015a029c00f0dda2352026c351002501061448090807b1694009400586fe21d401e84e505ea001201ec20d0912065c083400b89ba233400584e2806f12a430e401785320b440484015802e0e3c001801503e6005c1c784830926135a00bc9b7002e0eda014c00f165100864eb8b2313a9007e471894d14ed005e0108a1b002e22540148c690716009c1b8800f14f2007c25380370e0a28142f78756806f1c542bb88930e3e226a00fc9db13a626d43d3857502ce277a00bc00f04ca31a41c58029002a005c2d2802709ca082c60b801f0116105c1178ca516562cd403580ef021e1e8200fc01503f209942d28029002a2dec046801117562eec0bb82011765005e00781fb003e005a014cc6907161394014807f092d00a6634802704ca16940108a1b015e0054007802909ee07dc080820d012612b2014c35102ea0b6c44a800d005225544ac894f01de0132014c029006e21c4491891b00d2227a01bc909039618bc37488bc805323544ef889b00d22792010c35104ca0084640802905a62d740ba402986a20c4c0ba402198d20e2c013801504ca07e4584844d15120254049812d001224fc00780f510a62cbc5df8b95021e0454029401b801e20fa00ac021003600540528aed0049006e00d833f005231a41db402987c20054010801b067e0ccc1b88029007a00dc245403d944e00f400983a909c213aa01ec03710a500a600d853d004200540a583e1067e099427285a506a200a44cf807702920102014c3e1161200561328a89002a28f401e81a8802b0084132801500c10086132801b067e01bc010853d071e0b040fe8079092e07f412e8b090192070c014807d0626303401a402983fa0974204809b0335008613285c518d20084014406f80fe01bc35b40298052116a037c06f00ff01fc105810680df006c047826504160cfc127817b182e026c04e801106b2082c228833f00de2be40d140a581c2006a04ec26500360cfc1f0808f004e0b0422885a506ca004c1ed834b06aa) (ReplayFast.packedGroup 6 0x104022811700d2115c0198217001a2ff2022c28503dd01060438117006600940c6820f0052030c0454029809a28240c681a902ce003c04180490052267c0514029800a0102012c02502322824026867104b606a40f74025822e06a400784a7004a03ac0a680ef01710096019811709ba085c2bd8033001e129c54e4021806606a4083821701d5007e07e82170299006e0ad818d001e129c0ed801b0c5e00840128101145a053200dc00f094e001440180bb015604e2006c01f000e21d4006800f0bba007c2538007041e058c0568117017e07a2006c117015a007c003820f0bba003c2bd800d0036028a006c005001a101c280858a803700cc02280ad003e1774007804f02ce267c02480290035013e0568217035217740e4801f000e083c0ad800f094e013c277806902c6042c1ea83ab026212dc1a681e2809f01140d480ad003e001c10785dd001e129c4cf816303d20eac0248029026101160d4800f094e029a014c21700510106203800503f602345c8403981de283a019c00500fd00b60c585871826085c0c0801a8053203425b804f035e02442c5862f0c6a16242cd84230316338c2938ac5027e00b405881a70065007e0ad81a9031a003c25381630c3a304c00f808b004202b400784a702b607fc1d08116804b07fc21081bd189a05ac278402180f2029405a84b7042e07b200fc00502c606340ad80bb0272022c005c1c900161c4200ec10d1519002e059857a800f0094002c005032a001a002c0070036002c045800500de12a4034818d0e26045a005c00b000e006c088809500720384671858709f201a2005c01d0082002c034808b003e04f45cd8028803f001c00d85090072075c2c38c13003e297c080401f88e6060a005c00b01390076003818d09c200e4045801d019e001a005c3ab089613840038039003a022a003c007003e0084022800b0286052407e814f02f212a41d4848f024e111443a809a8017008400f8007001603ec07a83a9033203c42bd400b808a008400f815b000e003403884a9001601dc087821d1212229c317812303c2076c43a81b080ef05d41d48199010a01a2038c7cd0236077c0ba83a9100d002e0038021003e046406c84a9069a00340ba83a900e2002c034407181ce044c0af40458042007c3fb814d020206641d480ef0189008600a801f000e0104034806b008a022c3b7800f07aa036425480690362056c0ed80b70c5e0b8c01083070371011603481b102b6022c25481ff0c3a02dc2108c5305c6302406b401f800e01340388015003e08342bd807702ca01a404580d9008a02bc1b2825104d2003c11c807d0282038404d81cb0221011606c815b008901de038801500821dbc0b180bf01c5011638880d902e2020c0ea84570b0e02a46098044803f01c400a80070082031c045876f02c615ec03b80b3003d031e0388015000e059404584a9002a03942bd4071818e063403840c7800e05f406340a98a0204aa041c7f7075e03aa038c04d117202a4003816f00e212a406e80bc80e3001c0388165009a056c05b81ff01060fe414180ca81bb12a40a187cd023a046c10e80dc80e301c4003818d10ea031e0fc80c680e3001c02080e3024e054c5cd8c2b00e1049e0b7812d03a6110c0988107026a05d428140e3811612a4003818480e300540a383930d29014e0b2818d0e19005e3e680bd028601a40298085012e05141b8804d0b2d001e00b843702b6001c2268069017e022c25481db0c5e006c52f8116800f005c21b8041000e0054228814b02e6054409d81910319001e0718017017e289c27b843702b602740458117023202b430c8007015e01c2071c1a901c502fe0c7809c814f0d2c02680bf0139001e09380070035005e00b80a701c7027419c8118817f307c03440a7802e006402680a706e20de41af825b03dd029e00b80a702c6289c04e811702320ebc38440a780821db41ee80a7002e01043b6816f068204a405f4017808200540d48b9b04de079c071826f002a0e4c1a48016800f046400380ac82a300a40bd4145828602f406287cc816f041c0988135075a03aa041c143017a1f3408e817f0235011652f814e808301145848041089e2b541474045961201040d6808304d2051400a844f0416006401e80450c1e1ae2022cb09010609a4026803d002a01ac0a88069027a0794057808707ae2c2404580b705b60112049c1b7020d0106584808304d2024c1c585910ada0d4c65280408127024c584808304d2054400a81f107e60f7c00c81ee83eb0d4c1af41f1810e01a41eb815b027a020c00a8165161209a400c803d015e022c04e86e5046e0ebc3fb417b81160424056407780ee0292072c15b00d206340bd80e50fee13fc08740e5831a01a403b80e5029a13fc0a740e581ca01a20bdc18d01fa041c0bd80fb036e0ddc2f941ef809a07920f6c5c700d101de03b8079039602d20f4c4dd03fe0fe4361402b80fe045c0498457005504b6221812c83cf05541a4831e8347068c0d58b3081e7041407941e585e6004a0f0c43900d1002e21f800a8227066408941df83321f3200fc18d0c32056c00f41d99606068c5b741d3888603aa0c9c1930f9907360a18803013606ec61241c78892129c0a081871372050a0e0c04d002629b41af41b981fa003429d41b7867203ea0d6cb090e0e020a0d4c0151411)) (q (ReplayFast.packedGroup 6 0x2e1dc8348800b0024000804700a1000e000801f07a10006004801b009e179c00b804f0002005400d825f09da0014138835b157e128c0078a03003201040058002801f006c0008015002e00c400740178002005400d806506ce0d8404c849d002e001452b4001809e006c0748019000203e4652804108f20202000c04f00360d1c00c81b30001001602480048037009c00240178192055a006c2d30055002601b80058036016c00b802100720034074801b000a13cc00488db06ba00cc0f38188802f005c01c80210012007459a88db06ba24fc0cd847100822c9a00ec01b008e07ac2028155069200a41908c45008200b200bc009008a0d2400b80210045005e6398349002e1794004401b8012011400e801b001a293400e8025020a2132012c03903320094017800901d214f408a8b19001214f407488db0336252a01cc045001100be0048045003600740068a4d020a010a00dc009008a00740068161008200bc0b681b510ea006c0ee402f80120074022802101d2236c585835d00660a1c0c4402180420022016c14b005e017c5ea4029801201141a0846b0049007600f800880371ef40dd803a80130074029804b0052014c004801b07fa015a00dcb9108062fbc00d8bf0805300740298160803b011c01c400d819a0d040124001804a0174006801d00a20004016835d06b200340318029006b055401a400d803e0004016804f00c6003200ec02d000203a40128027001e009401384f3020a007441c80f30086065c01e878b17d900060168ca500022c4c0008045168a2c8406980e880970a3c28781f48007000c025400580ea001202fc0030f11017600187a480b7073c0024057800611da029cc33000901462688004809f1414002404989960012023c4c3000901161c780048087000c40440418006070a01fc0030e0100f600181c48077000c405403989ae0012013c4cf00090006002802d004e0e3c00284c300be000402882d905ae010c1ad824300722afc2518a03150500e600180e90e822f3406a8b80806f000c0f9403380061d02016c005005a0e3c07c89f3003100b60168cf316de07640d0819d16e617945b5402d96d6066c0328b02804f000c0f9802581d22f044738bc100422fec0698b96804300141c78064803f0e34002401180ce018c01e400380220324002801100060e3c033835d0a8e0302008c00500060e3c032800500060e3c00f80210926124426084cd00da0d94008848d07e62072010c00500061d9c1c78021004d007e0028003071e017400f8767004a13340328349004f009c0e8802b805600a6014819b033a2cfa015c1a5033e06ac59c402996762e7c5e480d101d1009e08f819f025100960028507189500860028003071e01741a4401f800a000c1ae805a802f068c59781a3002d007600280db0ef5006e1b4883a802f06945fb400f80c6055a006c00509a213040ab400b809a004c4ff835e800f310c002c0f7022e022c00284dd00d6003409c8007031a002c05d4007822e0014006880300d204bc04b8006801b00340c6800f02620eac003400f822e06340348007012e0272003c017000e003c227816703820f2c611400d80d6045c04584a909ba076c317800d022e003c035808b095213740ed862f000e113c10b879312a212d200bc017000a001c00787ff06dd005e00b8005000e003c08b876f010e07f4050845d1785005e00b800f000e00141c983790a160d040b78af518de02845e64017801e001c00a809e801f003c0028139005601a2007c007001e013400b856d003a03fc010818d003e001c00b816500361374007804d0ada007403d80250249007600d84dd003e0594010818d004e00740998025801603aa00ec0270036137400f81650042063400e8073004a011a013c01b09ba00840c68121011e12a40bb847a803b006c26e801f02ca00840c6801d012a009600580e0803b06ec00d84dd003e0594007804d004202240c68005003a06fc512401b803e0594010818d017a044405284a902b6007200bc021031a007c007804d000e059400b819302ba024c0b784a909ba09a40ff835f0846009c0b489fa802f001c010818d003e006c00b81328037007c0ad801b00d200842548025096e014a00dc0210036026a012c021022203ec02b80a48043003c00f8021000e01340f2803f09ee1e02010c13d022e02b4016808a803f001c09b800f02ce001c0268be9000a084407683cb000a142a007c159001d007600e857a8037050c0a4806100f1003e08b801b003e003c0a6811d096e12a407784e2801f13840028217039a2624254800e803f006c04d80e1012a12a44c4401b800a001c0c683ab0036026c3da80e10076025425b82f90b16072409e8910803706341d58007003604dc075401b87560634003800f005a04f417c8c470261003e6238142800f003c0d48033022e001c00d801f0756061c075802d0265007e08b801f02a600cc00784a7131202b200fc01b02a6001c01981170352003c098801f013605340a183ab038e042200dc08b004a054c003801b001e129c0128153022e1374019818d0c3a314c003801f0042188c0344025841e022c00381170352003c253806907aa00941d58131004203ac25b834d01bd00960a9811709ba003c253803703d2304c006c0390299001e0d48163000e28240d480250052) (q (ReplayFast.packedGroup 2 0xc42a8051001e00ac1ae80550e3a00fc25b8001008e01443e687f7009a085c2c586350742004c005874a801f013401a400d8012011c0038018800b0ee400c8004801709141ae8103062a0bca002c00b002201341dc803500b200cc002800b00220ee40268035001a0d740078b571242040a007c04d0025) (ReplayFast.packedGroup 1 0x200240238003008a0142001c009008e001c1a480050012011c000800d0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19669 : (runProg 6 (evenMask 217) (s19669,get4 s19669 0) p19669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h20 h28 h30 h47 h52 h56 h64 h76 h79 h84 h90 h93 h106 h107 h110 h111 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u80 := (R u111 (R u79 (R u71 Z740 71) 79) 111)
  have u77 := (R u111 (R u79 (R u71 Z746 71) 79) 111)
  have u75 := (R u111 (R u79 (R u71 Z749 71) 79) 111)
  have u95 := (R u111 (R u79 (R u71 Z751 71) 79) 111)
  have u42 := (R u106 Z2136 106)
  have u116 := (R u52 Z2666 52)
  have u119 := (R (R (R (R (R Z2875 u87 87) u103 103) u117 117) u120 120) u127 127)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s19669 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5115 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1461,Z5980,Z1461,Z1461⟩,⟨(R u52 Z2623 52),Z7799,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3823⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z5250,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1788,(R Z6273 u77 77),Z1788,Z1788⟩,(R u57 Z2939 57),(R Z4403 u93 93)⟩,⟨⟨Z695,(R Z5463 u127 127),Z695,Z695⟩,⟨Z1931,Z6741,Z1931,Z1931⟩,(R (R Z3234 u47 47) u64 64),(R Z4831 u76 76)⟩,⟨⟨Z1088,Z5661,Z1088,Z1088⟩,⟨Z2260,(R (R Z7197 u75 75) u80 80),Z2260,Z2260⟩,Z3545,(R Z4987 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5136 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1577 u15 15),Z6052,(R Z1577 u15 15),(R Z1577 u15 15)⟩,Z2722,Z3875⟩,⟨⟨(R u7 Z343 7),(R (R Z5328 u90 90) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u52 Z1826 52),Z6352,(R u52 Z1826 52),(R u52 Z1826 52)⟩,(R u121 Z2963 121),Z4623⟩,⟨⟨(R u1 Z814 1),(R Z5502 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1974 u110 110),(R Z6788 u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3352,(R (R Z4874 u76 76) u107 107)⟩,⟨⟨Z1126,Z5738,Z1126,Z1126⟩,⟨Z2320,(R Z7268 u75 75),Z2320,Z2320⟩,Z3595,Z5036⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5165 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z1678 1),Z6128,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u62 (R u56 Z2783 56) 62),(R Z4019 u76 76)⟩,⟨⟨Z497,(R Z5391 u90 90),Z497,Z497⟩,⟨Z1849,Z6432,Z1849,Z1849⟩,(R u121 Z3046 121),(R (R (R Z4733 u20 20) u76 76) u84 84)⟩,⟨⟨Z882,(R Z5540 u93 93),Z882,Z882⟩,⟨(R (R Z2077 u103 103) u120 120),Z6865,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3413,(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R Z5819 u117 117),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z7448 u28 28) u80 80),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3663,(R (R Z5071 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z5185 u20 20) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1744,(R Z6208 u75 75),Z1744,Z1744⟩,(R u56 Z2833 56),(R Z4219 u107 107)⟩,⟨⟨Z605,(R (R Z5427 u93 93) u117 117),Z605,Z605⟩,⟨Z1876,(R Z6581 u95 95),Z1876,Z1876⟩,(R u62 (R u57 Z3130 57) 62),(R (R (R (R Z4767 u20 20) u76 76) u84 84) u127 127)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5602,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z7077 u80 80),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3469,(R Z4952 u93 93)⟩,⟨⟨(R Z1363 u28 28),(R Z5864 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2542 121),(R Z7591 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3735,(R (R Z5094 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5121 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1472 u30 30),(R Z5996 u95 95),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R (R Z2662 u116 116) u119 119),Z3837⟩,⟨⟨(R Z298 u69 69),(R Z5264 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6300 u80 80),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u57 Z2945 57),(R Z4455 u117 117)⟩,⟨⟨(R (R Z703 u77 77) u110 110),(R (R Z5480 u107 107) u127 127),(R (R Z703 u77 77) u110 110),(R (R Z703 u77 77) u110 110)⟩,⟨Z1946,(R Z6753 u75 75),Z1946,Z1946⟩,(R u126 Z3306 126),(R Z4838 u76 76)⟩,⟨⟨Z1103,(R Z5689 u117 117),Z1103,Z1103⟩,⟨(R Z2266 u42 42),(R Z7223 u75 75),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3564,Z4994⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5141 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6068 u95 95),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2732,Z3879⟩,⟨⟨(R u1 Z401 1),(R (R Z5354 u90 90) u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u52 Z1830 52),Z6376,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4647 u127 127)⟩,⟨⟨(R u1 Z828 1),(R Z5509 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1984 7),Z6835,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3372,(R (R Z4879 u76 76) u117 117)⟩,⟨⟨(R u7 Z1135 7),(R Z5748 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u62 Z2351 62),(R (R Z7289 u75 75) u119 119),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3613,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5170 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z1700 65),Z6148,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u62 Z2790 62),(R Z4067 u93 93)⟩,⟨⟨(R Z519 u15 15),(R Z5401 u90 90),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1857,Z6464,Z1857,Z1857⟩,(R (R Z3094 u28 28) u64 64),(R (R (R Z4753 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5564 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z6913 u75 75),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z3427,(R (R Z4913 u20 20) u84 84)⟩,⟨⟨(R u57 Z1242 57),(R Z5828 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 Z2485 111),(R Z7463 u80 80),(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3690,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u106 Z1752 106),(R Z6219 u75 75),(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2839,(R Z4263 u90 90)⟩,⟨⟨(R Z621 u15 15),Z5435,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1893,(R Z6628 u119 119),Z1893,Z1893⟩,(R u62 Z3191 62),(R (R (R Z4790 u76 76) u90 90) u107 107)⟩,⟨⟨Z1044,Z5625,Z1044,Z1044⟩,⟨Z2198,(R Z7133 u28 28),Z2198,Z2198⟩,Z3491,Z4959⟩,⟨⟨(R (R Z1388 u75 75) u95 95),Z5902,(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,⟨(R u52 Z2576 52),(R (R Z7688 u28 28) u95 95),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3741,(R (R (R Z5098 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1547 u90 90) u93 93),Z6012,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,(R u56 (R u52 Z2667 52) 56),Z3859⟩,⟨⟨(R u7 Z335 7),Z5285,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1818,(R Z6320 u80 80),Z1818,Z1818⟩,(R u121 Z2955 121),Z4523⟩,⟨⟨Z773,(R Z5487 u127 127),Z773,Z773⟩,⟨Z1951,(R Z6757 u75 75),Z1951,Z1951⟩,Z3321,(R Z4851 u76 76)⟩,⟨⟨Z1112,(R Z5703 u117 117),Z1112,Z1112⟩,⟨Z2285,(R (R (R Z7248 u28 28) u75 75) u95 95),Z2285,Z2285⟩,Z3570,Z5007⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5146 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1653 u80 80) u95 95),Z6084,(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,Z2741,Z3883⟩,⟨⟨Z443,(R Z5367 u90 90),Z443,Z443⟩,⟨(R u52 Z1834 52),Z6408,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u57 Z3021 57),(R Z4671 u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z5519 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1996 7),(R Z6843 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3378,(R Z4889 u76 76)⟩,⟨⟨(R u7 Z1145 7),(R Z5800 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u62 Z2364 62),(R (R Z7413 u28 28) u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3619,(R (R Z5058 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5174 u20 20) u84 84) u117 117),Z141,Z141⟩,⟨Z1712,(R (R Z6175 u75 75) u80 80),Z1712,Z1712⟩,(R u126 Z2818 126),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨Z551,(R (R Z5407 u90 90) u127 127),Z551,Z551⟩,⟨Z1866,(R Z6492 u119 119),Z1866,Z1866⟩,(R (R Z3118 u116 116) u122 122),(R (R (R Z4757 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5577 u93 93) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6961 u28 28),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3439,(R (R (R Z4917 u20 20) u84 84) u117 117)⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R Z5839 u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z7491 u28 28),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,Z3718,(R (R (R Z5083 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨Z247,Z5220,Z247,Z247⟩,⟨(R u106 Z1756 106),(R Z6240 u77 77),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u56 (R u52 Z2885 52) 56),(R Z4295 u90 90)⟩,⟨⟨Z653,(R Z5442 u127 127),Z653,Z653⟩,⟨(R (R Z1919 u69 69) u103 103),Z6656,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u126 Z3199 126),(R Z4800 u76 76)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5638,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2242,Z7154,Z2242,Z2242⟩,Z3505,Z4964⟩,⟨⟨Z1427,Z5934,Z1427,Z1427⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z7737 u28 28) u95 95),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3762,(R (R (R Z5103 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5131 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1560,(R Z6036 u75 75),Z1560,Z1560⟩,(R u56 (R u52 Z2672 52) 56),Z3866⟩,⟨⟨(R u7 Z339 7),(R Z5308 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1822,(R Z6332 u80 80),Z1822,Z1822⟩,(R u121 Z2959 121),(R Z4551 u127 127)⟩,⟨⟨(R Z780 u15 15),(R Z5495 u117 117),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1963,(R (R Z6783 u28 28) u80 80),Z1963,Z1963⟩,Z3335,(R Z4857 u76 76)⟩,⟨⟨Z1121,(R Z5731 u127 127),Z1121,Z1121⟩,⟨Z2313,(R (R Z7253 u28 28) u75 75),Z2313,Z2313⟩,Z3589,(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1659,(R Z6112 u80 80),Z1659,Z1659⟩,(R u62 (R u56 Z2774 56) 62),(R Z3983 u76 76)⟩,⟨⟨(R Z462 u42 42),(R (R Z5383 u90 90) u107 107),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u52 Z1838 52),(R Z6416 u95 95),(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u57 Z3031 57),(R Z4707 u127 127)⟩,⟨⟨(R u65 Z853 65),(R (R Z5531 u93 93) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u56 Z2044 56),Z6856,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3385,(R (R Z4903 u76 76) u127 127)⟩,⟨⟨Z1182,(R (R Z5810 u107 107) u127 127),Z1182,Z1182⟩,⟨Z2454,(R (R Z7443 u80 80) u119 119),Z2454,Z2454⟩,Z3642,(R (R Z5065 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z5179 u20 20) u84 84) u117 117),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1739,(R Z6188 u75 75),Z1739,Z1739⟩,(R u56 Z2828 56),(R (R Z4163 u20 20) u84 84)⟩,⟨⟨Z559,(R Z5419 u93 93),Z559,Z559⟩,⟨(R Z1870 u116 116),(R Z6532 u119 119),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R (R Z3123 u116 116) u122 122),(R (R (R Z4762 u20 20) u76 76) u84 84)⟩,⟨⟨Z958,(R (R Z5586 u93 93) u127 127),Z958,Z958⟩,⟨(R u106 Z2166 106),(R Z7048 u75 75),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3451,(R Z4944 u90 90)⟩,⟨⟨Z1341,(R Z5856 u127 127),Z1341,Z1341⟩,⟨(R u57 Z2522 57),(R Z7578 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3725,(R (R (R Z5088 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨Z270,(R (R Z5234 u93 93) u127 127),Z270,Z270⟩,⟨Z1767,(R (R Z6260 u77 77) u95 95),Z1767,Z1767⟩,(R u56 (R u52 Z2897 52) 56),(R Z4371 u93 93)⟩,⟨⟨(R Z673 u30 30),Z5457,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z6688 u119 119),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z4813 u76 76) u93 93)⟩,⟨⟨Z1076,(R Z5652 u127 127),Z1076,Z1076⟩,⟨Z2250,(R (R Z7191 u75 75) u80 80),Z2250,Z2250⟩,Z3527,(R Z4971 u93 93)⟩,⟨⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5964 u75 75),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2613,(R (R Z7753 u28 28) u119 119),Z2613,Z2613⟩,Z3803,(R (R (R Z5110 u20 20) u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1469 u30 30),Z5984,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2632,Z7808,Z2632,Z2632⟩,Z3829⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z5251,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1790,(R Z6276 u77 77),Z1790,Z1790⟩,(R u57 Z2940 57),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R (R (R Z700 u77 77) u80 80) u110 110),(R Z5475 u107 107),(R (R (R Z700 u77 77) u80 80) u110 110),(R (R (R Z700 u77 77) u80 80) u110 110)⟩,⟨Z1937,Z6743,Z1937,Z1937⟩,(R Z3237 u47 47),(R (R Z4834 u76 76) u117 117)⟩,⟨⟨(R Z1098 u30 30),(R Z5662 u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2261,(R (R Z7198 u75 75) u80 80),Z2261,Z2261⟩,Z3547,Z4989⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1579 u15 15),Z6056,(R Z1579 u15 15),(R Z1579 u15 15)⟩,Z2723,Z3876⟩,⟨⟨(R u1 Z389 1),(R (R Z5332 u90 90) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1827,Z6356,Z1827,Z1827⟩,(R (R u121 Z2964 121) u122 122),Z4627⟩,⟨⟨(R u1 Z817 1),(R Z5504 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1975 u110 110),(R Z6789 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3353,(R Z4876 u76 76)⟩,⟨⟨Z1127,(R Z5739 u117 117),Z1127,Z1127⟩,⟨(R Z2321 u47 47),(R Z7274 u75 75),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3596,Z5040⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5166 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z1689 65),(R Z6136 u95 95),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 (R u56 Z2786 56) 62),(R (R Z4047 u76 76) u127 127)⟩,⟨⟨Z503,(R Z5395 u90 90),Z503,Z503⟩,⟨Z1851,(R Z6448 u119 119),Z1851,Z1851⟩,(R u121 Z3048 121),(R Z4749 u76 76)⟩,⟨⟨(R Z887 u20 20),(R (R Z5557 u93 93) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6870,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z3415,(R (R Z4909 u20 20) u84 84)⟩,⟨⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R Z5822 u127 127),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120)⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R (R Z7452 u28 28) u80 80) u119 119),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3675,(R (R (R Z5073 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z5186 u20 20) u84 84) u127 127),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u106 Z1746 106),(R Z6212 u75 75),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u56 Z2834 56),Z4223⟩,⟨⟨Z606,(R Z5429 u93 93),Z606,Z606⟩,⟨Z1879,(R Z6584 u95 95),Z1879,Z1879⟩,(R u62 (R u57 Z3131 57) 62),(R Z4776 u76 76)⟩,⟨⟨Z1023,(R Z5604 u117 117),Z1023,Z1023⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z7078 u80 80),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3470,Z4953⟩,⟨⟨(R Z1364 u28 28),(R Z5868 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2547 121),(R Z7592 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3737,(R (R Z5095 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5122 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u126 Z1541 126),Z6000,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2663 u116 116),Z3840⟩,⟨⟨(R u7 Z305 7),Z5266,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z6304 u80 80),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u57 Z2947 57),(R Z4467 u127 127)⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z5481,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1948,(R (R Z6754 u28 28) u75 75),Z1948,Z1948⟩,(R (R Z3315 u120 120) u127 127),(R (R Z4840 u76 76) u107 107)⟩,⟨⟨Z1105,Z5691,Z1105,Z1105⟩,⟨(R u106 Z2279 106),(R Z7234 u75 75),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3566,(R Z4998 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5142 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6072,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2735,Z3880⟩,⟨⟨(R u65 Z421 65),(R Z5356 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1831,Z6380,Z1831,Z1831⟩,Z3018,Z4649⟩,⟨⟨(R u1 Z830 1),(R Z5513 u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u7 Z1987 7),(R (R Z6839 u28 28) u95 95),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3373,(R Z4881 u76 76)⟩,⟨⟨(R u7 Z1137 7),(R Z5752 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u62 Z2356 62),(R (R (R Z7297 u28 28) u77 77) u80 80),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3614,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z1701 65),Z6156,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u62 Z2792 62),Z4091⟩,⟨⟨Z547,(R Z5403 u90 90),Z547,Z547⟩,⟨Z1859,Z6468,Z1859,Z1859⟩,Z3104,(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5565 u93 93) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2083,(R Z6919 u77 77),Z2083,Z2083⟩,Z3428,(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R u57 Z1248 57),(R Z5833 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2486 111),(R Z7469 u80 80),(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3691,(R (R (R Z5080 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5196 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u106 Z1753 106),(R Z6220 u75 75),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u56 (R u52 Z2879 52) 56),(R Z4267 u90 90)⟩,⟨⟨(R Z623 u15 15),Z5438,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1894,Z6632,Z1894,Z1894⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z4792 u76 76) u90 90)⟩,⟨⟨Z1046,Z5630,Z1046,Z1046⟩,⟨Z2204,Z7147,Z2204,Z2204⟩,Z3500,Z4960⟩,⟨⟨(R (R Z1390 u75 75) u95 95),Z5906,(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,⟨Z2585,(R Z7693 u28 28),Z2585,Z2585⟩,Z3756,(R (R Z5100 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5127 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1554,Z6016,Z1554,Z1554⟩,(R u52 Z2668 52),Z3860⟩,⟨⟨(R u7 Z336 7),Z5296,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1819,(R Z6324 u80 80),Z1819,Z1819⟩,(R u121 Z2956 121),Z4529⟩,⟨⟨Z774,Z5488,Z774,Z774⟩,⟨Z1954,(R Z6759 u75 75),Z1954,Z1954⟩,Z3325,(R Z4852 u76 76)⟩,⟨⟨Z1114,(R (R Z5704 u117 117) u127 127),Z1114,Z1114⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z7249 u28 28) u75 75),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3572,(R Z5008 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1655 u80 80) u95 95),(R Z6100 u119 119),(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,Z2743,Z3885⟩,⟨⟨Z452,(R Z5371 u90 90),Z452,Z452⟩,⟨(R u52 Z1835 52),(R Z6409 u28 28),(R u52 Z1835 52),(R u52 Z1835 52)⟩,(R u57 Z3022 57),(R Z4679 u117 117)⟩,⟨⟨(R u65 Z847 65),(R (R Z5520 u93 93) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2030,(R Z6844 u28 28),Z2030,Z2030⟩,Z3380,(R (R Z4890 u76 76) u117 117)⟩,⟨⟨(R u7 Z1146 7),(R (R Z5803 u107 107) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 Z2368 62),(R (R Z7424 u28 28) u80 80),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3620,(R (R Z5061 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5176 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1724,(R (R Z6176 u75 75) u80 80),Z1724,Z1724⟩,(R (R Z2821 u117 117) u120 120),(R (R (R Z4135 u20 20) u84 84) u93 93)⟩,⟨⟨Z553,(R (R Z5413 u90 90) u117 117),Z553,Z553⟩,⟨(R Z1867 u116 116),(R Z6500 u95 95),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R (R Z3119 u116 116) u122 122),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107)⟩,⟨⟨Z917,(R (R Z5580 u93 93) u127 127),Z917,Z917⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7018,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3441,(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),Z5841,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2509 57),Z7508,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3719,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117)⟩⟩,⟨⟨⟨Z267,(R Z5222 u93 93),Z267,Z267⟩,⟨(R u106 Z1758 106),(R Z6244 u77 77),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u56 Z2888 56),(R Z4307 u90 90)⟩,⟨⟨Z654,(R Z5450 u117 117),Z654,Z654⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z6672 u119 119),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,(R u126 Z3201 126),(R Z4802 u76 76)⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z5639 u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2247,Z7163,Z2247,Z2247⟩,Z3519,(R Z4965 u127 127)⟩,⟨⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5950 u119 119),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R (R Z7740 u28 28) u95 95) u119 119),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3763,(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5132 u20 20) u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1564,(R Z6040 u77 77),Z1564,Z1564⟩,(R u56 (R u52 Z2677 52) 56),Z3868⟩,⟨⟨(R u7 Z340 7),(R Z5312 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1823,(R Z6335 u80 80),Z1823,Z1823⟩,(R u121 Z2960 121),(R Z4595 u107 107)⟩,⟨⟨(R Z782 u15 15),Z5497,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1966,(R (R Z6784 u80 80) u95 95),Z1966,Z1966⟩,Z3339,(R (R Z4868 u76 76) u107 107)⟩,⟨⟨Z1123,Z5732,Z1123,Z1123⟩,⟨(R Z2316 u47 47),(R (R (R Z7256 u28 28) u75 75) u119 119),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3591,Z5029⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z1663 1),Z6116,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u62 Z2777 62),(R (R Z3995 u76 76) u93 93)⟩,⟨⟨(R u106 Z473 106),(R (R Z5384 u90 90) u107 107),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1845,Z6420,Z1845,Z1845⟩,(R u57 Z3032 57),(R Z4715 u117 117)⟩,⟨⟨Z859,(R Z5534 u93 93),Z859,Z859⟩,⟨(R u56 Z2047 56),Z6858,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3386,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R u56 Z1197 56),(R (R Z5816 u107 107) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2469,(R (R (R Z7444 u28 28) u80 80) u95 95),Z2469,Z2469⟩,Z3644,(R (R Z5067 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5181 u20 20) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u106 Z1740 106),(R Z6192 u75 75),(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u56 Z2829 56),(R (R (R Z4187 u20 20) u84 84) u127 127)⟩,⟨⟨Z561,(R Z5420 u93 93),Z561,Z561⟩,⟨Z1871,(R Z6572 u95 95),Z1871,Z1871⟩,Z3124,(R (R (R Z4763 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5587,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u106 Z2171 106),(R Z7049 u75 75),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3454,(R Z4945 u90 90)⟩,⟨⟨Z1353,(R Z5858 u117 117),Z1353,Z1353⟩,⟨(R u57 Z2524 57),(R (R Z7588 u28 28) u95 95),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3729,(R (R Z5090 u20 20) u84 84)⟩⟩,⟨⟨⟨Z291,Z5239,Z291,Z291⟩,⟨Z1770,(R Z6264 u77 77),Z1770,Z1770⟩,(R (R u56 Z2902 56) u64 64),(R Z4375 u93 93)⟩,⟨⟨(R Z675 u30 30),Z5458,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1924,(R Z6731 u75 75),Z1924,Z1924⟩,Z3229,(R (R Z4824 u76 76) u93 93)⟩,⟨⟨Z1077,Z5655,Z1077,Z1077⟩,⟨Z2251,(R (R (R Z7192 u28 28) u75 75) u80 80),Z2251,Z2251⟩,Z3530,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R (R Z1445 u76 76) u84 84),(R Z5968 u77 77),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u52 Z2617 52),(R Z7759 u28 28),(R u52 Z2617 52),(R u52 Z2617 52)⟩,Z3805,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5119 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1470 u30 30),Z5988,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2660 u116 116) u119 119),Z7823,(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩,Z3830⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z5254 u117 117),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1794,(R (R Z6292 u77 77) u119 119),Z1794,Z1794⟩,(R u57 Z2941 57),(R Z4415 u93 93)⟩,⟨⟨(R (R (R Z701 u77 77) u80 80) u110 110),(R Z5476 u107 107),(R (R (R Z701 u77 77) u80 80) u110 110),(R (R (R Z701 u77 77) u80 80) u110 110)⟩,⟨Z1942,Z6744,Z1942,Z1942⟩,(R u126 Z3302 126),(R Z4836 u76 76)⟩,⟨⟨(R Z1100 u30 30),(R Z5673 u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2262,(R Z7211 u75 75),Z2262,Z2262⟩,Z3548,(R Z4990 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1606,Z6057,Z1606,Z1606⟩,Z2729,Z3877⟩,⟨⟨(R u1 Z392 1),(R (R Z5338 u90 90) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u52 Z1828 52),Z6360,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4635 u117 117)⟩,⟨⟨(R u1 Z823 1),(R (R Z5505 u117 117) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1976 u110 110),(R Z6808 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3355,(R Z4877 u76 76)⟩,⟨⟨Z1128,Z5741,Z1128,Z1128⟩,⟨(R u111 Z2332 111),(R Z7279 u75 75),(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3609,(R Z5043 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5167 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z1692 65),Z6140,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u62 (R u56 Z2787 56) 62),(R (R Z4049 u20 20) u84 84)⟩,⟨⟨(R Z514 u15 15),(R (R Z5396 u90 90) u127 127),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1853,Z6452,Z1853,Z1853⟩,(R u121 Z3059 121),(R (R (R Z4751 u20 20) u76 76) u84 84)⟩,⟨⟨Z897,(R Z5559 u93 93),Z897,Z897⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6874,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3422,(R (R Z4910 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5824 u117 117),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z7457 u80 80) u95 95),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3677,(R (R (R Z5076 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R Z5188 u20 20) u84 84) u117 117),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u106 Z1749 106),(R Z6213 u75 75),(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2836,(R Z4251 u127 127)⟩,⟨⟨Z609,(R (R Z5430 u93 93) u127 127),Z609,Z609⟩,⟨Z1885,(R Z6588 u95 95),Z1885,Z1885⟩,(R u126 (R u121 Z3156 121) 126),(R Z4782 u76 76)⟩,⟨⟨Z1032,Z5606,Z1032,Z1032⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7091,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3471,Z4955⟩,⟨⟨(R Z1365 u28 28),(R (R Z5871 u117 117) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2548 121),(R Z7593 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3738,(R (R Z5096 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u126 Z1542 126),Z6004,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R (R Z2664 u116 116) u119 119),Z3854⟩,⟨⟨(R u7 Z316 7),(R Z5277 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R Z6308 u80 80),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,(R u57 Z2948 57),Z4483⟩,⟨⟨Z770,Z5482,Z770,Z770⟩,⟨Z1949,(R (R Z6755 u75 75) u95 95),Z1949,Z1949⟩,Z3317,(R Z4842 u76 76)⟩,⟨⟨Z1106,(R Z5698 u117 117),Z1106,Z1106⟩,⟨(R u106 Z2280 106),(R (R Z7238 u28 28) u75 75),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3568,(R Z5001 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5143 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6076,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2738,Z3881⟩,⟨⟨(R u65 Z422 65),(R (R Z5362 u90 90) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u52 Z1832 52),(R Z6400 u119 119),(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R u57 Z3019 57),Z4651⟩,⟨⟨(R u65 Z840 65),(R Z5516 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1990 7),(R Z6840 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3375,(R Z4883 u76 76)⟩,⟨⟨(R u7 Z1141 7),(R Z5790 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 Z2358 62),(R (R Z7322 u28 28) u77 77),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3615,(R Z5056 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5172 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z1703 65),(R Z6168 u119 119),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2815 126),(R Z4119 u127 127)⟩,⟨⟨Z548,(R (R Z5404 u90 90) u117 117),Z548,Z548⟩,⟨Z1862,Z6472,Z1862,Z1862⟩,Z3107,(R (R (R Z4755 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z913 u84 84),(R Z5570 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2095 57),(R Z6920 u77 77),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3430,(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R u121 Z1276 121),(R (R Z5834 u117 117) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 Z2488 111),(R Z7479 u80 80),(R u111 Z2488 111),(R u111 Z2488 111)⟩,Z3696,(R (R (R Z5081 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5206 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1754,(R (R Z6232 u75 75) u119 119),Z1754,Z1754⟩,(R u56 Z2881 56),(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R Z625 u15 15),(R Z5439 u117 117),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1897,Z6636,Z1897,Z1897⟩,(R u126 Z3195 126),(R (R Z4793 u76 76) u90 90)⟩,⟨⟨Z1047,(R Z5631 u127 127),Z1047,Z1047⟩,⟨(R Z2210 u47 47),Z7148,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3501,Z4961⟩,⟨⟨(R (R Z1392 u75 75) u95 95),Z5910,(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,⟨Z2605,Z7723,Z2605,Z2605⟩,Z3758,(R (R (R Z5101 u20 20) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1555,(R Z6028 u119 119),Z1555,Z1555⟩,(R u52 Z2669 52),Z3861⟩,⟨⟨(R u7 Z337 7),(R Z5299 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1820,(R Z6328 u80 80),Z1820,Z1820⟩,(R u121 Z2957 121),Z4531⟩,⟨⟨Z777,Z5489,Z777,Z777⟩,⟨Z1957,(R Z6760 u75 75),Z1957,Z1957⟩,Z3326,(R Z4853 u76 76)⟩,⟨⟨Z1115,(R Z5719 u107 107),Z1115,Z1115⟩,⟨Z2295,(R (R Z7250 u28 28) u75 75),Z2295,Z2295⟩,Z3575,Z5010⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1656 u80 80) u95 95),(R Z6104 u75 75),(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,Z2744,Z3886⟩,⟨⟨Z454,(R (R Z5372 u90 90) u127 127),Z454,Z454⟩,⟨Z1836,(R Z6411 u28 28),Z1836,Z1836⟩,(R u57 Z3029 57),(R Z4691 u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z5521 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2041,(R (R Z6847 u28 28) u119 119),Z2041,Z2041⟩,Z3382,(R Z4892 u76 76)⟩,⟨⟨(R u7 Z1148 7),(R Z5805 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u111 (R u79 Z2431 79) 111),(R Z7439 u80 80),(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,Z3632,(R (R Z5062 u20 20) u84 84)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5177 u20 20) u84 84) u127 127),Z163,Z163⟩,⟨(R Z1734 u42 42),(R Z6180 u75 75),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u56 Z2826 56),(R (R Z4139 u20 20) u84 84)⟩,⟨⟨Z555,(R (R Z5417 u90 90) u127 127),Z555,Z555⟩,⟨(R Z1868 u116 116),Z6508,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R Z3120 u122 122),(R (R (R Z4760 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z938 u20 20),(R (R Z5582 u93 93) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z7038 u75 75) u80 80),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3443,Z4935⟩,⟨⟨(R (R Z1311 u28 28) u30 30),(R Z5848 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2512 57),(R Z7512 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3722,(R (R (R Z5086 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨Z268,(R Z5223 u93 93),Z268,Z268⟩,⟨Z1761,(R Z6248 u77 77),Z1761,Z1761⟩,(R u56 (R u52 Z2890 52) 56),(R (R Z4311 u90 90) u127 127)⟩,⟨⟨Z657,(R Z5453 u127 127),Z657,Z657⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6676,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,(R u126 Z3203 126),(R Z4807 u76 76)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5646 u127 127),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2248,(R (R Z7183 u75 75) u77 77),Z2248,Z2248⟩,Z3521,(R Z4966 u93 93)⟩,⟨⟨(R (R Z1442 u84 84) u90 90),Z5956,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2611 u122 122),(R Z7743 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3780,(R (R (R Z5107 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5133 u20 20) u84 84),Z35,Z35⟩,⟨Z1566,(R Z6044 u80 80),Z1566,Z1566⟩,(R u56 (R u52 Z2678 52) 56),Z3873⟩,⟨⟨(R u7 Z341 7),(R Z5321 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u52 Z1824 52),(R Z6336 u80 80),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u121 Z2961 121),(R (R Z4607 u107 107) u117 117)⟩,⟨⟨(R Z783 u15 15),(R Z5498 u127 127),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1969,(R Z6785 u80 80),Z1969,Z1969⟩,Z3341,(R (R Z4869 u76 76) u107 107)⟩,⟨⟨Z1124,Z5736,Z1124,Z1124⟩,⟨(R Z2318 u47 47),(R (R Z7261 u75 75) u95 95),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3593,Z5030⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z1666 1),Z6120,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u62 Z2780 62),(R Z3999 u76 76)⟩,⟨⟨(R u106 Z484 106),(R (R Z5388 u90 90) u107 107),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1846,Z6424,Z1846,Z1846⟩,(R u57 Z3033 57),(R (R Z4719 u117 117) u127 127)⟩,⟨⟨Z864,(R Z5535 u93 93),Z864,Z864⟩,⟨Z2052,Z6859,Z2052,Z2052⟩,Z3388,(R (R (R Z4905 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z1203 u20 20),Z5817,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2472,(R (R Z7445 u28 28) u80 80),Z2472,Z2472⟩,Z3645,(R (R Z5068 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R Z5182 u20 20) u84 84) u127 127),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1741,(R (R Z6200 u75 75) u95 95),Z1741,Z1741⟩,(R u56 Z2830 56),(R Z4191 u90 90)⟩,⟨⟨Z564,(R Z5423 u93 93),Z564,Z564⟩,⟨Z1873,(R Z6576 u95 95),Z1873,Z1873⟩,(R u62 (R u57 Z3125 57) 62),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5594 u117 117),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u106 Z2177 106),(R (R Z7072 u28 28) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3456,(R Z4946 u90 90)⟩,⟨⟨Z1358,(R (R Z5859 u117 117) u127 127),Z1358,Z1358⟩,⟨(R u121 Z2535 121),(R Z7589 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3732,(R (R Z5091 u20 20) u84 84)⟩⟩,⟨⟨⟨Z292,Z5245,Z292,Z292⟩,⟨Z1773,(R Z6268 u77 77),Z1773,Z1773⟩,(R u57 Z2933 57),(R (R Z4387 u93 93) u107 107)⟩,⟨⟨(R Z676 u30 30),Z5459,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1925,(R Z6733 u80 80),Z1925,Z1925⟩,(R (R Z3232 u47 47) u64 64),(R (R (R Z4825 u76 76) u93 93) u127 127)⟩,⟨⟨Z1079,Z5658,Z1079,Z1079⟩,⟨Z2252,(R (R (R Z7193 u75 75) u80 80) u95 95),Z2252,Z2252⟩,Z3531,(R Z4977 u93 93)⟩,⟨⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5972 u80 80),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u52 Z2619 52),(R (R Z7781 u95 95) u119 119),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3806,(R (R (R Z5113 u20 20) u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5120 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1471 u30 30),(R Z5992 u28 28),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R (R Z2661 u116 116) u119 119),Z3833⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z5260,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R Z6296 u80 80),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,(R u57 Z2944 57),(R (R Z4419 u93 93) u127 127)⟩,⟨⟨(R (R (R Z702 u77 77) u80 80) u110 110),(R Z5479 u107 107),(R (R (R Z702 u77 77) u80 80) u110 110),(R (R (R Z702 u77 77) u80 80) u110 110)⟩,⟨Z1945,(R (R Z6749 u75 75) u80 80),Z1945,Z1945⟩,(R u126 Z3303 126),(R (R Z4837 u76 76) u127 127)⟩,⟨⟨(R Z1101 u30 30),(R Z5678 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2264 u42 42),(R (R Z7217 u28 28) u75 75),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3563,Z4991⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5140 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1614,Z6060,Z1614,Z1614⟩,Z2731,Z3878⟩,⟨⟨(R u1 Z398 1),(R Z5352 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1829,(R Z6368 u95 95),Z1829,Z1829⟩,(R u62 (R u57 Z2970 57) 62),Z4643⟩,⟨⟨(R u1 Z827 1),(R Z5508 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1981 7),(R Z6829 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3357,(R Z4878 u76 76)⟩,⟨⟨(R u7 Z1132 7),(R Z5743 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2346 u77 77) u110 110),(R Z7283 u75 75),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,Z3610,Z5045⟩⟩,⟨⟨⟨Z87,(R (R (R Z5168 u20 20) u84 84) u117 117),Z87,Z87⟩,⟨(R u65 Z1698 65),Z6144,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 Z2789 62),(R (R Z4051 u20 20) u84 84)⟩,⟨⟨(R Z515 u15 15),(R Z5397 u90 90),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1855,(R Z6460 u95 95),Z1855,Z1855⟩,Z3071,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90)⟩,⟨⟨Z909,(R (R Z5562 u93 93) u117 117),Z909,Z909⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6912 u75 75),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z3425,(R (R (R Z4912 u20 20) u84 84) u107 107)⟩,⟨⟨(R u57 Z1239 57),Z5826,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2480 u64 64),(R Z7461 u80 80),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3689,(R (R (R Z5077 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1750,(R Z6216 u75 75),Z1750,Z1750⟩,Z2837,(R (R Z4259 u90 90) u93 93)⟩,⟨⟨(R Z620 u15 15),Z5431,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1888,(R (R Z6600 u95 95) u119 119),Z1888,Z1888⟩,(R u62 Z3182 62),(R (R Z4787 u76 76) u90 90)⟩,⟨⟨Z1034,(R Z5617 u107 107),Z1034,Z1034⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z7097 u28 28),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3472,Z4958⟩,⟨⟨Z1376,(R Z5894 u80 80),Z1376,Z1376⟩,⟨Z2560,(R (R Z7596 u28 28) u119 119),Z2560,Z2560⟩,Z3739,(R (R Z5097 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5125 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u126 Z1546 126),Z6008,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2665 u119 119),Z3858⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z5283 u107 107),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R Z6316 u80 80) u95 95),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R u121 Z2954 121),(R Z4499 u117 117)⟩,⟨⟨Z771,Z5483,Z771,Z771⟩,⟨Z1950,(R Z6756 u75 75),Z1950,Z1950⟩,Z3319,(R Z4847 u76 76)⟩,⟨⟨Z1108,(R Z5701 u127 127),Z1108,Z1108⟩,⟨(R u106 Z2282 106),(R Z7244 u75 75),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3569,Z5006⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1650,Z6080,Z1650,Z1650⟩,Z2740,Z3882⟩,⟨⟨Z440,(R Z5366 u90 90),Z440,Z440⟩,⟨Z1833,Z6404,Z1833,Z1833⟩,(R u57 Z3020 57),(R Z4659 u117 117)⟩,⟨⟨(R u65 Z843 65),(R (R Z5517 u93 93) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1993 7),(R Z6841 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3376,(R Z4887 u76 76)⟩,⟨⟨(R u7 Z1143 7),(R Z5796 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u62 Z2362 62),(R Z7337 u77 77),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3616,(R (R (R Z5057 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5173 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1706,(R (R Z6172 u75 75) u77 77),Z1706,Z1706⟩,(R u126 Z2816 126),(R (R Z4123 u20 20) u84 84)⟩,⟨⟨Z550,(R Z5406 u90 90),Z550,Z550⟩,⟨(R Z1865 u116 116),Z6476,(R Z1865 u116 116),(R Z1865 u116 116)⟩,Z3116,(R (R (R Z4756 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5575 u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2097 57),(R (R Z6931 u77 77) u119 119),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3433,(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R u121 Z1277 121),Z5838,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2497,(R (R Z7482 u80 80) u119 119),Z2497,Z2497⟩,Z3716,(R (R (R Z5082 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5214,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u106 Z1755 106),(R (R Z6236 u77 77) u80 80),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u56 (R u52 Z2884 52) 56),(R Z4283 u90 90)⟩,⟨⟨Z652,Z5441,Z652,Z652⟩,⟨Z1902,(R Z6652 u119 119),Z1902,Z1902⟩,(R u126 Z3197 126),(R (R Z4799 u76 76) u93 93)⟩,⟨⟨Z1049,Z5636,Z1049,Z1049⟩,⟨(R Z2212 u47 47),Z7153,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3503,(R Z4962 u117 117)⟩,⟨⟨(R (R Z1393 u75 75) u95 95),Z5930,(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R Z7734 u28 28) u95 95),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3759,(R (R (R Z5102 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5130 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1557,Z6032,Z1557,Z1557⟩,(R u56 (R u52 Z2671 52) 56),Z3864⟩,⟨⟨(R u7 Z338 7),Z5301,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u52 Z1821 52),(R Z6329 u80 80),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u121 Z2958 121),(R Z4539 u117 117)⟩,⟨⟨(R Z779 u15 15),Z5492,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1960,(R Z6782 u80 80),Z1960,Z1960⟩,Z3333,(R Z4854 u76 76)⟩,⟨⟨Z1118,(R Z5723 u107 107),Z1118,Z1118⟩,⟨Z2304,(R (R Z7252 u28 28) u75 75),Z2304,Z2304⟩,Z3579,(R Z5023 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1657 u80 80) u95 95),(R Z6108 u77 77),(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,Z2772,(R (R (R Z3979 u20 20) u76 76) u84 84)⟩,⟨⟨Z461,(R (R Z5382 u90 90) u107 107),Z461,Z461⟩,⟨(R u52 Z1837 52),(R Z6412 u28 28),(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u57 Z3030 57),(R Z4695 u117 117)⟩,⟨⟨(R u65 Z851 65),(R Z5525 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u56 Z2042 56),(R Z6852 u95 95),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3384,(R (R Z4899 u76 76) u117 117)⟩,⟨⟨(R u7 Z1149 7),(R Z5809 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u111 (R (R Z2448 u103 103) u107 107) 111) u127 127),(R Z7440 u80 80),(R (R u111 (R (R Z2448 u103 103) u107 107) 111) u127 127),(R (R u111 (R (R Z2448 u103 103) u107 107) 111) u127 127)⟩,Z3633,(R (R (R Z5064 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5178 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1735,(R Z6184 u75 75),Z1735,Z1735⟩,(R u56 Z2827 56),(R (R Z4147 u20 20) u84 84)⟩,⟨⟨Z557,(R Z5418 u93 93),Z557,Z557⟩,⟨(R Z1869 u116 116),Z6512,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R Z3121 u116 116) u122 122),(R (R (R Z4761 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 Z2126 121),(R (R Z7043 u28 28) u75 75),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3445,(R Z4941 u90 90)⟩,⟨⟨(R (R Z1314 u28 28) u30 30),(R Z5852 u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2518 57),(R Z7568 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3724,(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127)⟩⟩,⟨⟨⟨Z269,(R Z5233 u93 93),Z269,Z269⟩,⟨Z1765,(R Z6252 u77 77),Z1765,Z1765⟩,(R u56 (R u52 Z2891 52) 56),(R Z4315 u93 93)⟩,⟨⟨Z663,Z5456,Z663,Z663⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6685 u119 119),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u126 Z3208 126),(R (R Z4812 u76 76) u127 127)⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R Z5649 u117 117) u127 127),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2249,(R (R Z7184 u75 75) u77 77),Z2249,Z2249⟩,Z3524,(R Z4968 u93 93)⟩,⟨⟨(R (R Z1443 u76 76) u90 90),(R Z5963 u75 75),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7749 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3801,(R (R (R Z5108 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1574 u15 15),Z6048,(R Z1574 u15 15),(R Z1574 u15 15)⟩,(R u56 (R u52 Z2683 52) 56),Z3874⟩,⟨⟨(R u7 Z342 7),(R Z5325 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1825,(R (R Z6348 u80 80) u119 119),Z1825,Z1825⟩,(R u121 Z2962 121),(R (R Z4619 u107 107) u127 127)⟩,⟨⟨Z811,(R Z5499 u117 117),Z811,Z811⟩,⟨(R Z1971 u110 110),(R Z6786 u80 80),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3351,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨Z1125,(R Z5737 u127 127),Z1125,Z1125⟩,⟨(R Z2319 u47 47),(R Z7267 u75 75),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3594,Z5034⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z1672 1),Z6124,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 Z2781 62),(R (R Z4015 u76 76) u107 107)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5389 u90 90) u107 107) u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1848,Z6428,Z1848,Z1848⟩,(R u57 Z3034 57),(R Z4731 u127 127)⟩,⟨⟨Z873,(R (R Z5538 u93 93) u117 117),Z873,Z873⟩,⟨Z2067,Z6864,Z2067,Z2067⟩,Z3390,(R (R Z4906 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z5818,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z7446 u28 28) u80 80),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3647,(R (R (R Z5069 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u106 Z1743 106),(R Z6204 u75 75),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u56 Z2832 56),(R Z4199 u93 93)⟩,⟨⟨(R Z569 u28 28),(R Z5426 u93 93),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1874,(R Z6580 u95 95),Z1874,Z1874⟩,(R u62 (R u57 Z3129 57) 62),(R (R (R Z4766 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5597 u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z7074 u80 80),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3458,(R Z4950 u90 90)⟩,⟨⟨Z1360,(R Z5862 u127 127),Z1360,Z1360⟩,⟨(R u121 Z2541 121),(R Z7590 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3733,(R (R (R Z5093 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨Z293,(R Z5249 u107 107),Z293,Z293⟩,⟨Z1787,(R Z6272 u77 77),Z1787,Z1787⟩,(R u57 Z2938 57),(R Z4391 u93 93)⟩,⟨⟨(R Z677 u30 30),Z5462,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1928,(R Z6738 u28 28),Z1928,Z1928⟩,(R Z3233 u64 64),(R Z4827 u76 76)⟩,⟨⟨Z1082,(R Z5659 u117 117),Z1082,Z1082⟩,⟨Z2259,(R (R Z7194 u75 75) u80 80),Z2259,Z2259⟩,Z3534,Z4983⟩,⟨⟨Z1459,Z5976,Z1459,Z1459⟩,⟨(R u52 Z2620 52),Z7798,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3809,(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19669 ok19669)
