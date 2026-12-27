import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s35961 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954848892238331932) (lf 7305676346494193844244) (lf 155653)) (node (lf 6912663591) (lf 7379535393577343860780) (lf 6912663591) (lf 6912663591)) (node (lf 113263322349706) (lf 8265096218100487585864) (lf 113263322349706) (lf 113263322349706)) (node (lf 811091) (lf 137999849865254) (lf 811091) (lf 811091))) (node (node (lf 221195) (lf 116557561544788) (lf 6272631660065350516762) (lf 221195)) (node (lf 3154468903) (lf 123157785346106) (lf 3154468903) (lf 3154468903)) (node (lf 6375923735) (lf 1026943867054456922) (lf 6375923735) (lf 6375923735)) (node (lf 2089087) (lf 138003608305758) (lf 2089087) (lf 2089087))) (node (node (lf 12013756563) (lf 109957203165208) (lf 1071957877524906022) (lf 12013756563)) (node (lf 34638576115739) (lf 7822257256844736544822) (lf 34638576115739) (lf 34638576115739)) (node (lf 8523620447) (lf 134699302060040) (lf 8523620447) (lf 8523620447)) (node (lf 3260715) (lf 828753600028393480) (lf 3260715) (lf 3260715))) (node (node (lf 103914386186389) (lf 7379562406379015110684) (lf 103914386186389) (lf 103914386186389)) (node (lf 117111478853827) (lf 9371846811632964010042) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805189808295) (lf 1130525562327777302) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391845) (lf 693631312589963276) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1204363) (lf 13422878792) (lf 7969876226739257507860) (lf 1204363)) (node (lf 7046832165) (lf 900814489514475564) (lf 7046832165) (lf 7046832165)) (node (lf 1695943) (lf 1026930673317609544) (lf 1695943) (lf 1695943)) (node (lf 1859763) (lf 1130512369530224682) (lf 1859763) (lf 1859763))) (node (node (lf 774698310208405636) (lf 1144039658134208523) (lf 891803990382395424) (lf 774698310208405636)) (node (lf 4362477615) (lf 13422395464) (lf 4362477615) (lf 4362477615)) (node (lf 8120901657) (lf 1026943868396666976) (lf 8120901657) (lf 8120901657)) (node (lf 3219847) (lf 5682263782215928414216) (lf 3219847) (lf 3219847))) (node (node (lf 116558702747780) (lf 123151745499160) (lf 972878686393663536) (lf 116558702747780)) (node (lf 12953559197) (lf 9371810780636921724982) (lf 12953559197) (lf 12953559197)) (node (lf 53332690018337) (lf 101164466003980) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244351) (lf 882806691161735176) (lf 3244351) (lf 3244351))) (node (node (lf 2080595991) (lf 9371846795140289593372) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 8412724206189379584058) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032777) (lf 137999044902938) (lf 8121032777) (lf 8121032777)) (node (lf 3359091) (lf 747674510937079820) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9463472261) (lf 1138808) (lf 972859988789952534) (lf 9463472261)) (node (lf 102815948431523) (lf 1008900880974168108) (lf 102815948431523) (lf 102815948431523)) (node (lf 123159128375440) (lf 125351037190220) (lf 123159128375440) (lf 123159128375440)) (node (lf 974951) (lf 111063023444042) (lf 974951) (lf 974951))) (node (node (lf 1433735) (lf 900814488306286616) (lf 6494001601647080685604) (lf 1433735)) (node (lf 12282388627) (lf 17046683724) (lf 12282388627) (lf 12282388627)) (node (lf 123159866671304) (lf 137998105485324) (lf 123159866671304) (lf 123159866671304)) (node (lf 3162383) (lf 6493929528659879837704) (lf 3162383) (lf 3162383))) (node (node (lf 48930482233365) (lf 774704903854850076) (lf 909835988728627270) (lf 48930482233365)) (node (lf 35738356162593) (lf 1026920777310224438) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 693635714730115092) (lf 15369789603) (lf 15369789603)) (node (lf 3457353) (lf 8781541966586139164680) (lf 3457353) (lf 3457353))) (node (node (lf 87045020344130017658339344) (lf 1144000075715526684) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57729259970569) (lf 105559156686912) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742765) (lf 134704670638112) (lf 7315742765) (lf 7315742765)) (node (lf 3391869) (lf 6493929535256949604372) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1122439) (lf 102263910498362) (lf 101165136936982) (lf 1122439)) (node (lf 130304007577771) (lf 105565330604086) (lf 130304007577771) (lf 130304007577771)) (node (lf 117112149942421) (lf 139646433312844) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007675) (lf 1130525565414785092) (lf 1007675) (lf 1007675))) (node (node (lf 11879456905) (lf 17046683672) (lf 1071957877390688292) (lf 11879456905)) (node (lf 135802102669463) (lf 15033253984) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241869853) (lf 137997836353544) (lf 6241869853) (lf 6241869853)) (node (lf 3244315) (lf 747672307484590088) (lf 3244315) (lf 3244315))) (node (node (lf 102815008776339) (lf 10469965852) (lf 891820485338775620) (lf 102815008776339)) (node (lf 13356277955) (lf 864793388137316410) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 134700107366420) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424599) (lf 7231790286609372577804) (lf 3424599) (lf 3424599))) (node (node (lf 15235080355) (lf 109962706092076) (lf 15235080355) (lf 15235080355)) (node (lf 972888033719779464) (lf 9371972915721065496640) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911055) (lf 1103490771363348516) (lf 16040911055) (lf 16040911055)) (node (lf 1105944) (lf 693635713455046676) (lf 1105944) (lf 1105944))))) (node (node (node (node (lf 286739) (lf 1144000076588236828) (lf 8191147083631627206676) (lf 286739)) (node (lf 819750800901554310) (lf 8486340038001930223660) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928551710733) (lf 954873080219074632) (lf 59928551710733) (lf 59928551710733)) (node (lf 2023669) (lf 1103492970520854566) (lf 2023669) (lf 2023669))) (node (node (lf 1269899) (lf 126453166162010) (lf 828755800259641370) (lf 1269899)) (node (lf 7449468967) (lf 12483231802) (lf 7449468967) (lf 7449468967)) (node (lf 12618104422856315781142) (lf 1144037459110920282) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 69826438225983) (lf 5460866824533992112136) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 46731190542357) (lf 109959216431128) (lf 972868785957175334) (lf 46731190542357)) (node (lf 11585104751532957909018) (lf 8486340043499488362550) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105785658228184424664121374) (lf 1130484879725854732) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522861) (lf 8191102041038283653128) (lf 3522861) (lf 3522861))) (node (node (lf 121506572181645) (lf 8486367050803601473564) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111478853765) (lf 1035930175722324026) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108012517094375590) (lf 137999044313114) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3359079) (lf 738667307118886924) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597587) (lf 737291) (lf 891794097059708948) (lf 1597587)) (node (lf 1333122667527847944) (lf 900814491527741484) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 14966972619) (lf 1035937873511891016) (lf 14966972619) (lf 14966972619)) (node (lf 958565) (lf 134701583761450) (lf 958565) (lf 958565))) (node (node (lf 647185) (lf 9329115242) (lf 111063023042592) (lf 647185)) (node (lf 11215908654132681342992) (lf 125357748158536) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426865737) (lf 1144037459111002208) (lf 66526426865737) (lf 66526426865737)) (node (lf 3449251) (lf 828743704423596040) (lf 3449251) (lf 3449251))) (node (node (lf 100615985488019) (lf 1035951066443415576) (lf 107764488110142) (lf 100615985488019)) (node (lf 35738356244527) (lf 8265042165009354391606) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401457348640) (lf 1130512367516958732) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3375425) (lf 999900281473581064) (lf 3375425) (lf 3375425))) (node (node (lf 6375596055) (lf 1026906483658948636) (lf 6375596055) (lf 6375596055)) (node (lf 1035937878814244998) (lf 1035930175990972474) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030076801099) (lf 134701314785312) (lf 61030076801099) (lf 61030076801099)) (node (lf 3506547) (lf 7969786150348663422988) (lf 3506547) (lf 3506547)))) (node (node (node (lf 10000375941) (lf 100064886882358) (lf 6493992586751244533782) (lf 10000375941)) (node (lf 837764100167843978) (lf 94566053789740) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 745555) (lf 139646433181772) (lf 745555) (lf 745555)) (node (lf 17114783927) (lf 16443179112) (lf 17114783927) (lf 17114783927))) (node (node (lf 1695919) (lf 12214255640) (lf 828755800930730020) (lf 1695919)) (node (lf 1499191) (lf 126458065109076) (lf 1499191) (lf 1499191)) (node (lf 52232909905995) (lf 138000521404464) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293455) (lf 7305586267904576503816) (lf 3293455) (lf 3293455))) (node (node (lf 10330573015638421454856) (lf 9371720694350722990108) (lf 1071965575314260038) (lf 10330573015638421454856)) (node (lf 106115557171377) (lf 8412724203990356328502) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 1103472078591655956) (lf 1876069) (lf 1876069)) (node (lf 3260747) (lf 972852293282758664) (lf 3260747) (lf 3260747))) (node (node (lf 87046201075363972785569808) (lf 1008892086491807772) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 99135754527523827993837576) (lf 105561169952832) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1941733) (lf 16845176864) (lf 1941733) (lf 1941733)) (node (lf 3506557) (lf 8191029990041315360788) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1122313) (lf 109960491532360) (lf 882787997316579350) (lf 1122313)) (node (lf 97318390243469) (lf 12214550582) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330671253) (lf 116555346821204) (lf 121510330671253) (lf 121510330671253)) (node (lf 893021) (lf 1130525565549002822) (lf 893021) (lf 893021))) (node (node (lf 1543675923) (lf 102260621656088) (lf 828755801064947750) (lf 1543675923)) (node (lf 1107986675685277862) (lf 15301689444) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6241820749) (lf 1130496974085505032) (lf 6241820749) (lf 6241820749)) (node (lf 3178785) (lf 891787497707929608) (lf 3178785) (lf 3178785))) (node (node (lf 837755303000948874) (lf 819740899189112860) (lf 8191327255104513048646) (lf 837755303000948874)) (node (lf 13624729795) (lf 8412580091001303466042) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 137998775877654) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440987) (lf 8191020978444014092300) (lf 3440987) (lf 3440987))) (node (node (lf 6778363941) (lf 123156845821996) (lf 6778363941) (lf 6778363941)) (node (lf 50032947060803) (lf 105561170198592) (lf 50032947060803) (lf 50032947060803)) (node (lf 1144045712428351662) (lf 1103500666968145956) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 9060319256) (lf 101165002129428) (lf 9060319256) (lf 9060319256))))) (node (node (node (node (lf 1106053) (lf 900814492802809900) (lf 909828289731313684) (lf 1106053)) (node (lf 8486322024707295297670) (lf 864785691555921964) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 109958277054536) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 1130525563401519142) (lf 2056439) (lf 2056439))) (node (node (lf 42334217805837) (lf 139647037456474) (lf 972878684917268506) (lf 42334217805837)) (node (lf 16040468655) (lf 116561118134336) (lf 16040468655) (lf 16040468655)) (node (lf 5973385289) (lf 126450951569498) (lf 5973385289) (lf 5973385289)) (node (lf 140204310388959) (lf 6051162634893771505672) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10182981046451145187332) (lf 8053686296) (lf 909828291207708714) (lf 10182981046451145187332)) (node (lf 1126003273486450842) (lf 7379562420672666271798) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123160269275294) (lf 137998104789004) (lf 123160269275294) (lf 123160269275294)) (node (lf 3408183) (lf 7305676339897124077576) (lf 3408183) (lf 3408183))) (node (node (lf 990895282651873420) (lf 900805692481929244) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 954873085387358340) (lf 8265096210403906191418) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731273498697) (lf 1130500273828397082) (lf 57731273498697) (lf 57731273498697)) (node (lf 3441003) (lf 891789696731185164) (lf 3441003) (lf 3441003)))) (node (node (node (lf 872488965) (lf 15301959780) (lf 972858890352525332) (lf 872488965)) (node (lf 58827026571307) (lf 1026915279751970860) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040845519) (lf 116554273030220) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 1130512369932877872) (lf 2023543) (lf 2023543))) (node (node (lf 1187975) (lf 85767007469592) (lf 999906875724562464) (lf 1187975)) (node (lf 12953460909) (lf 139651399532616) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769369) (lf 9371981942711529554020) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178761) (lf 7453151213295266594824) (lf 3178761) (lf 3178761))) (node (node (lf 819742003734659206) (lf 1035953265466703896) (lf 122058139484222) (lf 819742003734659206)) (node (lf 34638576148527) (lf 9371846809433940754486) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305049) (lf 1130525561656688652) (lf 15101305049) (lf 15101305049)) (node (lf 3522881) (lf 7453367386077380771848) (lf 3522881) (lf 3522881))) (node (node (lf 14966579351) (lf 1144000075715411996) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964805) (lf 900825483691229248) (lf 48933166964805) (lf 48933166964805)) (node (lf 109412288176133265261609034) (lf 138000520839200) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424633) (lf 999900281742016524) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221666949) (lf 100064887128118) (lf 8191102048734865047574) (lf 13221666949)) (node (lf 26941055131661) (lf 1026915281094344748) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 123153356161100) (lf 14295916691) (lf 14295916691)) (node (lf 13872496543863466164312) (lf 138002265882686) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214731789) (lf 622616) (lf 7305703376888051138596) (lf 2214731789)) (node (lf 65425170161703) (lf 15033172058) (lf 65425170161703) (lf 65425170161703)) (node (lf 104576584825608357357961290) (lf 138004682154094) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162391) (lf 675614717875765256) (lf 3162391) (lf 3162391))) (node (node (lf 50031738724379) (lf 109961632350236) (lf 999917876880851032) (lf 50031738724379)) (node (lf 12953518256) (lf 1026920777712959542) (lf 12953518256) (lf 12953518256)) (node (lf 107598678076773038304280612) (lf 134702523645972) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490125) (lf 5682263784414951669772) (lf 3490125) (lf 3490125))) (node (node (lf 3422904355) (lf 1035913683316555804) (lf 3422904355) (lf 3422904355)) (node (lf 119310502125765) (lf 1008911876090445888) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826438324327) (lf 1130494776941264932) (lf 69826438324327) (lf 69826438324327)) (node (lf 3408255) (lf 6272586620770541846548) (lf 3408255) (lf 3408255)))) (node (node (node (lf 79791760533807327459983364) (lf 116557561364556) (lf 738675003700281370) (lf 79791760533807327459983364)) (node (lf 8707655931444491223180) (lf 12214681654) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002017000365523092) (lf 1008922872817385556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056381) (lf 1130534361642156102) (lf 2056381) (lf 2056381))) (node (node (lf 5570256915) (lf 900825483422728216) (lf 792724800862027814) (lf 5570256915)) (node (lf 12886417590) (lf 15436021862) (lf 12886417590) (lf 12886417590)) (node (lf 15101305045) (lf 137997836599304) (lf 15101305045) (lf 15101305045)) (node (lf 3293473) (lf 74773770272776) (lf 3293473) (lf 3293473))) (node (node (lf 18143888236557) (lf 819740901202378780) (lf 999910174930747466) (lf 18143888236557)) (node (lf 15235375299) (lf 9371810782835944980538) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798918) (lf 1130496975025029142) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162463) (lf 6272568601973985820684) (lf 3162463) (lf 3162463))) (node (node (lf 94569074278532) (lf 11543707692) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979607107) (lf 109957203198024) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941681) (lf 137999715991588) (lf 1941681) (lf 1941681)) (node (lf 126452897726488) (lf 972858889278324756) (lf 126452897726488) (lf 126452897726488))))) (node (node (node (node (lf 1597573) (lf 12214951990) (lf 1071957876316946452) (lf 1597573)) (node (lf 3288653833) (lf 864785693569187884) (lf 3288653833) (lf 3288653833)) (node (lf 6375989319) (lf 8486511190180933402696) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 1130534359494672422) (lf 2056419) (lf 2056419))) (node (node (lf 95118293082253) (lf 123152416636939) (lf 7969885237237047148570) (lf 95118293082253)) (node (lf 1071953480082866342) (lf 126456722931776) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 8120967257) (lf 139646433312858) (lf 8120967257) (lf 8120967257)) (node (lf 140204511707358) (lf 7453115184498247565320) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 954848892909928580) (lf 1026937269984591896) (lf 972870984980430890) (lf 954848892909928580)) (node (lf 12953559227) (lf 8412580088802280210486) (lf 12953559227) (lf 12953559227)) (node (lf 139652943691934) (lf 1130494775330652172) (lf 139652943691934) (lf 139652943691934)) (node (lf 3473723) (lf 7305703361494888349704) (lf 3473723) (lf 3473723))) (node (node (lf 2214846491) (lf 8412616103305648078876) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276696404100) (lf 1035930175722438714) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7047274569) (lf 1130512368456482842) (lf 7047274569) (lf 7047274569)) (node (lf 3285391) (lf 7969732107153134878732) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 1106026) (lf 7305604289999667413014) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 1144008871808434220) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1843401) (lf 116555346772044) (lf 1843401) (lf 1843401)) (node (lf 8121147447) (lf 138000521297968) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302667) (lf 85769020735512) (lf 108858631045152) (lf 1302667)) (node (lf 1466419) (lf 15301640268) (lf 1466419) (lf 1466419)) (node (lf 123159866671304) (lf 1144040757645885542) (lf 123159866671304) (lf 123159866671304)) (node (lf 3195149) (lf 5682272789415183171592) (lf 3195149) (lf 3195149))) (node (node (lf 18143619768329) (lf 139646433427480) (lf 972885284000301124) (lf 18143619768329)) (node (lf 96114251527134608856825886) (lf 1035927976699068470) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7181475939) (lf 1103464382010146836) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 7453376393276635529224) (lf 3227975) (lf 3227975))) (node (node (lf 53328528777233) (lf 1008892084881145884) (lf 53328528777233) (lf 53328528777233)) (node (lf 48933166964745) (lf 8486403099391829803072) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176132714901618730) (lf 134703462531104) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3539321) (lf 8191264172823892541452) (lf 3539321) (lf 3539321)))) (node (node (node (lf 73735) (lf 102263910252602) (lf 792716004769005590) (lf 73735)) (node (lf 11068532859376786292772) (lf 94566053920812) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974726248130400632852) (lf 1144039658134208588) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056315) (lf 138004682096702) (lf 2056315) (lf 2056315))) (node (node (lf 3288604689) (lf 15301640216) (lf 891813892295540772) (lf 3288604689)) (node (lf 11437512780695877238806) (lf 983130) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810525) (lf 1130484879457419272) (lf 1810525) (lf 1810525)) (node (lf 3326231) (lf 7453178234893030866952) (lf 3326231) (lf 3326231))) (node (node (lf 85232590957989897477251082) (lf 123155772080156) (lf 130854232637544) (lf 85232590957989897477251082)) (node (lf 5033730115) (lf 9371981917422762115126) (lf 5033730115) (lf 5033730115)) (node (lf 130307497435301) (lf 1130512368053829652) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473749) (lf 6272559594774731063308) (lf 3473749) (lf 3473749))) (node (node (lf 12013838499) (lf 1144000075715772444) (lf 12013838499) (lf 12013838499)) (node (lf 14564270277) (lf 1008911876761583680) (lf 14564270277) (lf 14564270277)) (node (lf 13503516619794991923246) (lf 134702523777060) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 9059893259) (lf 7305604288900155785236) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 109960357789828) (lf 139646433067019) (lf 891797393312579610) (lf 109960357789828)) (node (lf 1433647) (lf 109963645616186) (lf 1433647) (lf 1433647)) (node (lf 5973270551) (lf 1035944469642133588) (lf 5973270551) (lf 5973270551)) (node (lf 1941725) (lf 138002266128458) (lf 1941725) (lf 1941725))) (node (node (lf 14161191059) (lf 105561169854488) (lf 909828290939273254) (lf 14161191059)) (node (lf 12886417590) (lf 17046683768) (lf 12886417590) (lf 12886417590)) (node (lf 1826911) (lf 1130514566271811592) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 828752500516749320) (lf 3309863) (lf 3309863))) (node (node (lf 51129505521685) (lf 837755297698627612) (lf 51129505521685) (lf 51129505521685)) (node (lf 55530505183301) (lf 8265042167208377647162) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526567) (lf 1103489670912180246) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440993) (lf 6125012663782550487052) (lf 3440993) (lf 3440993))) (node (node (lf 1026915284114751620) (lf 7822239236948668891180) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 109958276939848) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974947) (lf 1130496976098770982) (lf 974947) (lf 974947)) (node (lf 819740903416971292) (lf 6494001592850987663380) (lf 819740903416971292) (lf 819740903416971292)))))) (node (node (node (node (node (lf 286725) (lf 85771235835932) (lf 7969759133148945661972) (lf 286725)) (node (lf 88859811120685952352403462) (lf 837764093791649836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132458688581) (lf 8412670170690432434248) (lf 51132458688581) (lf 51132458688581)) (node (lf 811059) (lf 1103489671985922086) (lf 811059) (lf 811059))) (node (node (lf 352267) (lf 123154631229530) (lf 6493992588950267789338) (lf 352267)) (node (lf 4228243499) (lf 125356808634426) (lf 4228243499) (lf 4228243499)) (node (lf 7986733079) (lf 1035951066443415642) (lf 7986733079) (lf 7986733079)) (node (lf 69826975227999) (lf 1130534363252768862) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14161240211) (lf 1008916274136809496) (lf 7305793449980110340134) (lf 14161240211)) (node (lf 34638576050203) (lf 837769592289312822) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087631) (lf 137997836943368) (lf 6376087631) (lf 6376087631)) (node (lf 3309867) (lf 7231871349203642138632) (lf 3309867) (lf 3309867))) (node (node (lf 121506572230805) (lf 864776895462899740) (lf 121506572230805) (lf 121506572230805)) (node (lf 125907571876035) (lf 102260621803578) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720846534) (lf 134700241584150) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424613) (lf 7305604284502109274124) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335435) (lf 1138764) (lf 7453376399873705295892) (lf 1335435)) (node (lf 7046733833) (lf 8412616112101741101100) (lf 7046733833) (lf 7046733833)) (node (lf 1827023) (lf 1026930674257133640) (lf 1827023) (lf 1827023)) (node (lf 1728691) (lf 1130514568553513002) (lf 1728691) (lf 1728691))) (node (node (lf 774704907479523466) (lf 1144040758250029158) (lf 999890383049900064) (lf 774704907479523466)) (node (lf 4362477613) (lf 116561655005256) (lf 4362477613) (lf 4362477613)) (node (lf 53332287332425) (lf 9371972933313251541088) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227907) (lf 666607513789169672) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 7114276888) (lf 101166881767472) (lf 1237015)) (node (lf 12684992669) (lf 900819986133090358) (lf 12684992669) (lf 12684992669)) (node (lf 53332555800609) (lf 137998105034764) (lf 53332555800609) (lf 53332555800609)) (node (lf 3277119) (lf 891813890416492552) (lf 3277119) (lf 3277119))) (node (node (lf 4228112411) (lf 954848888547278876) (lf 4228112411) (lf 4228112411)) (node (lf 127007083520195) (lf 8486529196882861523002) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030211084363) (lf 1130534358689366042) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391859) (lf 7969759128750899150860) (lf 3391859) (lf 3391859)))) (node (node (node (lf 10000343173) (lf 17046757502) (lf 82470351667222) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 1026915279752085548) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728595) (lf 126450683035724) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 138002266783818) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695879) (lf 94563100622872) (lf 828753601907441700) (lf 1695879)) (node (lf 12550824099) (lf 14227816532) (lf 12550824099) (lf 12550824099)) (node (lf 52233044189259) (lf 137999716098084) (lf 52233044189259) (lf 52233044189259)) (node (lf 3211535) (lf 828744803935240200) (lf 3211535) (lf 3211535))) (node (node (lf 48929945329673) (lf 8264916049926136627228) (lf 972886383511928902) (lf 48929945329673)) (node (lf 175926223028272) (lf 1035927976699183158) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 1130488178797658132) (lf 15504007363) (lf 15504007363)) (node (lf 3490121) (lf 7969903241739952013320) (lf 3490121) (lf 3490121))) (node (node (lf 87046200935750735069642768) (lf 8412724189696705167388) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57730333745161) (lf 1008911876090331200) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693645) (lf 138003205521440) (lf 7315693645) (lf 7315693645)) (node (lf 3416479) (lf 828744804740546580) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1237127) (lf 1144016568994218042) (lf 891795194289569814) (lf 1237127)) (node (lf 103915460059301) (lf 109963377180726) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510599237829) (lf 139646433427532) (lf 121510599237829) (lf 121510599237829)) (node (lf 2089211) (lf 134703328591940) (lf 2089211) (lf 2089211))) (node (node (lf 1187977) (lf 100060658843672) (lf 8191264186018032074788) (lf 1187977)) (node (lf 100617327796375) (lf 15033368672) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321749) (lf 1103472077786349576) (lf 6510321749) (lf 6510321749)) (node (lf 3277083) (lf 792708304429383688) (lf 3277083) (lf 3277083))) (node (node (lf 6862900449933387776138) (lf 139648446742556) (lf 8191327254005001420868) (lf 6862900449933387776138)) (node (lf 13624713411) (lf 7822284280641524072506) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820014244) (lf 137998642249748) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3490135) (lf 7305577262904345001996) (lf 3490135) (lf 3490135))) (node (node (lf 12013887651) (lf 11543347244) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 1035933474525855808) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 1130512369127571492) (lf 16040911023) (lf 16040911023)) (node (lf 1138712) (lf 738671705165398036) (lf 1138712) (lf 1138712))))) (node (node (node (node (lf 548883) (lf 11543863340) (lf 792714905257377812) (lf 548883)) (node (lf 1035923583015338118) (lf 837764095804915756) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124504285601153092) (lf 9371900862525073948744) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2056437) (lf 1130514568285077542) (lf 2056437) (lf 2056437))) (node (node (lf 1400971) (lf 7114276871) (lf 7305703371390492999706) (lf 1400971)) (node (lf 7449600047) (lf 139650460008506) (lf 7449600047) (lf 7449600047)) (node (lf 12618104419557378146326) (lf 1035953265466703962) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 14093884496544902529118) (lf 5534653800828964536328) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10182728842672787832836) (lf 1144024264971190296) (lf 8781623047872106397734) (lf 10182728842672787832836)) (node (lf 11585104749883086422042) (lf 837769593363054646) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202833862863) (lf 1130485979237498892) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244337) (lf 747672311913824264) (lf 3244337) (lf 3244337))) (node (node (lf 846763051944411276) (lf 864776897476165660) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125907571875973) (lf 102261695545402) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108016365720617126) (lf 1130493676758532122) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457383) (lf 747674506507845644) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597603) (lf 1138778) (lf 7969903248337021779988) (lf 1597603)) (node (lf 1400875) (lf 954857684640301100) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 9371981927318366765128) (lf 16040714443) (lf 16040714443)) (node (lf 958549) (lf 138000118644778) (lf 958549) (lf 958549))) (node (node (lf 647215) (lf 139646433312779) (lf 118759604551712) (lf 647215)) (node (lf 106114751783085) (lf 126457259802696) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426865689) (lf 1144037459111116896) (lf 66526426865689) (lf 66526426865689)) (node (lf 3514795) (lf 666607515802435592) (lf 3514795) (lf 3514795))) (node (node (lf 86871553228934) (lf 123152416636952) (lf 108863999754302) (lf 86871553228934)) (node (lf 69823350956091) (lf 8412616117599299239990) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401323098144) (lf 1130514566540247052) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3408193) (lf 101164197412872) (lf 3408193) (lf 3408193))) (node (node (lf 6375858207) (lf 1035913683047907356) (lf 6375858207) (lf 6375858207)) (node (lf 1035941177416278150) (lf 9371981919621785370682) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030076801067) (lf 137999849668640) (lf 61030076801067) (lf 61030076801067)) (node (lf 3252619) (lf 792710507210866700) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 954863185889493046) (lf 7969732112650693017622) (lf 11074117765)) (node (lf 837765199679471754) (lf 8412724198492798189612) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6107586627) (lf 1026943867054456908) (lf 6107586627) (lf 6107586627)) (node (lf 16577781943) (lf 16845832296) (lf 16577781943) (lf 16577781943))) (node (node (lf 7600842271574581133446) (lf 12482723864) (lf 7453250307880231714852) (lf 7600842271574581133446)) (node (lf 34638307680295) (lf 14227947604) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909905947) (lf 16845283390) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326223) (lf 7453160220494521352200) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 100066027552796) (lf 972888582535184458) (lf 1269787)) (node (lf 106115490054320) (lf 8486511180285328752694) (lf 106115490054320) (lf 106115490054320)) (node (lf 59930430971973) (lf 1130494775867523092) (lf 59930430971973) (lf 59930430971973)) (node (lf 3293515) (lf 8781623031379431981064) (lf 3293515) (lf 3293515))) (node (node (lf 1335331) (lf 9371954881531346681884) (lf 1335331) (lf 1335331)) (node (lf 12101532535098123534344) (lf 1144019866924712000) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1941677) (lf 134706147213344) (lf 1941677) (lf 1941677)) (node (lf 3539325) (lf 675621314945531924) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1677860873) (lf 1008916276754251848) (lf 8191246163922941165590) (lf 1677860873)) (node (lf 103915728511117) (lf 123157516910646) (lf 103915728511117) (lf 103915728511117)) (node (lf 9003002018649834406084) (lf 116556286345300) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1711434936395595868) (lf 134703462809670) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1812111379) (lf 102261695397912) (lf 828759099599880230) (lf 1812111379)) (node (lf 1107986675685277846) (lf 15301804132) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6241820701) (lf 1130500272620437512) (lf 6241820701) (lf 6241820701)) (node (lf 3211553) (lf 909801896485847048) (lf 3211553) (lf 3211553))) (node (node (lf 837756402512576650) (lf 7822239228152575868956) (lf 972886378143219782) (lf 837756402512576650)) (node (lf 14161600707) (lf 8486367067296275890234) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 1103472078725873686) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473755) (lf 666609717644263436) (lf 3473755) (lf 3473755))) (node (node (lf 10773348923200854310916) (lf 125355869110316) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829040083011) (lf 1144019866924957760) (lf 58829040083011) (lf 58829040083011)) (node (lf 1958125) (lf 1103503965503078436) (lf 1958125) (lf 1958125)) (node (lf 116557561364504) (lf 81368021467156) (lf 116557561364504) (lf 116557561364504))))) (node (node (node (node (lf 1138821) (lf 1144008872681259052) (lf 972878684514615316) (lf 1138821)) (node (lf 3288653861) (lf 864785692495446060) (lf 3288653861) (lf 3288653861)) (node (lf 5302214727) (lf 109959216578632) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 134701315325990) (lf 2023651) (lf 2023651))) (node (node (lf 80999653353768227677749252) (lf 139646433181707) (lf 999900282681540634) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 12885639232) (lf 11745452199) (lf 11745452199)) (node (lf 8120901717) (lf 126451891093594) (lf 8120901717) (lf 8120901717)) (node (lf 1148555360443678942) (lf 6124949611188743929864) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 117108525670547) (lf 139646433067032) (lf 972878685991010346) (lf 117108525670547)) (node (lf 1126003273486385306) (lf 7822284278442500816950) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 139653010940062) (lf 1103472078054785036) (lf 139653010940062) (lf 139653010940062)) (node (lf 3522871) (lf 7453250292487068925960) (lf 3522871) (lf 3522871))) (node (node (lf 8117414155484147122316) (lf 7822320292945868685340) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026930679425286276) (lf 954865382698156090) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274597) (lf 138001058578458) (lf 7047274597) (lf 7047274597)) (node (lf 3457387) (lf 909804095509102604) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1409359877) (lf 15436144742) (lf 999880488116797460) (lf 1409359877)) (node (lf 58827831877675) (lf 1035922479140929580) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101190345) (lf 1008922871206674508) (lf 15101190345) (lf 15101190345)) (node (lf 8523817079) (lf 1130514568956166192) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302673) (lf 954848888546885656) (lf 107759119400992) (lf 1302673)) (node (lf 11879686289) (lf 14227767372) (lf 11879686289) (lf 11879686289)) (node (lf 66526426767385) (lf 125352379498596) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227913) (lf 7969660047360073564168) (lf 3227913) (lf 3227913))) (node (node (lf 18143619768341) (lf 126450951569432) (lf 12348883006) (lf 18143619768341)) (node (lf 69823216705591) (lf 954863182198439990) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709958095064) (lf 134699570495500) (lf 123709958095064) (lf 123709958095064)) (node (lf 3547567) (lf 7969876220142187741192) (lf 3547567) (lf 3547567))) (node (node (lf 122056462254230) (lf 954848888949997596) (lf 122056462254230) (lf 122056462254230)) (node (lf 57729259987013) (lf 7822320312737077985344) (lf 57729259987013) (lf 57729259987013)) (node (lf 109412288176133265261609002) (lf 12349038624) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3449251) (lf 101164465848332) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 900822189384204346) (lf 6494019608349008805910) (lf 13221798021)) (node (lf 24741897609229) (lf 9371972904725949218860) (lf 24741897609229) (lf 24741897609229)) (node (lf 116562394103954) (lf 1144037459110920268) (lf 116562394103954) (lf 116562394103954)) (node (lf 1693419988264583272) (lf 138003205521470) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3288473613) (lf 14227767320) (lf 7969786163542802956324) (lf 3288473613)) (node (lf 65425170161687) (lf 15301640282) (lf 65425170161687) (lf 65425170161687)) (node (lf 104576584825608357357961242) (lf 1130480481410842632) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227927) (lf 693629111553441800) (lf 3227927) (lf 3227927))) (node (node (lf 50031738740763) (lf 10469605404) (lf 118759604682840) (lf 50031738740763)) (node (lf 106115490054320) (lf 9371972910223507357750) (lf 106115490054320) (lf 106115490054320)) (node (lf 107598678076771388835266596) (lf 134700107022356) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375445) (lf 666609712812425228) (lf 3375445) (lf 3375445))) (node (node (lf 6644129827) (lf 9371981903129110954012) (lf 6644129827) (lf 6644129827)) (node (lf 110514274869385) (lf 105560230543424) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030076833871) (lf 1103475378200330276) (lf 61030076833871) (lf 61030076833871)) (node (lf 3441023) (lf 6493947549655459119124) (lf 3441023) (lf 3441023)))) (node (node (node (lf 79174032212100) (lf 9328869452) (lf 747682203089240090) (lf 79174032212100)) (node (lf 8707709976289488486540) (lf 12214796342) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002018649834291348) (lf 9371954912317672259668) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007277) (lf 1130522267282505802) (lf 2007277) (lf 2007277))) (node (node (lf 10134659219) (lf 105558217064472) (lf 101166210334758) (lf 10134659219)) (node (lf 12886417590) (lf 139653412798566) (lf 12886417590) (lf 12886417590)) (node (lf 15101304989) (lf 1103489669972656136) (lf 15101304989) (lf 15101304989)) (node (lf 3227941) (lf 6125057697579801018376) (lf 3227941) (lf 3227941))) (node (node (lf 51129505521691) (lf 9371765730346996776988) (lf 999917871512141912) (lf 51129505521691)) (node (lf 8338874188302428700867) (lf 900822185156345914) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 1130500273559961622) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277151) (lf 6493929530858903093260) (lf 3277151) (lf 3277151))) (node (node (lf 125355869642914) (lf 139649520484396) (lf 125355869642914) (lf 125355869642914)) (node (lf 99739700883462732043010058) (lf 1008916274136842312) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15973843120) (lf 1103512761596231716) (lf 15973843120) (lf 15973843120)) (node (lf 9060679704) (lf 81370840039444) (lf 9060679704) (lf 9060679704))))) (node (node (node (node (lf 1204359) (lf 12482723851) (lf 891794094777942036) (lf 1204359)) (node (lf 7046832167) (lf 9371810775139363586092) (lf 7046832167) (lf 7046832167)) (node (lf 7449731143) (lf 1008916275747618888) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 1130500274902138922) (lf 2056403) (lf 2056403))) (node (node (lf 95118293049477) (lf 123154362990688) (lf 972862188887408666) (lf 95118293049477)) (node (lf 1450033) (lf 12885770304) (lf 1450033) (lf 1450033)) (node (lf 6510288921) (lf 139646433427546) (lf 6510288921) (lf 6510288921)) (node (lf 3162371) (lf 7969624018563054534664) (lf 3162371) (lf 3162371))) (node (node (lf 116558702747794) (lf 1035944469373550616) (lf 999892582744703018) (lf 116558702747794)) (node (lf 12685107373) (lf 8486367065097252634678) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 1130496974353940492) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 7969786148149640167432) (lf 3506491) (lf 3506491))) (node (node (lf 2214846487) (lf 8486403079600620503068) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 102261695660090) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 1130514567479771162) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309935) (lf 6494001588452941152268) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2483134469) (lf 1138794) (lf 7969687076654419230742) (lf 2483134469)) (node (lf 90068884532267570048622602) (lf 954857685043019820) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15101141137) (lf 116556286296140) (lf 15101141137) (lf 15101141137)) (node (lf 8523800679) (lf 1130534360165761072) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433739) (lf 85769960259608) (lf 999910174259494944) (lf 1433739)) (node (lf 3959873587) (lf 15435874380) (lf 3959873587) (lf 3959873587)) (node (lf 15034163412) (lf 1144040757646000230) (lf 15034163412) (lf 15034163412)) (node (lf 3244301) (lf 675614713043927048) (lf 3244301) (lf 3244301))) (node (node (lf 48930482233367) (lf 94568469331996) (lf 999906881764573252) (lf 48930482233367)) (node (lf 96114251527134608588390430) (lf 1144014369366573110) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7181492323) (lf 675621316220600340) (lf 7181492323) (lf 7181492323)) (node (lf 3293511) (lf 7969885227341442498568) (lf 3293511) (lf 3293511))) (node (node (lf 53330676293661) (lf 1035913683048022044) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729259986953) (lf 900825485704495168) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 138001997414432) (lf 1941613) (lf 1941613)) (node (lf 3187075) (lf 909804097522712588) (lf 3187075) (lf 3187075)))) (node (node (node (lf 188423) (lf 1008908580441292858) (lf 909828289865531414) (lf 188423)) (node (lf 11068532859376786243596) (lf 1144008871808679980) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 102762974726246480931749908) (lf 126450951569484) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1040507) (lf 1103490773510832196) (lf 1040507) (lf 1040507))) (node (node (lf 9731940489) (lf 15435874328) (lf 909828290805055524) (lf 9731940489)) (node (lf 101717107957927) (lf 17046683738) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321755) (lf 1103464381204840456) (lf 6510321755) (lf 6510321755)) (node (lf 3490073) (lf 7969687068957837836296) (lf 3490073) (lf 3490073))) (node (node (lf 85232590957989897410068490) (lf 125354795368476) (lf 118754235842622) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 1144014369366818870) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820260036) (lf 1130514567077117972) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3490133) (lf 6493920523659648335884) (lf 3490133) (lf 3490133))) (node (node (lf 15235063971) (lf 100067101294636) (lf 15235063971) (lf 15235063971)) (node (lf 13490495625) (lf 1008911877701107776) (lf 13490495625) (lf 13490495625)) (node (lf 13503584176538449985582) (lf 134701180764196) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 85770966892568) (lf 7453178241490100633620) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 109960827576454) (lf 139647305891916) (lf 909811792090497050) (lf 109960827576454)) (node (lf 3288719403) (lf 12482871354) (lf 3288719403) (lf 3288719403)) (node (lf 6376022087) (lf 9371981933915436531796) (lf 6376022087) (lf 6376022087)) (node (lf 1941693) (lf 1130534361910591562) (lf 1941693) (lf 1941693))) (node (node (lf 10403111059) (lf 1144019866924613656) (lf 972878685722574886) (lf 10403111059)) (node (lf 1573049) (lf 7084387493895012302902) (lf 1573049) (lf 1573049)) (node (lf 6510338139) (lf 1103500665089097736) (lf 6510338139) (lf 6510338139)) (node (lf 3457321) (lf 7969732104954111623176) (lf 3457321) (lf 3457321))) (node (node (lf 51129505521677) (lf 837755298638151708) (lf 51129505521677) (lf 51129505521677)) (node (lf 55531042054213) (lf 8412616119798322495546) (lf 55531042054213) (lf 55531042054213)) (node (lf 127008828350631) (lf 1130512368188047382) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490145) (lf 6272586616372495335436) (lf 3490145) (lf 3490145))) (node (node (lf 125355869642884) (lf 8486322023603420708908) (lf 125355869642884) (lf 125355869642884)) (node (lf 113263322349706) (lf 109959216463944) (lf 113263322349706) (lf 113263322349706)) (node (lf 974931) (lf 1130500274633703462) (lf 974931) (lf 974931)) (node (lf 837755301926486044) (lf 828753600833699860) (lf 837755301926486044) (lf 837755301926486044)))))) (node (node (node (node (node (lf 548869) (lf 1035913685262712860) (lf 7305703368091958116372) (lf 548869)) (node (lf 127005875298467) (lf 837764094731173932) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 8486457146985404858440) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 1103490771497566246) (lf 679987) (lf 679987))) (node (node (lf 614411) (lf 125351037190155) (lf 7305649328194964455450) (lf 614411)) (node (lf 7449468971) (lf 126456320278586) (lf 7449468971) (lf 7449468971)) (node (lf 7986536471) (lf 123152416637018) (lf 7986536471) (lf 7986536471)) (node (lf 69826975227967) (lf 134706147213416) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 7748434236364146507923) (lf 1026930672914726936) (lf 7969885243834116915238) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 8264979114614571089974) (lf 32439015923739) (lf 32439015923739)) (node (lf 8523604059) (lf 1130534357481406472) (lf 8523604059) (lf 8523604059)) (node (lf 3326251) (lf 7305658325498614562824) (lf 3326251) (lf 3326251))) (node (node (lf 121506572230797) (lf 864776896402423836) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377182403) (lf 1008908577555447866) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846502) (lf 137998776467478) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457381) (lf 7453178237092054122508) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597579) (lf 14227767303) (lf 7969885233938512265236) (lf 1597579)) (node (lf 7046832137) (lf 8486403088396713525292) (lf 7046832137) (lf 7046832137)) (node (lf 1958095) (lf 9371972920119112007752) (lf 1958095) (lf 1958095)) (node (lf 9224480056518695862450) (lf 1130522265135022122) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 774704907278172292) (lf 1144040757645852683) (lf 91266444738592) (lf 774704907278172292)) (node (lf 3288702993) (lf 13422510152) (lf 3288702993) (lf 3288702993)) (node (lf 66526963769429) (lf 1035951067651424352) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293443) (lf 6124985639985762959368) (lf 3293443) (lf 3293443))) (node (node (lf 3691192343) (lf 8053800984) (lf 891809490222497840) (lf 3691192343)) (node (lf 864795044787617948) (lf 7822320307239519846454) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1585320401457348696) (lf 1103489670241091596) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309887) (lf 909828288926007304) (lf 3309887) (lf 3309887))) (node (node (lf 6375596059) (lf 85767947386908) (lf 6375596059) (lf 6375596059)) (node (lf 927851487757353094) (lf 1026922976736215098) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61030211084331) (lf 134701180551200) (lf 61030211084331) (lf 61030211084331)) (node (lf 3424627) (lf 8191120057635816423436) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11074084997) (lf 17046683659) (lf 6125057705276382412822) (lf 11074084997)) (node (lf 783720904639398026) (lf 1035922479141044268) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 696403) (lf 7114276940) (lf 696403) (lf 696403)) (node (lf 974903) (lf 134704671424600) (lf 974903) (lf 974903))) (node (node (lf 1433759) (lf 1035922479140667416) (lf 7305658340891777351716) (lf 1433759)) (node (lf 12550824083) (lf 123159530176596) (lf 12550824083) (lf 12550824083)) (node (lf 52233044189211) (lf 137999850315814) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244303) (lf 675614715057192968) (lf 3244303) (lf 3244303))) (node (node (lf 48930482233353) (lf 8486276978811053899804) (lf 999907981276201030) (lf 48930482233353)) (node (lf 175926223028256) (lf 100063611928630) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007331) (lf 134700106776596) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 8191264170624869285896) (lf 3162443) (lf 3162443))) (node (node (lf 87046201075363972919820304) (lf 8486511165991677591580) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12101532535098123534404) (lf 1035933474257207360) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7315693613) (lf 138003608223776) (lf 7315693613) (lf 7315693613)) (node (lf 3441021) (lf 7305586274501646270484) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1368199) (lf 1144016569262653498) (lf 972859988790198294) (lf 1368199)) (node (lf 95119232770189) (lf 12214435894) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237781) (lf 1008922871206723668) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056379) (lf 1130534361507938372) (lf 2056379) (lf 2056379))) (node (node (lf 1450129) (lf 100062672109592) (lf 909817291662245924) (lf 1450129)) (node (lf 135801968320663) (lf 139653010145376) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321741) (lf 1130493675550572552) (lf 6510321741) (lf 6510321741)) (node (lf 3293467) (lf 101164196823048) (lf 3293467) (lf 3293467))) (node (node (lf 711654513434574986) (lf 6863008536317934354460) (lf 972885278631592004) (lf 711654513434574986)) (node (lf 14161584323) (lf 864793389076840506) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 1130534358286712852) (lf 1892455) (lf 1892455)) (node (lf 3359067) (lf 7453151215494289850380) (lf 3359067) (lf 3359067))) (node (node (lf 15235113123) (lf 116559775957036) (lf 15235113123) (lf 15235113123)) (node (lf 50033081294923) (lf 1035933475465379904) (lf 50033081294923) (lf 50033081294923)) (node (lf 17114718415) (lf 1103492970386636836) (lf 17114718415) (lf 17114718415)) (node (lf 109960223064088) (lf 747678904554356756) (lf 109960223064088) (lf 109960223064088))))) (node (node (node (node (lf 548899) (lf 837764098019508268) (lf 101165002375188) (lf 548899)) (node (lf 1035927981061849222) (lf 9371783753541599313964) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939107644646129676) (lf 1008916274136957000) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007267) (lf 1103500667102363686) (lf 2007267) (lf 2007267))) (node (node (lf 1663115) (lf 7114276875) (lf 7969786158045244817434) (lf 1663115)) (node (lf 11879702699) (lf 109964048269376) (lf 11879702699) (lf 11879702699)) (node (lf 1777753) (lf 125351439925338) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529086) (lf 5682227753418909384712) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 83418980732527781374738436) (lf 6040420376) (lf 7969786166841337839658) (lf 83418980732527781374738436)) (node (lf 102816351084699) (lf 837769594302578742) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202833862815) (lf 1130488178260787212) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309873) (lf 6494019600652427411464) (lf 3309873) (lf 3309873))) (node (node (lf 990878240020267148) (lf 864776898415689756) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182341) (lf 102262635069498) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870067985174806694) (lf 1130494776270176282) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359083) (lf 101164465258508) (lf 3359083) (lf 3359083)))) (node (node (node (lf 7158066364012550996100) (lf 15033491552) (lf 8191264177221939052564) (lf 7158066364012550996100)) (node (lf 25841543503907) (lf 94564040409132) (lf 25841543503907) (lf 25841543503907)) (node (lf 14966972615) (lf 109959216709704) (lf 14966972615) (lf 14966972615)) (node (lf 2007269) (lf 1130534359763107882) (lf 2007269) (lf 2007269))) (node (node (lf 81605370723245044590002182) (lf 10469212184) (lf 122058139484192) (lf 81605370723245044590002182)) (node (lf 11879702701) (lf 13422641224) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769417) (lf 1035953265735155812) (lf 66526963769417) (lf 66526963769417)) (node (lf 3547567) (lf 7231790284410349322248) (lf 3547567) (lf 3547567))) (node (node (lf 100065692762246) (lf 123153356161048) (lf 111063023042622) (lf 100065692762246)) (node (lf 35738356211759) (lf 900819988146356278) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321437) (lf 972854493581082636) (lf 15101321437) (lf 15101321437)) (node (lf 3440961) (lf 972852292208803848) (lf 3440961) (lf 3440961))) (node (node (lf 10671579287) (lf 85769021128732) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177349128326) (lf 1144016568390074426) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076604459) (lf 134701583253536) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375481) (lf 101164465504268) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221601413) (lf 100064886997046) (lf 828753600967917590) (lf 13221601413)) (node (lf 1417261) (lf 1008900881645305900) (lf 1417261) (lf 1417261)) (node (lf 6107586579) (lf 1035951066443415628) (lf 6107586579) (lf 6107586579)) (node (lf 139654554501302) (lf 138001863180350) (lf 139654554501302) (lf 139654554501302))) (node (node (lf 1187857) (lf 12885426200) (lf 7969759141945038684196) (lf 1187857)) (node (lf 34638307680279) (lf 14228062292) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232909840411) (lf 138002266234954) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 7969669054559328321544) (lf 3195157) (lf 3195157))) (node (node (lf 32437539397651) (lf 102265050841116) (lf 999910180299456586) (lf 32437539397651)) (node (lf 12953551032) (lf 1008906380142968886) (lf 12953551032) (lf 12953551032)) (node (lf 57731139018789) (lf 1130496974890811412) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440973) (lf 999873891047030792) (lf 3440973) (lf 3440973))) (node (node (lf 2885984291) (lf 8486529180390187106332) (lf 2885984291) (lf 2885984291)) (node (lf 12101532535098123517960) (lf 8265096213702441074752) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15906676909) (lf 138004682096672) (lf 15906676909) (lf 15906676909)) (node (lf 3359103) (lf 6051225691885624573972) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4899086345) (lf 109960491778120) (lf 972859989864153110) (lf 4899086345)) (node (lf 6936768500368374268044) (lf 125356540198966) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9003002018649834406036) (lf 8412724220483030745172) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056429) (lf 138001997692998) (lf 2056429) (lf 2056429))) (node (node (lf 1812127763) (lf 102262634922008) (lf 7305703377987562766374) (lf 1812127763)) (node (lf 1107986675685179542) (lf 139653278580836) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6241755165) (lf 134702523547656) (lf 6241755165) (lf 6241755165)) (node (lf 3244321) (lf 972852292208558088) (lf 3244321) (lf 3244321))) (node (node (lf 1286173) (lf 819740900128636956) (lf 999907975907491910) (lf 1286173)) (node (lf 15235342531) (lf 864793390150582330) (lf 15235342531) (lf 15235342531)) (node (lf 57731273252903) (lf 1130493676490096662) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490139) (lf 8781316788803793485836) (lf 3490139) (lf 3490139))) (node (node (lf 125905692565667) (lf 126455380754476) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 1144019866925072448) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040960177) (lf 1130525563267301412) (lf 16040960177) (lf 16040960177)) (node (lf 123154362794008) (lf 891794094777696276) (lf 123154362794008) (lf 123154362794008))))) (node (node (node (node (lf 1204357) (lf 12214919222) (lf 999900282278887444) (lf 1204357)) (node (lf 2617548809) (lf 8265006130714777223212) (lf 2617548809) (lf 2617548809)) (node (lf 6375989323) (lf 1144024264971337800) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 137999850209318) (lf 2023635) (lf 2023635))) (node (node (lf 81000833945388945089052676) (lf 139647305891930) (lf 101165405372442) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 123158187999296) (lf 16040452267) (lf 16040452267)) (node (lf 5973385241) (lf 1144040757645852762) (lf 5973385241) (lf 5973385241)) (node (lf 140204511772910) (lf 6272523563778688778248) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 117108525670533) (lf 116554273030168) (lf 101166479114282) (lf 117108525670533)) (node (lf 9224218816401005428890) (lf 864791190053584950) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1144037465621381278) (lf 1130493675819008012) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3359035) (lf 8191120055436793167880) (lf 3359035) (lf 3359035))) (node (node (lf 990895282651824268) (lf 900805693421453340) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8412670170696942895236) (lf 1008908577555562554) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755017) (lf 137999044558874) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211631) (lf 972854491231813644) (lf 3211631) (lf 3211631)))) (node (node (node (lf 2483101701) (lf 15435874315) (lf 828747003898052630) (lf 2483101701)) (node (lf 58827831861283) (lf 94565114150956) (lf 58827831861283) (lf 58827831861283)) (node (lf 1695945) (lf 1026937269984591948) (lf 1695945) (lf 1695945)) (node (lf 8121147495) (lf 1103500667773452336) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433745) (lf 85767946993688) (lf 909835981346619424) (lf 1433745)) (node (lf 12953460881) (lf 737356) (lf 12953460881) (lf 12953460881)) (node (lf 123709622493385) (lf 1144039658134257764) (lf 123709622493385) (lf 123709622493385)) (node (lf 3260681) (lf 8191020976244990836744) (lf 3260681) (lf 3260681))) (node (node (lf 13745439023113) (lf 8053932056) (lf 130854232637502) (lf 13745439023113)) (node (lf 69823216705583) (lf 1008906378532192310) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859683) (lf 137998105378828) (lf 1859683) (lf 1859683)) (node (lf 3178821) (lf 8191237149027105013768) (lf 3178821) (lf 3178821))) (node (node (lf 35736342732825) (lf 8265096193911231774748) (lf 35736342732825) (lf 35736342732825)) (node (lf 40136939708425) (lf 8265042170506912530496) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261412394) (lf 16844832800) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3473785) (lf 1071957875780075532) (lf 3473785) (lf 3473785)))) (node (node (node (lf 7231862348606289805445) (lf 102263910137914) (lf 7305703369191469744150) (lf 7231862348606289805445)) (node (lf 59926403964941) (lf 1035922479409578028) (lf 59926403964941) (lf 59926403964941)) (node (lf 1744981) (lf 1035953265466703948) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583256) (lf 138003608223806) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214731785) (lf 737304) (lf 792723701350400036) (lf 2214731785)) (node (lf 11437512784544503578662) (lf 15435874394) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608357357895706) (lf 1103463281693196296) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277079) (lf 693629113566707720) (lf 3277079) (lf 3277079))) (node (node (lf 85231410240267290920763402) (lf 116558702215196) (lf 1071975470918910040) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 1035927976967716918) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304034852) (lf 137998641905684) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391829) (lf 6051198665889813790732) (lf 3391829) (lf 3391829))) (node (node (lf 11208532131) (lf 85769960898588) (lf 11208532131) (lf 11208532131)) (node (lf 14564270279) (lf 105561170067520) (lf 14564270279) (lf 14564270279)) (node (lf 69826438324303) (lf 1130496975964553252) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506559) (lf 828747003763834900) (lf 3506559) (lf 3506559)))) (node (node (node (lf 900799099506311300) (lf 123154631229516) (lf 101165404782618) (lf 900799099506311300)) (node (lf 8707709974640019669132) (lf 139650191573046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6376071239) (lf 8486529211176512684116) (lf 6376071239) (lf 6376071239)) (node (lf 2007261) (lf 1130525565817438282) (lf 2007261) (lf 2007261))) (node (node (lf 10403094675) (lf 1035933474257109016) (lf 882806693175001126) (lf 10403094675)) (node (lf 12886417590) (lf 983146) (lf 12886417590) (lf 12886417590)) (node (lf 14832803997) (lf 1130511267736879112) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 6272631650169745866760) (lf 3227943) (lf 3227943))) (node (node (lf 15944730714125) (lf 7084387479601361141788) (lf 1071975465952804952) (lf 15944730714125)) (node (lf 1613893) (lf 7822320309438543102010) (lf 1613893) (lf 1613893)) (node (lf 108203214755541699262988326) (lf 138001058545686) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3318163) (lf 675616916899020812) (lf 3318163) (lf 3318163))) (node (node (lf 1026915284114751620) (lf 7379517379178834346028) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 1026930672914759752) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974965) (lf 1130534359360454692) (lf 974965) (lf 974965)) (node (lf 139647037456408) (lf 7969732111551181389844) (lf 139647037456408) (lf 139647037456408))))) (node (node (node (node (lf 1335431) (lf 12483387450) (lf 81370840285204) (lf 1335431)) (node (lf 7046750217) (lf 900814488574951468) (lf 7046750217) (lf 7046750217)) (node (lf 7449862223) (lf 9371954905720602493000) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 138000118300714) (lf 2056371) (lf 2056371))) (node (node (lf 6346382602072256233604) (lf 1144037459110920203) (lf 792724797103849504) (lf 6346382602072256233604)) (node (lf 3288719405) (lf 12885884992) (lf 3288719405) (lf 3288719405)) (node (lf 8120901705) (lf 8486529217773582450784) (lf 8120901705) (lf 8120901705)) (node (lf 3187075) (lf 630578721601978376) (lf 3187075) (lf 3187075))) (node (node (lf 116558232961156) (lf 116556286296088) (lf 101166881423408) (lf 116558232961156)) (node (lf 12685107357) (lf 864791191127326774) (lf 12685107357) (lf 12685107357)) (node (lf 53332690051161) (lf 1130500272888872972) (lf 53332690051161) (lf 53332690051161)) (node (lf 3522875) (lf 792708308187611144) (lf 3522875) (lf 3522875))) (node (node (lf 4228128799) (lf 900805694495195164) (lf 4228128799) (lf 4228128799)) (node (lf 5302198343) (lf 102262635184186) (lf 5302198343) (lf 5302198343)) (node (lf 8121032805) (lf 1130525562596212762) (lf 8121032805) (lf 8121032805)) (node (lf 3342703) (lf 828753600296828940) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2483200005) (lf 1106040) (lf 792716001010778134) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 8412670155297269645356) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1646737) (lf 1144030862041055308) (lf 1646737) (lf 1646737)) (node (lf 1040503) (lf 134703463465030) (lf 1040503) (lf 1040503))) (node (node (lf 1695883) (lf 1144000075715018776) (lf 118754235842592) (lf 1695883)) (node (lf 12550856883) (lf 868428) (lf 12550856883) (lf 12550856883)) (node (lf 14564360392) (lf 139646433427562) (lf 14564360392) (lf 14564360392)) (node (lf 3260685) (lf 6051207670890045292552) (lf 3260685) (lf 3260685))) (node (node (lf 48929945346057) (lf 7379472334386467536924) (lf 107764488405060) (lf 48929945346057)) (node (lf 96114251522628260181950494) (lf 8265096208204882935862) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504023779) (lf 1130485979774369812) (lf 15504023779) (lf 15504023779)) (node (lf 3342663) (lf 8191246156226359771144) (lf 3342663) (lf 3342663))) (node (node (lf 35736342700049) (lf 85769021243420) (lf 35736342700049) (lf 35736342700049)) (node (lf 57730333745221) (lf 900825486644019264) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742821) (lf 134703730999328) (lf 7315742821) (lf 7315742821)) (node (lf 3219847) (lf 5682272796012252938260) (lf 3219847) (lf 3219847)))) (node (node (node (lf 319495) (lf 102261695397895) (lf 972878684648833046) (lf 319495)) (node (lf 97318390292645) (lf 1144008871808794668) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530437) (lf 1144040757645852748) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007723) (lf 1130514570298343492) (lf 1007723) (lf 1007723))) (node (node (lf 11879456909) (lf 868376) (lf 972878685588357156) (lf 11879456909)) (node (lf 101717107859607) (lf 125359358771296) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869909) (lf 1130485978969063432) (lf 6241869909) (lf 6241869909)) (node (lf 3162395) (lf 8191047997842755108872) (lf 3162395) (lf 3162395))) (node (node (lf 102815008792731) (lf 126454307012636) (lf 7453376426261984362564) (lf 102815008792731)) (node (lf 5570650179) (lf 1144014369366933558) (lf 5570650179) (lf 5570650179)) (node (lf 1099008066820260004) (lf 1103500665894404116) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3359063) (lf 828743704692031500) (lf 3359063) (lf 3359063))) (node (node (lf 11476983971) (lf 102266124582956) (lf 11476983971) (lf 11476983971)) (node (lf 119310502109321) (lf 9371954901322555981888) (lf 119310502109321) (lf 119310502109321)) (node (lf 13503584176538181550126) (lf 137999715647524) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 85771235328024) (lf 7969687075554907602964) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 109960827576452) (lf 116557561413716) (lf 972862187813208090) (lf 109960827576452)) (node (lf 3288719399) (lf 116560715481146) (lf 3288719399) (lf 3288719399)) (node (lf 5570617367) (lf 1144030862041235540) (lf 5570617367) (lf 5570617367)) (node (lf 1810621) (lf 134704670769240) (lf 1810621) (lf 1810621))) (node (node (lf 12013723795) (lf 109956263641112) (lf 999900283486847014) (lf 12013723795)) (node (lf 1531963) (lf 7379535399074901999670) (lf 1531963) (lf 1531963)) (node (lf 53332690034767) (lf 1130522262853320712) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195179) (lf 738665112659066888) (lf 3195179) (lf 3195179))) (node (node (lf 10478164982626875817996) (lf 8264979100320919928860) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 55531042086981) (lf 8486403096093294919738) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941351) (lf 1130514567211335702) (lf 135805726941351) (lf 135805726941351)) (node (lf 3514795) (lf 6493947545257412608012) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 9371765739143089799212) (lf 1368103) (lf 1368103)) (node (lf 13826089098) (lf 1144024264971223112) (lf 13826089098) (lf 13826089098)) (node (lf 1007715) (lf 134702523793446) (lf 1007715) (lf 1007715)) (node (lf 900805696709787676) (lf 747678908983590932) (lf 900805696709787676) (lf 900805696709787676)))))) (node (node (node (node (node (lf 155659) (lf 85771235967004) (lf 7969786154746709934100) (lf 155659)) (node (lf 127005875364007) (lf 8412553061706957799468) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458688525) (lf 954873079279550536) (lf 51132458688525) (lf 51132458688525)) (node (lf 111830139851395718072385586) (lf 1130512369261789222) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1155211) (lf 126452897726554) (lf 828753601236353050) (lf 1155211)) (node (lf 4228243495) (lf 12483117114) (lf 4228243495) (lf 4228243495)) (node (lf 12618104422856315781190) (lf 123153356161114) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 69826975096895) (lf 138004682096744) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1220629) (lf 1035937872303685656) (lf 891803992664358950) (lf 1220629)) (node (lf 11585104751532957909034) (lf 8412553067204515938358) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8523604047) (lf 1103463281961631756) (lf 8523604047) (lf 8523604047)) (node (lf 3391789) (lf 7969741112153366380552) (lf 3391789) (lf 3391789))) (node (node (lf 103914386137229) (lf 8265006121918684200988) (lf 103914386137229) (lf 103914386137229)) (node (lf 125908377215173) (lf 1026922976333365306) (lf 125908377215173) (lf 125908377215173)) (node (lf 1071983720075411622) (lf 1130534358420930582) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3506533) (lf 7969687071156861091852) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335443) (lf 14228217940) (lf 8191246162823429537812) (lf 1335443)) (node (lf 1333122667527847972) (lf 900814490588217388) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 13893198023) (lf 1035937872572366920) (lf 13893198023) (lf 13893198023)) (node (lf 991349) (lf 1130525563669954602) (lf 991349) (lf 991349))) (node (node (lf 385041) (lf 9060679786) (lf 96764002959392) (lf 385041)) (node (lf 35737416605713) (lf 123158724870216) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287332377) (lf 9371981940512506298464) (lf 53332287332377) (lf 53332287332377)) (node (lf 3318163) (lf 6493920521460625080328) (lf 3318163) (lf 3318163))) (node (node (lf 84022336846697872777953286) (lf 139646433181720) (lf 972874283515314224) (lf 84022336846697872777953286)) (node (lf 35738356244535) (lf 900819987072614454) (lf 35738356244535) (lf 35738356244535)) (node (lf 12986944728738600517664) (lf 891789699885613068) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3350935) (lf 972878683709308936) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 1008892084881031196) (lf 4228112407) (lf 4228112407)) (node (lf 8486430125394151096454) (lf 9371972912422530613306) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930564976683) (lf 137999715434528) (lf 59930564976683) (lf 59930564976683)) (node (lf 3473779) (lf 765688909446594572) (lf 3473779) (lf 3473779)))) (node (node (node (lf 13221568645) (lf 837769595577647158) (lf 6272631657866327261206) (lf 13221568645)) (node (lf 837765199746654346) (lf 94565114265644) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6107603027) (lf 8053801036) (lf 6107603027) (lf 6107603027)) (node (lf 17114783975) (lf 138003206307928) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695903) (lf 94566053412888) (lf 747687705076613156) (lf 1695903)) (node (lf 837769598262853778) (lf 125358553464916) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133398212635) (lf 138000118751274) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260687) (lf 7231799291609604079624) (lf 3260687) (lf 3260687))) (node (node (lf 10330573011789929414664) (lf 774704904928591900) (lf 108864000032838) (lf 10330573011789929414664)) (node (lf 175926222913568) (lf 1144014369366687798) (lf 175926222913568) (lf 175926222913568)) (node (lf 1035953273856082082) (lf 137998641659924) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3195211) (lf 8191327221019652587528) (lf 3195211) (lf 3195211))) (node (node (lf 87046201075363972919787536) (lf 1008892085552283676) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12101460469257547055112) (lf 105560230428736) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7315497005) (lf 16442523680) (lf 7315497005) (lf 7315497005)) (node (lf 3473789) (lf 7969669061156398088212) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1630343) (lf 1144019866924613639) (lf 8191237156723686408214) (lf 1630343)) (node (lf 103915728511141) (lf 116560447045686) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311307415701) (lf 1026937269984641108) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007725) (lf 1130514570432561222) (lf 1007725) (lf 1007725))) (node (node (lf 1204243) (lf 864793387331960856) (lf 972867686445547556) (lf 1204243)) (node (lf 828762948696850582) (lf 126459138850916) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6510321693) (lf 1130494775062216712) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 882780298318970888) (lf 3391773) (lf 3391773))) (node (node (lf 837756402579759242) (lf 7379517370382741323804) (lf 999906876395864132) (lf 837756402579759242)) (node (lf 15235326147) (lf 8265006138411358617658) (lf 15235326147) (lf 15235326147)) (node (lf 65428391796839) (lf 1130488178931875862) (lf 65428391796839) (lf 65428391796839)) (node (lf 3391835) (lf 7969660049559096819724) (lf 3391835) (lf 3391835))) (node (node (lf 1351717) (lf 11543461932) (lf 1351717) (lf 1351717)) (node (lf 58829174317131) (lf 9371981922920320254016) (lf 58829174317131) (lf 58829174317131)) (node (lf 17114718383) (lf 1130514568150859812) (lf 17114718383) (lf 17114718383)) (node (lf 109960491499544) (lf 792714901499150356) (lf 109960491499544) (lf 109960491499544))))) (node (node (node (node (lf 77978150488493595035746308) (lf 900814488306286599) (lf 891813891221798932) (lf 77978150488493595035746308)) (node (lf 1035927981531652230) (lf 7379562415175108132908) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12249124504285601103884) (lf 1026930672914874440) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2007219) (lf 999890384593862694) (lf 2007219) (lf 2007219))) (node (node (lf 1155085) (lf 9329000538) (lf 891813891624452122) (lf 1155085)) (node (lf 11879702695) (lf 12885524544) (lf 11879702695) (lf 11879702695)) (node (lf 6510288981) (lf 125352379449434) (lf 6510288981) (lf 6510288981)) (node (lf 14093884496544902398014) (lf 630578716770140168) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10182981046450943836164) (lf 7114162200) (lf 101166478770218) (lf 10182981046450943836164)) (node (lf 1126003273486450858) (lf 9371783759039157452854) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 139653010940110) (lf 134699569905676) (lf 139653010940110) (lf 139653010940110)) (node (lf 3359031) (lf 828755799051681800) (lf 3359031) (lf 3359031))) (node (node (lf 990895282651873428) (lf 9371810766343270563868) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1026937276696404162) (lf 1144016568389828666) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66527500755045) (lf 1130496975293464602) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391851) (lf 76969974956044) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1089541) (lf 15033524320) (lf 909808495569223700) (lf 1089541)) (node (lf 32438747504683) (lf 1008900880974053420) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714439) (lf 1144024264971583560) (lf 16040714439) (lf 16040714439)) (node (lf 2007253) (lf 138000520953904) (lf 2007253) (lf 2007253))) (node (node (lf 1187979) (lf 900805692213133336) (lf 12348882976) (lf 1187979)) (node (lf 12953460911) (lf 13422755912) (lf 12953460911) (lf 12953460911)) (node (lf 53332287234073) (lf 1035953266674679908) (lf 53332287234073) (lf 53332287234073)) (node (lf 3383707) (lf 7305577260705321746440) (lf 3383707) (lf 3383707))) (node (node (lf 100066162565254) (lf 1144037459110920216) (lf 118759604551742) (lf 100066162565254)) (node (lf 69823350956087) (lf 900819989085880374) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321433) (lf 999876090942701580) (lf 15101321433) (lf 15101321433)) (node (lf 3506497) (lf 7305793433487435923464) (lf 3506497) (lf 3506497))) (node (node (lf 14966579355) (lf 85769960652828) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 1144016568390189114) (lf 1646665) (lf 1646665)) (node (lf 58830516477995) (lf 138000118136864) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408249) (lf 972878683977744396) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074183301) (lf 1026920777309929483) (lf 7305658333195195957270) (lf 11074183301)) (node (lf 26941055131685) (lf 1026915280154820652) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 123152416637004) (lf 14295916739) (lf 14295916739)) (node (lf 66528440295513) (lf 138001997414462) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1140957193) (lf 13422362648) (lf 828759099465662500) (lf 1140957193)) (node (lf 34638307581975) (lf 139652204838996) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 138003608412254) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227925) (lf 8191029983444245594120) (lf 3227925) (lf 3227925))) (node (node (lf 50029725442067) (lf 105563585773596) (lf 111063023288394) (lf 50029725442067)) (node (lf 12953551024) (lf 8486529194683838267446) (lf 12953551024) (lf 12953551024)) (node (lf 107598678076773038304280644) (lf 1130500273425743892) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457357) (lf 5534689831825006821388) (lf 3457357) (lf 3457357))) (node (node (lf 2886000675) (lf 1026906484061798428) (lf 2886000675) (lf 2886000675)) (node (lf 13490512069) (lf 954868682172563520) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 1103473179177041956) (lf 1957999) (lf 1957999)) (node (lf 3383707) (lf 6125012668180596998164) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4899151881) (lf 109960223457352) (lf 999881587628425238) (lf 4899151881)) (node (lf 8707709976289488486564) (lf 126456051843126) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9002984002601856041108) (lf 8486511196778003169364) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056413) (lf 1103512763877933126) (lf 2056413) (lf 2056413))) (node (node (lf 3422773267) (lf 1144016568389681176) (lf 7969786164642314584102) (lf 3422773267)) (node (lf 1107986125593821334) (lf 15435907174) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 105180088500219139439820828) (lf 138001058430984) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3277089) (lf 999873890375434248) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236565) (lf 8486322014807327686684) (lf 972888577166475338) (lf 18143888236565)) (node (lf 14161633475) (lf 864793391090106426) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 1130494776001740822) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178845) (lf 6051207673089068548108) (lf 3178845) (lf 3178845))) (node (node (lf 125905692565637) (lf 11543593004) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979639883) (lf 954873077803089992) (lf 58829979639883) (lf 58829979639883)) (node (lf 1958065) (lf 134701181108260) (lf 1958065) (lf 1958065)) (node (lf 125353386082328) (lf 909808493555613716) (lf 125353386082328) (lf 125353386082328))))) (node (node (node (node (lf 1335429) (lf 12214255627) (lf 101165002719252) (lf 1335429)) (node (lf 7046750245) (lf 8486367059599694495788) (lf 7046750245) (lf 7046750245)) (node (lf 7449731147) (lf 8412724213885960978504) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 1103512761730449446) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017446539126980612) (lf 1035951068658057312) (lf 972862187813453850) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 125357211287616) (lf 16040452263) (lf 16040452263)) (node (lf 6510288969) (lf 8053932122) (lf 6510288969) (lf 6510288969)) (node (lf 140204511772894) (lf 6493884492663606050824) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 85771907383428) (lf 1008922871206674456) (lf 909820590197129258) (lf 85771907383428)) (node (lf 1126002723126591642) (lf 8265006136212335362102) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1144037465621381278) (lf 1103473177566429196) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3391803) (lf 828759097586614280) (lf 3391803) (lf 3391803))) (node (node (lf 1302559) (lf 8265042150715703230492) (lf 1302559) (lf 1302559)) (node (lf 1026937276495052932) (lf 1026922976333479994) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121032807) (lf 1130511268944838682) (lf 8121032807) (lf 8121032807)) (node (lf 3244399) (lf 76972793528332) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4630585349) (lf 15436177510) (lf 693636810148102166) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 94566053675052) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1843407) (lf 1035944469373550668) (lf 1843407) (lf 1843407)) (node (lf 991351) (lf 1130525564072607792) (lf 991351) (lf 991351))) (node (node (lf 1695889) (lf 1035913683047514136) (lf 999907975236206624) (lf 1695889)) (node (lf 864788446912544912) (lf 15033172044) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123159866671304) (lf 1144039658134372452) (lf 123159866671304) (lf 123159866671304)) (node (lf 3178765) (lf 666607518621007880) (lf 3178765) (lf 3178765))) (node (node (lf 48929945346069) (lf 139646433312792) (lf 909834889216999492) (lf 48929945346069)) (node (lf 96111964126363120197550110) (lf 1026920777310109750) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040483) (lf 1130534357749841932) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 882780300735184904) (lf 3162439) (lf 3162439))) (node (node (lf 53328528777241) (lf 954848890023739420) (lf 53328528777241) (lf 53328528777241)) (node (lf 57730333745223) (lf 8412616123096857378880) (lf 57730333745223) (lf 57730333745223)) (node (lf 109412288167125515646877738) (lf 134703328296992) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3506553) (lf 891789699013197836) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1105927) (lf 102263641817146) (lf 7969786155846221561878) (lf 1105927)) (node (lf 26941055082509) (lf 1035922480349102124) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632900) (lf 125351439925324) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693419988130267224) (lf 16845176894) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 3288473609) (lf 15033171992) (lf 101166076117028) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 868442) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584816600607743361050) (lf 666607519896076296) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293463) (lf 7305604282303086018568) (lf 3293463) (lf 3293463))) (node (node (lf 85232590831888008332066826) (lf 10469720092) (lf 122058139566174) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 1035927977907241014) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 1103489670777962516) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424597) (lf 6124985642184786214924) (lf 3424597) (lf 3424597))) (node (node (lf 11476967587) (lf 1144000075715657756) (lf 11476967587) (lf 11476967587)) (node (lf 13490512009) (lf 1144019866924826688) (lf 13490512009) (lf 13490512009)) (node (lf 69826438291535) (lf 1130500274499485732) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539327) (lf 693635710636474388) (lf 3539327) (lf 3539327)))) (node (node (node (lf 900799099506311300) (lf 125351037075467) (lf 84666556350490) (lf 900799099506311300)) (node (lf 8707709976289488437388) (lf 105565599039546) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6376071191) (lf 1026937271326900308) (lf 6376071191) (lf 6376071191)) (node (lf 2007229) (lf 134703731245130) (lf 2007229) (lf 2007229))) (node (node (lf 12013707411) (lf 105560230330392) (lf 891813892429758502) (lf 12013707411)) (node (lf 1515702) (lf 17046683754) (lf 1515702) (lf 1515702)) (node (lf 123160135106716) (lf 1130512367248523272) (lf 123160135106716) (lf 123160135106716)) (node (lf 3260711) (lf 6493992579054663139336) (lf 3260711) (lf 3260711))) (node (node (lf 18143888187405) (lf 7379535384781250838556) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734412161093) (lf 900822186095870010) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118569510) (lf 137998776123414) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3408225) (lf 6051225687487578062860) (lf 3408225) (lf 3408225))) (node (node (lf 125355399856260) (lf 819749695282135084) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385855918090) (lf 1035937872303718472) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1007735) (lf 1103475378334548006) (lf 1007735) (lf 1007735)) (node (lf 10470121500) (lf 6272640663966070390804) (lf 10470121500) (lf 10470121500))))) (node (node (node (node (lf 1597575) (lf 12885426187) (lf 7305793440084505690132) (lf 1597575)) (node (lf 3288637449) (lf 7822320301741961707564) (lf 3288637449) (lf 3288637449)) (node (lf 1695947) (lf 8486529204579442917448) (lf 1695947) (lf 1695947)) (node (lf 1859795) (lf 1130511270018580522) (lf 1859795) (lf 1859795))) (node (node (lf 702640716170477700) (lf 125351439925259) (lf 101166210138144) (lf 702640716170477700)) (node (lf 35737416622125) (lf 139650862661696) (lf 35737416622125) (lf 35737416622125)) (node (lf 5973286937) (lf 1026943867457142880) (lf 5973286937) (lf 5973286937)) (node (lf 3195139) (lf 5534689829625983565832) (lf 3195139) (lf 3195139))) (node (node (lf 954848892909928580) (lf 1144030862041055256) (lf 909828291610361904) (lf 954848892909928580)) (node (lf 12953559213) (lf 864791192066850870) (lf 12953559213) (lf 12953559213)) (node (lf 53332690051105) (lf 134702523580428) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211583) (lf 101164197068808) (lf 3211583) (lf 3211583))) (node (node (lf 6375612447) (lf 900805695434719260) (lf 6375612447) (lf 6375612447)) (node (lf 6912811079) (lf 1144016568389943354) (lf 6912811079) (lf 6912811079)) (node (lf 7047258185) (lf 134700510019610) (lf 7047258185) (lf 7047258185)) (node (lf 3482023) (lf 7305658327697637818380) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 983051) (lf 101165136347158) (lf 4630814725)) (node (lf 102816082665643) (lf 954857686116761644) (lf 102816082665643) (lf 102816082665643)) (node (lf 1843345) (lf 123151745499212) (lf 1843345) (lf 1843345)) (node (lf 8523800631) (lf 134703731900490) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302663) (lf 11543085080) (lf 122052770775072) (lf 1302663)) (node (lf 12282388643) (lf 983116) (lf 12282388643) (lf 12282388643)) (node (lf 15034163400) (lf 137997837049864) (lf 15034163400) (lf 15034163400)) (node (lf 3293453) (lf 6124994647185017716744) (lf 3293453) (lf 3293453))) (node (node (lf 18143619751945) (lf 774704902915325980) (lf 1071964475802632260) (lf 18143619751945)) (node (lf 1581121) (lf 8486457137089800208438) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 1103466581033435156) (lf 15369789635) (lf 15369789635)) (node (lf 3375433) (lf 891787499989942280) (lf 3375433) (lf 3375433))) (node (node (lf 53330676293657) (lf 85769960767516) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933166948361) (lf 9371846814931498893376) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742797) (lf 138002265882656) (lf 7315742797) (lf 7315742797)) (node (lf 3375485) (lf 675621310113693716) (lf 3375485) (lf 3375485)))) (node (node (node (lf 581639) (lf 102263910383674) (lf 999900282413105174) (lf 581639)) (node (lf 97318390292621) (lf 102266795671606) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307530389) (lf 8053932108) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007707) (lf 1103500669115629636) (lf 1007707) (lf 1007707))) (node (node (lf 1187981) (lf 983064) (lf 101166076461092) (lf 1187981)) (node (lf 135802102669479) (lf 126458870415456) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869901) (lf 1130488177992351752) (lf 6241869901) (lf 6241869901)) (node (lf 3195163) (lf 693629116385280008) (lf 3195163) (lf 3195163))) (node (node (lf 102814874558611) (lf 10469851164) (lf 7969885260326791331908) (lf 102814874558611)) (node (lf 6644392003) (lf 7379562422871689527354) (lf 6644392003) (lf 6644392003)) (node (lf 1099004218327990436) (lf 1130525562193559572) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408215) (lf 666609714825691148) (lf 3408215) (lf 3408215))) (node (node (lf 12013854883) (lf 105564659515436) (lf 12013854883) (lf 12013854883)) (node (lf 14564270217) (lf 8486529200181396406336) (lf 14564270217) (lf 14564270217)) (node (lf 17114718439) (lf 1103489671851704356) (lf 17114718439) (lf 17114718439)) (node (lf 94567060045848) (lf 8191048004439824875540) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 106507) (lf 1008922874092453972) (lf 84669374922778) (lf 106507)) (node (lf 4228259887) (lf 12482986042) (lf 4228259887) (lf 4228259887)) (node (lf 7986733127) (lf 1144030862041350228) (lf 7986733127) (lf 7986733127)) (node (lf 1126034063100707004) (lf 134705073422430) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 14161207443) (lf 954873077803057176) (lf 101166210678822) (lf 14161207443)) (node (lf 34638576115755) (lf 837769591349788726) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825498701915) (lf 1130525561388253192) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244331) (lf 6494001586253917896712) (lf 3244331) (lf 3244331))) (node (node (lf 86322065875085) (lf 837755299711893532) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926090784102505085681668) (lf 900822188109135930) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 1130522263792844822) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375461) (lf 828747003226963980) (lf 3375461) (lf 3375461))) (node (node (lf 3691307043) (lf 7084387488397454164012) (lf 3691307043) (lf 3691307043)) (node (lf 13624688778) (lf 954873078205808712) (lf 13624688778) (lf 13624688778)) (node (lf 1007699) (lf 138001058676774) (lf 1007699) (lf 1007699)) (node (lf 85771235721244) (lf 765693304674533396) (lf 85771235721244) (lf 85771235721244)))))))
set_option maxRecDepth 524288 in
private def p35961 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9c00a80f503e24bde1348194a5e71f443b3c7c30ecd4b6e979865925ee480496d87d0a5ef141456b52db8f861c5c96d52f58c161864336859d0aba2ba2979c66315ed4bc62e785f28f631ecc3d852ef8d9202b2976cd9503f635da975c4230a311d8e3b1877d0fa91d563e18754a5cb100472851af8496387258ec33f0cca2c7497291aea5cf199497352e98cc619945058a5b06562862973cb1d16d92d6e2c78ba4963b198c58e832706662faa58ec66316b60cac58e52e5865e2c2a347c63d0a021a3a971ce51082e3962970c0890cca09241238027018a484a96fc58f232907ee0d681fa82ff0224332817ea5bb022433280310066348c6aa817f81ea05fc0b452db85760ccc18452d9827204d46a347cd8f9e1f3490352d79b1e16b46cd52c3808a4b0a96ad1ab19bd4b4e2828a48a5a3109406552cf844a3852966c04325854a9e20c8415254d4b2e10f8dd0a59307540f85227816602e491352c7a58e4b24684816f1a194b260bb81711a854b1e6a38d8902ea3442962c0d91a214b0e03080e300e5175e02e86c70dee02b42eb8202a48708e405692430df94b0603080e3257f0f5c03d52bd9c46474471052bb839e15bc10152b99ae2353467492b7826a049a95ac0d701a6334a959c21304323392958c6ed255f1eac35952ad80c604ba955ccf923a233da954c41708364a9e70591d11c0d4a9633184810a32384238ac7cf0e294a8e2b5856f1cd94a8606b80d324f2334a94fc08d07f94a7606c80d719c14a6e04380a0a53319b42f952979c1615bc73352958f7a1ae2949cd8d1b3615bc8e88d98a333181c33591990f411abe357868ea523037c04ec04b01394a3e3de86fc80eb0f5c03a528d885a49da945c19902e202b404a92898d821eec35b528780c601d4942c6710cde01040218192a4f3107c93c5283882e106c73352818d8a02b293fc7ab0e711cee37c87750e7549f602e805f1c0d49ee0e5824aa4f3021c1fe52778cc6146293ac027049549ce20b841b24e338cc8e88e30a4df16b41ad84cd07f107ee04481faa4db4744734526b8da6049a934c04300e5499e93180ac8e1b1c3405652658f561b4a931c6d30f561b12386c6c72382049a353c0ad0d920aa4353870ca4c316b46be525f8102020c6c7525d83aa496e02581f0a4b317444f652578746160a34ec05b0d3949561fe8dbe8dc71e643715253810e037c05052518cca0774125524f867e0702926c087013d492e0d08126a4931ef436f524784ee49160eb824a8e6f1eec39b52438f7a1b0a915d22b0dd14906332923f8112059a914d22902e2021c69b46a181660ada34ec0ed015a1b04361869d0d421ba436f81c309f6055a91ec0db00e548ee36887bb0d61042e0e0810b0d9b1bac3de86cca36f02348db52398d4e1be2916c4cd245948de0208072a46b1f443c7c7c30f1d48b61fe8e7a83f7199491641f383e6005c0fd523387ba01e2918c089245948be28c8e82a45b03ec0b5522b8f761b02914c16d02de05c46b28d37244f012404e522588321054911ce7123a239ea910c1d5041101e60308078a43f119c08e521da31a194290dc06706c20ea290cc019242f00ac0f85215808e4692357c7cd0d5e1efe3df866aa4271994908c08902d5483e2168518a31f18cc8c747138bbe1a52356c6ad0e2507860ef81e10c491aae35587b6a41b18bc33f520b89ce06dc29352098c6a165432852078c6647e28f7d1ef0e291aa63d886a90e5a0d0a8fdc641073e121a294c66b0a5247ec3e0520583b600b2901c04b03e9480631f868ea3ff0d1416b87290e1f1f3c38751fd8a4a1d548fdc7c30eed47e632d868ea3ef189c32a51f5824a0b5a3d2c7a50c0d1d5e3d987568db71aac36d51f380de127c766471b8eda1df438d51f18ea61d963e78764a3df1f3c3d651ed8cf60d3a8f5c4870ea61d763e7875ca3d319941888313058609128f3c5470c49479615a82af0195151e01380290a8d478e0f2829504894786322849b0e6b0494244469b864219fa226c29304890dfe223844d06fe003c39a87bb0d35477e32891dd8a4a476e3d887b30ef147663158491088a115a8ebc01500520e428eac06123a7038403951d1811a109c1b48400a39f03cc08b51cd822e009c0fb43158cca0c6c18a51cb8cca0c528e4c0b3016e14428e3c663238b0c7c33f51c380ce0e928e0c7990da946fe05e80c3005946f63148555237719ac3c187b30f89076e0ec81db0c4946e60338427074946de2148400a36b0f7c03a51b381f2114a8d8c06100e51dc63dd8770a35f198c3328baca35b14b433f51ab99f2133467f51a9811a0d8c1fd451388420e9e03383cf06c20e9a287c513018e143a8d3c06108420f5c1d351a580c2038c1ed807487f7107c1fd51a388420f5c1d251a18cd60d0c3e087c30e55467e31c84b10ca94676191867ea337137c32f83ed0b7e1344335876523331f3c3df5197852a091a2dac65f0b7e0fb42da51958c4e194c2a891938f5e1e063e18780a323197c26f83ed09ad10ee219843b0195463e329868d231b1eb48c5c7cf0f9946263138637094219528c3c10302c9461630f86150b12160c14b8208a307189c2d084ad0cad460631386390ca945fe2278451005945f633082bb064e0c1a8bdc1dd052608428bcc4db0cbe13ec22484d0844f080411346518c4e19428bbc39f0789) (ReplayFast.packedGroup 6 0x88c7434e6d8afe378c1118e6c9be3087c1128df0a6470ed41d0524f8aca082a1f5c1fb07d635cc1128d8487d707ec0d78d8126c635dc0ff8d6f267a35c41418d6901aa065c02c8083015a1b243ba879b018a02fc1f58d6d03aa082c2b293230d1217721f5c1fb044636120ffc14b09fa06bc0fd8197018e031405c80590c3a1844331866503fa0bbc0ff935d1ad235dc6c080d5050e4d8c9b59365249e02b468586c10d861b1401887bb0f7a1eac35b869f0dea08546b692cd1ae2073c1f5820302d215940b685e90126361c1198689161d4dae0fd935d043235ca9aec06926d64d749bec0d5253a36c29aed36b03fe07ec30e861103fa0bbc0a584fd035e065c06380c500b2086410a8e2f1c6e36c46eb935d0f321b54377937526f24d829bdc41d24494dae10e8e5726d6031410a821d26da07fc0fd861d0c2207f4177814b09fa06bc0cb80c700b24dcc9ae879926f206bc6e493751d014de63318665168e0cac58153779b7e47446dd53758dde1b540cb80b900b2199409c812701ce13ec0b4816d03854dae10a821d26da4dac9b9cdf1259a38aa9b8c6c70f321c8a9b7cdaf259a369a9b6c0d51b914dae0ff814b09fa06bc0cb80c7018a01649ae87990daa1bbc6e49361832e02e402c86650272049c0e080e726c107fe0ff82cf26d3087472b522b815a48ac0e341ff83f607fc10c92f683ff07ec0d78d8126c635dc1438d6901aa052c27e8197018e031405c80590cca4d9405686c10f761adc9278d0b006207fc6e18d3d01ea05a40b68093049a0ff49708d7d1ae216b499141ff83f6493c6858031035e36049b18d77050e35a406a819700b203149b280ad0d861ef434f86c10f761ba435b814b09fa02cc05c866503fe0fac0b4816d0382024c9b3c33f049a0ada1f5c1fb1ad2031c05c802901ce03d4200800f1a7a35f41f581770129493e0fd81af1b024d8c6bb82871ad203540cb8059018a4d9405686c10f761ba40bf8d3d027e08546b6924f01394d96041807f1ae24d2c6855363882a10646be91d11af54d860b68168a5ef38bc1678d72a49f05b40fd81971ada35a492792f6a6bf065c05980c50ce219b413a8da7249e0ada9aec281039e020c33186c70dee02b410185650ba617a49128e82a6b703b40d0808306060b3c0aa933324ca1b829accb1d16d91c0e3ba87029baf19946eb8e1b248b022c922535781e64d529a9d3531b454b360eb92cc825b018c096535580c606c40955353860638b29a8c4011c651c960d180810e494d3e0eb8272a69b0a346fc473d8e4e1cf29a5c0870cca097c1234725866e055439287750dc94a2694480aca693075c0f853478d8602b29a2c0d51b554d0e07580e91b1a07ec6b753419c364cfe1818e2ea67b022c378533ba62e0d1a966c665011609741244dc3826a4b326bfcdc31afd4ce61818154a66f0164067809300e24cd695786baa66703b40935331860608da997c2fb05d54cb626d844909f6134a97fc06525fd4ca60418236a6334c1c05652fb8c4e4bea928c5e10c3218449284167811219c43378665051e0adc05980dd02ce4c2690980f503294b661518346a4ab0224338866f0cca0054027804b2611494621085829b270cac1a146f18cca4c6227ec0591a8607ec04492db0592187430886630cca364c19f92d9018a031c0cb81af05de494446e806b265232644559255027e04e469e92ed1b0235c407a828302d20cec0b687250eea1b2437880ad09fa071292ac059011236d46e28daf05060cec39287750d9202b420a9254a65319c41a781af265236d46e28689265717bc6e6532983f619c41a781af02724bb46c08689264717bc6c352d99a864b6446e47178f861c5a98ac05901aa066c0e0812725eb499437652d9a42603d40fd92d91a7a4b3609f8d689b27350c96d88dd00d207ec04486710c16187430c86110cda19946e18d7f1b264bd409f81391a7a4b346b952f583f601a46e18d7f011219c4305861d0c32184433686651b6235a409a8d47259b05fc07a82ef02d60a3c0599251056e09d40ea804f03ee0474233855a9b2708946e481391b09350e96d8671264636446c48d4319be08646c98d8d05ba36541a78d6702724c526a1d2f5259a350a991d2f51a864c8c993c0610086474a991ccdf2646359c6c4813911b94c8e97a8d4301e619c433793231b1a08546c5804f022e064404380dd26214c9610e8da0a6474b6c16e8d92a62b198c3329314a643019c210931f86c20e9235fc7030eea1afa98ecd8b2637037413482b6813b021c06e826901394c5e3d8872ca62b24dc475832b11ed4bd697a86630cca2a1c57b8a9b0656365297acaf5262a4bd46d05315a62e4c5466f531983ba0a4c12553158ce24c548ea834ea62f237409f8d88a62b041c338866f0c16186c029804b08e2064c46e8acb0212257a989c51b0a1d1a96381800f0eea1a92988c26901414c3e1478208a61b194c97ec66b0f5e1f0c3e046fb8f3e1bea96dd2db25fa198c538833315ed4c2e00a8041261306540b453078f321b1a6e1cdc31ad2051466e4dc3827a04ec6704d7f9afe370c09c8cfca60b02cc05f9268a607018c079812ca60317bc1a746ab8d561d6a97fc28f2441476e8ed8526a5b74b6c97ec665150d4bde338866f018a02cc97b82b6a5b74b6c53852fb8c66194a97cc0890cca05ac0b386710cde)) (q (ReplayFast.packedGroup 6 0x4e406a8197018a02e4332817103821ae437783030f3237e435e8247049a00c40495267832e03149a58df906061ae40b78d4b0562489a35cc0ed0102370c0aa43eb83fe04e406a8197018e031405f80590ce219bc1678d95235e020407686b902da063c0c883eb038201241a786ed0dde4d2c3d587991c3a1a8c35986c7050202b49338071001e0ebc1ce8355074a393a933c0b3017200d49888ddc8d730b3c9334231867e08c435c82cf07d6499e72981ff024606cc09c86632552143c28d9266a55302cc05c802f0062027c691526783fe365406a819700b201c435987ab0dda4aa40e151af818a02e433281cb039e46ba729c12303fe06cc33183af24ce39341df8e5325bb14bc287526783fe048c93381b2a55302cc05c926b82de05c46aa82a11a45499e06380bf0cc6143c2978e5308f24c7c72743eb83fe198c1678123036604e406a8197018e02fc0b6926703861bb43d586b307d60ebc287852f1ca611e41df8e4f263e3932933c1ff0cc6048c98981b287d719c433781ff032205b41678d95024604e406a805900e200d410c83eb25ed370e33186df0f7a1bac6a3d31303851ae63328663046204e47008327065e23ba150c049013d08c619f813901aa048c0ff819700b208c42e98d8d01024ccc36886d50f761e6435b86c70d7202b41508dd104463852150c1ff1b1a020419f80d5016603141508dfb013a0adc68c824d0def00c46a346b9818e031430e86190c22198c9548e190bd20bbc7009379163a0fbc70591d10b11174e0ff9325032e086409c80d500b2020499986d50f321b1c37b85d3042a1ae22e9c5d31b8549562b285e89b87085410e93729a8f05c404946e19c5a4b346fa45d380b204e40cb93330daa1e6438086f70d8e020406a80c70166031433181cf050202b41018565056e17a41268239046e174c1818e588d73065c06380c50cc6375c0e78281015a080c9398565065b17a471d4231867e07fc338866f032208c419680810ce219bc0ff819100b204e40cb832d2666085410c86d30f561b84076816d018a05541f5933f1bad0fae062934b263637549ad8ddc865b07fc0628219042a4c746c84329818e02e41fe423183fe05b409c80d50246065c06380b900b2363404080ed26661b5436987990f561b1c370815502ae08c41fe8e0a846302040cb861d0c220bbc7008b1d06520fbc05641ff832e031c06280b90c3a184433281fb035e07fc1f5832d04620bbc9a28e011c2236ac9c1937f1bf24b84125824d004e00ac0b4840102da382c04286b906824de46fd937526961e6468c86bd01251ae609c9383268a070498a86ef26861e646a586bd02fe024c68c4231818e031405c8663267a4e1c35c936b04611ae6041807f010a346c93c8e2284634cf419683eb032e01641188e1d1b5e035409c8d47015a1b1435c87ab000249aa6a3d33d051609fc71685ef1c351ae61f5933d1b5e04e406a8e1d270e0cb40cb80b3018a02e402c86650d821b143dd87ab0d6e1ba4369812726c2039c19f834102d2386c0b682b727120934049423187d607ec0cb80b900b2199435c82311b8604e46da935f1a8e0a0c01880f5015a05a4360816d0f761adc049824d04a649546d342318d720cb41f5819700b208c400092dd024e0a0c93342318d724e1c19683eb032e031405f80b900b219941188169004e039c09386d50f321b1c0568283050a082c72c857f0902393a35cc06901aa4a74067932b1b6108c6034823126fa08c49c5816d270e0cb40a584fd032e016405686c10d8e4e243dd87990d721ba43918251046636c471781c30a020cf29c5c28304f638ba118c16d270e065c02c823126564e240568283050a17bc72c5389865a0fac0cb80590cc61b0436286c70f761eac3cc86e90da6049c074935f26ea070c2808926a6bf34440bf8d46a657052c27e80d51a2249e49958dbe846305b499e814b09fa065c02c808f019e1ae4126823104a602b436087bb0dd24d7c92ac1d524aa07c235cc0cf270e0fac0cb80c7017e016404993370d720ebc3de86c3015a120414182851c9e39642bf83aaa70f4cf419683eb035e065c05980c5017201643328e551b8a389c06a813901060a0c9c380ad0d821b143dd87ab0d6e1ba43699361024e0cfc1a080e7000203a471b81691abe0adc0b6817f049a024c6985387a67a06bc713808307d6371409c80c7017219949c28e7523a21004734802906c6106c0b48e611d0605b401b83b524f234c42f7933704a238da9c2c0c7018a198c20984171cd23a0c9b1c57f0bd10cb619681af059207fc70893631bda088c74052218b5a39d2196c3eb03fe065c06380c5017201643329221268a38046d58139254e4e0c9bf8df925c2092c12680270056075c0b484011ba205b47058085065a1ef435c80931a324d2c10f8dfa865b1b0c37580ad065a07029bfc1ff029613f49bf8e0b0b5a386470a82250bde37ea9c1c031006634640bf8d4aa703016401b83c100e14dfe0ff83eb23a21204703536b882a107420c92250bd215fc1fe8e66a6bb0a2c716532b8b5a4caa910c2c907d6031405f935d26d648846f391d10902378a9b5d35d0592031c06280bf017208240158401044639e29aed33d0592052c27e935d0b5a4d8c9b2cdd5044638aa9b1c0c5017e48829aec2c907d6031405f8209041e07542408e6d1bea) (q (ReplayFast.packedGroup 6 0x4cf41698e1b050607fc6c883031992497c0cb80c7018a016432c86630cca02b436187bd0dbe1bf43a3832d1c624744719800d07e238ec2d68bad173608f411d83f50d0a131c2678dc983a607442e3919887e3198c9b1400d85060c0c005800d02b60fc411e432d83fe08c499e925f05a6386c141819700b202b436287ab0e72031c05c8e3907760cb41d0835506b64d42196c0c7018a198c2b2856906590b4e6f882251b910b3616982cd23314d168e88e74a5cb08c499e8e1d03fe497c06380b900b200d40e6800f04720d542d692e4a62b04e498a4df18cda37c42f95283a50639c42098e7aa64739540d88d76a4bb1b040564df1a6464d14128824d046208946f8925d1a694d161189343a67a4d0a991c231267a4c8c9a1c2251c554c8e33682310ce24cf4991827324f2031c06286630bd215fc0ff925f032e016413d92cf26860d046cc8d9b08261a9a9a1c27b0cda08c4338933d264609cc93c81ff24be065c02c8665069e4b3c1a083030d4e2d945b683ef2657089473c532384624cf40ff86710cca0d3c96782251b4249b471552cf844a395a936c341245b0c0c4ff4d4ba71609fc70e42319a9608c4912d2cf1bf508c62f782309bdb035c2f78db09a9708c410c821d0bde38e237bc415083239442ebd1d11c9d08c611882d185a20a241458e0085a338641438e588463352c11880c5017219941688e191b9a396474185d71c5a092c0eb82151be9175e0ff8da30102065c02c9225015a1b0c3de86fd0dbe031c05980b90606073c11b824d245248b40ac42d19a9608c40ff82d11c2239546ce85d71c4e0c0c37b84170836375e9368e748def175c71381cf03fe36740408197018e02e402c80ad0d861b143de87ab0dfa1ce411e85ad1cea47442008e6906aa0d8c2b793231cc1175e06280b90cca092c0eb82151bd90b466a5819700b219c4331841d0dee0d3c168932b010202b436287ab0e72175c6eb8dab1c02382c6fd86892685375e0628219042a375a9a1c341099a2f5a995c1ff26490b4637b81ff05a24c966c682191b211bde20e8d4b03fe065c06380b900b21bdc27e8d8d264a497c6c792d7015a16b48e884010d8a4a4c6cc835506c61eac6cb873926454c960ff8d15a59a08546c546f785a21bdc6d5821526dd1bde20e8d4b032e016404080ad0d8a1eac39c82d10bae1b1c3cc87730d821eec35b81ff018a02e4332932526564d0c3448d15099a388c123934b049a1bdc69553438102031405c86651c3a091c9a5824d0dee348a68ac197018e02fc30c86110a12148468a8e211c4a0f5499fc585075534560ff80c50ce219bc331934b259a06444e08171042a3452995c6710cde198c7008e0b1bf21a24266934b032234640b889c0a64b10746a5819700b2020405686c50f561ce416885d70d8e1e643b986c30f7a1d1c30c86110cb2198c332839b0b1a4c946628e011c161a24266835b07f22e7c2848c950a76168c180847f08f6147c8cc5325883a065c02c8081015a1b043dd86b7018a02e4332856f1c3e091c9a592cd049a085437b8d149c3f198c70e8e230d12133464a45d7818e031405c80590cca0f8c200802b06aa0d8c1258e1f1bf2175c95e42d1883a352c0cb8059010202b436387990e461b0c3de87470dfa1b7c06380b907fa0b422ebc56f26450b46040841d032e196433186650e020b4470091af1996394426685ad173608e464c83f707f20c1434185d685a3196433186650d120c0c5cf833d175a133426584c50b5616947058ccd05970b4416591988e0319943808db4a5bb16b45cd4d4b846207fc062866501aa035c0678d891b6a37146e68db11a224d2c93c8daf0e0336fc18185ad099a2e6a2ebc5c700160d741af919902e6055a118c231036235bc10e8d848463187430881230462352c38092dd05de175a98fc1ff03654c7620b841b26ed49569b880ac8e43093412345d783fe08746d0821d042a08641678287032e031c06280590cc619940408db126da4dbc0e78303161e0cdc39087230f561e6437a85d7040649546e652dd846236d2954c5ad1c391c0611887011b691e8e3e187a30c0d1c0619f8d4b046207fc9548d890e020874740470181020b3c1438123032e02cc062805900d24b746bf93330daa1e643808219042a36c49b782b7039e0c0c988c24d046d4b7633192dca553048c0ff84f90365352e1188daa962b198c3329379064e0cbc5cf46d18cc6199458a8bd706662d922e9c219043a38e21f5c04f022d08c6118813901aa07fc0cb805907d6352c10c85d31b2a38bc0769333262a1b440b681710f76394c69186b100e2027401a8ddc8ba7065c1f58d4b046204e406280b900b219c43328287042a08749548247262203b499993150da605b40b887ab0ba61c841a783370606346c04e8dd4a62307fc6d052a99a960fac33885d324cf0ac41a74d4b87d6048c0ff81b3046204e40cb80c500b2363470080ed26664aa498a86d31a3205b40b787ab1a961c8491393111bf20a0c473c303066d0fae09181ff036608c409c80d5018a19941f58d8d1c024aa468c931d02da05bc6a59227262237e4181931f24ce239a98fc1ff1b1a38046fc83030ce219941a78a76a6234d2c1329310a63b4aa468c81ff1b1a04e406a8197018a02e433286b9060637e4125934b03ae4c469658dfaa55307fc6c680810462) (ReplayFast.packedGroup 6 0x8c46ac80c5018e05346a34d59865a08c4169814d1c7202740ff933d24be065c02c80ad0d8e1e643b986c30f7a1d1c37e86df24be065c06380b31ab205640ab800b244e0c0c7278e5923a24dac72852278d8e1e643b98e1d1c4236bc7138e2d0d12142428d85211c4a0f542204d59832e02cc05c816d1ab2370c913926b1b69489e331866506060ca45cf8b9b23a2372634492209b87373472c9229060609340ad8009046d35663318e1d1b5e389c71686890a1206dc49346cb8d9602b235cc4e10606196433186650b5a1334267800d175a08ec11e83f5199e1a146e443399b0213346be40ab9d061334911409d829a08c40cb80c7018a0ce40d8809d1a8e1ae46ac833723a20fc497183031abe37c40554d5f9b0e105c6be4337836205340ff8231267a497c0cb8dbb1af60cdc09c8dc29ab34cf471083f11a51351e6a38283050a393c1f88e589a8f4cf470e8e2107e24d6a35cc09d067206c40a681ff04624cf492f8197018e031402c80ad0d861ef436f86fd066e47441f886b30d72055400480ed047a49846c346b98672027435986c10f761ba427c81970cc60c0c6a346b38d8a1eac36986c10f761ba4118933d1c3a1ae46d743379af6388472780ed2671027619c81b1066e0cb404e80aba63a373204ec231267a053469480ab029e05440b682d303fe497c06380bf00b205bc0b88d59082e4a7c6be8d5b1a56399c09c809d244e379c1268035039a08dc37f87ab0d461acc007807106aa0ebc1d24d5982a2199491183ef07ca2e2a69ec7ab0d4534a695e84171c590cde118933d1abe0cdc685d35b26f10cde19c8d5f02a205b40a682d303fe08c499e925f032e02cc05c8059015a1b0436186c50f761ef43d586b10dd21b7c37e87470da639b419491d1066e37346da8dbf001a16b41fa823b012209340518d10866f13840a8816d0362053416981ff04624cf492f819700b21964331816f02e20cdc09c933308920b24287851b038e342c69485a50b5616b47288ccd059934a609c81ff04624cf492f8059047a2c740018e5300e1342e164865919a239649118b1d0b5e169c16643379a7a342c04e8336865305b46dd816f02e23564694809d244e0ca46f14e6d83fe08c499e925f032e016405686c50f561b4c36087bb0dd205341698e1d257a38b49b0809d26c9357e0b6814d05a608c406380c50cc617a41f88dbb02e234a404e8e6c867308c4169814d1c724cf415081ff24be065c02c83f906060a0c0568d5f0d861ef436f86fd065a05540048237047a093419c8e691d064744910433983fe08c499e925f032e016405686c70f321c8c0a682d30166031426692230d124ddc19c4e398bde4dec73493852689357e0b68231267a053415083f905060c0c0ff925f032e016405686c30d8e1ef43cc86fd0e460cb471c8e691d0637148e8816f02e239d46af8d310b5a489c126823a9c730fe41418303099a488c34483391c7236ec8e887009c73198c33281b511dd0fe67278e5523a2133472842a1a57a1334713414d83fe08c499e925f032e01641968e39029a368c6c783f9050a02b20a6c2a1065a08c499e8665029a49bc5cd8e1d1cb2493c2d68e50a4df053493782a1032e4b949888db51be235da972c14f25c905360a682a11c720cb40ff8231267a497c0cb8059263e02b49bcce1d050a396298fc2a1032e198c36087bb0dd24c4427c8d479b6a4c8c09c8d46a6234c7c937c2a11c720cb40ff8231267a497c0cb805902464c8c70e8e59050a02b436187bd0e8e493c9378e50a49f07fc118933d24be38e40cb805905420cb472c8e1d050a02b406380c5017e02e4200924f06c639320a6c14d25cb05b41508e39065a0b4c0ff8231267a497c0cb80591c3a39646da828502de05c40568d551a461b0c04e92270f7a3774126869f0dfa4b921fcce39065a08c40ff80c7018a02fc05c93710802493c1b18d96866f35c46858d6d244e0ca60e69310854307fc118933d24be38e40cb8059065a4d6c05686c70f321dcc36287ab0da61b0c3de87470dbe1b043dd86e90cb2198c332832926e20cdc7168cc71c460d6c6d7936105421ae47138689099a0fe42848b9f02ae16a42d1851f060203c423f9198854308c499e80b3017205b40b782a11a990cde196832926e207fc118933d24be38e40cb805926b602b436187bd0dfa0c0c9bc8237049a0cda9bcc32d04620e6c06280bf03961864308858304150cde196832926e20c0c0ff8231267a497c71c819700b24d6c05686c70f321c8c1cd82d30166031405f86190c22160c10782b705920cfc19b536780b202b436387990e461b143d587390d861ef437e83b506ae0e842b2820b041e072c164823726ce0cda9bbc33f056d4dd63318665173e13349b9c4811af94dc6118933d03fe4dbe27e936da5ae368a9b5c5ad07f14d8e18091988d7307fc118933d1b1e065c02c86b8a6c308c499e8daf03fe363c0cb80590ce219bc68d819102e24d7471386b9836235c409c93330d724d7e19381c0a6bb198c34484cd13814d6e141935ca49f1b143d5873906aa00ac02c83b5249e0e829a8c2c9041138e6196839b04624cf40ff8197083610649418da31c5a3a0c93c8e59036234dc1818dcd1b0e05c46f8c1390d710cb62f782d385a638bc11882d3018e031405c832d24e638ec1f88e3108260ff4719432d8462)))) (q (q (ReplayFast.packedGroup 6 0x17bc16880ad0d8e1e643b9812f0cc619946e1839b23a2003460a8303173637245cf4c1580ce00d460a927a9c4b03949b04c1580ce068c2f7812f006a186430886630d12225428480e501960a3460a83af267d30560978663182a0f5471284991935488e0b8935c801b068c0408059015a1b0c3de87470dfa1b7c09786650dc2488c0728303039e00341f9885902b208dc048816d049a028c69b4dc385a204bc01a86190c22198c332858d2696370c2b788871732325418193718d1249ee99c8e269b871b0c3de86fd0dbe068c09780810dc203941818dc302b1378e21282d124f610846f1527b825e186430886630736163493d8e111c321a242ee8c94a4f7068c0408059015a1b143d586f5019202f409786630cca4dc42b78b99192a0c0c19986891c4e49ec10153718346020402c80ad0d861ef43a386fd0dbe04bc01a86590cc619947418cd10dc2107c053830326cb00345cd8b9f02b2056c1f985a70b5e1a1c27680f101de46629b0c08b051a032a9a5c6630cca39a47388689173e22441818e2126730a34332808b048e4cce15980ca9bc704bc33186651cd2381c7388689173e0c0c71092cd042a378a995cdf9098a346298fce190ada3a1a98ecd23098a3872937c02907fd04be0978663006a49bc28c5311833236d2972c08d080149be211812ea4db17445c44dbba51a36ea935c2cf24c316b45854cc380ca0a3c0654cc19b5e131468844298c321844331842883a31b7c37e874703a10fc614b83f084770e6c2098d592505074e28c842d086239c20e8c3030506068c04086590cc6199426784c7001a16b41fa823d10be08ec5d685c7001207340e981d1049a1a140aa816d012246646609291198510a614881fe87fb023421483fca4b700d493b524f806a3a0633192ea8dc338b404586f11c3208543704e539abe0b4c7104d5f8736104c1698e229a8f09fc1438dfa866f0a5419b4ccd8cc600d40a7c4310a3104be2d5812f029e03546e248ef8ad22ea235cce111d06186430886651cd21634359c56f17511316146934a829f04bc73a8e551abe04bc7418417010201640d1828b015a1b0c3de86df0dfa1d1c0a7933d1c4e16b418186b9047a00240aa414f9abe04bc74184170102068c02c828b015a1b0c3de86fd1c22053c71385ad0606073c11e414f825e38446af8e83082e02040d18059051602b40a782191c6d053e04586c30f7a1a7c36087bb0d6e04bc04080590cca0a349a58247049634c412681cb0062131404983e9029e003a2eec5691c29132e04684ca825f04bc2d5c41f253d132e20f80e50d661002262c031012d04be2668e51099a17747118d4704f203046af8e7b199a1314265937b034a020401a80590cb2198c33283030d122eb42d285ab11de0a3c71980d7015a1b1c3cc8723067a0b24166812e91df357c2668e7b0d12177471183031a8e09e49bd81a50102016416588ef015904be097833891df198c332806b11dd0b2e2668e0b0cc61a243328303175a16ac2d28ccd098a132c0d286590d8e1e6439182cb067917766af937b010206946a3827900b213341468e3301ae02ec3788e0b1cf6394434485dd0ad639e22eec0ad0d921dd43cd85dc9a8f357c2668e7b006a394c7408e5110c7388c331866506061a244328863019603946a34e819abe133473d8e531c460a149bd81a50102016474080ad01aa36fa914c4211cce198c33292511cf215a45d54e819abe13347298e23006a3944053c6c70f321c8c2108e67018639ec14281a506061a2419e80a7059204ba736ce7b0c32184433186651cd9394e2668e529cdb163494b8baa9ca7199404586f10496382c0eb82151bcd38e610c8e109abf357c2f78e37044a3a026f8ce331bdb08647054d5f899a109494f8d598bde4cac71943378cca022c125801d066d351e7198e230ce219b433280df1b7e0d3c694cd2b04e61c06128926c866f19c433686650116091c12580cb03ae0cda359c01f01951a9694f8e50866f037c13b432d8cca022c14a824b005610ac20042d3884a1864308866301161bc414a81ff8b1217a204ec08d08560ff201ac1ff013a035c06780351b22343493c85ef26e108c61f885ef1c61053674184811b0d029e73d8e750d124dd201ac09d01aa033c68892791b7e08c499e8daf029a37342d686651b6a00d41818b9b07d22e2a01ac09d01aa033c68892791b7e08c499e8daf029a37342d680d71b62029c0ff925f1b6a1c041818dc5036235a407680351b4e0754134925a806b016401a81cd0d4a08f20a6c09d01aa37b204ec23103fe031c062814d013a36648e883f126e1027604e814d03fe08c499e925f032e031c06280590cc619946ac81b11a8e0cb4169833723a21acc69486df0f7a1b0c0568d5f25c60c0c5cf8b9b1be217546e64d2982ae056407683031aed1ace06280c7046205346a381ff267a497c0cb80591a521acc05642d3865a02740a680c70cc619940b68e3905a60ca48e892e306062e7c5cd85d524460f9e1f38b8286534a7c94142d382da38e419680c5018e08c40a68d591a8e06c404e82d303fe4cf492f81970166016405686c10d861eec3de86b10dbe1bf43a38dc30652474473680ed02b60c0c6da8e511ca604e49b5800500e139b66bb8d7d001a4daa194ce4f06060ca271cc32d018a031c118814d1a8e4cf46948e6c9ab3) (ReplayFast.packedGroup 6 0x184433286f703f605ac177802701ce03d4125806d01aa0b4c6e685ad1b7d0b4e30886190736163471383e705a51bde00584fd1b46363468a92d680db104400584fd00b201b404180ad0d8a1eac36986a50b5a382c6be83f71ab51a9602c8d871aca0fdc70c406d8822032405e805900d201b46fc8d71010a0b3c0569263257111fe0d38d871afa10ce2d68d7087ef0b3c95b43e79c5a15bc6fc42d38cc638b46fc8d710d120b3c5ac41ab850e37e2097c089248205ac00d80f5019603740ca409d8e6e1ac2035c00b006a19946ca8e1d011201aa036c00b006a19946cd8e2300d749d40b5400d834e06ac6c081fb1b39002e00580d701aa36c4097800b05a602740368e59006a003414784cb1ca216b4035892280db00d4097800b001a0a3c26582d3019a19941818b9b10b2330c211806d06ba4882036c035025e002c04e80cd001a199442c8cc308463a0c005812f0cca01b45bb843307ed003600693691c010cde7008e590c3218442c68e4f0ade3242006c00d05a7002c06b80d51b62002c06780d5198108ee30c86110cc60e6c2b7858d110e4dc464a409d884a17bc00580d7006a0b4c717800d8606002c097866500d623a2005c00d001604bc33886630cca0cdc04e86df04760c0c5cd8b9f0baa0d3c6e6832986822d9211dc00d013a4b8c8e88328813b0cdc006841104760fc404e83e71c9e104c72843e7813a04bc33283031ab20f9c5cd423b801a104401a866304761bdc28c8e54847708ec23f8337001604bc01a86710cca0c0c352834f16ca0d046dd46a58d4a38e423f46a5801a11fc10c92a6847711fc19b800d0822104c352800d0832104c005812f0606215c1fe823a90af08ac338866d0cca39d493c82731a620944502447f8016003401a847f1c6249c420a888e8da32c54368447f801a002c20984191c660ff471b4337801a002c01a833726f61b7c378841b082e11fc6eb46f19c5a022c37882191c311b7e9398e3a866f00340058035066e1b7c95e8415199a389a36fc4191abe0ff4713433788220cda169c3371c35003642b92a901020164006800b05a64cf46a580ad0d861ef437e86df26864b3c14b8065025e020401a8665060621640ad8009046e094421280cb01be089469a42d385a6215e005929885a74aa4006800b10ae4e2c1694857884a0034005885704610b4e097808100b2199405686c30f7a1b7c37e82191c020c0c42c815b02b200240b68237049a09441278d1925223742006c00b2532002c71781a305a64cf400642d38016109471781a3199204bc040803500b2196433186651a8e02b436187bd0dbe1bf43a382d324e20cdc92d8e1b26824d9471b42d3801638bc0d1839b05a600360068e1a911f4a3471b4857806a0cda370c6890ade3252006c08100b2002c9c580ad0d861ef436f822b025e00d4332934110ae056c07380ed001908c610c8df881df38dc2408d72813f05b404f400d825635ca005c12f006a198c14d800d00ca4cf4147800b082203bc11886e11cb2039406588950baa223a370d37b025e00d4734847fa51a0ca2077c28f0736132c2f7928280174aa4005800d051e4cf4032829b025e00d423d82310dc249ec077847e8dc3396407284cb1b86032a077c66501dd11fe3318e2d1c3a1a240728895019511ee2118425014e03c423d835d1cd111ee2108e4e86bb198c33283030d122e7a078c425084239c2053c4211c41002e006828f267a04bc040803500b2002c2f78d0b015a1b0c3de8747014e378c0408059001a4cf4147800b0bde342c0568065025e00d4332847b01df0c0c42c835c8017003499e808100b2002c2128d0b015a1b0c3de8747084a003499e84231995002e006828f267a04bc040803500b2109468580ad0d861ef43a3800b014f387472c84cb0d063942005c08100b202b436187bd0e8e1bf436f84f9016e00341478065025e00d432c86630cca11ec1818b9b173e4d9c0ad81590d121a1c732800b001203c40778cd1235208dc05385c10b5e37241f9447b8d8e1e643b986c30f7a1d1c006828f267a04bc04080350cb2198c33286e1198e1a242658b9f1932142423f847b1c460c042d485a306b60fcc2729198a553068c9884dc39b86394293dd33d025e00d433185191cd319947348e271d06474418192dd1ce9378e36187bd0e8e003499e80350cc61464665c12f01023a0c71385ab0d0639d260ad2f5038d1a0e1ad936a8baf32642808c8487ef198c3328b9f0a022e521afc1a3034a39521aec0e5019500360978035001a03941ae84110bde4b8c44485d686bb003401a866306ba4bac72a435d801a03946658e01025e020401a80590cb2198c33281a5182a17bc1688e59015a1b0c3de86df0dfa1d1c4448e4f00ce47447288dc301960a3470e81cf0b5a4dac5cd8c9904720fdc005835d06be0c1434185c702ae372627691989b87022c954888e9113396470086190c2219941cd856f0b1a221c4448c911732032c1468e1d055a08cc5224c15801a38040408059083e10842128e511c9e0b4472c835b0ade02b436287ab0e720e841dd8e56801b04bc01a8663001a104428c8c14865310441944c15882217bc9bd8e830836105c9a2934a801b493c00648918562091a006c12f006a198c3328de30bde00347088e190d1203945cf8891112a032c181934c801b068c04080591bc6)) (q (ReplayFast.packedGroup 6 0x3bc4de81711a450b2e946839b07f6497c23d847f1c1636fc6eb805d26f60d7416583d7015a03bc0688d2a88ff0c0c9468665082e16b442e8b9b099a07446e287bd0d8602b40688d3107ae03ba23dc303251a0e6c07086651b9a02ac1eb928701de25ec219c1711a6d0fde30886190b1a04bc07080630cca0fdc7288e011c9e3964444856f0b5a10065d4815113a24a1403943f78cc60c0c2008e7b1cda1a241fb44018cc614640d5c3030cc619940d585ad175a1a2435c41ab8c2218642c68e711d0613340d543fba6da350a1d2c0a70bde108c11dc4210476394473a8e7b06061a24736423b8476395474183030b5a1ae211dc6110c321634266847b03560cdc2d68e5883571994181835d263e2e62097c00b0c3218443328ce719e233e468283030b5a2e6c96a928d0b1a1acc67b40d79c5a18643088e210b1a0f9c70f40a79c4617bc71684171bf201740058ce901c2363c031806b24be36bc05380d7015a034491b8d1a81df0104070806300ed035e33185191c5a105c0058ce901c237e470e8e27099a08ec91340a79c5a186430880a7084610841f38e270b1a387a03ec04700f901b60658021025501ae035828305023802035c1ab1c3900d621884288017002c01a866500da3654044816b005204bc005806d25da36543328089006a05ac07a8d55026a039c00d802700d6035c27e80850992380499e8e1d01e216b472c829703fe03bc0a6c059029a02b20ffc41108260fc4727414d80b21b143d586d326a2049a077c19b1b6901b6036814d00ca4744046800b006a19940ff80ef1b3107fe04680350cca07fc077800b006a198c6b3841f090214646ce41ff806a107c972802902550536035806d011a00d4332840101df49bc0b5406d801613f40ff806d267a132c0fd847f03fe01b499e84cb0cca022401a816b01ea039c014802700d6035c0fd935b01de0164331814d1cce35f46ad8e23006604d404183a5015a10449bd83f78a3239d21d2c06500b21b0436287bb0f561ac43698071024e0ebc16483a4829b07fc036933d09961994044803502d603d40738029004e01ac06b81fb001613f4118935b01de01643318085029a02b42088415082e48ba0a6c00b09fa4cf41aa806500b201a436086c50f761eac35886d3029a16b47108d4d257200cc09a82c900e20ebc1d2c20901920e920a6c2251d0d01b6077806b001600d4331840103f601b40d3800d241e35ea036c06b01de01b46f6927080db07fc168806b080202240fd80d70cca00d40b5802701ce03d4036814d04560fdc36f84170de10fde970824d010a1994044803502d603d4073924102da035c0fd8059015a1b0436287bb0f561adc36983f704324e0c0498d1904ca4b2a1fbc0591ae6353c1fb8dfa829b1b5492d86a481df07fc077933d249e132c0fd800b09fa221c1aa83fb0b5a05321fdc4811c4d0d562198d86846338cc70d85ad1c7503be00580ef001a108c1aa40ef80d607fc16884010cca022401a816b01ea039c01381fb01ae198c036851903fe0b440358401011207ec06b8665006a05ac01380e701ea01b41fd806b080207ec10c80ee80db1994064824b00d907fe00580350cca10940ff85d300ca0a5c1f88d99011249040b580cb01ea08c22e9c06b244a132603585d2846319c433782308803002c99242d38992130c8cc41ff884a00d4338866f0cca0b4c044924102d6006c07a81ff052e032c118c0df032907fe21282d306aa01ac06b81ff052a08c46f84355801600d433185190019035e06a80d71b6108c61ad8413010a351c01a81fb00b202b436187bd0d3e08c41aa83fba54a35ba1aac665011200d40b580f501ce01640e7800f006608646a742318462386a169c06b0016364400582251b4107fe1cd86190c22198c0ff40f1a716352c70d406b801613f401a86650bde03c46ca8e59011205ac014806b0b5a04be1fd8e5080d703c4035828d1c3903c62f7803501e20b4c99e828f025e4a7c26542d381e2002c01a866505a60d5404691d108023664014816a86ab0b4c2f782d101e200d430e86110cc60d540fd812f05de1464146866503f6002c27e8663001a1a9436a92bd1bae382c6be8689059e2c3c11982ad13f91b563328089006a05ac07a80e703f6002c27e8059010a105c2d68df91a9a35c409a82cf024e1b543cc86c7015a03546d746a5801600343328089006a05ac07a80e703f601647168e830d4a020c9bd86d50f321b1c39b80ac86ab002c01a8d990996019c99c42d381e200d433185190c2217bc30c839b0b1a0b44078800b006a0164331800d05a60f8c046840100520d541b192131b2e368c6ce9293076a106c34483a1114a1ce43d586c5015a033c93c8d0c85a718442f780f1001613f401a861d0dee07ec09782ef051a0b4c42b85ad110f4dcc73a485783f6053239bc0d51b991bde30886190736163400580350cc6368c6c68d9d09960394344856f01160a3445180ca825f19c43378665025d132e005936e81e3002c27e803501921bdc99e84cb10ae03c2265c0c9018617bc99e84cb0cca02f401a816b004e082c30c86110736160a265c00b09fa00d46d184cb25ad1bde0058423019202f427e80350cca1bdc078873702d6009c1258857814e16b426584211ccd1cde2108d988def032401a84cb001600342f782d1019202f427e80350c3a) (q (ReplayFast.packedGroup 6 0xd041678afa846f19c401a834f0c3a18441f380c70cc603142f481ab03620bbc36885651a8e068c040866f0cda1994139819108660c0c1d282371b561c0468c423780ba073c11b820304360b3c6c24237839e017437c86f50eea1eac36486ff047a08dc1f78251258a02b21d2c61d0c220bbc3328dfb1b624bdc1d28d1c8867386c6fc821b1c550f9e01a83e71c460c0c71986710cc60d3c6df8341029e10a63328b650cc62dc42828e748803388c71986710cda199469443f786060d045b68b6507da2d821f3c4250cc614640d540a184de028219bc1a30102386c68d8daf02e2034c1a081c51316261437783ef26310ca636380ac835719c401a834f0356035c168c6710cde19b4332827303220b441818329066e13346e287011a610cde3328b65140a0d041288d10865319946d88d1d1c6e05c4266897a85a3386c68d8daf1c4e05c41a084cd130906ae005866519d233ac67092d506060ca206bc04100c248f201ac665006a02e4062819701ae36546cd8d8d010a017414385ef07f6368c96684c5048e092c20b8d8b1a1a093400b803b035601ac0688d888357002c66f8405234a365a06bc035018a02e400586190c22199406b81ab19e217bc1688e1d049600ac19b42d1835617bc9718e5905a200d470091af1ca2002c67880d7032e02cc05f85ad1b6a0f5c165805d001633c40408d2301a202b436187bd0dfa01dc11c804504a637721aec04523a90bfe02091d4835706ac06b800b258233e20d5c5ef05a2035c01a80c5017219c4337861d0c32184433282ff05de06ac96684c50496064401583370102002c6738cdd1a0a33846728cd300ba0b3c20b803b02e203444b8928b07da25b20d5c0350c3a184417f82ef0bde035c05980bf03560f5c165861d0c220bbc0d586710cde19940c8835d06060f9c2d6897f260a4b1a1f3c6651c32373469b8d87059e0e960b8896486bb196433186651c5a331c6fc8d1b1ae236bc167817112da25944b880ef12e50cde2c291a685ff17bc06b839b006a02cc06280b90cca06c416983d7250e0bfc00b8041049602aa17fc0b3017e01da055c66505fe0c0c0558e6906ba25ec2198dcc8157199426680ab1b8a34c42d6817112fd0bfe7168d1b1b5e488c71342d3801619c43378d0525aa33fc670835d19d213140c881d3a446334a097c0b3017e002c91b8ce881af020401a8197018e49f4214928305a2035c7288e011cb2393c8d7835b025e35dc07681d30b5a387498e92cd1bba00ec007869f0f7a1b0c05680d11b69074e3088e01018e10a472c8e4f0ade002c67886190b1a19c43378665066e2ea40a889d1260a063a097ce01018e10a472c8e4f0ade184430c858d0ce219bc09193231b6a133419b85ad1c3a4c742628171032226ea06bc611006a031c21486190b1a031405c861d0cc6199406b8e0b1cf64a5c17f80c7085239ec94b86110c321634338866f0cc606c473a86891cda325418181511c46274c262819081af00d406384290c2218642c6927d0102031405c86710cde187433280d705de0e94097822b259a1314123824b032209340e582d307ce381c6b78dab265637441ad80ed02e200ec068800f03a6024a1f3c2cf1ada085c6c242d385a60f9c2ee8e0687cf4a8c169c66516122d0c0a8896e825f184430c858d0cca04bc1698e071bf2385418185ad11dd0e9630886190b1a19c433786651c32361c73882cf1d0e15b45848b4326a60544262819112dd0bfe1778d7d059e2c245ac83030656388c4488b1a85a70b3c17f83031ae104be332812f04770c0c93041ab801633a418182d281af00d40638429018a02e433281b1047606ac1f380d71c4d00d601a800b07ee33c201ac665006a022c146824b003a0e941fcc0e50842032a1fbc0350116199414683e782a6092a1d2c665006a022c146824b003a17bc1d280e1012d0c06180868523310e9611d82a181ca108c065415381c2054a11dc6110c321634005866319ce341467b92d50dc233fa0e9cd3d0d75054e00e8097802e01ca035d289012d00d630c86110cca01ac01a83fb03460d7c7288e011c3a396494685ad0b1a393c19b856f02a62ea201ac1d31b2a00d400641d386be00d6946803480d7002c331806b0bde0fec15083a503a633c47288e5901c216b411d85190673002c678839b00ce0fe41eb80770086010494292c71379074e30e861105de198c332830303a6382c6be8e7b059e2c3c344920f1ce9074e181839b0c3a1844177866503a608ec19c8b9b06aa16b41678e1886730e6c0e986630a320ce211dc42d04750ce62668339059e38420e9c3030cc619945818b0b099a16b40e98e82874b0a842f783fb0c22002c30c86650b1a0e946788e511c02393c72c806101c215bc2d68401066d0e9630885ef0c32163415083fb0c3a01ac177866506060e947058d7d1cf64a5c1678b08874b0a842f783fb1d0206aa17fc665059e35ec6c383550d650b4e005866519ce33749358d04854317bc1fd861d0c2201ac17786631c3a388c6fc8d711c5a0b3c097839b241e0a82165c04100ed0a863318e2705421a245a3412f9c5a331c30c86110cb2198c3328e210b1a0f9c5848b4316b22d54077c301099e131c34285a90b464662053c68705fe0b4a035c0a70bde0fec1d283f7251a0e6c09780e100d60b2c7288db507f239642d683d7250e) (ReplayFast.packedGroup 6 0x16c670819d010a0b240448665067e0cec3448cff035e4a340b592f919ee039c07a8ce506b633640e6803d001d03be0058cee812f00d404b800b01de33c204bc03503f6187430882ef012e03be8ea80ab80860224338866f0cca4c2a050c1952481025e0a592db03f6022400586630cca339c67c8ce119ba01741438085033a0b3c2f78d05082e16b467492e1259a1314146824b049a3394669802701a200ec035921307da06bc5a3868919fd00d604b80350016337c9618d911b1608846d04035812e00d499e85ef07f5027e0158396812f00d499e925f012e027c72892991c5e36d406c8199001633c499e80f10cc60a5c0d581ff1c9e017c1ad80ad0d8a1eac39c84250bd2159472b83a107664854726409f8ce2025c1a78035267a002c04f8cf91c6636fc711840106820c0c214804101dd027e01a80970ce20d3c0558153013e0c0c16981d1010e02ac18182d301c64cf4338860b0c3219b48d2855b014207540fb41d1a67a0b44077c06503a1027e0718671069e4cf407880651c3638b46d78341013e0f5c1658daf198e19c433786590cc619940c880ef1a35027e99e8e1b1b5e0d041808e2701b2105c0d1925f0cc6388402f80ad0d821eec3748337010e027c28743379c3636bc02f83410602389c338866f0cc6064498983368603198c266847a83a702cc05b851882a700d404b8671069e02ac0d1933d01e2497c0328663052e06ac21280e30bd215940a981d306060744169c6650086010494292c712f625fc1f6897883a3038c33181d083a7386c6d78e531c4238ac06c805f06b602b436287ab0e720e8411083af03a637520a9c0e30ce20d3c99e830105a102ae99e800b0cca33a467583f719c1025e01a933d00ca002c30586190c2219b414785ef012e33c47288e1d1cb216b40a98e4f0b06395c1058569002e07548d28ddd0aba39342a68cac812f17bc01a828f267a0194005860b0c3218443368665012e33e47118e7b0606054c73385831cf2082c2b4801703aa46946f3855d1cba15345d140978bde025c01a828f00ca18643088663015603840a985830416005c0e8c23100ed054e07092be81574cf4685828f00ca002c30586190cda19946828ce9082e16b41818b9b03a21ef43ca80ab19ee176468185650416144c0ea8cf50ab633942a68ba48157105c00585d90ad2340a04bc035267a497c032800b06be025c6788e511c3a36d472a80e1082a13342f78e591a1616b444583391c9e1a0c3a387bd0d8602b406892371a45025e01a828f267a0194005809719f239d471183030bde39ec344922910c6390c0d9815305ba4c3a04bc0350bde0b4c070828f267a0194338866f0c3218441aa819101560e6c2c1809704150d56070830180ca48da0d5c42f07e101d60459196806b00d403a8d8d1b22086c6d0407580ea00d40d58e00859b0a542f4423b80c2074a11bc0c50a3108c621c850e83a7011403b41ab9c5e086c72b412f899e131c8cc407580ea00d46a381a3010219c430e86110cc619941a7812f017203140d58e0b1c6639ec6df805d068203642198e7503620bbc6be92e7059e2bec59083030baa388c39086a6835704bc06280b90ce200d41a780750cca06ac27c81b103a6091c1f38265046236ac6d882131b4d08c6126861d0c220bbc36884c7099e351c0d180810cb208dc1a080d925ce0fbc11d85a90b460c046628d6f059a08c2180c05d0d4d08ee70c82131be908de30e861105de1b4426786651bf6332471d92f704622c748cd8aff0cc60cac59d42318da2131c26786590cc6199418092e683a7187430882ef0ce20d3c6a3866503a608c46d58daf1b9a35a4167823a84631b4426384cf0346020432c86630cca0d0406c92e707de0d5402d80ad0d8e1e6439182310b5a16a42d18cc71bf20b3c57d8b210c7a4d8a118c1a31c3238b416788e683a71994118934126b106ae3388035069e01d40d581d31bf636c436f8e3b1c6e017411b412f8ce200d41a780751a8e198c0978e0b1c6636fc02e834101b210cc9758e748867002c67c80611b7e39ec0d180810ce219bc331866526f61a240568bd716e21b040a887bb131e1ba49428191038a036c29091b51ce504be01a8075025e10cc74081d2860316a42d18afb06022c8204fc51b01b6010404f81c483a719c401a834f00ea074c06b800b0cc6341467092d519fe0d0423dc68917ad074e338834f0cde198c0c883e7018202d40e9834108fe11ec02e88670d1238420e9c6710cde06440e98dcd1b8a4d7493492c688ff19643318665068211ec20b8237199e34c4077c171130a25d44c780ef131511ee7418d37099a05c44c241d38016341467081d319fd10ce338834f0cc637ec6d886df1c76017411b92eb1c6d0f9e04586710cda19949238246846f351c0d180810cc613343448bd7124e06fc0de8509015a4c1c3b9412f9d0206aa03ac035025e022c14a86650496075c00e80170c32184433182370166031c2f483e700ea0e921f3c02b003a002c30c861119d6468c2c442378cda19c404582950cca091c12581d704ee007400b8237247a0e9600592b319cd08de0058ceb01b64b42097c035025e382c719821b1cf104be33183e7018e03142f480b3017e00d4338861d0c3218441a781ab03620bbc11b812f06060e94020807580ea16221d2c00b0cca339c6758ce119ba))))) (q (q (q (ReplayFast.packedGroup 6 0x11ec3b488878f6247da433c42310c710fc065485d8a7216da42bc44709ad1f3e04284170d491f2e00a81f08f930134926433d86060cf23e3d059077641523e2c17701251f0e31681f68f8313cc0ca409d806e0ed41d0809d00e11ef60d680fb02c51d46049875103851eee0d382cf024d1ece026929a8f570f7c03d47a98bda19fa3d3c52f0a211e9627a867e8f43035c056436b86da0dac312479f86ce0e423cec11d0f3713d40c8479986460ada3cbc6c90ed213423cac5e508011e4e36a878d804e045a3c5c3490cfd1e2616492ac8f0b01c499a80948f07012494d477d89b613ba3bdc291056d1dd62f8867e8ee70324220476f802249323b6c04924991d8619185cb04e91d6e02983908ea34a54375474f89d2157a216c42d01411d1e21683388e8b0d8421691c28dfb4abc35986fd00e11d0e1c9802b03ed1d0621091c28e77037c0c4924c8e730d841c84737803a07c2399c30523311cc6025924c8e4f076c0fc472388420282390c041249909c621780ca84db09c433d826c8e3b46ec2a947138eca1342384c04b0e0f037c926470186c20e5237fc04901491bf6248810c8df3157c34f834486cf0d9c1b286248def010c8d846f58aba1a5429246f381e604aa1f5c0f307d51bc609c84c485db012c94d42e785ce185c17646af8e760e820a6c06502991a760d2869c80d701fc035444b8cb61aba1bfc44b06fd01ce31380728ddf020c9984683810a1a0a373c05f25751b8603f93368dbf196c8c746dd809e47321fcc06707f11b5602781f08da7196c90046d1801646aa038c05900e116e632e85b88b6f19742db45b38cba16ca2d8c65d0b61135632f84d489a3197c26845538c52154a0aac08102a908e6041823882af02040ab415b8102056a1d0c05f0741024e03f809287eb02141fa415981020562101c05d0405049e02d812687e702141f9409580fe025222dc62b08b511663158458847b020c11e46538c4e194a345c65b0d150c1e330830689af197c26b44d38cbe134a185c66106150c2633083088caf189c32b44578c56115a346c65b0d19155631485548a9f18a42a745518c521542367c06324d11b263d987a48d8f1ecc3b046c58f661e0a2adc7c30ab51b0e3e187068d831f0c373400f8f56003a35cc7ab0de51ace3d586ce8d4b1eec92e46a38f761d1234fc7330e611a66399871c8d2f1ccc38446958efa1dea349c77d0ed91a3e3be875a8d0f1df43a846858efa1d0a335c79f0f2519663cf878a8cab1e7c3a746078f3e1d022eec79f0f0913263e784c88bb71f3c3c645d58f9e1e222e9c7270f39168e3ba879a8ac71e643b945618f321bba2afc7cb0cd515763e4866a8ab71f0433544fd8f8e19aa277c7c50cd5133e3d4860689971e9c30344c98f42181a263c76f09dd003e351800e898b03b402d924a82a706640a9447f80ca4c3a23dc65f265911ce32d868e88e3198c389446f8116478a226c08b089911b603391a2814b021c052446b8c5a1572104c06504110ffe04683fe84230194108420d80ca0832105c0650415083e032820e8497022c12542438116090a122c08b0489091e04582468493022c12444338cc61a62214c6630d290c4633283108803198c34943fb8cc61a5a1fbc62f08d904c6031813080f7018403d40a3810e028a095c06302550fc6316855a87df18b42b143e78c5a157a1d6c62d0ac10eae3178472875318bc237439b8c5e11aa1afc62f08e101de0308076862f199418b43138cca0c4a187c665061d0d56044918682cb02240b241638112058a0b4c08902d10cee03383a88673019c1d5433787c600d2006c1a300190c0600592aa85e30da48dc42d380ca45ea168c00b1a090b2e0058cfe83ff002c67e41fb801633e20e8c00b19ed06f60058cea8357002c672418d801633720c5c00b19b105fe0058cde82d7002c67841678016340a0a9c08101d605bc0aa40f1863e09ba056c18d0cfa062a055c0ab02e205bc7b240ab9f2605d47f740a78a0a140c92a833c8143019c1d640738d0e195201ec7bb0db900d601a803d00e603ba04bc07f01a6095c01d8092807b00d400580ab006a002c050803d012e4cf40788671069e00d4039808503f6002c675929d19ba338402d81a70682029c66c80e90266054c0d78cff082a02b436086c50f761eac37486d3038e049c16484fb0da1054e00581fb19ba016c0428663248205b40e086ef0f321b1c0568411082a146467f40a7801633a46758cbf0ce21964331866d0cca05fc07a8cd304e6484c12892e9142606bc50d89ff0b4e16bc0538cfe815701cc67840a180e633e204bc03503f6187430882ef0ce200f41a782f080e7025c05580610ce219bc039923d0166028204bc0f5260a484a01ec097006a00f40058cf1015601948e9403d806a025c032803d261e009c909814b25b6054c00b80b300e5054e04b933d001633e467485ef0b5a341201ec09700ca00d401e80e1015601ca01ec2c9012e0a3c99e8065006a07ec005866319f2338466e8ce9010a067402d82830bde341420b85ad02a633fc344803d02ce2fac12685db0f2e1e6c3ce87ab0eea1c9c36986c90e0a02b411c81bd0012049a01ec5ad082e0a0c00581fb19ba016c670819d010a198c01e8937015a04cc0688cd902fe334a0a9c089035e0a8201ec6c70f321c8c36187bd0d3e0a0c00581fb19ba) (ReplayFast.packedGroup 6 0x87c87647ed8fda126c24f886a8fdb1fb424b87e49c3b3c9c09d8ec29c33385470c8ea900c6018470dc1331d8538660318e1500c23b9270ace15027204fc7e14e159fd204d481f4e118036004408e4e0b827242b2703c06300c23b3c77781331d69380634f87d69bf7084c78e4df98cfe13d41c84df59dc2086c7714df1843a089484e4ded86320d3a6f3c321069d378e06180bf0a220fea6eed00b1d4e08747fc4dd78fe20e7c3f24dd5843208548674dd180ce01942ef858a9b9b019c0328dc98a7a16226e2c06700c23c8c10a90d89b87030c05884409a5719dc69541a18342068c8ff4dbf849609146ddc2bd1ad30c6c1884ccd835a04aa2e9c0410ba51d2e02392328e07429c10c90a484c30774130844c8dcb03ac0ba815687eb1924214400983c20822001c3f50bb2168c3a540018606094400181550002002466640038dca1b8c38186bd0dde000c049415b899a056a666c27b19991c161b8862484070a0410145d381b601da152c0850b5a073c152823984721c142e985d8854b0a946b485d89b6b06040904db186e24b926d7c4fd0cd616c26d5c66b0ed5369e09582ee9b430c645b24d9d91b2256c0848ac680db018c0364d9780ca082c01180ca9b2b1ebc3c0854e9b23199418c867e9b13177c32384009adb18d43284cc98b863322391c72307c1350e02180789a6f0dec698c5390a9d340e32483fa99930de42cd854e962b18cc32848818cf619e40c887838f06063a430c53d07e1217e2c885370b86153c205885b8d0e1e1a42cc46b07e2014c58a440f8b8e024427e8655081d215626d84ff09a1214e1c1838b0059096e2e281e90546096a424c32f0689211e02680a4901b080487f47fb9a52095612a88610c4e211c4068d6d0ff6216c6b788490f5e156c426c65d10bd1fee12a886105ee2034043884b0ff621540488fb30b4210e4429484989b6216240cc627095a139c44544718c8e11c212ac25510811fe60f485548f37021c044879a8fd716fc6a146999992149a12ac2f710161fac40c82550ff221340a88087011221247bf42559a620bdc40587eb1032220441586270176021c0458023011213840a882bb0cc242247bf903504aa157c34c8309059e0824843488190060bdc046808b0ffe2204403487189da21c2440c23307da4442267c4cf10fb1a3c22b4851810e00840098089023a064a40cc84b105d1fae4058d3710a220643f586270cc221f440187dd09b6467c3d7855b0b82201a43ec6270cc220ac26d887d0ab61ebc8cf87e290fb13d419085bb24191fae40c87eb09c6136c43e47eb8a3619843f584a51a051fae3f585c11101340e313866123021ebc681855a90a3202c313866109ce362442887bf0eca21340a8847a9b1336244054d8b8a2210ca6c4c63909ce189c3308d031b0f156c3d7849923ed36162ad87af1b0318dc8fb4849812221226bec5cf085135ee7f48fd502e23d726bbc4ed09c221ca6b9c0870026022c01181f704e935c625a839a9a530c7c043808b056234a2425c321010e02244254d6f893246026b6c5c110bd35a62d192ee9acf3f8c0b88f549acb189c19986de9abf07a44184d5b8a72154269bc08d006921fe043808b011205440488d371efa093c7bd484b89e606423f5c6270fd6212c43f92fd233d35661f684d0904f1fdc3f18109104d355627487fe9a9f3ef47a781711f7d353632291f49a9713942774d4787da432a6a1c539046634f61f685b68f3b021c010801301121e740564d37810e022c0448f77210209448414d358026008c0f84d31817200840984d2b8f8609d2694c5cb04e51c662e08233061616cc33587189a4713f42ee854e9a3b19ac2d94d1b84ea3466009802303ed239e47385b29a2b202c681c5c110751ab668186ac9a0b18e468a4d039a063fac0ba8f8e8d5b341483b42d78d5a0b5a68ac2d723ee1ab635687b890a317044284d1189fe134a686c6ab08b1342e36487d292f725ec2774b0f961e115a682cfd702ee3e02681c16f02e23d7a67fc1751f2933f614981dd041533e69c0923b024d33de1478cee83c7078c0f2862499eb45e424c84fb19e31d9c3bb852699df07541054ceba4a60c8c9264ce9810a10543524ce7844a43fa672c63b0d19338614682448f9b1f343d64cdfa326194a66ec5390aa533663138cd3a5fa4602668cf67027a3d3a1f9c4cd07e533361288ccc999f013c08e4ccd81261afc9944ccb834203b40aa4cc98d2a1572663d1a91ec9331607480ed1ea13306029802c997f150c5ebc64b0c492eb60d680fb02612e7e2d98b7184560c3a5b6c5f90d152d9615e830e96c30ccc8c0918d23f12d5629b85508fab1a543ea4b4789e219fa5a1c4f10735048607a81628237048400a811a96771b143c84b218b9219fa58ec3230733172c33f438f871e00641cc4b1586c60e42587c68f0ab92c2e27f8b0389b6149a448c5bd11212bee3aa87810a9e180422b4a1b89fa19ac2db49ff8c3e11ac1f8805306ca0e424fec7770a49274627f84d4930b1a3c3db91f692f71d5c22c49758c6647da4b9c1bf0a5525c62a0853f005925be156933292db0c6c33f496590c610ca42bc4dd10ad218e2f385e510c5248e2f380ca91df4c5c1a248e98926222a473c66b09f9229697e86509147075c1224891810a020c42e488f8f621e42445d2fd23ed05f60dd817c9113)) (q (ReplayFast.packedGroup 6 0x86489185ef0b0e375a039c07303a20e622c5c45507210e6603280672142087485c41d180ce018c0e8819b033a418a0e8c3af018602c4220807300161cfc37685f10b1604fc06a803300ce01840e8806500c60e648278e0501d21bf43ef91048733162c09f806700c2074410a876f0fb613cc1cc47df8a620e623b7c067002200743e18de08be301cc005813f020e1dbc3e085f10fb51dbe039800b01aa00cc375929500ce01840e8867b0cee19f43b787c5049a393c06087371cf621ac10a90d08e6f004439b40c1818202c43c582b68edf019c0328f9f043a3eda39fc51b00e6002c09f80d5038617c605f816d0036019c005858b02ca39322c5c16d0edd0f1e00f801109e20e42039cdc300c2019c0318ec900163ba4099858b0a5e3cf4241806100ce14bc79e848d0fe6019c0308f3f00ca1fbc2ca83750fe20f1c2c38dd10e7e181c2e787f523161ed4039868c8b1701840338f3b093a1fca1d8c61f06bd0a963288e550791002e1d780c30162110400587df00ce01841528ee900c23b9c03083b31de10a9600587df00ce018415287ed1e450a966e2800b0762162c03380611ca614c47408eaf1e7e018403381d1033e0a94708867e854b0304033806100ae00742f885cb0bd638c478c82451e823ce413e8f11083a15ac1524e818fbe002c2c584811c79394e030801b002218bc08e8cd49c7b018c0308ec707663b42708ce531dc1371600587df00ce01940308f051e060ecc785400b80ce01947088e810782441c74083c11c22002c1d880671d5a370c2988ed3201e38f433f8dc51dc3006c00881169b8b004400e832303e23712769c5310016019c00d80111cd640a433f8e53022d3ab674083c11c22019c10c85f122493a0603387df1c220194881821d1d011fbe2ca859b0fe21fbc751c5c910c13a063ef8e1100ce4582708c3bb076a162c3ef8063090241a23efc3b10b160ebc031801f00221f7c1c884671c220eec2408fca9c2301841d7801f00220e44233806309023a7a0d4c06300c2067c0d48eba912f0a2403547e9846645f23efce8107620ebc6e18e110a62019c03081d1072a38dc33f80bf0162018c00d80111d5e3f147f6813919d63d8c44b87e91ca61f6c0b1809106361f7a747c31d02c90f1672a83c49d030ebc00f801107220ec42c5806700c6119c80784811f850ec674083af003e006c0088dc309e613c41c883b1023e3a3a1d8c01b0022047c033806107623abc1df901e87630ee41d88eac9d1f019c0308eb3204a0ed48104e87837614aa740cdc30b1639d627c8532877b0edc1de8f2e9ce33acc1db8eb691370eec1dc9030900b20148af83c322c120161df83c122d51e661da83bb077245922c5c58b1b86226c40287991d0e0ebc1da83b91ce23a041dd800b22ca38dc33f8065003a39d48738e8d842a4422738ce710a5a458a743c89b100a1e641dc83bb00ca3a0e8848219224d3a061ca8e5e8f33226c402806700ca1e64882821d22d539d613386d48f33201472788050786370c2c5889b1cea14b40338065220e086489280671cd6002c06080b1003600443ba83490f32045a73dc29b043221aa73ac06722d20f0c8b64e6d8f9a4bea402c89b00ce018c03088051e463b0c23c8f26900b370c2c5889b1cda019c032806300c2201473d83b71d923c14774813b1cea17bc2c38f410ad61fc273ac06100ce0194782821b1ce939ee402806700c23cfc031806108f23b4273ccf3f07623cda402c06700c23cec4028db59e660ecc7a4480580c239ec29683af19f60e6474d801f00220e4c7a48e7b0a5a3a0433d80611dda01947838cfb00ce3cec05f856d1cf2471418d83231b6a3b6c0b888051b9a192c1794e7980c239ec2968e810cf633ec06080b11d0639e415b8e749d070194030821b1e0d3a060308cfb00ce3cec1d7867f1e9238dc1d98f32873302c40088ceb0732494a73ac06700c239d273dc0c3017e49da73cc06700c239a48d683491ceb3c7478c83b71e3539ce09d819b038d0e5600f80110c5e18b41ca4e71803e004423483909cdb01840338f3d1e8e0edc7a6489b9b86162c0338061113614bc79e8f4d0766384479a4e698186018400f92e51ccf0cdc0fd4e65857a0c4244dcdc311360ed403380630a5e41ac72ed0b702721f8244dc58b1b86226c3f04e1188ce384244dc01b0022487c031852f20ce04e485847ed9e560ecc790458b8fda39742c5489780ce3f647f680ad1cca3d8a2c5c06100ce3abc81380c3017e40a41e190250a5e226c2ca858b112d1fb61d780c301621fb41dd83b9206240cc29784409ccb05c43ed47ed80c23ad41d78e650fda12fc7594e6580c2018c74f84790a5e3aca264c4c90f59397628d8dc29cb314e42de85509caf14f42354dfb9bf63c2a72ac6850f6d394e19082fa8f9f1f3c3584e518a6e153a6e1c3af1b85162e6e885168b0f162c30985869c9f019c03290f7043a451a3b7c0b10edd3936726907902ea3e42726c17702de3e0a71dc62d164138e6319868a9c6f007c00885c9072537463238dd09c670cac9034e318186007c9724e2f9c5e3a8c74481711d4138be7178e8f02ea3b4a717c17702de3a32716c5c907e11fe62e287f89c570c7c15883529c33018c0308e189c4f136c2254e2382663bc2710c5cd0cfd387e2228456813b0d5c04e486b80ce01940308f05218a) (q (ReplayFast.packedGroup 6 0x1ed432c8570a0fb14dc31a92dea0f3129456f4ee78a7617447735077893231b2837c69520d314042924fbf8c420c42587c62b161d216e0dd81b511ad154e92c89f2881b103442d85529c0f18d47df473780960292343c37d0b7e18ac2ae84ef1c0e1a1c362840d04a61cda382c36f0e09419e27e866b20c528c62de8a3086e300ac00c8370a0c714ec2e885b0a0b317042df89e2a08b17cc14780e5056d38c62768ab298af0c647324a3598ae17142e18a3498af293c2e38c56946317042df8a308e7f09141468e3086e30dc41b1873e936b411482c89a309ca26d282cc4e709da30ca822c4e909c613ac4d346f983761be281ac0df04e540862c78d6ca03f0c6c5b2501986360c3a807c5bf0b7a312a806c5bf0b7a26a272acafb1ca93fae1b191bf25c93c8679092e49faf185c66e4fbf8b1e194a019c37d0b8600ca785c5bf1e153ede33282bd197d3e7e2ce8ae899b7336c1fd4f958b7a156a7c9c14b09a93e46316896c9f1f197429c85bd1f0f46ec2a84daf8cba14e42de8dae92db19944b64f838a0a13427c0c63d0a0a112a3eac7d50a493df60dd88b8910f18cc4434f7b8c4e18a4575486f801621ba769c32f1da51c6e38d830a9eeb18dc6c34f4b804e00a412580c925c935e606280c71af127f63b389fc9e8300a400c811c9e7f333c90881929e6f4cec8fb485d8b7a217279ac2fb1bb13cbe31f832f0d193cb634787869e4736ac26b4f2186e20d8c1f84f1d83ca075c2354d799af2092a75dcebb0fa53c660d680fb02c93a2e32d8e8a963b18cc58e87909e231ebc32b4f0b8a76286a782c44710ae47c422b4f0380a607da777c347262e194a774c01903ed1f363e691f69dcf0e7c2b84ee18a7617442dc4ed391de4602765c1ef07593b1e80690190d12405275dc7b125f53ab636487909d37189c3158acc9d17156c3d792fa9d0315b41724a1b8cba286a73dc65b0ab639563d78b149043002c4104e538c664652727c7af0ca138f63148e069c6f06fc4564e31852a17ca70cc1dd0526092a708c3d50b0d381e32e85bd0a72286a6f8c65b0c66222a6ebd2fd0cad3746319863914e9373657585bd15e9368e330865d150d366e58a918114e936661798e449b1f128c2528aae9a57196c5b0c65d15ed129e25284a711bd000e20b8002800309fc000440f89da103a42fc63f16c11d4606887508067163c019480d8ce634aa381cdf10e0520162cb880c8f330de442f433d85060cf239bc5bd0e6d06963cc880482b706940ad4d378b7a34da4e8c4db13a11bbe14186ee8d07104c34146e7850a1b9a370c0310dc11b7e31386de9ae313c46b84ccd81f633326c6c32f0da533ae06f8cea99bb0c641884611810202146cd91d11b32020c6c7933d1b1a0cb46d186190c2233726e2c66502d200a491f8dc3818e36d69728034909b19844264d95835e0d5239dc0490e7535e601592e499ff10c414a80ca99bb15bc2c6883499b7185c18746ab8d56462258ec7b10ca524560ea820891670af4174486b8892135a3fac59303d217145aa47f3851e083a3f8c027002a07da3f7c1d504191fb631085888f8f037c0514203839e080a08fc04f023d1cbe26e872e8f8b453c8ac85ad22291cde1be8cdc8e5f13ac27489a487330e6467f907c8e433854793470d89e20fda372c6410c6e18f465d4485890a1374274890c890b245427088b2889b192c29e858281b7036c3904121835e04821cac54500590b96319921d0d1507460ee844c835324ec0f4895a82c713cc58e40c18b0e160c1728130816307541084073892a126c2508c7080af170c2a740338c6a14dc6ca86528017018c005805700e600cc1dc83bb20d900ce03180611d9a0edc768400b9b86015c0e8807300160ebc0b183b5077602c433d8032816302c4298806300c2063433f8e3720d102c603183951af100ce1dd852f00c600cc058819f20dd02c6031904280670eec0319043077600cc0588063002233ac7ba4033827e035433b80330a62146c0318061031a01940bb8751049a030439b81a90432087c82241a980ce018c3e3416380c6018402b818d00e6336c242876f0e5e3a2c031806100ae063466d8073090a1dbc2978ecf03523aec00580bf003600e40688ed107663b1c386824d06460c6c3e281630d6e3ae401e91a90dca1334765470d80c2015c03180651d7e1cdc10b8ebc890b0ebc71b8e3c80af015c1d784bf0fda01cc1dd83b5090a015c297870c8fdb015c1d784bf090a015c03980610a5e120479a83b31e991f7e26e844708ad12161d7805700e6002c08380c30162121409a84410a5e120470347db89ba111c2f8448580ae123403983af00ce019400f80110726375c3f98481090a161c6e685cf0c8e1fd43ecc68b231a47da3b7c5310cfd1cfe0f883ac8e5f02c40088cea8e1b12048b345f18eaa115a02bc00b00ae04d43f0439982ee05bc7c3405780ae11e4039405780e60e742f8806100163bb40328f0700e6015c1678f2c80af1f640cd806119f607fc07483af00ae1cbc38680d11d360e646da472f80ca0184783827d05123c6c2f78f4a8dfb0d1c29586950e5d17c6030800b02663bb20e8c00b020e38640e843c781de19fa0e8c3af018602c4220806100c60744761807308f23c9c240852f1e510e6671b80c3016200442208ceb078e19fa0e8c3af00e60eec033806521fe) (ReplayFast.packedGroup 6 0x323268ec4fd0a723472974c2010ae5420e6d585b084e3019c1384f05824a0522205c3ed08151d661f6837d0fbe3c143ac814b0cd6420c8e552e795d20df48534a35946228d27c7c6291f1d4b8e0c7819125c3012408e46559226195448552df852e002296ec3f100a607c2237c66508dd4b6e27c8488a16f197485b52d7a3ee463434652d58c6e2222967c0c70881089e1518226a59b03fc09652cb8c4e37c2963c55b20d31ddc8344b1d863a0c42261c4c316394b0e3b284d2a3fb0ddc25191fd0fbd4afe32f865d1889495622484fb23c148de0299217a42e0e42913c0270056114a6c3cacb14ce19746c351d989ca138c5594fbf8cb6197465e4b2186ee47623b4cb2118663a6c82c876915b22c8495f8ac290af37c456d476996421da45668abf15c63a6c223923715e91da65908e9b244e4b0c9308b211866495496392cb063a41641f684a510ae1da43b587670eae19ac3bb87df06ea38b429a86130b62173c20084f90a49215e2e4885702963efc1ba90a6a597129482c9261164230cc669929714c94b1e82c8ab307da15743499178a58b173c2005255a0b249845908c3315961294669929714e1489e5908e9b25864164619831d258a489c25292550c42429c1ba8e2ca4ab0c745908e9b20b2489c9308c330aba1a4c92a52279566489c56752c595962bdc2528df0a5872c846198ac520b24afe93088e8a57b0a5c10452bb83ae3382474c63711d14ae627c83faa52f0c7494b52b78b92395a959c61708513e4e27c8f92a55706fc1a34c33a14230ca954ccd314c94a9e97e918114cd195622383ed09460ddc32a8456a54b13e46c452a38b920fba8eed1dd23ed4a7694e85c70b7e28fa94ecc390b8228aa92ac31d224a4a7282cd05924aa27ba94eca4d10ae2b041f68af6a537111c8c85299802e00ac1c852979cca0574949cd0325230fd4946c5e50a2131961bb8c2a986730cc27284db186130ce61984df18c91f6e3ed8d10a43f17ec5874bd78c5a14f45eb4c0197de13946004d11a43e16fc2e08a2c949b111c6884a2f949a16fc2e08a2e949b313c2e38a4ca517165c2d08c0498d3197c32e8c68a50f18e431a8b3e98e731cc2568c0aa50b31cc258891e97672ecc5e6528385460d0a93dcaaf15c6128c5664bb3895a2eca93acb3d09522ca2900c0b924013c1626e8f049b1f48ec1874c7198e2363c24c8073123931c6638849324e931c6638849d180149e68e18586a4ef022418852758922306a939d0fb1e4e086489052718c6618e431a8b58a4df04ac1735241905e20b4920526b95ea2afc1f68ad8a4d3126456c5263a4b62b8c24d88dea4c3197c32e8ad6a4bf12fc1cd525d8a0213ec56d525b8932128446b52598c4e375a92ac5c71579493e27284db1569492e1888313011648ea923c08901160c4a920c31d247b48ec016815f0621465e18e8e6502be465a481c4a1093a240a8cbc31d1cca465c0ae812aa4770b0c162802c832702240438192a46b0c4c188808b0c2e48d27ebcfd707f548de27d919aa46b47a418982950851465e15e8649232e0bba919c0c90a2111be187846f0c49070e08686cd038548be3df8765232148a61b192e4a44f0fb442a4a5b94b616fc2e08a3894b7296c2e38c608d33197c3df876509f645e434c83ed179606fc48949fd89f627f48bc4b9f8a7617445cf5225a44a16fc2e08a36a44b29642e38c5ea13b08ac84e4b2189ea0c7431686651641488e28084990faa38e2910d14d227610147d8521f948e171c62250ed87da43b26d3c2bd1b4d48760a591909f7f3efc1f8520f8a0a38e2261c59525f63a2c3d6918b098642c2905c5890b0a10bc8e15201818a47a242ac4db10a9361e31c8d8690ab19743df876509fa19ac4e88855029618042db822b062547fe0ed81f09f0711247c151f5863a47d2853c65f214d47d6188830f02ba057c0e88da6a3e3140490551e3891a0ea28e9c4e509b631128e6c4e709b626f28dfc5cb12d946ee2e48f21883e3c828dcc4e509b631028dac28f0be546be8d784df09b631428d7cc8709ca311a8d5c4ff2161469632585450c49468e55b84df15a1467e2e583f0a32f0744187518f95be136c56a518795a6136c56e517b8c4e334c5a94bd197a2136c2728c48a0c7189c4454bd198a6137c6444bc197822f0c26f8bd09783136c2728bc0914b189c4524eef83763bba769d1930ca12c762ca8b1d20c5270e319863518b926a64d489af09ca27224d4c4ed09ce3142291c32f1352148c28e83451c021b4a4d4c32f23023b4c3d6851f23161b4a4c3c9c309ca139c4d4498393062f0c27689869307139427389829387312c27689c2a2db45b462984ed139545b627284e71361459e65184e518b1458e8b18ab722cb13b44ac516389ca139c4a95161957213b44ad515f80a6013c1af512582960c421b8c5c906e133962e89063246a3392883c4ff21d91aa63548652a2070af418b4cdf8b7a337c69850eda0c648d48584d378b8a156a43ec37b1a6e21f43c350d9a37634c2868c5c306fa2c3a865c6c50e59431626e84e9156942de2e0855ca163174431d868aa14f111c5874afb86fa2bea852c1e92329428626e84e909c630fa84ec14b0625422608488e0a10708ac42e46558eb2195420550818a021a2a2b8c39f0b2a12742b8488f911e16c22b8c57123ed17562ea87ac8ae3)))) (q (q (ReplayFast.packedGroup 6 0x17ac21443738cca04bc27984af0c5e0c7433f84b5232e21bc17a89650c2e0b0c42b824508e20fec214831315ea08443a3850b0bda022494f8373032a174c9018735216e3c9410f911e86e71884311811508ce0dcc91d4965895e04bc25a886f025e0c7493b8a310a5e259285bcad907da07a451b50a1a19243842d690da945714e42d847359df2430c10c90ce8b5f141439a44cf825e13cc18e8665214112be26784af057a45e456b865f14562b2a267c5af095e0af415c91790cba16f429c8629218a4aa41be90b713ce276c2238639099d42de34393049f27049482e45af895e0af48bc8ac31b3616f432e8629254d12be2578acb0b5e1d6626e84e9188916be51a8ad725ce2af2257c31d1f2612bc4f3875913c512be2578f930b7a1974314831d216e13743ac85af158142de8bc84af15b618cc6c34f93895e45e456185bd0c522b3c55984df1be127e626f888a895f45e463489f9095e2b5c32f8a2b89ba27bc31485c5261512be634831d0c5219742de84af09ba1d6495444af93ce12bc53449f9959631a48bc8a2b13f228ea634c64923e928ae5618d9b22f228fc18e8ac318d23e4a4fcc31d145627e41f691810f5e1d9c3c7885d0456472c224921c9f2718a466990b709de13f459986930f6219ac1f6902110ba2cfc1158d891f26472a8c9c64b0b0931f632d865d18f945ee19783428e6b112439a48a986fa22a28bccb6d260e2b32850c775069d3e7e2388aee9eeb137c2d74d9b89be2aca650c31d02ba480261dd2c30f7d1a36700868c96db2db426e84df18752db663584e9188d28c618e815d062122a61bd8bfa90af179c21447a38a1610ca3b4c86308011a6627a83f68b5f141442b44a79b564642097c12f0ed2129c56e45a989fe149a253c769025e2ba465087690d3228c415e86170572129c09791930932189c56988a90c6614048fb84490cba1ebc3d687670f1e1e8c8c591790b5e16a45b646998d3232860978769237131b627193109153197452985c122f51a6634c84a7025e1da418e88a90b82294c52185010c66126463648a9894e19743af4699a52e1a623afc6271ee91a66253812f0ed227ac24c91b92625129e3b48aeb025f129c570812f0d32188c27a88a9091a0fdc08a839b0ebe129c16188d7248212cc1c08aa691531a64253875f057a0ae4535863915a214e432e862923ee1ebc453c4490f451d7e2538ae2825f04bc2538699057a27a453584af8c722942253c699058a0b0c311875f094e13d4650848d07ee0e6c08a84991152229c49a802d095e0e046164ca18ebe1a644f785c515ea0af4538862924c22b5c26d8cd2894f1d7c09784a7094a2b2a253c6990ebe2b2c271812f094e0af44f785c50ed23e7c55e90a11b35323e075872498ef2ac46648ac08ebf1d7c34c82bd191e493c63b4c8f93ce12646504c778ebe1a6415e8c8f24c631da917c5b11b5613523afc6290d320ae415e865d0a721d7a8c9c31d246a464c1fd475f94e6191456c84fb08921e8c3af91e111bd476626f8c4ea24b197426f922e872b150c1ca48578892157434988569113141444446998d32496c89246998d322b84892869913d218dc6c351258d322b8a3b1c63d024a36343b18488a14b18142694c6d889222248fb469998da126434c509d888e22263d7876710af4494269469998da18dc34c885711123372528c5390b7a29426adc75520d122260a588888d33498c42b84db0cbe31b4314831d0d3227bc2e2855d0d26136c32f8cd314e211ec0a58e648f9b18cc3e6469990ae31b46ad91970b7a18a484e85bd09b618a434c509d89b637c26adc85718ee31b265bc14b14b132864ed84fb089246043d6875d23c222fa63bc5bd09b6197c31484fb0892466c9544887956a332455247d388e6221c3e9485798da18a463b868113ce49a42e2924f10ad31de63b929715b5323e934930498ef31b44f39269249e4c12636cad90c522bd427d8c3d8892466c55f4b518b7a356a52cc49925a929462ce90a490ab139461e412f94b21da42538fbf196e328463b862b196629442e084e3063a323c42a909d0b5204ba52ccae311d218a42538fbf063a2d4452e8a5925ea29225a8caf5159a138c8ec8ad8949f1b0c39548e98b8a16f452c46d389c613fc52692f30da5129e98784a7149e1da46368a4b193e170432e862711d213a46254a4fa61e129c3b48ac709c62d44527865d0c4e28d44744b51a61e1da42538ac7191a4c6498e929716a14c7625284e30c4e28d46695319991a138c31385c111d14c4e313865d0b82334c536531189ca30d2987c4a70ed22baa982c5c50c5249846698a688d471a8c35b50a195f61eba6c3c5bd03d216746ad44a7894e2b14571862915c219742de90a111d1129e3b48a351b0e4c14253530b99a629c2982c63724c212942719304a60f27c456c8af523b31a1c55f44a79b0e138c2538af5088a1974587837d157d361e5668a3f252e47646c35193885205749464a3f8b8a16f451f4d878c52361a6adc6512326356a982c62911154be63ae87aca5ef47941a747138e261dfa343c65d0d0d2db65b685b2a5eb14e442a812f89b61efc3b2863d08f604bc0a582b906211a1e1f6868699e3136c24d8cf122f1427627f862b0ab642743e88b6ca13b136c3df87650bb6293484e85b2a5db14e42d950d98cba4362646c65f0cba) (q (ReplayFast.packedGroup 6 0x1e2308c0b3259d145630884f309ea172428a92371d461dee92086a1a52e17ca28ac5150c2237e42e48e5709e613d499492972481002e2608063001631c43f24655818a1a82308c6110f9613d428a82d11bf2195405991828cab13d43e582b7018a460a308c4f50a2a0b442798df90b92395c99492970ef51456279812e865b172423540b7816e0ada168cdf90b920c8416884f324ce249a168c321067e37e42e4862d0caa13d46c8867f1cd209341588eed04e607bc0f68035267a092c1968f4b00f20f8c8e88d79083e49f413c82d1242206f40b583010a2a106c30892b5001a1a9a734c5c909ea249e31683210cfe18646c88e69124e0eb232ac3211bf2172431690410caa364433f8927056209cc01a8d791e963cfa60ec1d70491249e1908191032a322436a491f8c42076496e46558642499c63886548ee702d43b94655a0821f2c66790410f964b6c26c8df9015a484405981ad047616ac2608ecd11be4c8c52d8c1d126e247c32a89268f97009c3e552db8642499c09747e59d9a1f9273dc05307e139a67348191032a022464480f500a200d41b1802c9723124c9454b799cf62de42548b909cf7129496d4b9b8c4e39ea5cccb9b0ba22e62992c3ff0a7e0d8c1d650419bf2410499485c91cae4a5c23583ef248214fc8eb82af07224c942f453298b9211ac1f785f30a7e475c072844107224c96063805121914c8e74d911ea08317246fc83211dda04ba766cecd1fe23acc09c8fc6800f001c3524eed856209da766ceed1d9a04fc8204eed826604d4776531f85ee38aa98ec3910a7e11aa88fd0591be13d0e95489f09bab1d5488f8dd49b8716ac01a4c898056009c6e19210983b3074644892f00de3d0a1b7c36f25c9497e27a925ea60f45fc92f52758c3619fa643c5050a02321a592d275095a2c92979c6650b9218b418e8c11025d494e929804b07dd323e1418c8ea1330cac9894df9a5e637e42e49307009607c42a083f09d070e7c84c4c8f8606323a42ac85515c92ebe7418f4896bb2ebc1938b5ca6330cac1a25313a50627c2982c627099e170474552f38b9218b4191930525e630441ff8034a5e702646fc85c925e60fba988c3b31e754c3e17d9152a60f37e49515155a25e4544344915498d711242228c6aa60b172429f8df907e12c965928b29094a2cba97ac59714494bce134924085af18cc16b8974a3fb192c936862481f303e48fe4afd86562bf25bec5a10b2e2df2973c5ad0005375656787df15b51cd66ea87349207126448152db895a2dd296bc0ff0c494aa6544823315e9295e2d08a568d530cac3544df99bf24aa296ac50110bd295e2cc8a56a587189c938888aa4db0afc9364ebb80ca3aea954c04d24a548b68488341222648b489752a797a2418a94bc0b5016e17a28cbc50113d137568cb8dd49bf346a46fc526d858200b2931c423088137e66fc826901320c8c2e4862d24c64902934c2970415498e01a8c10a483110421285f2a46b18cc96b521da232456c181909aa407145c06285e88fb318cc3ec52018bf6115a8fecb6f06662c7a6fcc04d1bf147ee17d91f5a1f6437410a8f268a4b13942924c899952314c1f68c88a39749b45c5485589c621528cbc21f04263c026fcc3230b9218b423586190a7e37e28c1d211199e02b28bcc4490a0a47ea78bcf2b2246086487f4cbb89ea45fc016811307ed31fe63f8c2f0b3232ea63fd28b18fe1f7c2cb8c9498ff1a3c3db8ae523062ac2639cc7f1e2e31ca88fcac1159e0ddc5584bb58c460ba2580c4a516012ece5d98bbd179e128c5ed4bb3976612a42528bb498ff30bc63f84a319553c5e25484a518390d068979121068242aa490c5010a0a24826ead0eb1baa3c5a5b1c05102392c365b18333162503e6197832b161903de07b80f90c49438616082e8a1b731dc875821d1e2d432690880aca16f19343124fbf873e45127baca95151a2a4c5478a9109fe47f2652c20119493aee03182e6992f18dc3294c77843608947804c69865e1b4a608c4f30cfd12be75d8e38830b0c8c0ae818501960a4413943978022007c0308067072e0f82245c4af092a122a50fc49d1559229e24e8ab0910f127425088c090df124c24e8a1e899f124c24e8c06895f247424f8c08891712444844373895e18bc267848b06e60ae451a886f087204ba437c63724c218a48fb89f90f5e14e43c088a7110d1d8e5fc84df1821122e2578a3506e6122c3b192610c5204bc18e84b518d221bc2cd86570f5e1e0429c8c77199218cc6c389e298d32ac45528f751541122e18e9277146231a424582f50b3a454a245c12f096a16742454c3d8a723322245c4f30c6e19443d6875d0f5e1e0441092610c5227e429c8cdf0916221c1ba81071116137c1af88d114ca110c30a812525b61da24fcd26115ae27e455e448b8c6e19443db86db0f5a1d743d787810c5214e466f888b110e137c4688a6515421124092848b076a051a474cac109be2b6a437cd2b157a2b5c7ba8af68ec704bc2798533194210dc28c43738ec60af418e837311d218a44378ad915f2141461e8ad88ec70dcc54e8a7311be2b6457c850508921d8a4b2c2fb05cd21be7df8c97197a3dd462f4373895e18bc09784f3063a199433f837312ca185c43749658cca04bc279862f063a19fc1878c6903a221bc30a839b05ea1dd490a927290df) (ReplayFast.packedGroup 6 0x173c2cb857680cf030c324881500ce0194031884308fa413c09287e088fb20b441e80c31086192440a84990c6247dc3d6870f1cba181423e82d89cbb18c441e882d0932030c324881523ee1eb43ae91e10fc1210e32488150c8e080441940c3905a030c05f806700c6018428b88430a023a048358e5d1e793a0641688430a0220f424c8e81105a210c280806500c6030c05f851720a2018478487e10272428a740c06700ca3a0441985870b9e1f62740c56f1d01070606a81c11f234ac40384f7589ea1a6a7a3c3871c59388e09a8e229a1b343432842d585760c9c16a4f338b960ac42f94f1d8f5e1d5470f4f178b9a0ec61d883ac9d771724746c38710c139d62bf926899eb136c67a433d83460cf2515c5bd1455386e2de92ec9bf3198c71d4d318b7a34c21e3c5cd078d222e32d888a9913199464441a18332068234ec0810d39375684c812e9a6f18a469b4ce589be13ba08cc05123ae046263fd1d716c531ce224815109a52c862748b2091df23bc32949238bca248a632c50b0f29300618c834c976706ec2738526855709dc13a82ab04952e66026805101592df6044808703212de60d28f3326223d2250bd17322d20eec7a34a0fa49e468a4e1c53f070a0fc2000c0d300011f6e195844a8faf4c741f747c189ba429a3bdc13f02663b02366c6210c260baa2bec57d0c491aa619087c08beb1ebc3ed929c85a3300427184e917e508de325858883db16fc0c2c4e50ebd002e0c2823706460b446fc85c90c5a1aa42fa81ef05f6002c608807901dd002e41082371bf20c8c0c286a90bea07b4005879d03de13d498346a985a21aa436682fb1d751b3611b832300161e742e48df909ea0e141e3838d005a044c0ca46a985a2002c17987e501de13d431685c9233a08da1e3c54103da11aa0c2c00b09ea285a0c1ce19003e1612012cf1d0495007e2f1824a801708dc2e4800b1cae07b40f7853d1d460c8c1688df90c5a27fc17d807901de19fc191807905f603bc60891d716c60e441b08183064603bc60884c1003e00947db818504e608fc1048c7124e5061619182b304ba4bfc2c485870c2e17840c2831080170b4417d8237064637e42e4862d00161aa450781ef00f20f1a354ca1700170b4417d8237064637e42e484d909e61304005877b03de07b403c86cd053633dc5be927b0fae18cc7ba8b910d522de20c1c1830d9a0acc220477b8646283a0c1c0c72191002e11b89c303de01e40f6877b06461e7427985c907e2188429f8311247a060c00549c3a5461dee11b84f309820b4417d8df90b92270c0f780790ef633dc6388b7da1f63c9c10e91529387475c5b184f309820bec191827504ee33f4159807b16fa270c93d91f4938733f48eb89c301592df62608c7323f5270e27984c102ba49bc8fa8b7d13862eca5aecb5d17d92df686b90f3042a3c7a592c0c7143f4a7c01a4a0f8b92283a50bc2370b923e42507c34313f3150419649c3865e2c923ebcc731baa1ebc8fb8657138618d463f8c6525151b361398773049517d62e4827504ee0eb41568541049514568738e8d1e910d0e13a8277055a092a11bc2371d460d0c1c285c91cae014c29e86cd091a145416881f103aa17d490586150c961c341798d430a6610dc28c865511d117d60978d2b1206489454e91af15f22b8c56c85f515110d0e49382378c5a17241688ce5046e426491289f915f108de36688a70c5a172416885150d9a12346729099141e285c50f8b7d086e14cc19584f9240e1f5c34f8343053617cc11b85e894af08cc12c4a1f8c4e14cc27c8e6d095e0cac8e591971d16137c5cc4a1794ae285c1958e751cd9283e50790cd143d2ee62cb8bb8943f189c54c8a93143e130c5464e15895612a44674d9ba18a366c5614ce58d9a339457c8df189322b92672c12f05a2434c48186cc8e5338547728e1b1d511b3616886cd1d46172472b9237070a014c0f881d50e5210dc93c85ef242a0bec474d0db1e2d1b3631685c90e5242643668a5b111623a457c43c980de0f22474c627156223a42d08dd68d9b0b44394862d0b924264366922513f32a74544832b15b22bc455f8af507da3392366c2d10e5218b42e4909913f225d43dc869f221a3ea431391971be229ec26f8a7e821b1b34086510d8c4e43346f88a9309be2a3a4fcc6330c4e283c4fc8a178c4e282c5028a03141244345004a0f8c4e283c50b8a1314322844886c5bf098527e6195923520b2154c4fc50998cca0c746084d85835e02b25cac24f06851ca63948af914b6189c6958bd11b09222e3308a8a8e530b44097865b1116489454e8ad9235e2a2457185f58656426427f872b0e52156c8c585f523f1222e097865b12ea18cc3dc869f221a44ec7d48627232e222c89f8b9509be2e128cbc5c70b822e2a89fc4db09ca2e0a89dc9750f5a462c4ee832b232e481a886c9750f5e189c32d8bc113be43342ad50d3953a2b8c544832b26261ca48c58472a19b171c5474fa986564a0a7d1d12922761a2489f4a5794ae4bd27cccf99221a3ea412990d29f333e6412782571f453e667cc82512199460e1958308a23f011403c42b7815e02ec15b4859a5ca14fc42c435b86b616b42b78002a08316845584f4b851a091a79fc67f261206421b8c37125c902de06480b69cd3189c88f4d79851a090a493c5c91d4648dc72b47e5808e))) (q (ReplayFast.packedGroup 6 0x62c0cc819f06a233347ef418b81a2485402d808f0d52003c0bf84f1006205ec29984b5115e4c8419f81c700b2062c03f851b0c5e071437586e9252a02540498261199a46a44ca8331202a40b446083e520120a743524331849a140c28286a5134209e46818fd712ce25dc123822f06623ffa130c18b1f923f14394841911821a9414e8fc082f70cfc0e3852f0d5a05ec7e38fbd028a06640e041c7833604e40e0417f82fe14bc3568eb311363a7c09d8eaf079e22ba0bfc4f10a663ad425a93211d5e120474f8ccd1d4246a466b8994801f485404786a900b6003c666817b091a14bc0bf81c707263a7a0e3c1c702fd08b609c8fca838f0eec66683af264209847e5417f999a0ebc99083751d5e3f1481381391176168424183c4801f0ebc99080d1242a023c354805b00fe0cfc278851b038e06640e286ed0dd61ba492492950ee205fc7578031012a024c2e3800f0a66409c24691a920461054203400f849a01640cc84f10a5e108c35683f7204a3f141b78145199603b481188b505fa0fa41f2800f0d4a072c1168279048640020bfc33f01a2016c28d9215038e06640e286eb24920e740bf489b9d6611e474f417f82fe03b40ab91a9182a14bc44d8e7082ff05fc74f439d80be0cfc068805b0a3648540e38199038a1bac92486e9075e4c8404786a900fe1ab48d48e73182a055c0ac839d01ce1a9409683351a06270260acc1507763ad466bc4cd1d61305681984cd205d1ab6278852f03620fdc228812a880f133420389bf259614220e3c3af2642071a1a8c19f03363f22130d033090240a20bfc3bb1f9505ee278817e824f335c76d81392075016e0bd921509e2016c1a68319024e119c299816d0242119c1d781712642353c847412782f60ebc0bb8171242a4c8409381c79d423f641dd8fe082ff14cc6ca83f6824f05ec02d834d063205b40938169075e3052093c16d02f60ebc02d8351069a0c7c18c8f4b01a24854666932102e205dc7ea807f067e146c91f8169018a065c01380e7038e1ba473987cb256e082c093805f073a1a9414382831fed049e7e29051024d016e90a816d02e205fc278862f118213c402d85330c5e146c90a817b08ce0ebc9908261199a05dc19f8e730d5a3abc814822520091ab6068807f1d563a7c75a8ea7083209fc3564eab80be0674068807f077640cc7e5900b083204e413f922a9ce73aac80d83bb20391ab602f819d0d4a1ba40e381390727120475a426182da05c40bf817701a2023c7ef8ea123521ab47ed806f00b2067c19f81c70dd233a413f828705063f4c7e78fd104c21e2a02dc17b075e05dc0b8816d242a13c4297805b07ee4c846ca8fd91d420ee47ee405b8c5e13c490a816d02e205fc460834f063204840b6862f09e205ec90a817102fe23041a78051063e19ec297833f0a360e4c08b87cb08d6016c29e851280b703cc02d439380a20ebc1c98029022d353e6a783b9076e3b7a6a7cedb0776426a02dcd4f00b604e409d8eda80b7034403f8d4f00b6066c0e385611ce611e41ce9097211a09fc1944e739dae421410f908a9a9f3ae481d83b9207123061a4877482ff37140bf417b82f619ec1a7817b0cf619b4278862f0ee920b61e7932082f713c40bd84670a6601440b8816d01a2485419f851b0c5e36440908f9111820f3c81b882d1a9e39cc37692af1a8211e476b503782da473a6a7c33f1f2205c40b680d11d72350435a8561038e06746a74f9182e205b408b80f319ae20b2460c4f1242a05c40bd84670a6605b43178d91024205fc8e288c09a9f473c81b4d41806201c266bc14502763ae2416c0d11db640ec018819b02723e440e3417b82ee4854278862f0316353c38684b5105a353c38684b5091a48546a0817b0b9623020bdc5bb02ee05ec0b88cd72145230647e80911181353e068921502ee05c40b6808f067e13c428d845d08a214cc6ca8ea11fba00c40a280710d6a158473981c71a9e065c0954d418b9628a40488bfa9a7702444634c15802a305266bccd71a8204e46668d3aa14718dc831506b85760c227eac729199a3f52416d1c513c20244550477b905a1dec75341f980a600b41c281f8821b03a40864c1580520e4a086c19b026605dc01c810d038d049e0cd8c15024d417e1fa8254a0a343dc167912a8f57038c3d5504f808a07dc8cf81f0916f271445b81bf1311412e46b850111c10a4e0ee829304113ea648a8045016a46c263ac04302392f76956812d0166005403b492f993a31d42528cae884f109c1b480a091f724bc5ee88fb036e263a497cfa9139606d44974fa9837e06ec45e40f18b9603c278ec297041d2c0e27d8b029e130a5c05841f980a607e2740c0532416397610281f08fa712643e94d0b9a1647e2283c50706510f161e286509c1713842ad4de3863e499a6ebc62709da375a68ec6291a39210e2498f1d12e9018e031924b01f600b241ec56f0ad6451a419c23f025d1d161e7874481d703ac0cc81568f0b0efc2028784905b04fc09c8fc0818704e482540678186019c6f148158b96471a3f0ce012631180e8a991430ada43ea2bbc4e50ab511f682f8e0b1e51019e4168067018620f427c84990c6247dc3da87ad0cb21c3c23e88430c92205432388330c620b6430184330b9e165c2b9447d8c62191c4198649102a13e42408201093247dc3da86590866) (q (ReplayFast.packedGroup 6 0xebc316862f071e398a72ac2b105f639541e08e489cab0ac46ee8ced85f633b2700c2f31c9137d60158019101937761d788708e0301343804db98c5a18bc1c746fd89ce1bf26bbcd7721be43fc10a8f2a9aef35dc10e82171df135de86182231e01016e02d8d771d2e086c7494d77843a08947cd405b9f56016c74e47038e0637d47784d55a112258a582c5c70ab52bf648f81f28d770cac1978b048d6f377435b8eb704323ff235bce5504363a921e2c3c50d76380435b83c50d76380477b46bd865e2bf235dc3c50442088c10b8efe8d6f086c7794561954e139455044c58b8628720aac0ed02720354018817102aa024c12693772629055607686bb0d6e1af4932803d0ac213149af81549107038403e487181c201ea415c05101e60472411c5bf22491d1629e85df1b12191c3a2858288b30f3c1f84399888a124c22c408d87320234045882b1b721e74405831d0642207441d823310460fb417d91108fef46048f7917c873300840098117015720ac3fb882310760fb4055417f873205fa401cd771006137c3ff4801900213ac43848019aaa2002055c08d010e0224055888320f605dc7c24883811a021c04480ab1fb521d62798cca90e7220c43a84db10e5220e26f84e511051d86043808b0ec1363625a870c831b06346c644d187da16fc84184d08e8b1d147514d1d8466347272ac21d044a3fe26d7c6291b5d393630b86210b051be627386f89c3b0c7c18c82549acf359c7e641759f1241c40ba8fe29c03087411282232181134e22484d29bf70af493b4db986461e7218ac08b01120af418a4da982ea3e2a674c5ef0899054e7268152912b33a444a8e91049e3a5a44ac25104a63bda43fc0bd10f702e428848658b9217ca409c5cb063609ca3f6c6170fd92026432889510f6204c43f88089af3022c044910288970ccc2254d59811602246a7c319062533a674a8ef504ae3c3266bc65d0b7e13b42ad4ccb8cc619fa4bec4e509da25f260ad1d323b232125f3c5cd071a3b2a5dac27501ba49325b5d1cd138e1384642468d86561a3498c4b1b89ce156a48dc37d1a6123be2668ad891832b740f489e8913718bc5624849a5fa381a413c15115491e9629b8d228ee316f486c47438c7223ba1adcdb91b9636b46d4835b1b791c06316862f0e011c4e63784b11235064e08386750cee18bc0c988268ddb178c2f946eb8c960bba2dac6e907da16d43008f228dd316fc1f684df245d190e32192e88da33c743f985f288df43fc83082cf22650c361868d9508dd1ace04c82768d5b19848d046a58c5e0c8c3d2450383d23962241c1e72329101e2e6846a87d30ddc27485c30b3639521f2c1af06210f161e28dfb1df90f161e28219042a43521e2d0c7043e43c21dcc9ed150a08cc577439d8056008c00e8017063a363a1c9c4ff1c710dbe31b84fb23bd070e074819b03850d8e6da836300690d463198cde86731374223853906fa015c1f687128663387c22291ea860f0ccc15d8306824311246ac410f8662043c090433589ea0d7a198c17702410b860bb816f1ef10b56895856d21e50a7630a8bb4852b2f9c5b583331635098614a824a845f190c10082d48393108419c41c7838a437c891821321fd07160e28221042e43aa0e2d0cf0436430a0ccc37900ad0636700884882a7054c7b14127824e3d5a0c5c01900ed05fe7b38fdd02e23fc20a9cfed02e23f62093cfcf02e23f92090cf8d02de3dfa087c17520e904360f48aea818729b40f489da812f01148ff405b84323e82007d215001e119c086810f09e2016c6bf862f06420444460834e80b748540078467021a043c6bf84f100b60cfc28d862f012e09348e285cd02421b74061412181a200ec04986bd0ac207140ce819b1d8a051483241119c3a051409c905c812f025c02d843912a1025e90a800f08ce043408784f10a66016c28d862f075e04449908096822335fc02880d1067e1dd44608319022e048401380e7024e06640e286eb249205540378d791e1e0c0c78f409782a60ebc29980d1067e146c0c581110186025c35e8561038a066c8f940c382fe0514061418b80a2034419f8d910242045c0938199038a1bac94a80970315054e0a9813902763c6a0c5c06f0f9605fe77d813b1d7905ee107820b05be0782087c05b021e22b20a9d0571d820ee482a411180a215643a1410f89e2003c23385330226023c075862f064206bc909877523da3cfa086c4f1001e119c9ab853281d70c840c8400fa42a13c40078111028203ac29986ad1d9903ae29784b5001e0444068921500b6115428d833f021a05ec03f84f10c5e4c840758ecf031a3b24394819f00be10640e286e90d4a3b1413f88c10ef503ae25a932108ba003c068921500b600e428d833f02f601fc31791a9021e06640e286eb0dd2492494a80eb02a60254049818b038e017c352817f1e4a133479441c79e7a133479c418b87ca3d1420c8f3882ff093417e86d104f208bc0bf8f15099a3c4a0bfc243004e078c170812c821f034490a8ccd001e05ec01c808f0d52016c19f851b08aa3b7476b8ed9033e017c0e286ed0dd21acc674810f199a039c0968d0318ae3b544a6833512c50446068805b001e00e422a851b067e04420bdc4550a360cfc068800f0072016c09f811183921bb43598110801f485404786a900b6003c0bf803102f6) (ReplayFast.packedGroup 6 0x108c7b4841f1eca133405486e30ac6055c28481b91ea5001e7b6800701f63d440408279034609f47ab805d039e4bbc91c823d0ad63daa11ec27d1eae03f407d8027000a1b9c7ac87890405073e20d8417122d001e00280070c964ab2003cf6d01f63d440d1827d1eae017407f80fd04f200a400a80271a12341c312853d0dce3d6418b81cf0606001c377823d049a16b47b281f51eaa46dc0f48f6908021a245d34007810209e494793470836105c0038f628dcf092c6b4824484fb1b9c13e45818af6160431246f1800a4ab213ec027041109e613c8b091ed909e613c802704fa092c7ac82831ebd09f60108279003609f40148015004e3424683923b0de2082c2bec5790af91bc601480210036005491d827d02060a266b481d1062d09f67ab801b05123db4002842504f91b660958f4e8d6b225c7ad46b1885e0014148808d01c10b3e071807a817f08747b54005800a3d6c1678e8910e20b3c74483df07ae3d9c7b18475017d00167b580050aff086c7ab42cf859e3daa229c0d51ea5104e0f1824a859f00140a6c21d1ead01c67a782cf1ebd001e8e88f64800b00147a780b3018a001c74491b1002e1b9c1044007800a3d3c0628f5d00e20b7448a4005829a3a240038004829b02cc22940059ed63a2406282231eaa3d7448a82dd1e9e00147a940bf9ed206c423c8f4e80e33d541118f6a800f04e47a940059d1203540cb80c5000e3db405f82231eaa245467b857f059215947b183bb09023da40d78f51198a1bc467c86d923823d8439e86b500e200141d08413198d02fe05f8e88800f3a2400380bf844a3d6a003ce8901aa05347a881af1ed210745848197018a02fc05c80591a12341c1118f551eba075448a848119ee0b2416f82db1ec615ec31281030f9e3d849c08cf9000e1ac22bfc0c50afe33ba0a6cb091d122c347b1841b160e0532586ce89161a2c1e0ea8b06961b03b45848e89029a105c7b28b0706d2065c06380c51d1224541648cf91ec20f3c8e1414d81da02040cb80c502992c261458f5e960f088c7aa4b01886a330a229c7ab1ece01ec1eb84791ec50d9e03282e30c4a0d9c07f917f08a5062e1eb818b234d06760ce8f5e947303f496b49179eca109c7b1478589021e1244dc0e31d12225e1128f6a81c3018407080ca8503020c141928084fb09f41408f5b1c4a3d623e7c36719811e567ae82dd1e9d1e160988f4e8e033d541108f5a8dcf0b747ae4239850a08e2370c21b1ed51aee06c8f52842f3dac10b835d1ea91abe21187948adf12cc2568916876f17142e18a38821f043c6bd4295852a2eac1938b58872f2d4c5f08327174d0d6e1ad8b1906662da21adc32f06562c1a178c295065e0cac58442b3a1563b9409e903e81f303e45ae427584ea0cac35d832f160109d658684a5162e0ccc5b34251830219fa0eec1dd04a6093c7b941dd9ede0944824409f917e24ec08489e480d73e64916401d885e39d42bf802b0141000e00182b119da0acc15887ab05f601ec722801188721c02001cd51055a0ac400180d5019e369498d8d0e800701643068609055a0ac42f783b7013e000c6d28db71b964c6c12e80371a1e37d46d682850022370400e83d507fe160c6de8cf7080a0d6a008c5ef1b960a146878db7076e1234008801d87fe36f420285ad17f100462f78dcb0c5a18bc126843507fe0e5c68d8dbd032e105c202806a8007027c1db85ef1136183430482ad0562172c12680110aca16142c180650842346c238800307460f5400e8ddf1cbe4c6c0ea87c3028a349402786e102ee355a00ec19700b200dc00e825f04d2374c6f98de9050a47440a28de50f9e01c200ec01d03aa1f0c02783ff05f633cc7228e3f1a3e04fc01b81770f09007605c806500d219dc317824d1bd209d4689814503ba1b84016816d02360152001c4210c5a183c33b91c305e200ac00c81f71be6377c6f2800304be092c68983e5080a37ac6ed868917f9000e6f9862d0c5e374c14291d11bca0d642d68c21180e0df40014011876e17bc02c862d055a00440328cf7041633f46f78df30056072c6e9801d067637842b48d16803b17bc6f982850106093421a83ff1a3637940cb85ad082e490a008c09f076e17bc15682b11b9e4c6c12e8df50ade225c00e80110f8515be19d8d331cc638047428e131c5239ac164835708361b9c2b786ae9a6718b46dc8d179852167460f48978bde0edc04f8dcf04ba0ac4156931b1bea0164126843525ca346c0cb8d171cc63a146998e771c2600dc2028417112d345e68b821d1c2d345e6a0821d1c06345c6fb8e09050a0d6420292e69a8301646dc856b07aa383468b8df71c1205146a082850f9d027e2f7862d0c1a182431782ad071e0f3c2c1809f04163c0c6e7cdef043a373a04fc62d0c5e005c04f4d1b8c5a19dc15985cb12de4d840438d1a9aa30ac417d82231c9133ce17d8d509137226c31687f105620bec72482231bb1226e00a82b3056233ca380c62f0e02123c24c8acc8e031c0444d4ddd885e02826dccdb90ad615b47374db99c2e15a47024cf3a36233b2380c49315c50ede72a87011b72398c72d83b70776397c3d58cf29b730ebc6dc47019ce2377472a83af1ce609a43808ddf044633ca739cddd1caa0ebc739932119e539ce21083af238637d412e8e711caa0ebc316862f071e088c6ef4e719caa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdd455e8439155a23741bc8ae91d462bbc2ca9209073e1ed430383cb80de0f2a1f4c3e9157a0ddc21c8aac87d31d64389430995ea10e455e8aad06122b2c1bb84e907d2143438943e987d22b5a389c84315ed0fa641d843710720fa44b78abd08722ab41848acb06ee1d0c57a871309f21f7c3a9918b0e922bdc9788e388e9320ec21b883907d225bc21f87130f090fa655e8309159613a421c8aad06ee1d0c57a84f913de0fa431b8331073e3e7a1f4caad06ee2bd43138d2b15ee0fa42078ae90016257a184c743157a14bc21b852d087210fc57a8713107220ec3a4895f09da0c2443387790f1227bc3e380911a5a189c28c88570c924c2a3c4c839107625bc28c8785924617ca3bcc95f0c5e2ab482c91bf150e2b5c28c923f02a211c457781c91d050c2655e874912be13b4317852d15ea1c4c27c850d15ae16ac57b80350ef241648df91c5150e2a6c0a8832b06111de657a850d15ee2af43a4895f09da1d0c965474995ea18dc317874308722ab455e87132132368c3bc850d15ae002c26f87488ef318bc38990991b461d0c55e8437087e2bd431388391076146433189230d4a2b5c82c84df19a60fd4538474995d2166c2e188a48e872bd425088dc8e7b416483147218e422bda066c48d15ee18f41bc80cc8e4318f42e48ae90b9627bc55e85bb08722ab41bc849d019b07a40664713957a2b5c26f92610b922ba431485bb15ea156c3d7918911b91c1e314862b18050b1e07e82c68e0309dc136831b04c11bc628688668dc312ec21c84bc84af1274250849311fd077612b81dd1ee11b66100812505b10146028846723ae047236bd09f209a04e478046bb8c4e4c3228fc32b259625d43e687b90a3e1aea365c4b112e91aee34f93188d6b02fc2c246b189323602341c48f01cd11ce19584728b0347946f3457f83e607dc2e5934e8ac7188416082bf10a638b2184d2070fa21c5c3b390a50611095e04781dd208e095c829436b86d6470a2aacaa90a9f2a841be8aa28a132574564810911b5133690091f6882b0c9c1998bbe87e710541f9447f89de17f42a744798b8616fc65a446d81ea0592215cf97080a42ca210c0490e0d107e56084f10856108420f8c9b07da32ac49c84fb036e33c2229c4fb15c910be1b5833a885732f4210c41f09e210846548c99126e06dc21587790f624622215c48d160510862108ac107da2b6a210c4f115ca34ac20f84f103da31246298913036e33d220fc9d7136227041f684f11396136424689fc87f323ec85543f7990e32aa066c0cd0b363b4a1eec4a511490e862e5888086af11c428743298b8616f462242ed95a6279c3fa8ad485bf315c6d080fb19fa0bba16bc327036a1d0a02bc37d00ad0b3e2fe919484fb13ac13e42b3999a074437542859d1e0c3a140c4eb132909f6084897a84f300a400c811684e341e4389423d8cf60d2a11cc5011905050e06a8cf8826f1c8409b8fc302863b0a09bc13d026e3aa210bc6150c460baa101c3210699019666682ea8037019400d411182220aca0e7c3870752187c71641b98b9a0eb20cec4491111066e19982bb024a128416b418b84660c1a0adc49301cd053627a83f707b20cd2081c59d1691039e222837d09d2115a066c59b0aa903062ce8ca2817f188430982e881530374176406180c20f7465d4005819a001200dc1d50f9d00167b58005017e089474440059eb600147b540078b5a08e2002c007000a023400d80e71eae02a42108f630ad23db421880c081cf006c04680050ad615b47b68f63052209c200dc0bf1d12006c032814c8037023405f8e89000e00146848d07043a088c7ab8f551eba330c97f81d505be104416d84530f9e3d842108f63013a006c7a940e183c2082a060cf6909021e543c240bf817e3d8c00380050f563d9c23c86d8817f038c05f8f6d0d623d6c2178f6b011a018400280cb052e15fa05fcf6b017e15942b48f6301c6062a05fc0bf1eae1b8410b8f5a817f02fc41a82cf25823d8c20d8f6b242a3d841d9835707421cf4071805f011a3d4c0028cfd1eb20a140ce86cb0d762c047ad40bfa5823d8c20d8f6b242a3d841d98357074249fc02f85cf011a3d4c0308007000a161c05f804503aa00b42a185830182192c7a792ff0526066c7ad8f591ebe1aec14040bf8b9e4b042c38f6b059e038c046800516021c02054c00501ca330a00dc1390f29001e05f8f6900363d8c0038f4f000a108c23c80a8817f001c7a7801b09023d8a054c7a71ecd017608081030b01006e00d805d1ead006e0548e8900360b24013847f0d6902a6014846c80e3235c24784991239017600d800700e1006e210802923860f5c74486b5000e3d3c073802900360a44147828d1eda3d5c7af8f5923860f547b5856b040648e41eb86d71d1233443dd401b804200141fc4007800e006c7ad828f1eae085c05f8e8880371b847ab8f5d05ba1bc2003cf5f01f63d4407e80e7004e001c00d86e3015210c4215805d1ed102a613e8f5700423dac002821b043a3d6c0708e8880bb3d940ad83030371006e00380fb1ea2068c040827904fa3d5c02e80a90652008400d80050822032c066c0e511363d6a054c01b0042001406692d0800f03ec7a881a301fa039c00d8021004e00147b68007019a032c2108423083e3d8c7b48f650d12133405487490d0606e63738f588153) (ReplayFast.packedGroup 6 0x111c61085bf07da208c8cd84f91b12307c31a853b0e663c2a35fcb7b16fe2ddc5ba837d0b861afc3e0464f8a720fb4223837d09d22c3c3b888231c7a193c3994ce78e263c42672d26109262292113c597044d22a660488a918451bbe02b8f2d01cd1afe2498b7484a700ec12981cd01261afc3774cd3840a464a51cca39025520862e18cbc80cf208421c806699a313c46654cc98b2639420bbc70302ee016a5cac327172a45f2663c18f19d602b2662c0cd198316fc35d4cbd8cbe33923c4c4990f1132be2e186ba96c7119c5b140fb8f7a03ec5d681ad1b4d32ae6558caf0b3e30a2655c5990b26308a2c4c6210c2e1874311858925be3932651ccfd1165326e27a83aa873313ac0848398993315040ea846a967734c4515cb3b1455321e64f8233174105d60ba8d66990726e428289ca82eb05d40bb816f1eed00060b8800096d349745b48ad098773ecc0bb90ae980f47b42f94bd9815a04bc90849d9a15a3ec40b890928e3f276428289be80e745fc1af407180e601c219ec1a3067a0c0c38f924902b115ee70c827280bb0e8c02e802c8af301148d880b519de48540ea857b0af2413a2bdc57b1f5201148d880b517b233ba2bdc045236202d4677921503aa15ec8274bd983aa11340fb4bbf88c246ca5d3c04b03ed2e16233811a850b0a1418b4b81811633fa5b4c50515c92d9e18c830e96bb46048c68f2e96b34d541774b4983d227ca41ed159107a43fa5a3c493159d2c661a68654926f24dc0564b179206306c24d89089597173456583c710a52c3630b86210b092c262e285c313c516362c8853703310dae1b5858c960f1af45c04b0387f61a5427c8bb29603165c2d08aaa8e87166c2e1874295f718d42cb865295df0cac577417d8eee06fc0be45278b2e266a1cbc4ff072d05f695c8526811f023c0be4af78a76190a57ac91d0e012bbe1a2931725f52ba61058cfd051e09b2565cacb07e12b866aa8ace95af16742d08bb6959725c40f783ee85331fbc14c4abd91be25840848acc92f32e142738978955b0c9c8354a9b83764c62543cff31c46410a538c62105d5271e2de8c608d1b06ec34647498e9225d2143c287050643a23bcc77917b2271c0da892a8f9b22bc4c081bf132d0e5e19587cc86b70d6c1cb44138c2e183c30e86230825060e31086170c3a188c0f1818294af04040b44487889214142434a4d8c6e112427d865125f2121a4fecc87193527be92391e88e27170c38946cb837e1b2a20fc4f5083d0b7e16082de92f718f4840495f8b82295a090c4df02410dce2a4837282fb139c0be400183460002306c21919cd10be306842e81e30ac407849138b96244a49bc1ad2461247606f87c8922f494450f44c38c4e130a155c31f05551a1e26e8686881b170c20645af8c7a16ba489c31f1dd9122e12b848a91ff137452648f7857e469246ec3192495226e3138ad89113013c902442f8c26188430c842e9073045408983948ef31de40db81bf13151de67be88f68e87189c27788a50d8a17e4664436f8b1e309a066c36f019a2b8457b85010e851b2e98c93170d951d0e57a80cd15c212643bc8af50e8603343c48ae08e871d0c54d80cd10722b8241dd0590ab51bf60dd86fc907306fc46e47bb8b961a923acc3270eb11e9e2cf8645073e14dc10085748e870dbc57a87430b9e03345708af70ef2488a3a1c36f15ee1eec574874311122bbc31d80cd15c234ac3bc883910763ccc4f78af50c4e165c47f87cb0f4e38b482c861f12e20f74452804f23c62b2a3d3cf3313de2bd4313836f1a561e9c44d895e91ff0dbc69587bb15d217243d3895f07de226e1ba840f1579225e1058cf70a8211aa444cea3256e14f432580531e664b242c247438f762ba42e487431d464adc440c5f325fe1e1641685868e8729c43dd8ae90b922bbc10086d11e660334570836f15ee34ac3bc90590e86140483487851c1e156a1b7caf50e8611c457780cd15c21de42cb836f15ad1eee57a92610f76170c55e444b8a02112a264c4c920411fe62ef83f48f77033457087790ebd1e9e06687431bc604bc6d1877915ea1e5631b873c8f13476c6c047878b960ac42bf8eec8453165c10082288f0b0334287418d837606323bcc0cd18291d6615d8d4c8e4313840a88c3a8e2713a457d427d8c5609f2342c1091a1915c63138e8a8a6b18b4710430989423e4a152d3010865033657a82a5061203346c48aef08722ab42ca81c9093a0e7c8b542a5861203346c48aef157a10e45568af507d20a941ba837915d20fc431b85350c264b142b842a595ea237406683091b122bbc21c8aad0b2a0e7c31b848d00de0a92066c8dd15ea10e455684b301990fa621c8aad0b92172c5748abd13de0de42cd868507d21ebc3c087f88d0b10e455685c915d2166c55e837906123624577853719921e1c342849d22ed1aae27581090d560e621f4caf70c66166c24e8650859718bc5a340cd8e260fa456584f10c5e2bdc3138d2b06122af4299843911ba1d6490a8ad70a0a0b2c39080cd12be103c4f791bf238a2a1c3a98a9a819b2ab455e800b0d4a2ba44f7905901991d661f48acb15ee237421c8aad157a1c4c3ac895f00162ba42cd8b150f6a181c03783cc8eb313c43178af70c4e34ac184840f13de172c8df8a870ea62a6c8e28ad70a0a39823a9c1b523121d2698b93188e27)) (q (ReplayFast.packedGroup 6 0x12ae17b9152867312ac34241c38266070a06cc0d914c60ce448289750f5e1c5c2658a790666209c83544cb92ee066c457433994c603640198c25134218e49308bfd0b8613b419c44158cf217ca1f4c49318150dfe27f91dc81b303641f4837e84070bdc10143e994f2066c46740d981b200cc5988b2b165a18cc6f18a5113e908d611580f081b3298c53c8033046a0dfc06c819b11e103660b6890501b10dfe0198ab081b3066c15d918110be2d743a48d050f5e1ee420e87170d3e0c1c8c18d9304f60362193c6e10a650c3627f8e2681b3036434e42818502264c27584e117fd08d611a8b11046a10545af4235960e0c9c35e8b3083c711243cb41dd83c609220bec2bd036206bc14482ee82af3c64177403f86321924681803f07e900ce0198aae807f0c346d0403382fa00fc019885108e2055c554866312022c3c930862709de1ec47038aaa82af356418c862f09e2332c0ab827d23d9055e18c86630a1a10cc3d4834e807f2aa40ab8aa503ba2aa4313817d24c229e41f48d0307ea11c427c85cf1bc6132c0a884e10f7e13f439087650e2a1774300860509aa0c2c042803f0e32033201fc601101e289c51282350dd2163c728837f007e1542265c17d1bc60fd42e79261099624f44cb899d09b63472265c3f5006618bc33184f506421ea46f343e983ba0fa426d84df17e50fa655481dd14f20fa4265863924c22c5c83144cb8c4e49844fa87630f7e2cb459185db0fd50fa60be8aa9006618bc40a84d914c618e493083398b3a1aea0eecaa514f20ce4019862f02fa13c440a8aa907d213243fe881110d2077443644c987ea179c681850d0d1d0fa653c8aa90672298c31b89510892189c93084cb0576189c9308905155614dc26441dd82a211240ee4339806618bc0be84f1102a2aa4331871b132229e4313926113c22a8455283e914c611243f5853906721e424c8c32110961c1c681471b8c5e3dd226bc3ed0892054438d84d692031eec097485182ae2fd42df8c208f9b49843af8aa682fb05f446744a78b2e307a0bec17d16ee2abc55481570c5249842ad885083bb129c3f5417d83ba15840be47a38466386a3b1cb2909b62c9a0eec17d12a200cc317866303ba1d8c08487a309be12845fd4763955e24143b1918114f21eb4387875915191d8e0ee80330c5e288c5318aaf006618bc331816313c229e43b182330f9a21463d791888f9b1e3c70d84c58b9e0fd20eec9010cd221420bec1dd1ef613144cc898116f61f344cb817d0c920bd444ac4bf215505f6930899102f9131633180330f7622542628aa8912b3dec930855b0f5e462455741dda4c22dfc019862f0cc6058c0ee8905098a22525bfc99f133218dc25090631323170c4c84a238cc60c740848b7f0c9235e4732885702ba288a5bfc4a1165d288e3478d02912b49848518aae83bb00cc317866302c6240451181dd0b8e2fd20eed2612146308a09ec1dd027a22523bfc77f0bb6386a5bdc99f115e12c44cb4b7789c213b45f84b7589be264259dc96709ce2ca242ec23310b92c3e58784ed09ce2fca587c99709ca2642565c50d07f52ab61ba8c9a920b2abc25088ce9203308c250890490a349846118c0f17ea18dc26f90628f47304c250890082fb156c0be4757893230620c7cbad031d0dae30f862306d51c1e286827d069d1b166ac831910a2378c650427d856a09f22aac64918ae340c16f850d02c90b462f7843284fb133443387a282e709f41fd40dd8c6e1aea019c033154501ce06e80a2806700cc55482d10e0e49840ab84ef0d8a1d5c0b985551991019e03380729437019c5c0405d80ce0172444c067111125c60338aca91bb019c46e483980ce20e22b1c0670ac50e5603383948b03019c2c047cf80ce1f3a4b7c06723f9248e033897083f3019c0fc48a980ce363a433c0671245218e0338cba8ed3019c3b4485380ce49b2428c06725ed2126033923a9047019c92547c180ce214a378c06726c11afe033896e8d57019c431468f80ce219a150c0670541133603391e48197019c065443b80ce10ea016c0670059116e033917e860b019c8c2427da51a10a2084c16306e500ce4678109060a2aa4279831d10a209f422d890911fa00cc483445b95522abc2558aab0b1e18d435f8aa084fb019c3238d8910ae1bc2084caa90212170c5fd86ab13210426140870724c21574277868f0f6209f4454899f0212116c2238c1284fb0a0493084ab099a418c1be85fb04fa26423d2c109119d1dc60da83468d07079c7c744c7a4c21d7a0b9c47102e5068631b85bf24c2418a0b9cbf70d0630620abc5c30b7a2fe201ec2bb155a0c9c68281a1068a03b40b98157007a131a399cb0f0bf6418a35fc7131c9d159e2558ce689974a9439044c58b8a1312140c4dd050109f6255827c860b0c145f78bf109ba2fd45fd8bf906df16f431b859d19c90ce615d86390d910c163839261060a303c5ff8c130b8613a4277875702b50c1635f870709be1ccc2e1830518121dc42388c04860b11c4383844724c20ce41b78c2d185214e41f685c309be286c6d78823060a159c8cc436f8b864984327836e8673111c1be85c309be49843d283ed0a720ce469887c109f21dfc2ee85cf08021d942ed8631253616dc18284ca8f4b49843d28c268f830fb459d4771a4c22122399c4df0d7e1c1c9308c031846) (q (ReplayFast.packedGroup 6 0x124c5e647d9945e129494e45f192ea4b2c3d785f125391f5e56087bd8b7e03323adc8b7036a06ec49447578eae27142768c4c8eaf19a440c84e513551c664a285c713550a362e48e2d0eb611aa0ffc45d0c4903ae0ff801d00164104075828d0c6647dc2d087b717721a542cb8c190e02266a1f5c0f3022e013c483428d8b42165c3ab417b8e6209ca075c1ff2082007400585c9097e1f5c075817b1bc6247c30f8541051a36843de871907d6155c1d447198c6600741f78907108e03cc48191f702fe16843d6899b0e3226520bdc01d0b9223ec3f6862d1afe1f6430f86210c2615040bd47d9803a172447d8e2d08d60e344818ecd1bc61e4a075c01d03fe1fb425f87d91c5603ac48fc5c908d61f2c308812a8fb3172447d81108faf12fc00e85c911f607fc3f6800b18e2046c7668de30c2204ac00a87cb0fad0a36122828d016a4902075c6210c2615040754789811a1e24716805310a61f6417747898b9218843c44907811a0fbc235838d12451e0e3108782920b3c9c809813f215523ee88f87e507dd1fb62cb85a1120d03ae174820b24d20abc07547d98b9232649348f3303e105ee177817b24d20abc2f947898a820bbc9348cf70be51e1e17d85098236404c2cb85088f07247c23547018a022eca1b1c28f02f507fe00e85c9011a192c75192b70a7a014c25f890306c6270c90582050af207fc1d14363803a17240058ea3256e240c25f836300a6192c1c889ff00f20d840ff8dc9089a2f5c2e782db05c60fe48a1905d09021f621b1cea3256e014c29e864b0b92023438089c3241608141d1925106c51c0675192b700a6192c2e4839113fe12dc63883611b9215e40ff8bd705b638ac48f46e98c922d940e880268dbb192456546ad8b1e2a622bbc5bf07da419a2a1c4e309ca30da295c5c30b7a316a128d2b9176507b62e18576803b00740a1843903da00740a1808d04a21924681885702fa2c1a128c1ed057a00741ab859d04a2165c295831d0d62322c26d819c8a570074295859d0a9a165c1288357139a139c0dd85428a53196c31385288a87094435a878883db00742a1801d0b3a09442cb8ba3195a19840f682b28bd7189c138859d0b2e2f7c3568ba28bb7176c2f546b58b3a140412845eb8b3a09448ee8597125d176e2ce8c6d04a115362cb8bde83eb00ac00c81f48a5700740a184390a560c64980801d028614ac62b808d086a15340ae85808a9b00741fa854b84e20d5c319859d04a2126428091dc8a5714ac00e85438872050a1abc59d06ad14ae6f1801d094f16741288a350566061420dc6610bb50f862ce8251130e1d7a1e7c59d0b2e2b9a1abc59719610ace2cb8c5484e316744c342518b2e327211ec59d15b908c6972802b0485085e2cb8270828716742d084a681d708f42f9401d93020072035c78301d5007600e8143003a378c51a87f91116496c31b806b254d06ce04684cd0dda032a0a1cde3028505362d0828082870af462b82b31b410276038809c82473c7c11190d681830c7c3c3409d91164b2c3af80c080d7283c965401d803a205404e85df046100760468815013a178c58385eb0c96050c17d835700ca16ac01a801d05d6085c0d9862f14ae13d4128814c803b027440a85ab006a10e42f785eb06ae0814325814305f6019400f801d0bbe18dc2e7862f011a048c66682e30afa110c22d806b091a47dc3d687b70eba1a54244854b209626440608bd112e501ae1c482fb07c2035c022870124b601aa1abc815013a0bec32582e90fda17bc1eb88e8813b205404e843906ad027640a843501390e8e317845b12dd027617d86b5040a081c40a81431b1218dc3258565011a10e458383a31c9a160c175861f0a86333409492e51b7e00b41c4890524b647dc51187b707be1a5404e86dd00920f3c47d80c117a214aa1e7c63705f63e8c2a68b6923ba276491089a6813b0bec1af841f1f463b1c2a58b69228a3ca4856841b027e035404e43a39b12205421c808d05f61ad4102814307460f541e786e924b6288a2a6c98716d6153485046e98dd2326a35ac64b0d692d7631b8439034e1f64060885523b92c1e21a89b3887a032a2a5cb690fb1145e14d85f2868311e42a58c58834f124c2ce90768287205421a89b309f2260440a864b05922c1c03884bb16ba188417182db20ba11c428b81af212203b4897905d034e11c40a185830b9e17bc3ec83411321050e855905d07ae0f3c7938111028644e25aecb07040e26cc40a864b011a10f406581b1265d2c1e4d9898108e2145c4b2c1b112c9289633d85f2944745541fc49b39b122604038899d89760bec4cbcb6922a1264e325893c80cb0af403249918b3a2f824c0c439102924f615e88b300cb0194144491984de2e9c139490589ea04541af804d032a19ec191904491e3000c32a485f887e032a413ccd7197a26ca40ac59d0b422aa2408ca350ab50dfe31984db06fd203e444835e8ffb124c25088d28fd72ac42cd8aec8ecb141471947639a0610c41fa47498cc234da390c11311111c66282863723161d7471c8569090d009e15e8d0305de1434666812b062e009c6df46f98942124c48c46e9822a218a35ec2bd063a399466682ee846f081411b469d8226019a342d2610df22eda302c65b0cba32d22edc65d1749154628084990fb113564c084ed1761132e5bb8b751329) (ReplayFast.packedGroup 6 0xe4c27a840f011a03642e683c706ce270c431848d0ac24984531863920c603342df8aa087271684265840f072614f420382810b9a0f1c3e6911f003a14a417980ef05961bb413388e88f9b168438ac0cd154216fc3e64685a06a49021c9c01d0502168420783930b96036418d8665059614a442886848a53378c20743938066172c06c831b0cca0b2c930862716562cb44b38b3b16522cc42de87bf23160e4c58881bb0a5213fc59343939e662c9c2e78392881f168440a87eb256e3a8c2e484710016007420787151102173c26592610c4e1efc8c58a8d1e5e2ac238ac01d14c5103e40a84710016168414087eb1d460dd42e4862f003a189c4cc84f11b22103c26592610f7e1c5406689e11562062c53c440f8016189c2074999902a11c400585a10fd62c3c3e647eb8fd628742df8a268fd717042e38bf8881f49844fa8967081e2c8a342c0330c4e1fac56b832f0b3a26643428c16938b1f2c0b2499d974213945c34733932e1cca140c2810b422a8a140ce15102a3a8c1ba8471001616849308281019a1ccc2df884317f9266e5898b3d0e0225aa4cbc5ff08ad247e48f84eb09c6272a48fcdd107f11bb697f86ed04111fde715828d803a0bda0edc2330fed007e1ca8584803b076c00f801d051a247a2b1c0c524650a361c3808d0ac60a3495149958a7a02344e183f12416081405441ff8c5a155c0ff442d8cc2197450544019bba10b420049918c922d6468149658096013c0ca492f818a28e2494c53d1b920d8490548f58b2e23d2146c08d08e2192442c83fb125206c458341db803e0074497828d03b618b433186490aae02342b1862510b211c41fd892901fe4d52494ccef05dd076e00f864907f6023400f885903b61b7434741db803e0a3400e892f08e2076c94c85c912e62594948428d803e00742e483f50bca02342388e2d0c4215044b98929123d076e23885c90c92198c3168d0313fe076c4b98991051a378c90c49918c422d646f187ca925f007c046801d08e2172419686210a8225cc48f843512532164324843d1a06032c493c1b105dd247e00f847116011d6e2cb875a920f43344f185bf143121662f383f481530e14054480f89e61a6a3f6c2bd173d1f0632d865d19710b7e309862105d603cc09580c5125102a629e838d074501de2cb89d2803f02a421c801d0152007c16f85c909e20d9c21f87ed0c5a270c21b87c1078e25cc03b82fb01de0b2c47485c904ce02fc23547ed886e17242788367011a0f1c22d89c310a636d45eb47c19b6a47121b3c015071a0d9c483452789c213b462142df8152007400585c9003e13c416f90410cb6149c1ba8787a5461f2c1b345278c4e16842938787081e4bd23c3c59717ed0d9e4e1862d011a0fc430f86190c26203a16fc5c91386192c75192b70a7a3a020a6c65d0ab6335c2e089e2803f0b7c00e800b003e378c2e483c712e60d9c2f9872103de1e1c1ba90410c6605349458b9107f11e1e2e4808d07e2184c49182fb21c11c861e38af507dd0d9e0548437087e0b7c00e800b003e378c2e483c712e618b404686bf06ce07bc11d826710b2399c3b78b910e4204643f682fb12091c8600e808d07e2188430989230be304a4177436785be0074005801f1bc617241e389730f0e11aa00fc01d0b9227fc1e3862d011a192c75192b70a7a0464029828d06c23edc6e4844d003e15e42f8891d04e619c41b38bd705b6122c25e81371e4e450c1dd88ce8be30074751836119d10b7e00e800b124e05348208b910cb61b9439e42ab82260cd2075c08d0f82248c1f840a981d600742e4862d011a0aac16f80a9070e3d1c4e1861f0c32184c3908334815302a42f8821709760bec28789968be30aac075801d011a17c462b812f02be25c22f8c2ab0be20ac46f345f181521b942a18217116d150e2f885970a8517c62f884e90b2e31323c4c597194d0b7e15580a9003a03ac2e483ef070e085c287899d0b9224bc23585410c2602342b18973086a023417781290b010aae05480eb003a17241558f470a8225cc16f878785f602fa16fc2ab01d600741c38f470c3e172405489c32546184c16f83eb07520d7c20f84d9091a378c73442df811a158c3c4932e855702a407584bb05be10f415587310f0e378c48f4981863e0d3a48fcccd0976085c08d89b502fe165c38c92cb13a51e1e05484bb05be378c05484bb05be0aac00e80eb042e48643c486131c5a0e2c9a48da1136a247a16fc2170f0d0aae00e85c908d6184c07583ef125e27e40548217136a10f416f87c90556247a4b9c20b24d246d2497c5c9011a0fbc4fc87c09253150410580be924303342df8ab2923f1b9445bc88b0e7917c62cb8c6e866f0cdc72143f9888a0fe2221c59718f50fe64c284568153007407585c910c2192c95b83d30a7a3aec04685630c5a0fe405482fb01de2f5c17484bb00e2006c07b80ff0a1e04dc825915081531724430838b256e3aec04685631bce378c05481f10f964d246678c991b4224dc37543f9803a03ac2e488610c964adc1e98ebb0236110c17d84bb00e20fe4482850f12424542221c01d01d63aec04685631bc601c421a85c910c20e0c6da8bd7087a1f2475d811b07164adc32581f11932372437583d101f605fc4b184431d7626d42e4886106ea17c2103c64b0bc6081c2c243d387a615e46e448198932)))) (q (q (ReplayFast.packedGroup 6 0x7498f80d9086a10e404e8029011a048c10b82230d7e09d400e81da8447036421c81230a86085c21a843d00520274111835705e209d613a844286af173c06c8435013a0c8c2e582cd00ee0e7448c42759462185c31b83fb09f2176a111c09d0b9617ca0edd27106ae1ad42ed4123803a0bcc06c8439013a11c413a85ef034e048c97f8e11161a15ec0ed4123813a11c400e82f301b2088c1ad81db07be048a111c3a107aa0f5c793822321b9129e130891880ef00741ad860505e603640ed923507b21a2c894863900ed09d604e802901b209d406c85cf08e210e45b48b5c84eb172c191801d05e6129c13a84710a120d6c88e82251e3d142620a83230a1215fc0fb826505864062284c32312c9129e00e826f038b0a4c0e244438d5a00743138c33019a110c2c7852b15762b2456a864f1509110e55c85bf08850d0631c8635169d09d61eb85790b0d00a606c843d005210d406c41b3a01e327a03bc34120c500a604e80d90052378c21c8471003a085c17984bb0a1100a604e80d9011a129c4b88345013a129c00e80d9036602344b88015005201dc92692e5087209d2253c0d9094e10e400e82f9034e12ec2ce85288af7097480c45298236367480944a7803a4c7c04e4345863600a400a88a9104608fc0b080ca80ef036421c8217003a37448fb87b90d3e028403b8789153e06ec2538344814300746e880d9013a10e48fb87ad23160bcc0468971005202841e3820d0a5247e416a82388a530074253c597052909d67518375094e0a6c13a85290a9b124c9424529923e2b3a253c5cb094e178c4e58a250af5129e1798ea3078e08241fcd21511d109d644589b505e6189c1fc881904ea124c8d08fad225a102455943f99ba225d41fc87b70f721a5434f899b22f62a420d9c08d12e200a400a83c70b960c7c1588f33249a09cc16682610366058446e42f18b96023435f88670be50a561788294879f183c2c443a19c9a161c149901883b70d6c897414d9b0a144204ec1db013a036421c814d025e1f04253439381660e846f381af07250dc611e859d030a0aca0a6c0d9013a076c21c801d029a0dc42e48f47070e273436885412546123417c89990c6e11941ef87cb025a1ca447a875b18ee3cda1b8c14d013a153451a801d05f21d6c6d983e0829b036421c80d9029a076c1e7823d09320dc21e7cf47070e184c2a092a30852267433e930086e3027400e837105ee30021c9c5ed08650dc63568271146a336439942e18cbe1974646858f1921076e06c8439013a0f3c1708543003a17ec10b86370c5a17246ea859703b50b8606c843d0bf602744da80a3042e007404e863723ee1ebc06c83cf086a0dc417985970f7e418c1c9865d1c8234842028c5a83b714a40ed906282a7054c2b68127824e0b846d490728bf70f3c31685c90bf637540a686630d36368c26c809d0c6e085c39e45fb879e172431685fb09ee36422fdc09d042e165c4da86370a521efc8314443a0c617ec31c8635250e110c59c46ad8cc219745ad8528888743445a7414d81b210e406c814d079e1f043568a5b10aa18b42e48dd51116027400e844325851f062e4808d055713d47a3838706ce187c15589228d5b036421c86ac8f7f103c4f185c118b51ab604e8217013a150c73442398a0a08e21e7c09d079d05360a6843901b105363df80d90d5a2734246814d013a45b43e046ad829a02741ab414d8f7e027406c814d091a27344b5454d8d5a15324e6cf47070e073c2a086d5254525ae32d8a3507c105364b580d90f7e0e1c9518f470a82007404e9271133a13640a6499d8b9226661b381f092d70274138801d24e205324b3c65d18fa129465448b78ba203323e6cc7b094a329a3dfc7bf0f9920565a584a5167d1f3604e87cd136a1f0652d801d2586165c3e047cd803a027493889b5029b4b2c2cb814c83b7103c0ed47bf813a085a221c789094a110a38cc61901de4854716414d8e32103c0a68c5a82074854951409d88e2036421c925b0f9a04bc06c809d1d7628d444588150f7e040c2ce91668207040c31c91f70f5e1c5c1838c15046625aa3dfc59d1339040e00e896709ca040a04ec0d9087230cc04e469b8b9218b434d46ed8dda2cd42748b3c8ddb13942718b3286970bdc1a5409d81b210e404e468b803a1bb204ec01d01b211c404e8ea30b920e2c95b87cd025e07c464c87850b9e222c45b8b470c4e1f643df918b1ba22da434548b7803a11c43e6812f1ba222da4b5c99925aa25aa04eca350f9a04bc04e49cb8b9214f422c858686b700742ce835a93331674525496b8b3a281a4b3c01d0b3a2cda3e6c0d90f9a3aec2388ea306ea259c4aac72f1c6225524b4c969166613b44b5496989d613a44b44967803a374406c80cd12ce258c421895492cf0534428c493093210e456247cd8f9a16748b047cd946a1f3240ac01d2596418c31c86ec8f9b1f342ce84a111b11f363998cd908e21812399c01d0b3a29b2376c59d16a518162ce86048a53198432e8ba8881f171c2df8a5483b7316c0ed8b3887271d54313855b0e66197463c40d981b22c020edca33178a076c5c4414d8c4e47dc0a687ae82f705ec13742819bf2002a06cc40f0b420a0431783930a520364332816281b30c8c27a862f003a03642e68ccb001514a62948281072613d4207862f237d14a62d0801d0502) (ReplayFast.packedGroup 6 0x4adc17c845921ba063c87d8773041d116601e8123097d105600381da868f084c003865d09c62f0492c4213807a0c8c3ce81a9000e0be40ed41a9864613d4140812312e20e1c1e381ef0d39063e10a82131e4e21c48904109a2a60f6495140a184022a6203bc4f1059614a40c78e46807b18e400386270ca21ebc01e84d1007a028432e8077158e042451a8cd909ba2b4a084cac7000e18e432887ad0eba1c3c2e583231062236420a8445024a122427c8ad30b5e49545768add10ea183c3048a310ed101de01e80a1000e18e432887ad0e1e1ebc38b87b10c4e105403b8a35021204ba0c7c74b01dd00f600380a1031e00f400385bd0cba255492c403d8c7219443d787811cb218bc22c851b09e200f48df81a9068e14260f488be868f18e432887b90d3e06d41a386390ca21edc36d8125043e052201ec6390ca21ebc32e85bd08aa1ee434f87ad0e1e1c5c31383d524b2335c270803d14fd116617c82f1215d0d5e2739258831f028400386390ca21eb438787af0e2e063c1ab854305f21b842a543578c72001c2de865d09760c2446b835711a50c2617c830908b22eb498187a0831f001c31c86510f5e1e04698837501421eb4387871705f2063c284854386e60c143ac8d8713b9142627a83230b9614a20c7c007014218e432887af0f0239643dc869f0f5a1c3c38b818f06e623041828759037e4b644ee418f8b7a197492c84f505f20c8c0c7850911ae13944684509824a35d43dd40a1952e001c31c86510f5e14243aa80a10733253c46683991521028600386390ca21ebc3c085430c5e15f427891bf0c7219443da865901422a344668a770f4e066c54c8471153d15f62848983000e16f42b2c65d24b1142600386390ca21ebc3c085090a85152e6cc8e4702c5150e54b8e590a5707a44ef45098c720be42848a9709e6172c19180070ca21ebc3aa87811a620dd42948a8f02b62a42294c2cb0c3603bc1af8d711a85142654b80070c7219742de84eb97821aea271c5c10b7e2842268c95b19ae2ae225ad1630ab5129e6a183b51e55121e2e085bf13ed11fe8188f49027e42f223ec45917ba0c2222cc30926062412221c09104663e9a178c85b05e1105e2e08b1a81430bd405088cc882b23643ac8a82821318bc3328109197a2b4a1f4c6630f750f862df893e87bb465c505406780ce26921eac94f115a1d644a643ab8cca24020a1c14319550e8631e848686cb126452641838c1e060a167c5f7059d068e2a28cd280870d945df40418ce219bc0208043032905560d181548713197447343718c5211fa1adc65b1a150d5e27183dc80c3011c030428f851e225a167c667059d0d1626f84d08673137c2da4063a48e018a19bd2471151063e981818e860b22fc3f488ca82132a3c0b18ab913c604243f48a7a85e338dc4ac42e189c22ad2162c5cb05950ace48784ed11710a56038915284eb001c6d18c3324b109c600386ba847b263c2768bca844712741f44217911649620efc24f1c35076e25d91528397001c33085f70bfe19744bf8b93067223aa06cc0c1137a137c4d640c189c213b462240a1896a0c24096930308a21c3204ec4e11861019e26d89a6805300a44db84e9135900a627584ed1871001e014809d0b96019c00386630d49001e00380d90052019c3e08217087218141b84067813a007498f80d9087a10e40038029013a172c00e808d05e6019c36880a1018225c47a380150c2646c447481c58bde10a2060c2170d5a0f82050c09d01b210f421a8439000e00a431785cb011a0d144b6897109b208f410b82e10ebd019e00e82f301b210d421c8007005218bc04e81c500ce030414d82670b560cdc3ba81cb06ba03640148387013a172c4e180070e461234050841e8397085c0e540c180ce007417981c5000e1fbc0ef4067838a036421c8007013a023403381db12e2152a033c09d0636036421e801d05e607143988007087210d401485cb011a05ec1668241047e105458380c112e23d1c1c3836702c236c48d880670a1e4c0c1118b6908f9072e1ad85ea838b036401480c102470e1c95140c19a56001c06c8439042e0f8203bc62f0b96199484c8900800f02740148007064613d46e185cb2419001e09180d9087a00a404e85cb1d1a001c18f82b11e66129c00b924d0181001e09180d9005202742e58e8d08e21594126801d05e60d6c03b82ad0bde44d400390f30b0e0f5c10e8f1e800f0a4c104910f0056072c1ff912d082e001a03bc01d0246027423880290b960364746835b05e610e4138843d223a071413a867d144a173c03b848d052a07dc0ea821b21e50a561c4804f075509d639885cb02f615fc1498274838b0074091809d08e200a42e580d91d1a0d6c179911d0442435a091c0d9087200a404e86650fee240404e80d90052007417981c5055a17bc1d0812307ae2c342bd8d76838b0c6c21e85cb1d1a05ec1498241038a07dc13ac04511d107162e5843d038a05ea111d04b13b2453445888b507da22e210bc59d056616fc2cb8cac83bf00742cb829521e6086c88e4123852608240ef90188053027400e931f013a00a41e3801d01b202344b8843905e6048c1068015087a085c8d884bb1e4e087487d41db858a15ea091c719078e18b42e5801d0a7a3a8c95b8459242a162418281230bde15f447441238b9600744404029813a)) (q (ReplayFast.packedGroup 6 0x23ca359c8bd13a60f261cf83c887bb18cc32d9161146a1aea16cc3dd232e0b6224dc49b23e11ab64be89788d4b087487745f18c9217c20f0d22703c11a7611981508d172e341f68b9c8c9f035c1ae827284b3096452792828c8b1dfc72c45d597922fa41f68bd485e3172c178422f8ab61c44117440d8baa496219cc3ed081905460a883388bab175435d46438bf218d41a0857503d227ea270c4e1137e137c4d744e189da138462346418c8a19045ab460981ca1102302c729021e1f722ffd29d0b8e17043ef8c448bf7128449544a7a28e129c89e42978c521c72108c297042117b691f8135835e0fea04ec77b1fce3b8c09a903c8053189c452865100521cbc3d787b1013917ae63089ad0ea62e2a236c63512610a5625d8294876f0edc23645db8bf215d22eac6350c7220522dac2331269157e2e1855e836f06dc2da81bf139111b662c85c714a5079618781e5062216bc23645b591f206dc4c645af818a091418745ad985a2fec1f68c128b0f12f43a08178834b161c45d4149834a052475b45a59e96289223bc43f047504ee8a990af0276418211cc23908ed162651f85888b1f2ed41374589947a171c61a41b7836e06d45ed4587925a06ec47c457d89c2139c61f45758c523e1a2a5c65f0cc22e722a1c65b12cd14a60a290ae892f3cac857813920c108e611c84fb192911de11c8ca687ef0fdc27d89fc877b45bc24b9118845b119c08c4127824e38ba0d2ca87027e08b20bccb79034a0ef423b417782ee1ada0a4ce231da103060a48179018105d62e485410759049e0ba8215024d149e6318505188d138e9698a5c87ab2c5c48183d489ab13c48e244d189a215ac2b6914889a343dc2b4910082ff05fc50b88b50a0a22f224fc2af048a2d9a067c0cf01aa3e3224bc5ad22e9122612e92ba88fb28ac72c4477834a39e220bc703001e016a20ac00f215d0f5624b849f12590f2e250849d0fcd0d5e2ea8652860b132c31b8357060a0f2c77384e113610d5e26f84ed13823b9c4dd43058a4e26aa11ec23d09aa0c142768ee71311089e11384e522c9089e334822700ce0d5c2708c3e879731241dccbf11dce310a182cbcb05c32ec47738bc4813b0c1404e89a28427084c27682e087630ec427684df12810ec649f84e114590e5665f839512dd0e6631a86330f990a5e14b842886e3137c4de43478ca61ebc3d8878106e10c1e6b285a5060d0c2629d85d10c850c162df882685f3172c6b942f18ec21afc35980ca85b316fc50142d78cfa19ec1d8422989ca26e2113c49d09322fca109c95309be255a0d4c49309322b120cdc65d082d030e32e86271f2900f606680c3007a23220c7c65d0d75062e2e085bf118500f6061803d0c72001c31386530f62235482c8cbd11a105e60a48cd709c224320a4c8b5197a22c201ec03d018618e400386270ca6066c3d74147893a23f2092c49d115d04262df8ab6807b00f417a80c30ffa18e492d87e3021206a446c4109800e194c3d78767091a337c1ba8c9b16864c0c22788d507fe234409083ed08ee416a061c4a1007901de1fe8034807b033401e88c9000e042401e80770186195c3dc869f13b60a8c3b8894a818701dc01e84870cba001c92c80c314ce13a453240c3800e030c31685c91baa298432b87b90d3e1ed430387af0d86276c52f82a31b26257c53a81e708e2048c5378a63073e0f2a061c6570f5e1e040618e5914d901de01e8077000e195c3d786271296335c5324077807a01dc2df8a6480ef00f403b800705f2084c191879d03521bb42b24077807a001c03b8a6d0cae1ebc533871314c901de00382f9007a04242e586570f6e1a54191807707d229ac53a81bf161629a2084c03d14c102862e98d43032900f60c5803d000e18e432887af0c4e042405081250336001c31c86510f5e1ee434f87b50df6189c0a381b519ae4b644f1414792762544151806f22f608a44b1847112b9049605089df151a1704466806f129e18e432887b70db619740928147029205e492c40a1831e18e432887af05f2189c0508309033722b466b88d0814302842e4862d0c7219443d6870f0f5e189c278896d07aa335c46886390ca21edc36d81b505ae29e40378f04814318e432887ad0e1e1ebc3aa8399119a1724316863909e225b453b82bb0336049454f82d908e202820c7c2f9031e0bc444a418f85f212fc23e88cc821310e40c58007007a0be485791530212089c178818e844f3aec25d418f85f21fbc4028a98831700f42e4862d0c720be400386510f5e1ed43d687170df61964387818f2132084c20a822703160c1421c82f9061312f423e418b800e18e432887af0e2e29dc4ef818b153e11c4184422783ce18b42e490990c720be400384890772002c23883470fd2089c5424489983a0be44668a7713be0ee4119911f151a01bc7874415807a001c17c818f0c5a172484c821308724adc31c86510f5a1c3c3da86590df61ebc38b8309068e0a8c3f4830514f22a140378228868f0d1c462875914110d1e29d8201045e15d41cf8a008613001c31c86510f5a1c3c4668a7715320aec36c42138c5a392c0b1418f800e18e432887af0e2e00f42e4862d05f2084c6ea8347031e0c1420a85c90c5a375417c83b9097e0c221dccc1d000e3aec88a87ef100a0ee20c7c2f9031e105222cc1150226248a0c7c03d0246) (q (ReplayFast.packedGroup 6 0x1ed432c812301b60af418d822703a206741dc42178b920eb411e80070dca194432d87b50cb2046409187bd0ae21bec5b58ee70ead072e0e587b70d2a1eb43ae86690b7e085c0ce89bd190a175c5d9423d82320dd40ee803b000e1b94091862d09e246fc13d85710dca19443da86590c0e08f427683c9051e2aec2e88ee70dbe0cac5b9428f8bd60aca11ec6e5047a03344ae85d11dce1b7c1958976847b08f44c5427b82320dd400386510f5a1d748c587b50cb2181c091803b0f7a0f240e8827b0ba23b9c9078bf084f72e243b28c4283a307445fc42578b7e0b8210bcbe3177645e45e941dd800e046409186e50ca21eb43ae87b50cb207742b881eb042d07763f5825703ba074212bc40f0b7e171c8bc8a468493458c2b84217860a074426541eb860a0dc20eec5c11dce28ca0e8cc5b22f23112033c57d00cd073617d8a708397196c1138b9a82eb192418d8ca316c904f6313813d0f5e19442fb921e827b1d5436d411992aa001c08c8125a4c2037208cc92112aa124c00386570f5e1d5470f8375254503ee55b870112a502fe21c848a80ab0e643ec85430d7500ee95b803b0246015204fc61f08b20cd202acde300aa00ec06d862d0b920cb421e92a313f237544b986210c261ecc177882b126d01ce1ed83c480ab00ec091807300aa26d406d80bf0a7a395c20385bb013e072c85140bf8076036c05f87631a0619242e4832d087a27e442c862112e60bbc0d8806c817f01544da803b000e0cb438789f90c42244c07d849f1bd901ce428803a80ab10e401dc055120600ea02ac0db0076015436e8d0310b20f2c34740558076240c03980bf01b6172495b8055023102fe0058de30076240c01d8073091a37b444381470b8e049427684f10f8e001c05f80c50166091c03d8533036215c409e849d121502fe01d8073091a13c4975853280e7122c01dc0730642103401d82b101b601cc05f803b07ea0a440ba86490b924adc4fc82b512e64a8c19687b318fe188449b82ee82eb0c84374812e817f002c039407d89ea04540ca406b89e60c840354073a56e00ec15880730076036c003862d0b920ad403d807d0cc64a8c196828f017e1e2c231851481f7416410b407d800e00ec03e80fb024f12fc8a940fb8b9218b41a485ab1a5600d433f84d901f618cc35a407d80e613c431685c900f90466196828f017d01561a4805480e700ec158807281f741644524073a546475c94c811906ea03ec01d87e500e6036c00382af02d2368c10585ff024e2644310832c81f700ec06d8da119c24a640ba403ba56e00ea069c64b03a2091c03a81dd01920daa04fc64b057a368462b81d101f61baa01dc03b06a6378c04f40a587ce0b7c16b409f81b6029404f8d030ec61844288409f814a37b406980070f8e027a069c773048d027e25f86e51f32027a052c0db014a21643b186dd087e01ec6cb83c4814b172401d84f10c5a01f60038d9100f9027e44583b120b21aea03ed0590dca222c10986ba80ab172420a82ca8077379c6f18ded0b920154260833f13f2092401d884707dd00ee08d85491f32027c0028ff52006401c01d81cd04f6034c154870b0d7207aa02ac2570b92260403e83ad0a8237b4124811b00aa005405280790e21015603e80db075a18842a08ded00aa2164105899080ab046c1d6853f0a82001c3e3843f00f6015401688011a2a2e6c404407d80fa095e190825680fb26044238119253210fc03e87111bda0922388c4bd0e21049e09389628bff18cc58a87af0eaa17fa388cf99013e401c759821f1fe914d62768125894204920a3c4a1028d0d4e190840c86170aec18541b989ea06e422c8f1681b7036c01e832106a6103627a812305010d4e01e8de306a50b3621282cc86a7001c95b80db007a0c8412b8c3320b2033432e840c84af17243168c110c320cb20d0c65d1981036e0d08353007a036c489870f04ad036e1a980db1566255495b9287000e27942e3853483430d4c06d895515660684066470f887a1f2495140db81b61c3c25484a514c610e4535470f81b6299406685bf06a625a438e40db8e224adc4fc820d007a4164158891301b61c3a38ec0070ac91c46003803d06a64adc4fc820d0e221c744aa85648e3b4adc00384a518e2256455b8adf087a4a8c10087c912263e8404889e88e3315c45584711800e0d4c4aa84930c7219443d787550f6a196421c80cd256e1c4438c8abb16422aaa38cc5c915ee173c70f8375075a1c4e30984288e23001c1a98955092610e431c86510f5e1d545cd8ac116422ac21f0c3e1128d0d4e09183528acb1594066435386a600f448980f10562174c149870f85ee1cd21a9c3530e22416495b80070e1e18d48b185348e23189c1a99059000e195c3d7916324c2156a29ad2610d750d4e09184f1007a0d4c18f85cd0a6a105630c846a86a70d4c43892b706a61fcc17b8d7684fb09f428682d086a74adc01e800705ee0d4c42384151f650d4e01e82f706a605d4106873486a71f946a182d706a50dc627683708e1f2aac2568ade84531ec465e87af0cba335c114855a8afb4afc2be855a8e1b19f413b46fba4c22c3c92c46ed835e032a36dc9970ab51b660488ac088bb117485b458f8b1e1db405a824a82af055c6b446c399fa0c3a2ffc0290bfe4a743ef8a2d0b7e291a35aca5b24b10f265e28bb10792) (ReplayFast.packedGroup 6 0x1f2159ce1905d10aa606280c70bd10a3e444828380563ba2036c27b056201b40a3427b8a9207cc03341cd9e6607ca0a3c59d028e299431c808f03ce194c3d787810399074619f803c828f001c2e181468397458c35d4147811e079c10981da811f023c02a916100aa023c13d801d028e18dc0e84147811e015412b40d983960d0a047c08f01b20a3c8b184c7156d023e13d8283057a0a3c06c801d00ce01542dd85bd146a313c5e389ad028e0c6c31992fb1dde1ebc14d86c11ad209dc0a5808e828f31843248c4f0d6212640a3428f851e13c4317827b00aa0a0c1548291803a033432e8290855346fc51a428381b209ec092801d050629ea148c21301b90a3e4aa80d915660dbc06641258b7a033206cc27b051e04942e1801d0c6e0fd406c82910ca6173c29c8403111d04962e1827b003a0492147c213051d0a4606c863719bd0a3e13d801d0b8615c45b080dc8507084c33080dc84f7019c01e42758c4e0d1c2fc85f71a45095e3de8ab884a319842ba42498cc61c6a123c2c10be108f626e909c845319742bb42279d1a265210bc65f0f2d0176044805c83d718f422541e38b9a1c820eec3eb023506762f28580807f00fc62b40ed8c921af2030c38100c101ce1b182ee80cf378c02a8073000e0674033876307ea340c36285cf0ff20b2410b816d0cc60cfc03a929f03ba078c2c08393035e06c438d8071097641b490e909b22b6446407682830e49078e40580cd1abe07aa0eecda300aa28d40f191b924b21aec258846c80cf001c0ce8067056201b2033c21700aa01cc003819d00ce177c113812f146a283c0ee422780e6019c02a8007033a085c09785e7048e28d42ef85e508360d0494f81e323721aea0f1c8c11496312c6408c9f190e351a033c07300aa001c0ce821700cd077600381e280cf04bc0038471085210cc31884f903ba283c6d18627019a14e452889dd13b6278c4f382bb00cd077651a918703b9085e0398007033a212c190870706420a920cecde3033907ae322847d046629ec1f68a7e83c7078c2fb86390c85067631b819d019a189c3298a510f5e278c66b893a83c71aec0ed866103d227720cec055033a261c51a812483bb0d040e8cc8d0d75067602a8073033a07441fa8d030b9e13e44f58ab912b60334541869d15a5074602a8073033a27ac55c916112b603345368a8304660aec26b8ad2833b0c642388555033906e62468aac81f712642fd40739bc6015403980fb03720edc00e8ac11692074457284e503b70b3c2ed86ba83a306e403980fb003a23840e885dd0f6a076c21c8ab083b712cc32b41d1969200740e6ce59019906e607d8073039a00740dc41cd803a4bec3d8865b0c4e278c2e181cd1a9627a20e6c9e3003a4bec3d787810872278461e80cc83734bec3d787810a06033207dc05515da01cc02a89eb01f62ae40dc84df15a506e600e857080e7001c03981b916920bdc86f41b980e601545764073840601cc319805502320f72039c20300aa27ac5848072833b0bdc1a6411994a2033207dc5c71571036e36c896280e70ec42b8406d86420d2a032c4e909520ddc09e4055a56e00ee032811900aa0c8c01d83870f3a06e201dc06d00e201b401d800705f6076a02ac11902464a8c06d8055023200ec4fc832d0b920e2c4b980fb056e01ca07dc4350c42216449185f113650156036837500ca001c31685c91baa30cc02a80fa824f472450d411980da240c01d82fb00da001c09340fb8cae17d413a40a58dba03ea036c0db014a1b74324803b10b2319407d80af065a01b40e640fb8d1e1da2052c0650872002a033c3ed03c5019608c806700ca048c4814067833a00ec003806700cb036c01d811901f6048c2e486490c5a1b7466880a5071a01942f682fb0fca13240108087022e04ac302419d823206740918903033a046409181d101f6132406d41d183a216fc24e886883a31274436419d800e195c3db86950b76036c07d8649023200ec091885903a212fc3de81470b82067417d8175264a452c2d39113082633f4174419d920e06741f041d181f6046400385bb01b6192401d862d19a2029403285ed05f607448a984670992021c08787fe83a319242f685bb264a16fc0e884670992021c087880683a3452c204891d1f5d019642c8649004e0bec03241cb8092163a033c1cb257e189c32b925900ce1eba0e5c6270cae08a45b5877924b20bec6d9419d84a228ba0a3c7b70d2a313c5e38251135903ee07d81190246229c07d81190246051c0038119024603ec3de85350ae103ee08c81230076001c37286510f6e1a5407d819d22da34ac35d81cb18a631745fe839f06ca31220e5c5bf17d6275c7438ca8833b03ec08c81230b9200ec06d8007033a072c1d680a50c320b2a0e5cac10fae0dd444586e50ca21ed43038dd70d6626820cec0fb158203ec08c84f10c5a46fc52d80070dca19443da8659024634ac0f586ba81f7001c37286510f721a7c3db86950f6a196408c81230076085c0ce82490f7a03ea0cec1dd0636085c0e886210076001c37286510232048c0e5819c842f074430c81190b9200ec06d823d0596029617d80a483a3077401d80070dca19443dc869f0f6e1a543da86590232048c2e483ad047a085c0ce824901f7074407d825683a32f1c4d68c4f15362e2a0cec1190cb6001c32887ad0eba))))) (q (q (q (ReplayFast.packedGroup 6 0x79c1e44171819a001c66f4159845203320a0c65716061eda082c0070ca61ebc3c780cd19be00f4324865d117e34dc6be85390b7a16c420188d081cb00f400380cd119a0bec07292b721be236428485bd0a72172c23888e125f61ebc3dc878f0d3e03f42e781051196145c6c94105807a0bec4c940fd812616cc465822b203d039606681e701ca23642de8539032a11c447040e585f600f432588cd08e2238407285cf012624f446540e59d4614f4325882d0b0503761cf899e816f02dc32a86f081ab187c2ab835e814f18d41ab8572812b001c0c7409386560b8203dc00701b900261078647001101a6179805995e203e416a9132805b02e40d78105005900e601c858b038500de2d590ff21f200dc0038049922224d41f68924806f427c07280371e02012482681330dee3fea024c0371e0201247fd814121f60f7c072807a809300dc78080e50d9d00de0498069028a43ec17a90fd027e3fec36b80f301aa03f4843815900b2046c23390f5006e045c13c80491f3a05c404a83ff21f1016658e816d018e421c87e80f301aa2d8c87a8037025a0b2402c8f4125c23e7404a92e521f1016601b816d21e6031c062908721fa067c06a805908ca061c7ce8191012a0c8c053823121f1061e0b690f3018a067c06a805900d2061c053826500d2075c39a825f1631056603482ea81fb01a466686d6812701a40a290fb05ea43f409f8ffb0dae03cc06a8dfd1bfe188c30b862101fa3e74018815905920af415f90f316c643d41298381125e0d4487e819f01aa05c4879803121fa0164053807f04860984126910101260a2c944425381e637f46ff812b199a02e48438171012a43e41b4842711121614861826104a643a20acc069027e3fec98186d681fb01a417a813f1ff61b5c06a805901fa4c0c0d6908721e6031402490fd033e03cc16482bd057e045c0b68265014f43a414383030102029c181808102b20cf4371850684cb090c12f82650e6903f636b80fd02550bd684f82f51e010d6613288a286a3333484340e581c63c04072860d21d50bd636b813f26ae3fea175c6d7027e1bcc7fd42e399324af2163cd631ac219fa03ac0750b490ace86587f4852b0bec14a429d803a39b2147ca1f0cfd0a0e18f817a833b0e4c0ce42598656096213ac9510f4a2a8a127c5010faa25ea04ac359080a0fcc3518094820b187c31081048497125424788d6848318a41b1421f89f2340a00bc0170f19081600e806d05e907de4b281f0821b04344f841d98892141410b41cd8fc211ca0dfc1e700cd02a6325862d0cca02a415e879e8373001c2b84195800e394a0c1c65325f618d46154181a24244bc8898faf2156000484840738c26188403986cc81b7001406d89f2822b212418b4113864a2bf418b40fb83b20b1a03ec195032203d463a4061800e007e1e5864b003d00ae029804d0685007e2a4802b064603ec00f80670562014c2bf87bb01ae059a00fc02b003e0bec03083230c5e058c30d80ef00fa363403c4061803e00ac03080fb06ea0fa432b87af0f0234c43db8695141e09d42e18329178e313c4878c61037e16a207dc02b0646172c00f84f50c5e49d41af406186460fa42e5862f091a1a6464d861b06ea30446f8835101f500ae2a48a35003e00ac03080cd0cba044c26f8346822709d40dc925880c307a44f1402b8a9207cc03382fb21bd007e1e5816d003e19c4191831d064206040c382fb0a9207cc31790df1f6642bc295850901a206fc460843901a60ec200fc113022a0f2c3178549003e1184120802b05f6018448b88f71fd60f2c0e68183056507363e280cc80c315241e5801f08c200ac17d862f022a13d472588f70f5207dc10f8115236201e405780608057044c31781cd0bc20a3a00fc3cb09ea152400f839b0c3600ac03387bb03e500ae27a839b089e045417d829d040a2df4431401f822604541e5862f08be00ac48b88f70f3620e401692570a92117c1e5802b039a0bec08a8917022618bc1ca88f71a8615240fb90df003e0b8c92f8163092e14220e6c1cd00cd00ae31783cb022a044c22f82410a921784147802a848319946fd824080570bec2f085e309ea18bc2a483dd00560a0c12583e101660bc437985df05d618743d4911521be448c899852b1692093c19589dc87c3045427a862f236203bc3d4821f9e56437c10f912287bb117c27a8b7d022a18bc41c8db512dd0a3e0338d19051e0a0c6da43cb80da00f21e4c01d03b50ee6649820116890a8e00386330d7508a626f822884b30a8c12c43b7a392498a188c5af02ca0c4204ec09d02921adc3818225043604cc75f43b1a1be3ecc88a909504a644ca160c2c123cd0e761738ccd021d0e661649133222a405c6479094870343dc20c90fc85c3007436f411f977a2f3c5ed8be505c22fb206cc5cd023e03621bdc61f17ce116a1bbc7cb12450dc632a80b70a31054656c896113e22afc54480cd255205421a2c53b06890dbe1c38c3286d7192c75192b71252014c72e4365885e486c1f843638c562b1a1a5c34b118d0d4e1f690e283db18a40f6417588e205d21a5c5b511d90d2632d866114190d1e0f489e686831c141ff433586f62aca198c591088a124443e43058cb64b1a170c4a30c760e7c280833085bf192445942d79736238215dc50518e5090615e8394813709041ce407d8136) (ReplayFast.packedGroup 6 0x138448489351222249449c83c107760f0c2df840b0e9a1b1c1d04031805217247908001087211c401890a9007224241e083bb226e486c8a04039827e04e480881dd20b500c602980bc8053014c01480bd007200a42e48f21006203040299171087e00046f180a300e63eea01cc2fb005100c6014807702ce1724316803100ee014c06c8f4d1de2000402481670b9218b406781b50baa036c75b811b084213c426a8e9d0a6600e403940db9de2041c0b781491e323b7a06cc001009200a403b805301b2041c09f8149217e030478c88ef20fd036601480c101b23fcc000843900a6046c21084f10a662e14751842b216607245fd83b5217103660008049005201dc0b3843f0872051406080d909e214c408d903081b3033c0da85d50b9218b471d8d91063e033c051807501b201bc5fd40d981b201bc61640d98d160fb42218a48819f27544df83ed135d00e601482fb087e028c2e4843900a60fec30984bd07e208b401c40c180ee059c2e4862d0063203c17d402980ee172479080010872014c79590af229e012424b8529027e454c80b8051005203cc1f783f1199e023404f402984f2046c21084f11f6614cc0288741227a129c2028bfa800301dc02985c90c5a146c02a800702ce00a4126816303de378c17d8f2b215e455c0cf87090062405c08d8117059603d41338263000100c67d98031215e30ec09f8750817b340c17b402980a600a405e8d03007902f6014805308720a9433e8533097a00a402a862d0b9201dc0038167101e1cdc0298d0308e20b2c70e83fb086609f43098f09082e0fc201ccff3001e0012014c0550872002c06c80bd007249c4060843900ee001c0b3805500a6033c0a480db005214cc23f84d90966088c3f585708053002c6958007091a00a206dc5c90c5a13c406a85331b220fc407d845c819f02f401c84390016036c32680ce81b7001c24280db0446040c26740db800e416416b40cf80aa01dc003816700a6172427880d50a660fc457e81fe807302f406080550872002c39b85c9000e014c316851b0a7a3a8c0558375022613c44e185331b22374424680510ca21ed4303813b079a036c3e582f7025a05a48578fb3021e033c01c906081b7001c18180da8277001c26587eb0e31044e2e4853d01563a8c02a8439242d02f621c836b0872002c06085c900aa090c6d0807700a6044c06c80bd00aa002c39b80070f9648640b4833b027500a682c8028827712f423f903102fe09d205ec43900aa01dc00381670016030406c85c90486368419f87370c5a13c406a80ab03e21f2c0ea8169017a17cc3c5839d073102f62e4805509e2035405e83f0818310e40058055018203660278792818300f421c836b0872002c01e85c900aa090c03b800702ce014c08980d91c760c9406081491e32440a060c439001601dc003816700aa1724029811301b214cc69586270dc2035432b83f10f5e1ed43d883750c0e04ec06092588277062c3f591771265036633e80d9261d044e003848d05c614ca081c18b0ae103662e4862d0edd02ae73d846a80ef10e423b810280e71c7c27180910a4d01ae2e081b880d30af40ab405380a602342e4806925d6142c35f86ab0be501a603583fd006a014c6f1808d087217bc09d806880d718b402983fd006a058c6f1850d035e02cc1e3808d0b9210e42f982a90a5e078c8d687090a7a07bc11d826305f6060424582d513860e8a029c05300e613e40358ad9157e11c45788449068a0332035c06b06e210e400585c90c5a17cc9758431035e0aa429692b7051e090c089406b815610e403b81d300a601cc1fe85c90c5a14b42f992eb035e06c4297803500d61f1c3c588fb1f6a044412f40ab80ee053c0d781d30b920aa495b82431a9e01ac029807309f2054203bc08d0a1a0d4460385e70d1d014e2968055011a1724055807703a64bac06280c7035e01ac39b84390476014c154813b0be5014e21c805524323a8c1b58053122a0e4493c80bd8bde105a03bc5c9048611c4285850d06a210fc03b40ab811a00f417585c900aa090c3168439001610dc97581af02260a3a03bc86701960fd414c407380e602f405c85190b9e022c044823100e602f405c8519067a173c03b905f056d01de03980bd0172146419e86630042008c2e4862d02c601dc16580d9015501de1338055108101ce2e7833d027601dc1708439086e10fc0348cc3086e10e428c847105d62bc43a382f304a501a6296862d0eea17240d8850d0caa099c18d826b080e0f1c95b828b0c3e01cc574806885c30cf431685c90b9e04ec03b82af08720a84297852d03621e2c47d811111bd04ee21c83fd006a01542e4862d0276099c8d6413b827600f432a80550b9218b4296877505d6002c170413b80aa486409d8ea300a610dc0f881d524f104ee15780550912001c1fe85c90c5a33dc29682a10a5e1e2c0d8846f02760b9c3e288e486a3142c28684cc867b173c4324303842641642b842f5819a174457c42eb8a1a2164347425984660962171c4f109b2229c982886e85c3090c4e2811285ab0b8c474428b8676144c14542bf864a38ea145c36d07590a1e29f83ac82b32afc57c815915b1099627685c709dd097e4888d3b117500068999095215e445489180011f65094e268883c8487075c39f4231a5660c5a0e1c10d1bb1063e2e9807c830f)) (q (ReplayFast.packedGroup 6 0x1e3c04280830002074c1fa87f90b9e033441a81d58a7616e20e9c7af00ca1d9c0408085108a274441441cb8e2e020404188170616206a0e4c83f000e325a0dfc86b105106e6314855e82db0004032415b8b7e21e209dc63701cf056c249898481b304ec06c816d12c604ec07380d9037206fc0e48c5d09ca1ac43d7874907562eaa0e4c06101cd06fe0dc80e7027603640308ca6837304ec06c824d0372381c3d78749025e2a2a0dcc13b01b22f4209dc13b00ce09342a481f2827704ec00e81b90c66196c2e284ea827706e409d8a7714c2171431381b90c660ccc032830d152506e609d85c503724b2c0df8499150106fe313865b0b8a156c3e8872b25964c64719852100c906e609d81b9003a06fc03284e50a461b2c47141bf950213942918afe837318cc32987ad2316171432d86bb027601942728a7b036f147c28e8e32827718cc32d85c50276051c00e81ca8277093409740e781b204ec2a68065159e1ac43d7875501ce2b0209dcc330b8a01c496540d9800e01942e2925b0cae1ebc3dc87810e2e1e3c34f813b037230cc27280d900c20eac53d8abb16aa2e54532804925560fd42e781b681b303645e041b9a4b617142b2413b8b8a051c8b1813a836f03340ef815681b301b400e83f50b9e05b4066865d02fe195c3d7878f1c361e8c1158da11a6e253440e80d9186505b60db81e702da023a0dbc16d028e00742e281db09ce01920c6c99f165e2ef4617818d183506d6394804883672af47f441a5836e06920d0c66309ee0afa04dc09b025d06768b59105043a3cea0b4cc830a0205a20cac11b0317035c03e41878fe2333a09bc137009106060d9900f0b86313a093c649063639945b28d03035e049c214417f894201220b4c4fb1381056615685e70be5055e06680071cb105461599282829f170412c41498b7a0a8a0a2c3790669044608880488277061c04741218c6e194483787b68233151411b41138c6e1902087c60b1b8a19b4338866f191207dc1348b251e7d042631081e4820b192c11340278c92009a081c32305e103f600e92fa81f74064072c25d059a17ca06dcca5169902f67608ed10442086c75e89151d7d019604a8de300af033402b8aa715c6001c55b85bf017a019456240bd819a2adc2df8ae30cba039456f882f017a2b7423880f301b62b9205ecae3000e03340728adf00c202f202bc0e515be11c457280cd01f62b742de853915c6001c97d81950f5e079c3c08ab700ae023c0308ac481f7039456f80950b963a345628ea306de0dd42388ae510862b8a072c0e50b2e2b8a072cae3007a039408480cc81cb02540728ae3192e1ebc3c78ae5152a033429d85d10b66024c115901f150103d642c8971048e2c1a072cae30c4e18d40728c330ca61ebc55b80cd0cba16fc2ad40f18b7e34f2072c09507d22564571862715f61ebc55b8cd70199025604a8ae2818305f4288409593d203342e0865d000e02540728adf0c6a072a04ac9e901e2039456f80c1012a136407a866301ca2b7c31a89e9019a001c097853b0ca62a043d782330f1e16cc2e7869b07ea00f204ac0e515be18d404a80cc81eb2b940728adf0c4e03345688229156d03060608adc81e71724155800a81e3171c55b40e588e203944f48add15ca18cc08c40e588e23a8c4f480e501e20dbc00540f1819a17040dc8ae481cb27a406685c115ca196c06dd163054503660ce82488183230483e40bda2c61a0c04740a39afa1e8a03bc31f05621a1203acabd028e3672014cad900522afa039c0b925261fea029c539052d01460f687ae80930124029805108e2236c46f86350002235c46884e503420332029c8df00a211c42cb88da80a30144470805300910146470807311be00e446c80011d76412c92d88db000e0142039c8e111be233c24e803911b2000446b8007162a1edc34a88d10a4a13fc46a4053800230cc46988d70496111402988d900e6356c22b407386fa2342029c5c920d21d5470f837510c2236c06685d1049d014645b82e48093236446f803980920f2c01c88db019a14e42de87f911c206fc0ca404991be00e407288da8073033429c85bd11be0f2c02488cd1c0e1ebc3c7805111c200e42e880fc80a3033429c85bd000e18d48ca81e702e20414468808f06fa0fa4469404991be18d406685390b7a0f2c00391951c0e079c3d7878f009223841fa85cf0b6608ac6d088cb0f4603c445f404991be381c3d7878f019a14e42de80070c6a46540f380390ba208d42d9403991be18cc08c88be80630c6c3f6402982420332007caf11d360562000c00100ee10e402985c90c5a3c84046800f09e64264005828106420c8c681853300ea0bec018911106963c9485480290272014482d83ef07e203cc027892280630a0419185c9009216b4014805107e214fc04f858680531ca45d68cc7015a2e64929400f800249ac2e48f21000210e40078abd091601ca007c0770b923c840188eeb1e4a07ec014843f000210e431684f113860d9c3a0924d1e723a6401c83b31e62003c17d40399212267c5fd81b501222ef426a8a28806300a42e48f21000210e40298031007242ec05189c30e8242d41dd8c130a0a30ba051c11b157a3fba01cc0530872000401485c91e4200c401c813f028a2abc1e083bb00e613c44e185330e824574116902280e7046c25e902a8073) (q (ReplayFast.packedGroup 6 0x2a2417a868c81b7192406d40d187ca144205ec03703922bc2056c0cd13da170405680cd0cba01ea056c001012a20dc61984e712ba006c079409d8c9200740a0409787d2006a025c65f0ef900be088804b086a00bc23883a7007e025c0968001003602740038af100e206742b4856d22163c1c2f781ca813b01c4255404b8036012c0008c71096e02740038aae813b00bc04b812d00360272025c471007e006c00083af18e212dc17b804b22a5027691b85148097001c2cc8af0805f11c42e483ef24320fc43098401012e006c00081310b920fbc69a83f10f96248c025862d0c3e184c0d486af04861e0c00d8001005e016c0d083fb050a06bc18b405b829a0fea017c5c907de34d41f887cb1246012c316861f0c2606a4000802f17b204d4056402f805e17241f780011a6a0fc430987cb1246012c316861f03521abc04b812d02e500be00081670b920fbc19f83f10c2634d43e58923009600bc316861f0352025c096803f160e0fec0cb81b1085217bc0bb86b700b61c0c04e80d1038202f4074810a82e718240bb895082630ebc0ba40978b9248541f886130cc618b41f783f10c3e025a06dc9271a0500fe000862d025a036c097803f05f60b7a06dc001003601c4098800115c6489400d854b1d3630cc06d41318002006c61981de825b172464c847112e50446000801b0975036e10f86f480e70e14143401b8b9201cc06d8111024617cc2f38f470c42187c746801b0cc618b43e58cef0352025c17d82e9025a06d2088c07300020edc1fd40db838a01ce323801b0c9200f43098f47000217244e1846b0676010e3238af10c920bcc3f78253006e1a4406d81be8037172400d861308d6191c324800103060e1c3e5861102620edc90d84bf05ee0f548a8905d0902450a00dc183070e00042e4801b070a0e34331862d08520fec2f291c90a2249040d8888303460cb42a0802d08d2119c3c581108037172400086630c5a187c3118451008611ac0b980730036264490a92cd05ee06d20d4c04f0345060e2e481830bde076c3c341a38cc647fa0c1c7131c59059e06280c98192179c6c540778c4e060a02ec53d00ba3d1c03b874500ba0154325801d00023a8c02b8903125215e492e850f02ce45cc8ab82db03fd01de02e853d0c9600042e48ea306d60f1c4e180ab125234a403b933d074501763a280011866078c3d8862700ba16ec0c1cd2b09dd017600e81e3000230cc0d480650f5e1d540c18ea30a7a02ac103862d0c9603342a885cf237611340d18585006a1ce402e83d11b7e0ef20c1cb47159e387c1ba8860828b078c3d7801d0c4e156c2b88b60826f07cc047407f80fe4bba08cc07f0d4d03fe62f8a3704662e32075c53d1c5a0e0c046838b10a6192c316853d026e046495b83d301de2f5c2ac80eb01fe03dc0da4137811a192c316853d07a24adc1e980ef07060e2c4298bd7026e006c174413781fe03dc09b403383a615240198183156218cc0b8808f00c205120c1c549006600740c187ad23162ac40668aab2162141455241d383ce074c3d781e2830b0004093417986322bf41874145828a153a0bac4b902f1029e56d80a715b100961e385c9004a098415685f2814f2a9405381850cc605d434d84d91bc64bcc0efcda302fe1e520eecda30e7905d60bf817522c607740ef843283bb029c0c2817f011e05d48b18471000e07741fd81df89f218dc8ee806483bb17bc30986491c5a3c241ec83db175d076e33e834e830b05d45698de301b2279a076c0ed00cd05d60008439006503b66f181f28183000456940a7814e030455a8ad31b4611c40008ad5141e18d40038cc4818329fc0038661156a170c2a486370ca61aec3d78d9b04261e041f4806105d9029e0ba80a724c200cc5108bf10002171c0c28c0c814f029c01e86490002340c21a80c0814f00f4324801d1af221642388d03146a05f40538c41191a322c31a86bb09ca10ec64040a787ea173c238801d24c2033456a85390c6a029c35d81fd01da084a0bac03d05f605d20ead2e30235072e0e58219044a44220e5c6a5224d01d655e801d00e9036e1dc84fb01b507261008a72837f455c2b6914482e70fec0b9831907c906ce21186ec834b0bec0adc11b034a06ca07ec62b0e9d02166d580f081072afc4b0809113e10206005896280ff033403f883f000e020c448407f907e06fc19f803d00fe02040e488ab01fa1ebc3b3889f010a000444c89d1111901fe41f800700fe020e3c887b1192d01fe41f81bf067e00f40e4815b106a0204042808300fe228443b80fd0b7e1ebc2db87670c024644442407f907e06fc19f803d0c96001c042807f010618b429e92b7040e072c33282bd0682445c1ac8fba839720fc0038085010649148dd911682b70214041853b1dc2056c2db41c988e220d40e487af0f1e20fc0df833f007a03342628085010607520dfc1cb107e207c0ed806d109e18e40df81de83b706fc0ee883e839706fc41f81db000206fc41f81cb107e02044498a591139078e00e8c9683bb03f40ee884483bf001c32941dd907e00740df87f902fe35b441a41db88e22bec41a41cb800e4bea0dfc81f037e1ebc3b3878f039602040418885113e21dc8c8860101e1072e41f81cb03ce074e3c081568397019c41f41bf83961ebc3b3862d0b92364426c8081010a06fa0e5c7af0396) (ReplayFast.packedGroup 6 0x18b403a40238cea18b433b862f0ce635740d382c68043004c00880e3084a1102009c0110cea1eac299401180860044011862d0c5e0e3c01980210025004631786e10022008c00180868113000c33985f2810f38d41128e7c80fb18bc08d4015802a18bc3708e44808718bc37040238c5e00543708cfa802b18bc05f8070800b081437c4003802a001431688711a02001c00181f3021a338a00ac62f000a18b41c7801480430f0c1df8e62802b0014019862f091612f4009ce5f078239f2002c0150cee183c93b80bb017202bc04380210026022c01180890c5e203415b82550592064c8ea812b023a354c6a28cd51a7200140aa8d3e802b01f400a80071c910056021807d05ee00746e380ed05ee18b416e812b1c2600543f891d51bde085468040438c5e01f404c86750cee19cc47880eb05ee00746e3804302360b1c07681ad0362367c73f816f064e05a2021c2f7003a371c33a86770c5e010c97181ad01db360c0768048808723c4316804281d719dc1a6407d81ee012433a862d0cee18bc00181f301d6043407a8ce305fe065403e8abd1a9103d66d282f70cea19dc317813f01ea35240d6812903a903de31680f70006043207bc0030c5a07cc79a82af160d03d6316862f027e04e469c81871ad503b633a86770ce604e40998d01264e0b1a075c62d03e6070a074c10d1a91021604288fe81a318ac27f844706b502460dc80910d2e096a019caaf01a22aa401983ca81cb05fc1b940d18002158438a8aae818712640904099819a026406880a903c61ebc61980c281a3032c06880e1815200dc01f40d18152078c3d780cb013230cc31380e10196026406380e500ca129406840e5808e001c04c80c7158a2a440bf814081c3273c32e900d0ab50346023800700ca256c0a08a96819702a4068802501950376254856e81a3032c0f187af013230cc31381271b46034412b855a81a3078c3d78627024a156a065c627013230cc0f187af025e00fc40880a5885a036420d4099814a02a40f187af01a2216436e80c718ca000427986630646040c0b182f90006032c4b280990afd0346068801d000205fc51a8d9b0c4e156c09e8c8d06fa4afa068c01d0002189c3c086810b12366c2ad865f0bfa319c05381991861029605481e30f5e189c00080a5100635e442680d0814b02a442c80c7014903462ad808f03ce078c3d7878102ae095a063c6490152191c57880d100c6031c5b68aeb019a0cc421c8aae81a3000403140c7818e2b32031c063018f1924054c047007901a629b853b1965018e0388649159a018c034802b15d501a63238af10a6e164c3778abe80c7191c5788abf005e2bac29b85930ddd016e33181e10421011e6f1804680b3001c06680ad15ee276a026c65f1c15011e01780ec80871fc40334037801e378c0008627007a078c3d787b1006e010c3568da309dd010e33084b4806f00046f1803d00ae001c33380370c9205fc0264037805a00046f1805702fe19a400380cd0b7e0484560402d805a00ac012c0251a0500b60078de3000203a401580251bc6173417d864b00ba362495b8ea3000203ac494800b0af203bc082815a8057378c00782f3007a0094000802b01f20fdc898402b9bc600946c4810b1bc6003c179803d004a0f1c95b8407041a184c29f83fb006e2bc407c8059226637742b59134804b011c3a280250002108c2884025801e0f1c2e68973004a018c6fc80d11bc602e406381b101b600f4015802d04e6010c30981c480870f1c3318de3000218b48cf83a700861f3c31280f706f6016c27b402d9bf2378c2e6873b05e6193c0da402b836202cc1e385cd080e0fbc1a1853f00561f240c4802c80c7003c00085cd06460094031840707de184c287891d038a09b2031c0010b9a099c2f9842300c614f490180630a7a037403440638b9a099c2f9867101a20004316919f00c61894348850e80c71734133882d01ba378c21185f30ce203441e380010c5a18541bd87cf0a1e158c28885df0416018c123803d01510376000887e81a30004211887b0b9a188423580010a1e11c4034c06300020eda031c3c70b9a05641058de301ea042a026c1110199003e00780bd008f0004287400f9bc61734007846b233e011c02680631252185c32582f30af60fe2031c00f008e01342e680bd1bc600041b28063007a01a44e180a985e612dc638860315e101a618d85cd015611ac072833680c70af42e6800f08d602f407d404d86360f1c026820d057a1b0a026c5cd0156467c18d804d05260c3c19b8361079d01362e680ab233e0f1c18a80a8808f003c8cf83830b9a02ac18d924710460cdc4b8823f02c22c1a007c0bd0b9a188429e901901ca184c06886650c5a14f430f8621203208fc02380e1009a02f4091800e808f02f4310853d01a205b4309853f0cca18b430f9019047e0384023804d9bc601a401e40479bc60cec18d83c700021734578806303de0fbc4d48375008e0e34026811f096e31c413b829b0dfa03740ce406395e20cec18d806305de0fdc1798fbf031903463108d69063649dc05e815f12e2002a05ec0bd0c42184c35783fb0636000406840bd830a17340ac83c70412467c05e85df0f0902f62e6818502b20f1c1048de3017904468b192590b7e2a3c0a0895282171fbc05ec2f3007a02f2074caf115f218ec0328961153a)))) (q (q (ReplayFast.packedGroup 6 0x463c269405f989e11ec01040418fa6313a01ac3cb03a60144047832300be172c01a806b05f603bc06b804123aa09da01ac09903c61ec43138021006a20840308ac10c4e078c3d8882114f6017c5598065151e12941cb40618b7a0144047832303c602642a482bd0302318427f823d1871017e0e9806680a309ec0408089010e222c1e581e30f5a462c030805f00a201f403f405f80be021e1e581e30f6215243138a35010e022c1e5864900c21e3c4f180a30199022e1e581e30f62022453d8549146a022a03fc0890a9203640528a8103da280a03ec0d90c4e27cc5848095036e156a030c7af03c60f2a028c0890796036450a81e306920144508405f9612189c02f8061012601f4547807f1531024e3138ac115e601fe70387b1010d01f603e84390c6600cc1bc817080fb02244f18a7b15760cac0a8405f9612022402f8a8f14f62b0419584390066166c03e405f812618cc02f80e71521017e32d807f0e5a1a7c3d880fd03c6017c533409382762b3a03fc3cb003a01fc2b884e913c901fe044801d03c615c43d787ad09d21e048c58a7d104a38cc6c9809315de1074153829f033e10e403f80330b46163461e85d8813b170c045c627010d02260728013004202240a381e30f5e189c49d8b09009902260a385c504260512043ccbd004102062a4813680fb4bec3dc869f2506278a02fc2c903a100d604c8d9b02890036006866d06420ac413b80d7001a19b419082b104de4cf41d281bc801b00341ae8de6801b0cfc0b58035001a19bc1908269021e0642006c3e30602017c12681bd04fe4a8494f83fd0822003408c40778cf21c3202dc09701e5000e001805a8013000c004407580060b02036c00301a501ae001816280b3000c84c403b8006304201cc0030c49004697f8c99052608240f880b50505001601e801100720014008802b000e00e404c80330002037431392710ca21ebc3da865900ca0334056803b0336154c02c403b80160204184894a8073004401c801b0016172401d853d256e02ac01e93491ba205fc109817903b900ee00885c90072006c01d803d048649c40058001006605e444591630e7a12b404a4057856a1a8201cc02b00230f2c00840318006457c393401194da004401985a1008e01b457692fb0f62009e01086271572095c65e4021804e2b640108adb0196025c5698021014e2b6401885950c6a194c3d787810b1a2ad2018c02700422b6c56c80cb00d6009c0108adb15b2032c04b8ad2804300e456c803d15b21a0401381e30f5e1ec43c780cd00421704018805714fe01dc18e82bd173e366c035c06115a9015e56c8021006203340f187af0f0200746988e59049a1e3c035885d080601d2018c0cd00421a0456c802700d62b4c0008c33011a03ca010c0cd15b201f4043805700622a0489f802080af021c0668ad903c61eb48c5801d00722b4c549800115de38cc55a80570a4216fc28f4087819a2b640f187af0f0200e40248087156a2a4c61e86cb006610e402b408794fe01f603e80cd15b20bf400780870cd216f4010408780060af456c81e30f5e1e3c0138323019a2e7c2e590990d02021c8c78144810f000c01385cb21322b643408087190246e40a24087819a2b6432d802700c230cc0a4407d8006033456c81e30f5e1e3c3c0801d004e01f4502831d057a37542dd85c9145a2e7c521891b148a018451d407d8072284c56c81e30f5a462c719850115b22904000807d148501d60f48a2c807301d401c853715b201b400e804715b618cc0338329090500e656c807500da00740138ad500c22b0c01c8567156901f60f187af0f020d1c0ab407595a62b640238adb000e4bec3d78de30cb6189c0008075148e30545828c4480eb378c56c804700022b6c4f38a0f00d5010e1bc84390065009e02480430182009a021cad9028e007402180a70c6e196c1098caf1569011600191be80872b64259804515a6010c00e808f04262ad40f382cf0e8501160008027804e2a4c0328ad9008a226c013916314fe00f4066926103c61ebc2ad8d110b7a003c569404592ae2b640dd8027007a001c5778adb014e12b404e4043804e00440a38b40806300045cb40279bc6009c56c81e3008e2b6c32d87b11136255c4f382651569009e56c814715a6226c534800100ca378c4f3804715b6196c4ab8ab504ca1ec46b740238b7a00c2010c0070ae216fc5168b83001e310200ad16300260514009808f03ce078c3d78781003a00540bf818106fe11e462c8e5918c100561948ad2802700f468183f50c9205f42f2808f0a2211c442c8cef004d0046164803c800b3a8c95b8de3246d000e04480110c5a19dc3398003008a07cc3e181d70c9d000e009801107be00840018107000a00543178abd00e2004406b86a905f5000e0028011000618b433b86731bd2043406b82768043004433a86770c5e065433980030cee008413b80050c5a03a2009c0050022000c33a862d0cee18bc339911f0ba6063c13b8abd00fa03a2002c62f0132173c00984f9000a010c257802315c1010e1468014800b001400886750cee18bc88f818f011d00160218015004601f46ae862d0c5e0014011807d0cea19dc33982c680870f7c00840138026008e31780110cea19dc0c5402181ae0042009c0130022008403e83df07ae008c0218e7f1cfa11d473540438c5e) (q (ReplayFast.packedGroup 6 0x712001c4710052198c00d8003000e192401f82bd1a060a24097817d0059001e00d8471000e215c1074007803611c41698617000e19ec1874007803611c436840038036198c2e581590006185432480088007000c2e581590636006c2388429000e17bc16980b104dd000e00d847100520eac06381270005006e2388029006a006c18d800f005e28c41d5815d0572185c15e8241062610a411585cf019a008432f8075000a01a408980611d5a386a017c01b063600d401785ef038a10cc30b83e4805f011418d85cb09b2003c05984710be605ec2e7822b00ea03347bd806900260e2200dc02f08e200d402e80770072016433e8029025e458c00d869102fa044c05980b9018a06cc27c802100ea033429d8663000a3dec03583c511461cdc0fa83170802045431182b9009e00c40308f8f042e054c03d401b80520fec031801b006d0166062805911460f1203bc0b3018a02e42198a25036627ba02ec0350bde10cc05c84290c2e02cc062805c807300d405980c5017200e42f784290866185c02ec1b3062e337405b4059818a27bc0d78cda807300d401480c500b219f44f781af0072336a02cc61107be0f6c0978ded0166031405c803900b20fec0d983170c460e6c04040598c2a0e6c03140399bda031445182450586036c17981c6806b00a40648471005202345838033006a172c05e8045007249042f980df0b9e204c03b822b03ce01d406680050b22191201cc2a105a100de0f983c4805b05941aa8101005900d6014812f011a2c1c019847100ea03340179163000a16440358f8e805b151c01c402b80aa00b4015802e805b11c403a80051ef6170c01a806b1bc600b4023804b009a19841174035800a170c23880750a6e00a4032804b09ca164c128402d8052198c61987bb22c500a602a8021019a0fb426f843908e201d400080050f3200ca013c3ed00410036066802d1ef600142de800d019a19748b1855d0d262da4014400d801a033401680050b7a3dec01a83ab00aa020c013803700b2017427281ea806b00b47bd80cd000a16f40068035010f0134041c02300ca012c02a863d09ca14043ed4035805a033400285bd0a720c8c15e8b690042033401480550ed60fb43358b710b6d00b60168323006900160028aea80d300140344081800a0692016c005005901fe00280fe80fb00140414029800a00a203dc005019d01d60028af080d700140864067800a3d0a030c00518d5017e00292a880bb00145b74059800a2f6a02ac005157d01460028c50809b001454e404b800a2a22023c00514e500f60028acc806f001458f4027800a2fb2011c00515f1007e00289f0802b00144b04013800a3732003c6491a0605f423882bd0cc635a405e8d9500ea0592002c013000a01740028013000e009c00f806508aa008c00a802109b6378c01e8144804f008c6f18021000a078c3d780270c4e41640264027804200140f187ad2316007c00a8059008e078c3d88627019a17040258064800b008c6f18013000e01540028d3500b500160098007000a01540138015070e008c00f80370ff600848b18e2d00a2017c06a81cf02fe0dfc20f405f870e38b40278376806f008c18c8013000e001402a83870b9238b43c181090081009e00980071d760012003c0231bc6033401b865d004e007c619800700be4bec2b887af0e2e0b64183848680bf007c00a8a5b186601ea02ccde3004501464459271145e09c201bc0230026172402a824302f1009e0118de303c61ebc00f8c33002a189c695883a8047004c0118027006e4162023c9471292250c8d5894480831f2c2a080d50cfa0c42013c0130046009c01e8323006a248201ecd1500b64a72013c01f08aa001c14a4023807a005400f80130046009c0a240358f3a016a013cc3310e6016a011c2910079007e0008013802a007c0098aec803f001c97d87b10026009a00ec49b0091005600e8099002a0fa405481e30f62189c0108a35197a004c55c4015803a02a43248859002a1b74632808f1a32217a00ac065002a007604c809701c1005604c801502fe02a4023800700260fa454b80130c9205044ad40158152078c3d880990c4e0084025801b1469004e1e581e30f6202740098015028e023c00e81e303ce1ebc3c08e59178e00d4028801f0636199400a8147003a023c0f381e30f5e1e0472c82c518ae008465b8c4e802b00d4028801f002a004c2e58059001a001c0118bca803f004c01a8051003e0034547402397862f04061400d801a1eea00fc01514f600840a381e30f5e1d9c560895304260aea00ac013008e2a3a009c035067e00540098015003e001c01a805107d218dc047817f03ce2d445c5401380a20fa40094015803e0054003803500a22e3c2e5866506360b2c62986370ca61ec40108627138e012a00fc03500a2198400a80cd158216f41f4821300f5005600a800725f61eb48c587af0f0200d40bf8023008216f472c81e7011e007c02f91cb0aa22a0202fc51f00c9010662784731715008e066800725f61ebc3c080350b7a39640f3808f0872007c010803309862aea00ac03500a2199418d82c5000e0cfc01e92fb0f5e1e3c34080350a92014402f829d0082008c00a801f0471017e01a8051067e00f415e92fb0f5e1e3c3b387811b7640640a5822b00be39640118e1b03ce1a24047801f0042) (ReplayFast.packedGroup 5 0x9c69a87cb009e016c08b40278012006c091800b0b9201cc19d80170006498400080750dfe00ac1ea8055003e084c2e3806500fa349c9638022803301f40668fa5007e3ee200bc0171a6a00f200bc0090006006c2e48017004e00041c38783065a150402b873f2482127c00c403d8012006c0018017004e0e343e581f9269200bc00cc0090006005c00c402f8632011a00cc01b0b92270c00080190041009e00d85c90f06270c00092a31c5a008469a8243013e010400cc0cd07fe00ec2879171007e446a00bc00100ea006c00b8019254638b4010861f01aa0ea420f9059004d006600d8387005d005e00d808d00b6005c36a8123005d00266f181f300d6012401e80190012050c03c80311df900260018d2b1bc628d403a80050872010c00480548087164c03a403d9bc607cc0358075000a164c02a80cd00420ffc1f690e4803700f40328003004630cc74d801b00e20c1201ec03d00aa000c021405183d2000c02840538cca38ec0144051819a34ac02940478586075c187404580d646f2013c0cd00aa019401391068087003400f8001000a03343438020807f0fb403f4029806a008402a80cd07da137c00285390c520c740148f8305721dac3358b7101e100b6016800480771414229403989b6137c028403780aa000402180048067009402a8033003e084c00a80030002008c002865b012100ce9308032806b000c0114033804a007c00a80650376006c58d872b25b100c60378032805f1664019402d8b3e00ca015c39f006500a631e81d8804b000c006c00d009600a4010801b0046378c0128f7b009a0cac7c040298042137c02a4025801a00040128e9b0036378c04340258002378c032804b00460234026805b002a06ec0e6401b819a16fc02a400f849a01ac0a7400b8006002a006c0cd0cba003c0028f7b0b7a14e4006821309fa19ac00d822b004203c402a401b8006378c7bd865d000a16f410984ef0a720134011831b061e0ae415e80470c7e0cbc36480210006008c18d8665061a111c03282c5007900366f1804d0006008c2e5831b0cca00ec032800d007a008400d8313061e052c15e8c69008d006e01080031bc6013418d86650b9600ec006803d01360194066800f000a14e4011822b1066006c023863f065e034436982b902961b9a00dc02100060c6c33285cb0076003401e8065019a003c0028539004636ec0a5808500a90026002853700d615d42728064800f0de40194003804200a403284db000e000c0338009019a001400d8e3c800f03340048005000e008401485cb0be6173c03284db1b5e006e1f680548013000c0158025007d001e001802b0c92))) (q (ReplayFast.packedGroup 3 0x18a4041400b800e10e401a80050c52196c109855b0eee00d400a801d00c9001e0168025146a002c01080390cbe001402a80070089002e00780030022008c006800b003d004602580250052084c51a8005006e014400f400f80120132005c00f0199002600180211bc6007c0058001000a002410980cd0a7201ac01b807d06720152004c001003613c4004832100a6012421c81f300d602840d5820300da017c0188ef48017378c005806b03e603345b480550b56143c1a98020801700242e4801b1bc64adc75d836b0486002c75188470a7a02ac00881f10f0a00bc2f09229004200ec28780188013378c004801b002e) (q (ReplayFast.packedGroup 1 0x23402d803300060014000803b0a1e0154011807d000e34bc4238ea2800f000c0028001007601d487680cc800b004c003800b087200a40078003000a) (ReplayFast.packedGroup 0 0x128009009a008482c80050036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35961 : (runProg 6 (evenMask 217) (s35961,get4 s35961 0) p35961).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h43 h64 h76 h80 h84 h90 h95 h102 h104 h107 h109 h116 h117 h120 h124 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s35961 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4084,Z7111,(R u1 Z5 1)⟩,⟨(R u20 Z926 20),Z5223,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5665,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2945 57),(R Z6416 u95 95),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4576 u117 117),Z7308,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5333 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2207 43),(R Z5817 u109 109),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3211,(R Z6704 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4841 u76 76) u109 109),(R Z7596 u28 28),(R u65 Z430 65)⟩,⟨Z1459,Z5421,Z1459,Z1459⟩,⟨(R u43 Z2407 43),(R Z6022 u116 116),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3522,(R Z6808 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z684,Z4979,Z684,Z684⟩,⟨Z1740,Z5531,Z1740,Z1740⟩,⟨Z2659,Z6224,Z2659,Z2659⟩,⟨Z3776,(R Z6923 u95 95),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4266 u26 26) u90 90),Z7148,(R u65 Z28 65)⟩,⟨(R u20 Z983 20),(R Z5250 u109 109),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5694 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2962 121),Z6468,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z296 u102 102),Z4691,(R Z7416 u80 80),(R Z296 u102 102)⟩,⟨(R u20 Z1187 20),(R (R (R Z5352 u26 26) u90 90) u102 102),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u43 Z2252 43),(R Z5841 u124 124),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3320,Z6732,Z3320,Z3320⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4876 u76 76) u109 109),(R Z7693 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨(R u126 Z1542 126),Z5442,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2461,(R Z6063 u28 28),Z2461,Z2461⟩,⟨Z3609,(R Z6840 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z716 7),Z5001,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1788,Z5566,Z1788,Z1788⟩,⟨(R u20 Z2686 20),(R Z6288 u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3833,(R Z6969 u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4308 u26 26) u90 90) u124 124),(R Z7198 u80 80),(R u65 Z62 65)⟩,⟨Z1054,(R Z5285 u109 109),Z1054,Z1054⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z5726 u102 102) u109 109),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z6547 u28 28),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4772 u76 76),Z7490,(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5372 u26 26) u90 90) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2294 u76 76) u124 124),Z5878,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3382,Z6753,Z3382,Z3382⟩⟩,⟨⟨Z559,(R Z4929 u109 109),(R Z7748 u28 28),Z559⟩,⟨Z1614,(R Z5482 u109 109),Z1614,Z1614⟩,⟨(R u121 Z2542 121),Z6107,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3656,Z6868,Z3656,Z3656⟩⟩,⟨⟨Z779,(R Z5035 u109 109),Z779,Z779⟩,⟨Z1834,(R (R Z5600 u102 102) u109 109),Z1834,Z1834⟩,⟨(R u62 Z2781 62),(R Z6334 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3874,Z7042,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4416 u124 124),(R (R Z7255 u28 28) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1106,(R (R Z5314 u26 26) u90 90),Z1106,Z1106⟩,⟨Z2171,(R (R Z5749 u102 102) u117 117),Z2171,Z2171⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6620,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4798 u26 26) u76 76) u90 90),(R Z7530 u28 28),(R u71 Z366 71)⟩,⟨Z1377,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1377,Z1377⟩,⟨(R u62 Z2358 62),(R Z5972 u80 80),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3445,(R Z6780 u80 80),Z3445,Z3445⟩⟩,⟨⟨Z637,(R (R (R Z4950 u26 26) u90 90) u124 124),(R Z7801 u116 116),Z637⟩,⟨(R u65 Z1689 65),(R Z5510 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,(R Z6162 u116 116),Z2611,Z2611⟩,⟨Z3719,Z6893,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5196 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1868 u116 116),Z5642,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u120 Z2857 120),Z6374,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R (R (R Z3986 u26 26) u76 76) u90 90),(R Z7066 u116 116),(R (R (R Z3986 u26 26) u76 76) u90 90),(R (R (R Z3986 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4120,Z7125,(R u1 Z15 1)⟩,⟨(R Z964 u84 84),Z5230,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1934,(R Z5670 u124 124),Z1934,Z1934⟩,⟨(R u121 Z2949 121),Z6426,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4632 u109 109),(R Z7333 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5338 u26 26) u90 90) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2212 43),(R Z5822 u109 109),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3231,Z6713,Z3231,Z3231⟩⟩,⟨⟨Z453,(R (R Z4847 u76 76) u124 124),(R Z7628 u116 116),Z453⟩,⟨(R Z1470 u30 30),Z5426,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2425,Z6032,Z2425,Z2425⟩,⟨Z3534,Z6815,Z3534,Z3534⟩⟩,⟨⟨Z696,Z4986,Z696,Z696⟩,⟨Z1753,(R Z5537 u102 102),Z1753,Z1753⟩,⟨(R Z2663 u116 116),(R Z6236 u80 80),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3784,(R Z6932 u80 80),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4283 u26 26) u90 90) u109 109),(R Z7156 u116 116),(R u65 Z32 65)⟩,⟨(R (R u20 Z995 20) u28 28),(R Z5256 u124 124),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u71 Z2018 71),(R Z5700 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6486 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4716 u117 117) u124 124),(R (R Z7447 u28 28) u80 80),(R u7 Z306 7)⟩,⟨(R Z1206 u56 56),(R (R Z5357 u26 26) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2256,(R Z5849 u117 117),Z2256,Z2256⟩,⟨Z3333,(R Z6738 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z531,(R Z4884 u76 76),(R (R Z7733 u28 28) u95 95),Z531⟩,⟨Z1555,Z5447,Z1555,Z1555⟩,⟨(R (R Z2478 u40 40) u64 64),Z6076,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3614,(R Z6845 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z723 7),(R Z5006 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1815 u107 107),(R Z5577 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2731,(R Z6298 u80 80),Z2731,Z2731⟩,⟨Z3840,Z6988,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4328 u102 102),Z7204,(R u65 Z66 65)⟩,⟨(R Z1074 u117 117),(R (R Z5290 u109 109) u124 124),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R (R Z5731 u102 102) u109 109),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u121 Z3057 121),(R (R Z6562 u28 28) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4784 u26 26) u76 76) u90 90),(R Z7502 u28 28),(R u71 Z332 71)⟩,⟨Z1341,(R (R Z5377 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2306,Z5910,Z2306,Z2306⟩,⟨Z3388,Z6757,Z3388,Z3388⟩⟩,⟨⟨(R Z571 u28 28),Z4936,(R Z7753 u28 28),(R Z571 u28 28)⟩,⟨Z1643,Z5488,Z1643,Z1643⟩,⟨Z2560,Z6114,Z2560,Z2560⟩,⟨Z3666,(R Z6879 u116 116),Z3666,Z3666⟩⟩,⟨⟨Z784,(R Z5040 u124 124),Z784,Z784⟩,⟨Z1842,(R (R Z5606 u102 102) u124 124),Z1842,Z1842⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z6344 u80 80) u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3878,Z7050,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z141,(R Z4472 u102 102),(R Z7270 u116 116),Z141⟩,⟨Z1114,(R (R (R Z5319 u26 26) u90 90) u109 109),Z1114,Z1114⟩,⟨Z2180,(R (R Z5764 u109 109) u117 117),Z2180,Z2180⟩,⟨(R u62 Z3191 62),Z6644,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4818 u76 76) u109 109),(R Z7568 u28 28),(R u1 Z389 1)⟩,⟨(R Z1389 u95 95),(R (R (R Z5404 u26 26) u90 90) u117 117),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u62 Z2365 62),Z5984,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3469,(R Z6786 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R Z650 u109 109),(R Z4955 u102 102),Z7827,(R Z650 u109 109)⟩,⟨(R u65 Z1698 65),Z5515,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,(R Z6176 u80 80),Z2619,Z2619⟩,⟨Z3737,Z6898,Z3737,Z3737⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z5201 u26 26) u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1876,(R (R Z5648 u117 117) u124 124),Z1876,Z1876⟩,⟨(R Z2877 u117 117),Z6386,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨(R (R Z4006 u76 76) u102 102),(R (R Z7072 u28 28) u80 80),(R (R Z4006 u76 76) u102 102),(R (R Z4006 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4208,(R Z7131 u28 28),(R u65 Z19 65)⟩,⟨Z969,(R Z5236 u102 102),Z969,Z969⟩,⟨Z1977,(R (R Z5683 u109 109) u117 117),Z1977,Z1977⟩,⟨(R u121 Z2954 121),Z6440,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z267,(R Z4646 u109 109),(R Z7358 u28 28),Z267⟩,⟨(R u71 Z1165 71),(R (R Z5342 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2244 43),(R (R Z5828 u109 109) u117 117),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3254,Z6717,Z3254,Z3254⟩⟩,⟨⟨(R Z466 u26 26),(R (R (R Z4857 u76 76) u102 102) u124 124),(R Z7646 u28 28),(R Z466 u26 26)⟩,⟨(R Z1496 u95 95),Z5431,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z6044 u80 80),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3574,Z6822,Z3574,Z3574⟩⟩,⟨⟨(R Z702 u80 80),(R Z4991 u102 102),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1760 u102 102),Z5544,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2669,Z6252,Z2669,Z2669⟩,⟨Z3805,(R Z6939 u80 80),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4292 u26 26) u90 90),(R Z7168 u116 116),(R u1 Z36 1)⟩,⟨Z1027,(R Z5262 u102 102),Z1027,Z1027⟩,⟨(R u71 Z2023 71),(R (R Z5709 u102 102) u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,Z6508,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4740 u76 76) u102 102),(R Z7465 u80 80),(R u71 Z319 71)⟩,⟨(R u120 Z1223 120),(R (R Z5362 u26 26) u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2261,Z5856,Z2261,Z2261⟩,⟨Z3351,Z6742,Z3351,Z3351⟩⟩,⟨⟨(R Z545 u107 107),(R Z4889 u76 76),(R (R Z7738 u28 28) u95 95),(R Z545 u107 107)⟩,⟨Z1564,Z5453,Z1564,Z1564⟩,⟨(R u104 Z2491 104),Z6092,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3619,Z6857,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z749 71),(R Z5011 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1820,(R Z5587 u102 102),Z1820,Z1820⟩,⟨Z2740,(R Z6308 u80 80),Z2740,Z2740⟩,⟨Z3860,(R Z6998 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4356 u117 117),Z7224,(R u65 Z70 65)⟩,⟨Z1079,(R Z5301 u124 124),Z1079,Z1079⟩,⟨(R u121 Z2119 121),(R (R Z5736 u102 102) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3092 u64 64),(R Z6580 u95 95),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102),Z7515,(R u7 Z336 7)⟩,⟨Z1359,(R (R (R Z5390 u26 26) u90 90) u109 109),Z1359,Z1359⟩,⟨Z2316,Z5950,Z2316,Z2316⟩,⟨Z3422,(R Z6762 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z609,(R (R Z4940 u26 26) u90 90),(R Z7763 u28 28),Z609⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z5495 u117 117),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩,⟨Z2582,(R Z6130 u28 28),Z2582,Z2582⟩,⟨Z3677,Z6885,Z3677,Z3677⟩⟩,⟨⟨(R u1 Z828 1),(R Z5047 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1846,(R Z5625 u109 109),Z1846,Z1846⟩,⟨Z2836,Z6352,Z2836,Z2836⟩,⟨Z3882,Z7056,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z163,(R Z4516 u102 102),(R Z7293 u80 80),Z163⟩,⟨Z1125,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1125,Z1125⟩,⟨Z2187,(R Z5772 u124 124),Z2187,Z2187⟩,⟨(R u126 Z3199 126),Z6652,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4826 u76 76),(R Z7586 u116 116),(R u1 Z405 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5410 u26 26) u90 90) u124 124),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2386 126),(R Z5996 u95 95),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3473,(R (R Z6791 u80 80) u116 116),Z3473,Z3473⟩⟩,⟨⟨Z654,(R Z4962 u117 117),(R Z7840 u116 116),Z654⟩,⟨(R u65 Z1704 65),Z5520,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2634,Z6188,Z2634,Z2634⟩,⟨Z3750,Z6905,Z3750,Z3750⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5206 u26 26) u90 90) u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1888,(R (R Z5655 u102 102) u109 109),Z1888,Z1888⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z6396 u116 116),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,⟨(R Z4030 u76 76),(R Z7078 u80 80),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4256 u26 26) u90 90),(R Z7136 u28 28),(R u65 Z23 65)⟩,⟨(R u20 Z976 20),(R Z5243 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1995 7),Z5688,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2958 121),Z6448,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z287,(R Z4659 u117 117),Z7379,Z287⟩,⟨(R Z1177 u95 95),(R (R Z5347 u26 26) u90 90),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u43 Z2248 43),(R (R Z5834 u109 109) u117 117),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z3261 u95 95) u128 128),Z6725,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4862 u76 76),(R Z7683 u116 116),(R Z488 u76 76)⟩,⟨(R u126 Z1530 126),Z5437,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2453 u107 107) u109 109),Z6052,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3594,Z6832,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z707 7),Z4996,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1764 u102 102),(R Z5561 u109 109),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u20 Z2676 20),Z6268,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3823,Z6955,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4298 u26 26) u90 90) u117 117),Z7181,(R u1 Z40 1)⟩,⟨Z1046,(R Z5267 u102 102),Z1046,Z1046⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R Z5713 u102 102) u117 117),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u57 Z3022 57),(R Z6528 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4747 u76 76) u117 117),(R (R Z7472 u80 80) u116 116),(R u71 Z324 71)⟩,⟨Z1235,(R (R (R Z5367 u26 26) u90 90) u102 102),Z1235,Z1235⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z5865 u117 117),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3373,Z6748,Z3373,Z3373⟩⟩,⟨⟨Z551,(R (R Z4903 u76 76) u124 124),(R Z7744 u28 28),Z551⟩,⟨Z1577,(R Z5459 u102 102),Z1577,Z1577⟩,⟨(R u57 Z2512 57),Z6102,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,Z6863,Z3645,Z3645⟩⟩,⟨⟨Z773,(R Z5029 u109 109),Z773,Z773⟩,⟨Z1827,Z5593,Z1827,Z1827⟩,⟨Z2745,(R Z6322 u80 80),Z2745,Z2745⟩,⟨Z3864,Z7024,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4392 u109 109),(R Z7246 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z5308 u117 117) u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2159,(R Z5742 u102 102),Z2159,Z2159⟩,⟨Z3124,(R Z6600 u95 95),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4793 u26 26) u76 76) u90 90),(R Z7524 u28 28),(R u7 Z342 7)⟩,⟨(R Z1365 u28 28),(R (R (R (R Z5395 u26 26) u90 90) u109 109) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2348,Z5960,Z2348,Z2348⟩,⟨Z3430,Z6773,Z3430,Z3430⟩⟩,⟨⟨Z623,(R (R Z4945 u26 26) u90 90),(R (R Z7768 u28 28) u116 116),Z623⟩,⟨(R u1 Z1666 1),Z5502,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2605,Z6144,Z2605,Z2605⟩,⟨Z3712,Z6889,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z845 65),(R Z5056 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1855 104),(R Z5634 u117 117),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2848 u56 56),(R Z6362 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R Z3895 u76 76),Z7061,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4551 u102 102),(R Z7300 u80 80),(R (R Z191 u76 76) u84 84)⟩,⟨Z1129,(R (R Z5328 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u43 Z2198 43),(R Z5779 u117 117),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u126 Z3207 126),(R Z6668 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4836 u76 76) u124 124),(R Z7591 u28 28),(R u65 Z422 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z5417 u26 26) u90 90) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2401,Z6008,Z2401,Z2401⟩,⟨Z3505,(R Z6796 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z665,(R Z4968 u102 102),Z665,Z665⟩,⟨Z1724,Z5525,Z1724,Z1724⟩,⟨Z2652,Z6202,Z2652,Z2652⟩,⟨Z3760,Z6919,Z3760,Z3760⟩⟩,⟨⟨(R Z915 u90 90),Z5212,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1897,(R (R Z5659 u102 102) u117 117),Z1897,Z1897⟩,⟨(R u57 Z2939 57),Z6404,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4064,Z7096,Z4064,Z4064⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4092 u109 109),Z7114,(R u1 Z6 1)⟩,⟨Z943,(R Z5224 u102 102),Z943,Z943⟩,⟨Z1929,Z5666,Z1929,Z1929⟩,⟨(R u57 Z2946 57),Z6418,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4624 u109 109),Z7309,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5334 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 Z2208 43),(R Z5818 u109 109),(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨Z3228,Z6708,Z3228,Z3228⟩⟩,⟨⟨(R u65 Z431 65),(R Z4842 u76 76),Z7605,(R u65 Z431 65)⟩,⟨Z1461,(R Z5423 u109 109),Z1461,Z1461⟩,⟨(R u43 Z2412 43),(R Z6024 u116 116),(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3524,Z6810,Z3524,Z3524⟩⟩,⟨⟨Z685,(R Z4980 u102 102),Z685,Z685⟩,⟨Z1741,(R (R Z5534 u102 102) u109 109),Z1741,Z1741⟩,⟨(R Z2660 u116 116),(R Z6226 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3778,Z6925,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4272 u26 26) u90 90) u102 102),Z7152,(R u65 Z29 65)⟩,⟨(R u20 Z986 20),Z5252,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5696 u124 124),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2963 121),Z6472,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z297 u102 102),Z4706,(R Z7420 u80 80),(R Z297 u102 102)⟩,⟨(R u20 Z1193 20),(R (R Z5353 u26 26) u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2253,Z5842,Z2253,Z2253⟩,⟨Z3321,(R Z6733 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z493,(R (R (R Z4879 u76 76) u109 109) u117 117),(R (R Z7695 u28 28) u116 116),Z493⟩,⟨(R u126 Z1546 126),(R Z5443 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2467,(R Z6068 u95 95),Z2467,Z2467⟩,⟨Z3610,(R Z6841 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z719 7),(R Z5002 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1794,Z5572,Z1794,Z1794⟩,⟨Z2722,Z6292,Z2722,Z2722⟩,⟨Z3835,Z6978,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4310 u26 26) u90 90),(R (R Z7200 u80 80) u116 116),(R u65 Z63 65)⟩,⟨Z1070,(R Z5286 u109 109),Z1070,Z1070⟩,⟨Z2083,(R (R Z5727 u102 102) u109 109),Z2083,Z2083⟩,⟨(R u57 Z3033 57),(R Z6548 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4773 u76 76) u102 102),(R Z7491 u28 28),(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5374 u26 26) u90 90) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2297,Z5898,Z2297,Z2297⟩,⟨Z3384,(R Z6754 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z561,Z4930,(R Z7750 u28 28),Z561⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5483 u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6108,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3658,Z6870,Z3658,Z3658⟩⟩,⟨⟨Z780,Z5036,Z780,Z780⟩,⟨Z1838,(R Z5601 u102 102),Z1838,Z1838⟩,⟨(R u62 Z2789 62),(R Z6336 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3875,(R Z7043 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4418,(R Z7258 u95 95),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1107,(R (R Z5315 u26 26) u90 90),Z1107,Z1107⟩,⟨Z2173,(R (R Z5752 u102 102) u124 124),Z2173,Z2173⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6622 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4802 u76 76) u102 102),Z7554,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1381,(R (R (R Z5401 u26 26) u90 90) u124 124),Z1381,Z1381⟩,⟨(R u62 Z2360 62),Z5974,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3446,(R Z6782 u80 80),Z3446,Z3446⟩⟩,⟨⟨Z646,(R (R Z4951 u26 26) u90 90),Z7812,Z646⟩,⟨(R u65 Z1692 65),Z5511,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2612 u116 116),(R Z6164 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3722,Z6894,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5197 u26 26) u90 90) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R Z5643 u117 117),Z1871,Z1871⟩,⟨(R u120 Z2858 120),Z6376,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R (R (R Z3988 u26 26) u76 76) u90 90),(R Z7068 u80 80),(R (R (R Z3988 u26 26) u76 76) u90 90),(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4192 u26 26) u90 90),(R Z7126 u116 116),(R u1 Z16 1)⟩,⟨(R Z966 u84 84),(R Z5231 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1945 u40 40),Z5671,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u121 Z2950 121),Z6428,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4633 u109 109) u117 117),Z7346,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5339 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2213 43),(R Z5823 u109 109),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3232 u64 64),Z6714,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4848 u76 76),Z7629,(R Z461 u26 26)⟩,⟨(R Z1472 u30 30),(R Z5427 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2435,Z6036,Z2435,Z2435⟩,⟨Z3547,(R Z6816 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R Z699 u80 80),(R Z4987 u117 117),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1754,(R (R Z5538 u102 102) u117 117),Z1754,Z1754⟩,⟨(R Z2664 u116 116),Z6240,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3789,(R Z6933 u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4284 u26 26) u90 90) u109 109),Z7159,(R u65 Z33 65)⟩,⟨Z1023,(R Z5258 u102 102),Z1023,Z1023⟩,⟨(R u71 Z2019 71),Z5701,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6488 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4719 u117 117),(R (R Z7449 u28 28) u80 80),(R u7 Z316 7)⟩,⟨Z1210,(R (R Z5358 u26 26) u90 90),Z1210,Z1210⟩,⟨Z2258,(R Z5852 u124 124),Z2258,Z2258⟩,⟨Z3337,(R Z6739 u95 95),Z3337,Z3337⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4885 u76 76) u117 117),(R (R Z7734 u28 28) u95 95),(R (R Z541 u76 76) u107 107)⟩,⟨Z1557,Z5448,Z1557,Z1557⟩,⟨(R (R Z2480 u40 40) u64 64),Z6080,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3615,(R (R Z6846 u28 28) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z725 7),(R Z5007 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1816 u107 107),Z5580,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2732,(R Z6300 u80 80),Z2732,Z2732⟩,⟨Z3854,(R Z6990 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4332,Z7211,(R u65 Z67 65)⟩,⟨(R Z1075 u117 117),Z5292,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u57 Z2100 57),(R Z5732 u102 102),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3059 121),(R (R Z6564 u28 28) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4785 u26 26) u76 76) u90 90),Z7506,(R u71 Z333 71)⟩,⟨Z1352,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1352,Z1352⟩,⟨Z2308,(R Z5918 u95 95),Z2308,Z2308⟩,⟨Z3390,Z6758,Z3390,Z3390⟩⟩,⟨⟨Z599,(R (R Z4937 u26 26) u90 90),(R Z7755 u28 28),Z599⟩,⟨(R (R Z1654 u95 95) u128 128),Z5489,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨Z2572,Z6120,Z2572,Z2572⟩,⟨Z3668,Z6880,Z3668,Z3668⟩⟩,⟨⟨Z811,Z5041,Z811,Z811⟩,⟨(R Z1843 u40 40),(R Z5607 u102 102),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6346 u80 80),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3879,(R Z7051 u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4486,Z7275,(R u20 Z158 20)⟩,⟨Z1116,(R (R Z5320 u26 26) u90 90),Z1116,Z1116⟩,⟨Z2183,(R (R Z5766 u109 109) u124 124),Z2183,Z2183⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6646 u116 116),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4822 u76 76) u117 117),(R Z7578 u28 28),(R u1 Z392 1)⟩,⟨(R Z1390 u95 95),(R (R (R Z5406 u26 26) u90 90) u124 124),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u62 Z2367 62),Z5988,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3470,(R Z6787 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R Z651 u109 109),Z4956,(R Z7828 u116 116),(R Z651 u109 109)⟩,⟨(R u65 Z1700 65),Z5516,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,Z6178,Z2620,Z2620⟩,⟨Z3738,(R Z6899 u116 116),Z3738,Z3738⟩⟩,⟨⟨(R Z889 u26 26),(R (R Z5202 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1877,(R Z5649 u117 117),Z1877,Z1877⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6390,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,⟨(R Z4012 u76 76),(R (R Z7073 u80 80) u95 95),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4252,(R Z7133 u28 28),(R u65 Z20 65)⟩,⟨(R u20 Z971 20),(R Z5239 u109 109),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1990 7),(R (R Z5685 u109 109) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),(R Z6442 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z268,(R Z4647 u109 109),(R Z7359 u28 28),Z268⟩,⟨(R u71 Z1167 71),(R (R (R Z5344 u26 26) u90 90) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2245 43),(R (R Z5830 u109 109) u124 124),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3258 u128 128),Z6718,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z473,(R (R Z4858 u76 76) u102 102),(R Z7648 u28 28),Z473⟩,⟨(R Z1497 u95 95),Z5433,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2450 u107 107) u109 109),Z6046,(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3579,Z6823,Z3579,Z3579⟩⟩,⟨⟨Z703,Z4992,Z703,Z703⟩,⟨(R Z1761 u102 102),(R Z5547 u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u20 Z2670 20),(R Z6256 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3806,(R Z6940 u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4294 u26 26) u90 90),(R Z7170 u116 116),(R u1 Z37 1)⟩,⟨Z1032,(R Z5263 u102 102),Z1032,Z1032⟩,⟨(R u104 Z2061 104),(R Z5710 u102 102),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z3019 57),Z6512,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4741 u76 76),(R (R Z7466 u80 80) u116 116),(R u71 Z320 71)⟩,⟨(R u120 Z1224 120),(R (R (R Z5363 u26 26) u90 90) u102 102),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2262,(R (R Z5858 u117 117) u124 124),Z2262,Z2262⟩,⟨Z3353,Z6744,Z3353,Z3353⟩⟩,⟨⟨Z547,(R (R Z4894 u76 76) u117 117),(R (R (R Z7739 u28 28) u95 95) u116 116),Z547⟩,⟨Z1566,(R Z5454 u102 102),Z1566,Z1566⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6094 u116 116),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3620,Z6859,Z3620,Z3620⟩⟩,⟨⟨(R (R Z754 u80 80) u95 95),(R Z5013 u109 109),(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨Z1821,Z5588,Z1821,Z1821⟩,⟨Z2741,(R (R Z6311 u28 28) u80 80),Z2741,Z2741⟩,⟨Z3861,(R (R Z6999 u28 28) u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4376,Z7227,(R u65 Z71 65)⟩,⟨Z1082,Z5302,Z1082,Z1082⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z5737 u102 102),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6588 u95 95),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4789 u26 26) u76 76) u90 90),Z7518,(R u7 Z337 7)⟩,⟨Z1360,(R (R (R Z5391 u26 26) u90 90) u109 109),Z1360,Z1360⟩,⟨Z2318,Z5956,Z2318,Z2318⟩,⟨Z3425,(R Z6764 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z615,(R (R (R Z4941 u26 26) u90 90) u102 102),(R (R Z7764 u28 28) u116 116),Z615⟩,⟨(R (R Z1658 u80 80) u128 128),Z5498,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2585,(R Z6134 u95 95),Z2585,Z2585⟩,⟨Z3707,(R Z6886 u80 80),Z3707,Z3707⟩⟩,⟨⟨(R u1 Z830 1),Z5050,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1848,(R (R Z5628 u109 109) u117 117),Z1848,Z1848⟩,⟨Z2837,Z6354,Z2837,Z2837⟩,⟨Z3883,Z7057,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4524 u102 102) u109 109),(R Z7294 u80 80),(R (R Z188 u76 76) u84 84)⟩,⟨Z1126,(R (R (R Z5325 u26 26) u90 90) u124 124),Z1126,Z1126⟩,⟨Z2188,Z5773,Z2188,Z2188⟩,⟨(R u126 Z3204 126),Z6660,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4827 u76 76) u102 102),(R (R Z7588 u28 28) u95 95),(R u65 Z415 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z5411 u26 26) u90 90),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u126 Z2390 126),Z5998,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3491,Z6793,Z3491,Z3491⟩⟩,⟨⟨Z656,Z4965,(R Z7849 u116 116),Z656⟩,⟨Z1706,(R Z5521 u102 102),Z1706,Z1706⟩,⟨Z2635,Z6192,Z2635,Z2635⟩,⟨Z3754,Z6906,Z3754,Z3754⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5207 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1893,(R Z5656 u102 102),Z1893,Z1893⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6398,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨(R (R Z4042 u76 76) u124 124),(R (R Z7080 u80 80) u116 116),(R (R Z4042 u76 76) u124 124),(R (R Z4042 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4259 u26 26) u90 90),(R Z7138 u95 95),(R u65 Z25 65)⟩,⟨(R u20 Z977 20),Z5246,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u7 Z1996 7),(R Z5691 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2959 121),Z6452,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z290,(R Z4666 u124 124),(R Z7393 u116 116),Z290⟩,⟨Z1182,(R (R (R Z5348 u26 26) u90 90) u117 117),Z1182,Z1182⟩,⟨(R u43 Z2249 43),(R (R Z5837 u109 109) u124 124),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3317,Z6727,Z3317,Z3317⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4863 u76 76),(R Z7685 u116 116),(R (R Z489 u76 76) u90 90)⟩,⟨(R u126 Z1535 126),Z5438,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2454,Z6056,Z2454,Z2454⟩,⟨Z3595,Z6835,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z710 7),Z4997,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,(R (R Z5562 u109 109) u117 117),Z1765,Z1765⟩,⟨Z2680,Z6272,Z2680,Z2680⟩,⟨Z3824,Z6960,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4300 u26 26) u90 90) u117 117),Z7184,(R u1 Z41 1)⟩,⟨Z1047,(R Z5269 u109 109),Z1047,Z1047⟩,⟨(R u104 Z2074 104),(R (R Z5715 u102 102) u124 124),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u57 Z3029 57),Z6532,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4749 u76 76) u124 124),(R Z7476 u80 80),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5368 u26 26) u90 90) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),(R Z5868 u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,⟨Z3375,(R Z6749 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z553,(R (R Z4921 u26 26) u90 90),(R Z7745 u28 28),Z553⟩,⟨Z1578,(R Z5463 u102 102),Z1578,Z1578⟩,⟨(R u57 Z2518 57),Z6103,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3649,Z6865,Z3649,Z3649⟩⟩,⟨⟨Z774,(R Z5031 u109 109),Z774,Z774⟩,⟨Z1828,(R Z5594 u117 117),Z1828,Z1828⟩,⟨Z2772,(R Z6324 u80 80),Z2772,Z2772⟩,⟨Z3866,(R Z7025 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4396,(R Z7251 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5309 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2161,(R (R Z5743 u102 102) u117 117),Z2161,Z2161⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6602,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4794 u26 26) u76 76) u90 90),(R Z7525 u28 28),(R u71 Z361 71)⟩,⟨Z1369,(R (R (R Z5396 u26 26) u90 90) u109 109),Z1369,Z1369⟩,⟨(R u62 Z2351 62),Z5962,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3437,Z6775,Z3437,Z3437⟩⟩,⟨⟨Z625,(R (R Z4946 u26 26) u90 90),(R (R Z7792 u95 95) u116 116),Z625⟩,⟨(R u1 Z1672 1),(R Z5505 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2607 u116 116),Z6148,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3713,Z6890,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5193 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1857 104),(R Z5636 u124 124),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2849 u56 56),(R Z6366 u95 95),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨(R Z3974 u76 76),Z7062,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4552 u102 102),(R Z7301 u80 80),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R (R (R Z5329 u26 26) u90 90) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2200 43),Z5782,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R u126 Z3208 126),Z6672,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4837 u76 76),(R Z7593 u28 28),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),Z5418,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u43 Z2402 43),Z6014,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3512,Z6802,Z3512,Z3512⟩⟩,⟨⟨Z667,(R Z4971 u109 109),Z667,Z667⟩,⟨Z1726,Z5526,Z1726,Z1726⟩,⟨Z2655,Z6208,Z2655,Z2655⟩,⟨Z3762,Z6920,Z3762,Z3762⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5217,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5661 u102 102) u124 124),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z2940 57),Z6408,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4068,(R Z7097 u28 28),Z4068,Z4068⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4102,Z7121,(R u1 Z7 1)⟩,⟨Z958,(R Z5227 u109 109),Z958,Z958⟩,⟨Z1931,Z5667,Z1931,Z1931⟩,⟨(R u57 Z2947 57),Z6422,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4627 u109 109),Z7313,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5335 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 Z2209 43),(R (R Z5819 u109 109) u117 117),(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨Z3229,(R Z6710 u116 116),Z3229,Z3229⟩⟩,⟨⟨Z436,(R Z4843 u76 76),Z7614,Z436⟩,⟨Z1464,Z5424,Z1464,Z1464⟩,⟨(R u43 Z2413 43),Z6028,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3525,Z6811,Z3525,Z3525⟩⟩,⟨⟨Z687,(R Z4983 u109 109),Z687,Z687⟩,⟨Z1746,(R Z5535 u102 102),Z1746,Z1746⟩,⟨(R Z2661 u116 116),(R Z6228 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3780,Z6926,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4273 u26 26) u90 90),Z7154,(R u65 Z30 65)⟩,⟨(R u20 Z989 20),Z5253,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5697,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2964 121),Z6480,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z298 u102 102),Z4707,(R (R Z7421 u80 80) u116 116),(R Z298 u102 102)⟩,⟨(R u20 Z1194 20),(R (R (R Z5355 u26 26) u90 90) u109 109),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2254,(R Z5845 u124 124),Z2254,Z2254⟩,⟨Z3325,Z6735,Z3325,Z3325⟩⟩,⟨⟨(R u43 Z503 43),(R (R (R Z4881 u76 76) u109 109) u124 124),(R Z7716 u116 116),(R u43 Z503 43)⟩,⟨(R Z1547 u90 90),Z5444,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6070,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3611,(R Z6842 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5004 u102 102) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1813 u107 107),(R Z5573 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2723,(R Z6294 u80 80),Z2723,Z2723⟩,⟨Z3837,Z6979,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4311 u26 26) u90 90),Z7202,(R u65 Z64 65)⟩,⟨(R Z1072 u117 117),(R Z5287 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R (R (R Z5728 u102 102) u109 109) u117 117),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z6554 u28 28),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4779 u76 76),Z7494,(R u71 Z330 71)⟩,⟨(R u121 Z1280 121),(R (R Z5375 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2299,Z5902,Z2299,Z2299⟩,⟨Z3385,(R Z6755 u95 95),Z3385,Z3385⟩⟩,⟨⟨Z564,Z4932,(R Z7751 u28 28),Z564⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5486 u109 109) u124 124),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z6110 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,Z6871,Z3661,Z3661⟩⟩,⟨⟨Z782,Z5037,Z782,Z782⟩,⟨(R Z1839 u40 40),(R Z5603 u102 102),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u62 Z2790 62),(R Z6340 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3876,Z7046,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4420,(R Z7261 u95 95),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R (R (R Z5316 u26 26) u90 90) u102 102),Z1108,Z1108⟩,⟨Z2175,(R Z5761 u109 109),Z2175,Z2175⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6628,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4809 u76 76) u117 117),(R Z7555 u116 116),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1387,(R (R Z5402 u26 26) u90 90),Z1387,Z1387⟩,⟨(R u62 Z2362 62),Z5976,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3447,(R (R Z6783 u28 28) u80 80),Z3447,Z3447⟩⟩,⟨⟨(R Z647 u109 109),Z4952,(R Z7813 u116 116),(R Z647 u109 109)⟩,⟨(R u65 Z1694 65),(R Z5513 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z6168,Z2613,Z2613⟩,⟨Z3733,Z6895,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5198 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1873,(R Z5645 u124 124),Z1873,Z1873⟩,⟨(R u120 Z2859 120),Z6378,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨(R Z4002 u76 76),(R Z7069 u80 80),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4200,(R (R Z7128 u28 28) u95 95),(R u1 Z17 1)⟩,⟨(R Z967 u84 84),Z5234,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1949,(R Z5680 u109 109),Z1949,Z1949⟩,⟨(R u121 Z2951 121),Z6434,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4635 u109 109) u117 117),Z7349,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5340 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2242,(R (R Z5824 u109 109) u117 117),Z2242,Z2242⟩,⟨(R Z3233 u64 64),Z6715,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z462,(R (R (R Z4851 u76 76) u102 102) u109 109),Z7639,Z462⟩,⟨Z1490,(R Z5429 u124 124),Z1490,Z1490⟩,⟨Z2437,Z6040,Z2437,Z2437⟩,⟨Z3550,Z6818,Z3550,Z3550⟩⟩,⟨⟨(R Z700 u80 80),(R Z4989 u124 124),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1758,(R (R Z5540 u102 102) u124 124),Z1758,Z1758⟩,⟨Z2665,Z6244,Z2665,Z2665⟩,⟨Z3801,(R (R Z6936 u28 28) u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4286 u26 26) u90 90),Z7160,(R u65 Z34 65)⟩,⟨Z1024,(R (R Z5260 u102 102) u109 109),Z1024,Z1024⟩,⟨(R u71 Z2021 71),(R (R Z5703 u117 117) u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6492,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4735 u26 26) u76 76) u90 90),(R (R Z7450 u28 28) u80 80),(R u7 Z317 7)⟩,⟨(R u120 Z1212 120),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2259,(R Z5853 u117 117),Z2259,Z2259⟩,⟨Z3339,Z6740,Z3339,Z3339⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4887 u76 76) u124 124),(R (R Z7735 u28 28) u95 95),(R (R Z543 u76 76) u107 107)⟩,⟨Z1558,(R Z5450 u117 117),Z1558,Z1558⟩,⟨(R u104 Z2482 104),Z6087,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3616,(R Z6852 u95 95),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5008 u102 102) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1817 u107 107),(R Z5583 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2735,(R Z6302 u80 80),Z2735,Z2735⟩,⟨Z3858,(R (R Z6992 u28 28) u95 95),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4340 u109 109),(R Z7217 u28 28),(R u65 Z68 65)⟩,⟨Z1076,(R Z5294 u117 117),Z1076,Z1076⟩,⟨(R u57 Z2102 57),(R Z5733 u102 102),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3069 u107 107) u124 124),(R Z6572 u95 95),(R (R Z3069 u107 107) u124 124),(R (R Z3069 u107 107) u124 124)⟩⟩,⟨⟨Z334,(R (R (R Z4786 u26 26) u76 76) u90 90),Z7508,Z334⟩,⟨Z1353,(R (R (R Z5380 u26 26) u90 90) u124 124),Z1353,Z1353⟩,⟨Z2310,Z5930,Z2310,Z2310⟩,⟨Z3413,Z6760,Z3413,Z3413⟩⟩,⟨⟨Z605,(R (R Z4938 u26 26) u90 90),(R Z7756 u28 28),Z605⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z5492 u124 124),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩,⟨Z2576,Z6124,Z2576,Z2576⟩,⟨Z3674,(R Z6881 u116 116),Z3674,Z3674⟩⟩,⟨⟨(R u1 Z817 1),Z5042,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1844 u40 40),Z5610,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u126 Z2816 126),(R Z6348 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3880,Z7054,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4500 u117 117),(R Z7288 u116 116),(R u20 Z160 20)⟩,⟨Z1123,(R (R Z5321 u26 26) u90 90),Z1123,Z1123⟩,⟨Z2185,Z5768,Z2185,Z2185⟩,⟨(R u126 Z3197 126),(R Z6648 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4824 u76 76) u124 124),Z7581,(R u1 Z398 1)⟩,⟨(R Z1392 u95 95),(R (R Z5407 u26 26) u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u62 Z2368 62),(R Z5990 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3471,(R Z6789 u80 80),Z3471,Z3471⟩⟩,⟨⟨Z652,(R Z4958 u109 109),(R Z7830 u116 116),Z652⟩,⟨(R u65 Z1701 65),(R Z5517 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2623,Z6180,Z2623,Z2623⟩,⟨Z3739,Z6900,Z3739,Z3739⟩⟩,⟨⟨Z897,(R (R Z5203 u26 26) u90 90),Z897,Z897⟩,⟨Z1879,(R Z5652 u124 124),Z1879,Z1879⟩,⟨(R u120 Z2908 120),Z6392,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨(R Z4022 u76 76),(R Z7075 u80 80),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4254 u26 26) u90 90),(R Z7134 u28 28),(R u65 Z21 65)⟩,⟨(R u20 Z973 20),Z5240,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1992 7),(R Z5686 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),(R Z6444 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z269,(R Z4648 u109 109),(R (R Z7360 u28 28) u116 116),Z269⟩,⟨(R u71 Z1171 71),(R (R Z5345 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2246 43),(R Z5831 u109 109),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z3259 u95 95) u128 128),Z6719,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z484,(R (R Z4860 u76 76) u109 109),(R (R Z7650 u28 28) u116 116),Z484⟩,⟨Z1498,(R Z5435 u109 109),Z1498,Z1498⟩,⟨(R Z2451 u109 109),Z6048,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3589,Z6826,Z3589,Z3589⟩⟩,⟨⟨(R Z704 u80 80),(R Z4994 u109 109),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1762,(R Z5559 u109 109),Z1762,Z1762⟩,⟨Z2674,(R Z6260 u95 95),Z2674,Z2674⟩,⟨Z3820,(R Z6942 u80 80),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4295 u26 26) u90 90),(R Z7178 u28 28),(R u1 Z38 1)⟩,⟨Z1041,(R (R Z5264 u102 102) u117 117),Z1041,Z1041⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5711 u102 102),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u57 Z3020 57),Z6518,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4743 u76 76) u109 109),(R Z7468 u80 80),(R u71 Z321 71)⟩,⟨(R u120 Z1228 120),(R (R (R (R Z5365 u26 26) u90 90) u102 102) u109 109),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2279,(R Z5859 u117 117),Z2279,Z2279⟩,⟨Z3355,Z6745,Z3355,Z3355⟩⟩,⟨⟨Z548,(R (R (R Z4899 u76 76) u117 117) u124 124),(R (R Z7740 u28 28) u95 95),Z548⟩,⟨Z1568,(R Z5457 u102 102),Z1568,Z1568⟩,⟨Z2507,(R Z6096 u116 116),Z2507,Z2507⟩,⟨Z3632,Z6860,Z3632,Z3632⟩⟩,⟨⟨Z770,Z5014,Z770,Z770⟩,⟨Z1822,Z5591,Z1822,Z1822⟩,⟨Z2743,(R (R Z6316 u80 80) u95 95),Z2743,Z2743⟩,⟨Z3862,(R Z7000 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z87,(R Z4380 u102 102),Z7241,Z87⟩,⟨Z1086,(R Z5303 u117 117),Z1086,Z1086⟩,⟨Z2136,(R Z5738 u102 102),Z2136,Z2136⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6592 u95 95),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109),(R Z7520 u116 116),(R u7 Z339 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5392 u26 26) u90 90) u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2319,Z5958,Z2319,Z2319⟩,⟨Z3427,(R Z6770 u95 95),Z3427,Z3427⟩⟩,⟨⟨Z620,(R (R Z4942 u26 26) u90 90),(R Z7765 u28 28),Z620⟩,⟨Z1659,(R Z5499 u117 117),Z1659,Z1659⟩,⟨Z2586,(R Z6136 u95 95),Z2586,Z2586⟩,⟨Z3708,Z6887,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5052 u117 117) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1849 104),(R (R Z5630 u109 109) u124 124),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2839,Z6356,Z2839,Z2839⟩,⟨Z3885,(R Z7058 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4528 u102 102),(R (R Z7297 u28 28) u80 80),(R Z189 u76 76)⟩,⟨Z1127,(R (R Z5326 u26 26) u90 90),Z1127,Z1127⟩,⟨(R u43 Z2194 43),Z5774,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u126 Z3205 126),Z6664,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4833 u76 76),(R Z7589 u28 28),(R u65 Z418 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R (R Z5413 u26 26) u90 90) u117 117) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u126 Z2393 126),Z6000,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3501,Z6794,Z3501,Z3501⟩⟩,⟨⟨Z657,Z4966,(R Z7851 u116 116),Z657⟩,⟨Z1712,Z5522,Z1712,Z1712⟩,⟨Z2637,(R Z6196 u28 28),Z2637,Z2637⟩,⟨Z3756,(R Z6915 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R Z913 u84 84),Z5210,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1894,(R Z5657 u102 102),Z1894,Z1894⟩,⟨(R u57 Z2933 57),Z6400,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R Z4046 u76 76),Z7091,(R Z4046 u76 76),(R Z4046 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4260 u26 26) u90 90),(R (R Z7143 u95 95) u116 116),(R u65 Z26 65)⟩,⟨(R u20 Z980 20),(R Z5247 u102 102),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1997 7),Z5692,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2960 121),(R Z6460 u95 95),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z294,Z4671,(R Z7412 u80 80),Z294⟩,⟨(R u20 Z1183 20),(R (R (R Z5350 u26 26) u90 90) u124 124),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u43 Z2250 43),Z5838,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3318,(R Z6729 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4866 u76 76) u124 124),(R (R Z7688 u28 28) u95 95),(R (R Z490 u76 76) u90 90)⟩,⟨(R u126 Z1536 126),(R Z5439 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2455,Z6060,Z2455,Z2455⟩,⟨Z3596,(R Z6837 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z713 7),(R Z4998 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u43 Z1770 43),(R (R Z5564 u109 109) u124 124),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u20 Z2681 20),Z6284,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3825,(R Z6961 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4306 u26 26) u90 90) u124 124),(R Z7191 u80 80),(R u1 Z43 1)⟩,⟨Z1049,Z5271,Z1049,Z1049⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z5716 u102 102),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z6542 u28 28),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4750 u76 76),(R (R Z7484 u80 80) u116 116),(R u71 Z326 71)⟩,⟨(R u121 Z1274 121),(R (R (R (R Z5369 u26 26) u90 90) u102 102) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R Z5871 u117 117) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,⟨Z3376,Z6750,Z3376,Z3376⟩⟩,⟨⟨Z555,Z4925,(R (R Z7746 u28 28) u116 116),Z555⟩,⟨Z1579,Z5466,Z1579,Z1579⟩,⟨(R u121 Z2535 121),Z6104,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3651,Z6866,Z3651,Z3651⟩⟩,⟨⟨Z775,(R (R Z5032 u109 109) u117 117),Z775,Z775⟩,⟨Z1832,(R Z5596 u124 124),Z1832,Z1832⟩,⟨(R u62 Z2777 62),(R Z6326 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3868,Z7037,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4405 u117 117),(R Z7253 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R Z5312 u124 124),Z1103,Z1103⟩,⟨Z2164,(R Z5746 u102 102),Z2164,Z2164⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6608,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),(R Z7527 u28 28),(R u71 Z363 71)⟩,⟨Z1375,(R (R Z5397 u26 26) u90 90),Z1375,Z1375⟩,⟨(R u62 Z2354 62),Z5964,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3441,Z6776,Z3441,Z3441⟩⟩,⟨⟨Z628,(R (R Z4947 u26 26) u90 90),Z7797,Z628⟩,⟨(R u1 Z1677 1),(R Z5508 u124 124),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2608 u116 116),Z6154,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3716,(R Z6891 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5194 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1859,Z5637,Z1859,Z1859⟩,⟨(R Z2850 u56 56),(R Z6368 u95 95),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R Z3976 u76 76),Z7064,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4560 u109 109),(R Z7303 u80 80),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R (R Z5330 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2204 43),(R Z5785 u117 117),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R u126 Z3209 126),(R Z6694 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4838 u76 76) u102 102),(R Z7594 u28 28),(R u65 Z427 65)⟩,⟨Z1447,Z5419,Z1447,Z1447⟩,⟨Z2403,Z6016,Z2403,Z2403⟩,⟨Z3519,(R Z6804 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R Z676 u30 30),Z4972,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1729,Z5527,Z1729,Z1729⟩,⟨Z2657,Z6212,Z2657,Z2657⟩,⟨Z3763,Z6921,Z3763,Z3763⟩⟩,⟨⟨Z917,Z5221,Z917,Z917⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z5662 u102 102),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z2942 57),(R Z6410 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z4076,(R Z7105 u116 116),Z4076,Z4076⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4108 u117 117),Z7124,(R u1 Z12 1)⟩,⟨Z961,Z5229,Z961,Z961⟩,⟨Z1933,(R Z5668 u117 117),Z1933,Z1933⟩,⟨(R u57 Z2948 57),Z6424,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4630 u109 109),(R Z7322 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2210 43),(R (R Z5821 u109 109) u124 124),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3230,(R Z6712 u116 116),Z3230,Z3230⟩⟩,⟨⟨Z440,(R Z4844 u76 76),(R Z7616 u116 116),Z440⟩,⟨(R Z1469 u30 30),Z5425,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u43 Z2418 43),Z6030,(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3528,Z6814,Z3528,Z3528⟩⟩,⟨⟨Z695,Z4984,Z695,Z695⟩,⟨Z1752,(R Z5536 u102 102),Z1752,Z1752⟩,⟨(R Z2662 u116 116),Z6232,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3782,Z6928,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4276 u26 26) u90 90),Z7155,(R u65 Z31 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5254 u117 117),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u71 Z2016 71),(R Z5698 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6484,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4714 u117 117) u124 124),(R (R Z7442 u80 80) u116 116),(R u7 Z305 7)⟩,⟨Z1196,(R (R Z5356 u26 26) u90 90),Z1196,Z1196⟩,⟨Z2255,Z5846,Z2255,Z2255⟩,⟨Z3326,Z6737,Z3326,Z3326⟩⟩,⟨⟨Z514,(R (R Z4882 u76 76) u109 109),(R Z7728 u116 116),Z514⟩,⟨Z1554,(R Z5446 u109 109),Z1554,Z1554⟩,⟨(R Z2477 u64 64),Z6073,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3613,(R Z6844 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z722 7),(R Z5005 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1814,Z5576,Z1814,Z1814⟩,⟨Z2729,(R Z6296 u80 80),Z2729,Z2729⟩,⟨Z3839,(R Z6980 u116 116),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4316,Z7203,(R u65 Z65 65)⟩,⟨(R Z1073 u117 117),(R (R Z5288 u109 109) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u57 Z2089 57),(R (R (R Z5730 u102 102) u109 109) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3055 121),(R Z6556 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4782 u76 76) u124 124),(R Z7499 u116 116),(R u71 Z331 71)⟩,⟨(R Z1282 u90 90),(R (R Z5376 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2304,Z5906,Z2304,Z2304⟩,⟨Z3386,Z6756,Z3386,Z3386⟩⟩,⟨⟨(R Z570 u28 28),(R Z4933 u117 117),(R (R Z7752 u28 28) u116 116),(R Z570 u28 28)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5487 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u117 117),(R Z6112 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3663,Z6878,Z3663,Z3663⟩⟩,⟨⟨Z783,(R Z5038 u117 117),Z783,Z783⟩,⟨(R Z1840 u40 40),(R (R Z5604 u102 102) u117 117),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u62 Z2792 62),(R (R Z6342 u80 80) u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3877,Z7049,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4465,Z7269,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1113,(R (R Z5317 u26 26) u90 90),Z1113,Z1113⟩,⟨Z2177,(R Z5762 u109 109),Z2177,Z2177⟩,⟨(R u62 Z3181 62),Z6632,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z387,(R Z4813 u76 76),(R Z7562 u116 116),Z387⟩,⟨(R Z1388 u95 95),(R (R Z5403 u26 26) u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u62 Z2364 62),Z5980,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3452,(R Z6785 u80 80),Z3452,Z3452⟩⟩,⟨⟨(R Z649 u109 109),Z4954,(R Z7815 u116 116),(R Z649 u109 109)⟩,⟨(R u65 Z1695 65),Z5514,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2618,Z6172,Z2618,Z2618⟩,⟨Z3735,Z6897,Z3735,Z3735⟩⟩,⟨⟨Z864,(R (R (R Z5200 u26 26) u90 90) u109 109),Z864,Z864⟩,⟨Z1874,Z5646,Z1874,Z1874⟩,⟨(R u120 Z2860 120),Z6380,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨(R Z4004 u76 76),(R Z7071 u80 80),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4205,(R Z7130 u28 28),(R u1 Z18 1)⟩,⟨(R Z968 u84 84),Z5235,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1950 u40 40),(R Z5681 u109 109),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u121 Z2953 121),Z6437,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z247,(R (R Z4636 u109 109) u117 117),(R Z7355 u28 28),Z247⟩,⟨(R u71 Z1161 71),(R (R (R Z5341 u26 26) u90 90) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2243 43),(R (R Z5826 u109 109) u124 124),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3234 u64 64),(R Z6716 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z465 u26 26),(R (R (R Z4855 u76 76) u102 102) u117 117),(R (R Z7643 u28 28) u95 95),(R Z465 u26 26)⟩,⟨(R Z1495 u95 95),Z5430,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R Z2448 u107 107) u109 109),(R Z6042 u80 80),(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3572,(R Z6819 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R Z701 u80 80),Z4990,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1759 u102 102),(R Z5541 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2668,Z6248,Z2668,Z2668⟩,⟨Z3803,(R (R Z6937 u80 80) u95 95),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4288 u26 26) u90 90),(R Z7161 u116 116),Z35⟩,⟨Z1025,(R Z5261 u102 102),Z1025,Z1025⟩,⟨(R u71 Z2022 71),(R Z5707 u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6500 u95 95),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4739 u76 76),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u71 Z318 71)⟩,⟨(R u120 Z1217 120),(R (R (R Z5361 u26 26) u90 90) u124 124),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2260,(R Z5855 u124 124),Z2260,Z2260⟩,⟨Z3341,Z6741,Z3341,Z3341⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4888 u76 76),(R (R Z7737 u28 28) u95 95),(R (R Z544 u76 76) u107 107)⟩,⟨Z1560,(R Z5452 u124 124),Z1560,Z1560⟩,⟨(R u104 Z2485 104),Z6089,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3618,Z6856,Z3618,Z3618⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5010 u102 102) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1818,(R Z5586 u124 124),Z1818,Z1818⟩,⟨Z2738,(R Z6304 u80 80),Z2738,Z2738⟩,⟨Z3859,(R Z6997 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4347,Z7220,(R u65 Z69 65)⟩,⟨Z1077,(R Z5299 u117 117),Z1077,Z1077⟩,⟨(R u121 Z2117 121),(R (R Z5734 u102 102) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3079,(R Z6576 u95 95),Z3079,Z3079⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4787 u26 26) u76 76) u90 90),(R Z7512 u28 28),(R u7 Z335 7)⟩,⟨Z1358,(R (R Z5381 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2313,Z5942,Z2313,Z2313⟩,⟨Z3415,Z6761,Z3415,Z3415⟩⟩,⟨⟨Z606,(R (R Z4939 u26 26) u90 90),(R (R Z7757 u28 28) u116 116),Z606⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z5494,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩,⟨Z2581,Z6128,Z2581,Z2581⟩,⟨Z3675,Z6884,Z3675,Z3675⟩⟩,⟨⟨(R u1 Z823 1),(R Z5043 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1845 104),(R Z5615 u124 124),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2825,Z6350,Z2825,Z2825⟩,⟨Z3881,Z7055,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4506 u124 124),(R Z7290 u116 116),(R u20 Z161 20)⟩,⟨Z1124,(R (R Z5322 u26 26) u90 90),Z1124,Z1124⟩,⟨Z2186,Z5769,Z2186,Z2186⟩,⟨(R u126 Z3198 126),Z6650,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4825 u76 76),Z7584,(R u1 Z404 1)⟩,⟨(R Z1393 u95 95),(R (R (R Z5408 u26 26) u90 90) u117 117),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2370,(R Z5992 u28 28),Z2370,Z2370⟩,⟨Z3472,(R Z6790 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z653,Z4961,(R Z7838 u116 116),Z653⟩,⟨(R u65 Z1703 65),(R Z5519 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,Z6184,Z2632,Z2632⟩,⟨Z3742,Z6903,Z3742,Z3742⟩⟩,⟨⟨Z909,(R (R (R Z5204 u26 26) u90 90) u117 117),Z909,Z909⟩,⟨Z1885,(R Z5653 u102 102),Z1885,Z1885⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6394 u116 116),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨(R Z4026 u76 76),(R Z7076 u80 80),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4255 u26 26) u90 90),(R (R Z7135 u28 28) u116 116),(R u65 Z22 65)⟩,⟨(R u20 Z974 20),Z5242,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1993 7),Z5687,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),Z6446,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z270,Z4654,(R Z7366 u95 95),Z270⟩,⟨(R u71 Z1174 71),(R (R Z5346 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2247 43),(R (R (R Z5833 u109 109) u117 117) u124 124),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3260 u95 95) u128 128),Z6720,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4861 u76 76),(R Z7676 u116 116),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1499 u95 95),Z5436,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2452 u107 107),Z6050,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3591,(R Z6829 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z705,Z4995,Z705,Z705⟩,⟨(R Z1763 u102 102),(R Z5560 u109 109),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u20 Z2675 20),Z6264,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3821,(R (R Z6944 u80 80) u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4296 u26 26) u90 90),(R Z7179 u95 95),(R u1 Z39 1)⟩,⟨Z1044,(R (R Z5266 u102 102) u124 124),Z1044,Z1044⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5712 u102 102),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6524,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4746 u76 76),(R Z7471 u80 80),(R u71 Z322 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5366 u26 26) u90 90) u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2289 u107 107) u124 124),(R Z5862 u124 124),(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨Z3372,(R Z6746 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z550,(R (R Z4900 u76 76) u117 117),(R Z7742 u28 28),Z550⟩,⟨Z1574,(R Z5458 u102 102),Z1574,Z1574⟩,⟨(R u57 Z2509 57),Z6100,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,(R Z6861 u116 116),Z3642,Z3642⟩⟩,⟨⟨Z771,(R Z5017 u117 117),Z771,Z771⟩,⟨Z1826,Z5592,Z1826,Z1826⟩,⟨Z2744,(R Z6318 u80 80),Z2744,Z2744⟩,⟨Z3863,(R Z7020 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z88,(R Z4390 u109 109),Z7244,Z88⟩,⟨Z1088,(R Z5305 u124 124),Z1088,Z1088⟩,⟨Z2157,(R (R Z5739 u102 102) u117 117),Z2157,Z2157⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z6596 u95 95) u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4792 u26 26) u76 76) u90 90),(R (R Z7522 u28 28) u95 95),(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2320,Z5959,Z2320,Z2320⟩,⟨Z3428,Z6772,Z3428,Z3428⟩⟩,⟨⟨Z621,(R (R (R Z4944 u26 26) u90 90) u109 109),(R (R Z7766 u28 28) u116 116),Z621⟩,⟨(R u1 Z1663 1),(R Z5501 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,Z6138,Z2596,Z2596⟩,⟨Z3710,Z6888,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z843 65),(R Z5053 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1851 104),(R Z5631 u109 109),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2842,Z6360,Z2842,Z2842⟩,⟨Z3886,(R Z7059 u95 95),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4531 u102 102),(R (R Z7298 u80 80) u95 95),(R Z190 u84 84)⟩,⟨Z1128,(R (R Z5327 u26 26) u90 90),Z1128,Z1128⟩,⟨(R u43 Z2196 43),(R Z5777 u124 124),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u126 Z3206 126),(R Z6666 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4834 u76 76) u117 117),(R Z7590 u28 28),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R Z5414 u26 26) u90 90) u117 117),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R (R Z2396 u102 102) u109 109),Z6004,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3503,Z6795,Z3503,Z3503⟩⟩,⟨⟨Z663,Z4967,Z663,Z663⟩,⟨Z1723,(R Z5524 u109 109),Z1723,Z1723⟩,⟨Z2638,(R Z6200 u95 95),Z2638,Z2638⟩,⟨Z3759,Z6918,Z3759,Z3759⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5211 u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1895,(R Z5658 u102 102),Z1895,Z1895⟩,⟨(R u57 Z2938 57),Z6402,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R (R Z4060 u26 26) u90 90),Z7095,(R (R Z4060 u26 26) u90 90),(R (R Z4060 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4263 u26 26) u90 90),Z7145,(R u65 Z27 65)⟩,⟨(R u20 Z982 20),Z5248,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5693,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2961 121),Z6464,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4679 u117 117),(R (R Z7413 u28 28) u80 80),(R Z295 u102 102)⟩,⟨Z1184,(R (R Z5351 u26 26) u90 90),Z1184,Z1184⟩,⟨(R u43 Z2251 43),(R Z5839 u117 117),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3319,Z6731,Z3319,Z3319⟩⟩,⟨⟨(R Z491 u90 90),(R Z4867 u76 76),(R Z7691 u28 28),(R Z491 u90 90)⟩,⟨(R u126 Z1541 126),(R Z5441 u124 124),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2458,(R Z6062 u28 28),Z2458,Z2458⟩,⟨Z3608,(R (R Z6839 u28 28) u95 95),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z714 7),(R Z5000 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u43 Z1773 43),(R Z5565 u109 109),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u20 Z2682 20),(R Z6286 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3830,Z6964,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4307 u26 26) u90 90) u124 124),(R (R Z7192 u28 28) u80 80),(R u1 Z45 1)⟩,⟨Z1051,(R Z5273 u117 117),Z1051,Z1051⟩,⟨(R u120 (R u104 Z2076 104) 120),(R (R Z5725 u102 102) u109 109),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u57 Z3031 57),(R Z6546 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4768 u26 26) u76 76) u90 90),(R (R Z7486 u80 80) u116 116),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),(R (R (R (R Z5371 u26 26) u90 90) u102 102) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u124 124),Z5874,(R (R (R Z2293 u76 76) u107 107) u124 124),(R (R (R Z2293 u76 76) u107 107) u124 124)⟩,⟨Z3378,Z6751,Z3378,Z3378⟩⟩,⟨⟨Z557,(R Z4926 u102 102),(R Z7747 u28 28),Z557⟩,⟨Z1606,Z5468,Z1606,Z1606⟩,⟨(R u121 Z2541 121),Z6106,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3652,(R Z6867 u116 116),Z3652,Z3652⟩⟩,⟨⟨Z777,(R (R Z5034 u109 109) u124 124),Z777,Z777⟩,⟨Z1833,Z5597,Z1833,Z1833⟩,⟨(R u62 Z2780 62),(R Z6328 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3873,(R Z7038 u80 80),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4408 u117 117),(R Z7254 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R (R Z5313 u26 26) u90 90),Z1105,Z1105⟩,⟨Z2166,(R (R (R Z5748 u102 102) u117 117) u124 124),Z2166,Z2166⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6614,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R (R Z4797 u26 26) u76 76) u90 90) u124 124),(R (R Z7529 u28 28) u116 116),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1376,(R (R Z5398 u26 26) u90 90),Z1376,Z1376⟩,⟨(R u62 Z2356 62),Z5968,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3443,(R Z6777 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z631,(R (R (R Z4948 u26 26) u90 90) u117 117),Z7799,Z631⟩,⟨(R u1 Z1678 1),Z5509,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2610 u116 116),Z6160,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3718,(R Z6892 u95 95),Z3718,Z3718⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5195 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1862 104),Z5638,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u120 Z2856 120),Z6370,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨(R Z3982 u76 76),Z7065,(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4564,(R (R Z7305 u80 80) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5332 u26 26) u90 90) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2206 43),(R Z5788 u124 124),(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6702 u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4839 u76 76),(R (R Z7595 u28 28) u116 116),(R u65 Z428 65)⟩,⟨Z1458,(R Z5420 u102 102),Z1458,Z1458⟩,⟨Z2404,Z6020,Z2404,Z2404⟩,⟨Z3521,Z6807,Z3521,Z3521⟩⟩,⟨⟨Z683,(R Z4975 u117 117),Z683,Z683⟩,⟨Z1734,(R Z5530 u124 124),Z1734,Z1734⟩,⟨Z2658,Z6220,Z2658,Z2658⟩,⟨Z3775,(R Z6922 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u20 Z919 20),Z5222,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5664 u109 109),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z2943 57),(R Z6412 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4080 u102 102),(R Z7109 u95 95),(R Z4080 u102 102),(R Z4080 u102 102)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35961 ok35961)
