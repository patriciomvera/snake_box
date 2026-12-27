import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s39277 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 8191246156226359771144) (lf 57349)) (node (lf 12013838499) (lf 119856096591962) (lf 107764488208452) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 8412697182392592056374) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 991305) (lf 1130494775330652172) (lf 991305) (lf 991305))) (node (node (lf 9740205138888510980100) (lf 85771235524636) (lf 101164465651724) (lf 9740205138888510980100)) (node (lf 59926672416781) (lf 1008892084880883740) (lf 59926672416781) (lf 59926672416781)) (node (lf 12396644407632502259728) (lf 7822320312737077985344) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1728691) (lf 765696606900404250) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 136348770959412) (lf 8191102048734865047574) (lf 1543675923)) (node (lf 1387172460461703204) (lf 1035922479140782124) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101272265) (lf 1035937873914544200) (lf 15101272265) (lf 15101272265)) (node (lf 3227907) (lf 1103500667102363686) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897410068490) (lf 954868683179196480) (lf 972888576092618784) (lf 85232590957989897410068490)) (node (lf 106115691372703) (lf 15033172020) (lf 106115691372703) (lf 106115691372703)) (node (lf 12986944727638820388896) (lf 1117015860944126048) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3391789) (lf 138004682096720) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1204357) (lf 3457381) (lf 7231790286609372577804) (lf 1204357)) (node (lf 125355869642914) (lf 125352782102539) (lf 8191327250706466537534) (lf 125355869642914)) (node (lf 5436416069) (lf 1116992771602710582) (lf 5436416069) (lf 5436416069)) (node (lf 7315693613) (lf 1103464382010146836) (lf 7315693613) (lf 7315693613))) (node (node (lf 9887580933094851559428) (lf 1116978478823964700) (lf 675621313334919188) (lf 9887580933094851559428)) (node (lf 130303739076749) (lf 8486403079600620503068) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 8043735284817523802176) (lf 1744981) (lf 1744981)) (node (lf 1040503) (lf 138000118136864) (lf 1040503) (lf 1040503))) (node (node (lf 1220629) (lf 1008906381418037302) (lf 738675003700281370) (lf 1220629)) (node (lf 105015777091751) (lf 126455380754476) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 125359358771296) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 1130525563669954602) (lf 3195149) (lf 3195149))) (node (node (lf 10478164982626875818004) (lf 954873081225707592) (lf 101166076264484) (lf 10478164982626875818004)) (node (lf 106115624304816) (lf 1117012562409111604) (lf 106115624304816) (lf 106115624304816)) (node (lf 15504007363) (lf 138002266234954) (lf 15504007363) (lf 15504007363)) (node (lf 3424567) (lf 5682272789415183171592) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409359877) (lf 3506547) (lf 7010456379322219577356) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 774704901304713244) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 972888033719779464) (lf 1117002666804314170) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040960177) (lf 1130514567077117972) (lf 16040960177) (lf 16040960177))) (node (node (lf 81605370723245044590002182) (lf 1008900880973791243) (lf 882786895388737556) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 981870487788011548) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 1008911878103760960) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905573990584) (lf 1103473179177041956) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 3691175955) (lf 1105978) (lf 828755800259641370) (lf 3691175955)) (node (lf 12953526455) (lf 94566456573996) (lf 12953526455) (lf 12953526455)) (node (lf 14832853149) (lf 8412697198885266473044) (lf 14832853149) (lf 14832853149)) (node (lf 3211543) (lf 16845832272) (lf 3211543) (lf 3211543))) (node (node (lf 2214846487) (lf 15301640203) (lf 972878685722574886) (lf 2214846487)) (node (lf 13624729795) (lf 1026920777309962294) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820014244) (lf 1103473177297993736) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3506497) (lf 999873890375434248) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074183301) (lf 3539325) (lf 76971182915596) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 85770363109404) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 1026940568519524410) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 138001058545686) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 109960223064116) (lf 693636808134836246) (lf 1187857)) (node (lf 11215908654132681342992) (lf 900814488306352172) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5973385289) (lf 13422805064) (lf 5973385289) (lf 5973385289)) (node (lf 2007229) (lf 1103500666968145956) (lf 2007229) (lf 2007229))) (node (node (lf 14564139157) (lf 126453166161978) (lf 909817289648668704) (lf 14564139157)) (node (lf 35738356244535) (lf 954868679756480564) (lf 35738356244535) (lf 35738356244535)) (node (lf 123160269373646) (lf 8486511200076538052698) (lf 123160269373646) (lf 123160269373646)) (node (lf 3211553) (lf 1130525565414785092) (lf 3211553) (lf 3211553))) (node (node (lf 53330676293663) (lf 1026937272601968724) (lf 972870983906623530) (lf 53330676293663)) (node (lf 125908377182341) (lf 9150485880549023481910) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143297191) (lf 1103500665089097736) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260747) (lf 828759097586614280) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548869) (lf 3440987) (lf 999873890375827464) (lf 548869)) (node (lf 15235080355) (lf 123154631311456) (lf 1071965575314260038) (lf 15235080355)) (node (lf 1646665) (lf 8412724203990356328502) (lf 1646665) (lf 1646665)) (node (lf 61030076801099) (lf 1103489670241091596) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1138699) (lf 864776894657298443) (lf 7453376395475658784780) (lf 1138699)) (node (lf 11068532859376786292748) (lf 1116978477548388380) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1513262256791027728) (lf 8486403099391829803072) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 958565) (lf 138001058578458) (lf 958565) (lf 958565))) (node (node (lf 1812127763) (lf 100059450884107) (lf 909828289865531414) (lf 1812127763)) (node (lf 1499191) (lf 8043645201829859950636) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 123159530176596) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 1103512761730449446) (lf 3350935) (lf 3350935))) (node (node (lf 120407194820755) (lf 1026926274868150279) (lf 6272640672762163413028) (lf 120407194820755)) (node (lf 105565935485086) (lf 16643981364) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101313244) (lf 1035953267077333092) (lf 15101313244) (lf 15101313244)) (node (lf 3178801) (lf 5460866824533992112136) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1204359) (lf 3359083) (lf 7969660049559096819724) (lf 1204359)) (node (lf 3691307043) (lf 1117019160754192486) (lf 999906875724660804) (lf 3691307043)) (node (lf 4899512329) (lf 981890277923356730) (lf 4899512329) (lf 4899512329)) (node (lf 1957999) (lf 1103472078591655956) (lf 1957999) (lf 1957999))) (node (node (lf 95118293082253) (lf 94561490010123) (lf 828747003763834900) (lf 95118293082253)) (node (lf 8707709976289488486540) (lf 119857237147676) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102762974726248130400632852) (lf 954868681233039424) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974903) (lf 138001460477984) (lf 974903) (lf 974903))) (node (node (lf 10182836931262867980292) (lf 100062672109575) (lf 855768595756744730) (lf 10182836931262867980292)) (node (lf 135802102669479) (lf 8265096202707324796972) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029609626) (lf 15033417824) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326221) (lf 1130514568956166192) (lf 3326221) (lf 3326221))) (node (node (lf 86322065875085) (lf 1026930675263766600) (lf 8191327236412815376420) (lf 86322065875085)) (node (lf 4765294659) (lf 1035953265466703924) (lf 4765294659) (lf 4765294659)) (node (lf 6778806341) (lf 1130480481410842632) (lf 6778806341) (lf 6778806341)) (node (lf 3440955) (lf 7453160220494521352200) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 693631313797922828) (lf 2483134469)) (node (lf 3288653833) (lf 774704904928591900) (lf 3288653833) (lf 3288653833)) (node (lf 58829979639883) (lf 15033172026) (lf 58829979639883) (lf 58829979639883)) (node (lf 1949872) (lf 1130525562193559572) (lf 1949872) (lf 1949872))) (node (node (lf 1433745) (lf 1035922481355735084) (lf 972858889278324756) (lf 1433745)) (node (lf 12819243183) (lf 9150593952646429409308) (lf 12819243183) (lf 12819243183)) (node (lf 6376071191) (lf 9150620994035402981440) (lf 6376071191) (lf 6376071191)) (node (lf 1007707) (lf 1130500274499485732) (lf 1007707) (lf 1007707))) (node (node (lf 12282159251) (lf 116553870163979) (lf 855785094605422618) (lf 12282159251)) (node (lf 136352328261814) (lf 1026920777309929524) (lf 136352328261814) (lf 136352328261814)) (node (lf 1008927827197329564) (lf 8412724220483030745172) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326231) (lf 1130511271360757822) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 868363) (lf 8191210143922015158310) (lf 4228112411)) (node (lf 15235375299) (lf 7379562420672666271798) (lf 15235375299) (lf 15235375299)) (node (lf 7449927751) (lf 1130500272620437512) (lf 7449927751) (lf 7449927751)) (node (lf 3195205) (lf 7305649318299359805448) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 3441023) (lf 828753600296828940) (lf 1105927)) (node (lf 783720904639398026) (lf 100066027552796) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 1026943867054456890) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 1130514567211335702) (lf 2007267) (lf 2007267))) (node (node (lf 5435957261) (lf 1138740) (lf 693636811356061718) (lf 5435957261)) (node (lf 11879686289) (lf 1026915279751774252) (lf 11879686289) (lf 11879686289)) (node (lf 8120901705) (lf 954873080621727816) (lf 8120901705) (lf 8120901705)) (node (lf 1126034063100707004) (lf 1130534359360454692) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 118759605059732) (lf 136348502523962) (lf 91264834125856) (lf 118759605059732)) (node (lf 69823350956087) (lf 1035933474257109044) (lf 69823350956087) (lf 69823350956087)) (node (lf 123160269275294) (lf 8486529214475047567450) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227943) (lf 1103500669249847366) (lf 3227943) (lf 3227943))) (node (node (lf 10625756950164884652048) (lf 1117009264881107028) (lf 999900284157935664) (lf 10625756950164884652048)) (node (lf 8412670170696942895236) (lf 123157516910646) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1071983720075411622) (lf 1103512759717183496) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3211601) (lf 101164197216264) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286731) (lf 3318163) (lf 5682263784414951669772) (lf 286731)) (node (lf 3557072931) (lf 123153758814219) (lf 130854232637520) (lf 3557072931)) (node (lf 40136939708425) (lf 1008906380545622070) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261609034) (lf 1130514566540247052) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 614411) (lf 981870490002604060) (lf 7969903243938975268876) (lf 614411)) (node (lf 97318390292621) (lf 7822284264148849655836) (lf 97318390292621) (lf 97318390292621)) (node (lf 745555) (lf 116561118134336) (lf 745555) (lf 745555)) (node (lf 2007269) (lf 137999044706330) (lf 2007269) (lf 2007269))) (node (node (lf 12013707411) (lf 900819990092513334) (lf 855766397941694486) (lf 12013707411)) (node (lf 65425170161687) (lf 109962706092076) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232909840411) (lf 136353669906516) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 138001058709546) (lf 3547567) (lf 3547567))) (node (node (lf 981870491076804746) (lf 105560230330375) (lf 8191102056431446442020) (lf 981870491076804746)) (node (lf 35738356162593) (lf 1026937269984591924) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 1117019159881777254) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 6272523563778688778248) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335435) (lf 3162479) (lf 6272568601973985820684) (lf 1335435)) (node (lf 56628540203047) (lf 136347495776267) (lf 8191327257303536304202) (lf 56628540203047)) (node (lf 5973286921) (lf 105560230330426) (lf 5973286921) (lf 5973286921)) (node (lf 69826438324271) (lf 1130496974890811412) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 774698310208405636) (lf 94561892663307) (lf 7453178241490100633620) (lf 774698310208405636)) (node (lf 3288719403) (lf 136349911810076) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 8486484164185122619456) (lf 117112149942421) (lf 117112149942421)) (node (lf 136356019617974) (lf 138002265882656) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 117108525670547) (lf 1116992772206690358) (lf 84667764310042) (lf 117108525670547)) (node (lf 105015642742935) (lf 981879285223211052) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321755) (lf 15301853284) (lf 6510321755) (lf 6510321755)) (node (lf 3260687) (lf 134702926594110) (lf 3260687) (lf 3260687))) (node (node (lf 846763051944411276) (lf 109960223506504) (lf 7453250308979743342630) (lf 846763051944411276)) (node (lf 5033746499) (lf 136347495776308) (lf 5033746499) (lf 5033746499)) (node (lf 6778560549) (lf 1130485978969063432) (lf 6778560549) (lf 6778560549)) (node (lf 3244351) (lf 6051225685288554807304) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 738667307118886924) (lf 4630814725)) (node (lf 401445) (lf 864776894657495068) (lf 401445) (lf 401445)) (node (lf 99740291233317385788735498) (lf 16643981370) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007735) (lf 137998775877654) (lf 1007735) (lf 1007735))) (node (node (lf 1695883) (lf 94566456066059) (lf 7305658332095684329492) (lf 1695883)) (node (lf 16040452267) (lf 9150611967044938924060) (lf 16040452267) (lf 16040452267)) (node (lf 6375923735) (lf 1116998269160849472) (lf 6375923735) (lf 6375923735)) (node (lf 958573) (lf 1130507971080994852) (lf 958573) (lf 958573))) (node (node (lf 10134659209) (lf 119856096297018) (lf 7969849208440028119066) (lf 10134659209)) (node (lf 11585104751532957909034) (lf 475188) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8523620447) (lf 8486529211176512684116) (lf 8523620447) (lf 8523620447)) (node (lf 3277083) (lf 138001460625470) (lf 3277083) (lf 3277083))) (node (node (lf 6375858207) (lf 16643981323) (lf 8191327237512327004198) (lf 6375858207)) (node (lf 11953940559313576148996) (lf 8265006136212335362102) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 56631493189671) (lf 1130507969201946632) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162439) (lf 828753600028393480) (lf 3162439) (lf 3162439)))) (node (node (node (lf 581639) (lf 9328607239) (lf 828755799320117260) (lf 581639)) (node (lf 1417261) (lf 8412535038512355262492) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 1117018059967332410) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 1130522263792844822) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 119856096297012) (lf 891795194289324054) (lf 3288604689)) (node (lf 3691421747) (lf 8043600165833586163756) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769417) (lf 8486511190180933402696) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902529086) (lf 134702523793446) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1269787) (lf 8456192011) (lf 111063023042592) (lf 1269787)) (node (lf 69823216705591) (lf 13422362676) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018385) (lf 1117012562409242714) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457321) (lf 1130534361642156102) (lf 3457321) (lf 3457321))) (node (node (lf 1335331) (lf 1008926169741606923) (lf 882809992917844030) (lf 1335331)) (node (lf 5302198343) (lf 136351656640566) (lf 5302198343) (lf 5302198343)) (node (lf 6913040457) (lf 1103464381473275916) (lf 6913040457) (lf 6913040457)) (node (lf 3342673) (lf 855758701360300040) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548899) (lf 3490145) (lf 6272559594774731063308) (lf 548899)) (node (lf 55528894341157) (lf 125353654567012) (lf 8191246185913173721150) (lf 55528894341157)) (node (lf 5973286983) (lf 9150620988537844842550) (lf 5973286983) (lf 5973286983)) (node (lf 109412288176132714901618730) (lf 1103503963892465676) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1663115) (lf 1035913685531148316) (lf 8191327223218675843084) (lf 1663115)) (node (lf 97318390243469) (lf 9150449837458353291292) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 126456722931776) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 1130534358689366042) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 954863185889493046) (lf 8191246163922941165590) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 116559775957036) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584825608357357895706) (lf 126458467762266) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227913) (lf 1130514568553513002) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236557) (lf 105562176995392) (lf 7969759141945038684196) (lf 18143888236557)) (node (lf 106115691389105) (lf 1008926169741606964) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913024035) (lf 137999045009434) (lf 6913024035) (lf 6913024035)) (node (lf 3506485) (lf 666607513789169672) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597603) (lf 3482023) (lf 6051225687487578062860) (lf 1597603)) (node (lf 819750800901554310) (lf 8456585227) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502109321) (lf 1008916274136809530) (lf 119310502109321) (lf 119310502109321)) (node (lf 13503584176538181550126) (lf 1130507970007253012) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 253963) (lf 11543085067) (lf 747678904554356756) (lf 253963)) (node (lf 3154468903) (lf 9150539909450900865052) (lf 3154468903) (lf 3154468903)) (node (lf 121510330671253) (lf 8412724209487914467392) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775325369) (lf 138003205521440) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 117108525670533) (lf 105557411708939) (lf 6272640667264605274138) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 1026915281496997932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321693) (lf 16643981418) (lf 6510321693) (lf 6510321693)) (node (lf 3195157) (lf 138001998348358) (lf 3195157) (lf 3195157))) (node (node (lf 8117414155484147122316) (lf 14630469643) (lf 882806693175001126) (lf 8117414155484147122316)) (node (lf 13356277955) (lf 12214288438) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820260036) (lf 137997836353544) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3375425) (lf 765686706262507528) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 855760899175350284) (lf 13221568645)) (node (lf 1400875) (lf 1008892084880834588) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 116555346772026) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007699) (lf 1130494776001740822) (lf 1007699) (lf 1007699))) (node (node (lf 1433759) (lf 9060171828) (lf 7305793440084505690132) (lf 1433759)) (node (lf 1450033) (lf 1116978477548781596) (lf 1450033) (lf 1450033)) (node (lf 12618104422856315682838) (lf 125357748158536) (lf 12618104422856315682838) (lf 12618104422856315682838)) (node (lf 2056413) (lf 1103492970386636836) (lf 2056413) (lf 2056413))) (node (node (lf 14563860617) (lf 125351036928007) (lf 8191327230915257237530) (lf 14563860617)) (node (lf 12953559213) (lf 136347495383092) (lf 12953559213) (lf 12953559213)) (node (lf 8523604047) (lf 1035944470984310868) (lf 8523604047) (lf 8523604047)) (node (lf 3440925) (lf 1130534361105285182) (lf 3440925) (lf 3440925))) (node (node (lf 12819095703) (lf 1138814) (lf 999900283755282474) (lf 12819095703)) (node (lf 125908377182403) (lf 9150449851752004452406) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526567) (lf 1130512367248523272) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342663) (lf 8191102041038283653128) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 774704900767711243) (lf 7969759128750899150860) (lf 1630343)) (node (lf 59926403964965) (lf 864776894657544220) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040714439) (lf 136347495776314) (lf 16040714439) (lf 16040714439)) (node (lf 2056403) (lf 137999044313114) (lf 2056403) (lf 2056403))) (node (node (lf 11879456909) (lf 126453166161972) (lf 738672807629848598) (lf 11879456909)) (node (lf 3959873587) (lf 864785690750566444) (lf 3959873587) (lf 3959873587)) (node (lf 136903762026697) (lf 8486529204579442917448) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162371) (lf 1103490771497566246) (lf 3162371) (lf 3162371))) (node (node (lf 50031738707987) (lf 12885426183) (lf 972881979022753824) (lf 50031738707987)) (node (lf 96114251527134608856825886) (lf 1117002666804314164) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332287299617) (lf 9150612004428334268512) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260715) (lf 1130534361910591562) (lf 3260715) (lf 3260715))) (node (node (lf 3422871587) (lf 119856096428122) (lf 972881985465417790) (lf 3422871587)) (node (lf 98531217785703672605851654) (lf 8412670160794827784246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843849) (lf 134699569905676) (lf 843849) (lf 843849)) (node (lf 3490133) (lf 7969876220142187741192) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 90117) (lf 3490135) (lf 909801896888844296) (lf 90117)) (node (lf 15235063971) (lf 1026943867054456843) (lf 108863999836230) (lf 15235063971)) (node (lf 1035937878814244998) (lf 8486484158687564480566) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1621361843396968520) (lf 1130496974353940492) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 13490004101) (lf 819740903416971292) (lf 972878683977744396) (lf 13490004101)) (node (lf 59926403915789) (lf 1026906483658801180) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513254010252492816) (lf 8043681241621995257920) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 9224480056518695862450) (lf 1130496975293464602) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812111379) (lf 9060728884) (lf 765694405394120726) (lf 1812111379)) (node (lf 1387172460461703188) (lf 94565114003500) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16711950553) (lf 109959619362888) (lf 16711950553) (lf 16711950553)) (node (lf 3260675) (lf 1130522264866586662) (lf 3260675) (lf 3260675))) (node (node (lf 87421711769747) (lf 981890281211904064) (lf 999910174259494944) (lf 87421711769747)) (node (lf 864796144030826654) (lf 15301640244) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025212121) (lf 123153758896224) (lf 123710025212121) (lf 123710025212121)) (node (lf 3457325) (lf 1103503968992739416) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335429) (lf 3539301) (lf 7305577262904345001996) (lf 1335429)) (node (lf 125355399856260) (lf 125353654730852) (lf 891820483728162884) (lf 125355399856260)) (node (lf 44535120437257) (lf 900825483422728250) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941733) (lf 1130485979774369812) (lf 1941733) (lf 1941733))) (node (node (lf 9887652990688889487364) (lf 85770967695388) (lf 6051225691885624573972) (lf 9887652990688889487364)) (node (lf 6936768500368374268044) (lf 9150485866255372320796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933972254741) (lf 8265096213702441074752) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800631) (lf 138000520839200) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801122323) (lf 1026920777309929483) (lf 747682203089240090) (lf 46732801122323)) (node (lf 105015777091735) (lf 11543593004) (lf 105015777091735) (lf 105015777091735)) (node (lf 120410684874907) (lf 126458870415456) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 1130534359763107882) (lf 3244301) (lf 3244301))) (node (node (lf 10478164982626875817996) (lf 981894678989979720) (lf 7969849213937586257956) (lf 10478164982626875817996)) (node (lf 106115624272048) (lf 119855223881780) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007331) (lf 138003608412254) (lf 15504007331) (lf 15504007331)) (node (lf 3522871) (lf 6272568599774962565128) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 7231817308207136849932) (lf 2483101701)) (node (lf 3288653861) (lf 774704901707366428) (lf 3288653861) (lf 3288653861)) (node (lf 118760746303624) (lf 109959619084346) (lf 118760746303624) (lf 118760746303624)) (node (lf 1949932) (lf 134700107169812) (lf 1949932) (lf 1949932))) (node (node (lf 1187979) (lf 1026915279751708679) (lf 891794094777696276) (lf 1187979)) (node (lf 7449600047) (lf 9150566931048665137180) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834291348) (lf 8486529200181396406336) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056315) (lf 1130494776941264932) (lf 2056315) (lf 2056315))) (node (node (lf 3691241495) (lf 475147) (lf 7010528444612839030810) (lf 3691241495)) (node (lf 136902151184567) (lf 1116987274044571692) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305045) (lf 8486484175180238897236) (lf 15101305045) (lf 15101305045)) (node (lf 3227927) (lf 134704671424600) (lf 3227927) (lf 3227927))) (node (node (lf 4228128799) (lf 15301959780) (lf 999900283486847014) (lf 4228128799)) (node (lf 14161600707) (lf 1035927976698921014) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 1130494775062216712) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 6272631650169745866760) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 972854491231813644) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 819740897981153308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 119853881704506) (lf 7449747535) (lf 7449747535)) (node (lf 111830139851395718072385586) (lf 1130507970141470742) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1140957193) (lf 109955995041803) (lf 6125012669280108625942) (lf 1140957193)) (node (lf 11879702701) (lf 11543150636) (lf 11879702701) (lf 11879702701)) (node (lf 8120901717) (lf 8265096218100487585864) (lf 8120901717) (lf 8120901717)) (node (lf 1941725) (lf 1103503965503078436) (lf 1941725) (lf 1941725))) (node (node (lf 14564139145) (lf 9060565050) (lf 999889283538255904) (lf 14564139145)) (node (lf 35738356244527) (lf 981890277923356724) (lf 35738356244527) (lf 35738356244527)) (node (lf 1008928926708908190) (lf 1008926170412744794) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244321) (lf 1130514570432561222) (lf 3244321) (lf 3244321))) (node (node (lf 53330676293661) (lf 1035944471588290644) (lf 855785096081817648) (lf 53330676293661)) (node (lf 1026937276696404162) (lf 900819989488533558) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 135805189808295) (lf 1130522262853320712) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293515) (lf 855785093397463048) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 155655) (lf 3490139) (lf 8191327221019652587528) (lf 155655)) (node (lf 12013887651) (lf 1117015861950873696) (lf 111063023091786) (lf 12013887651)) (node (lf 44535120453701) (lf 8486511180285328752694) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076801067) (lf 1103490769752735756) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 106507) (lf 10469212171) (lf 891789697402585100) (lf 106507)) (node (lf 11068532857727317475340) (lf 85770363158556) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728595) (lf 900825485704495168) (lf 1728595) (lf 1728595)) (node (lf 958549) (lf 1130507970409906202) (lf 958549) (lf 958549))) (node (node (lf 5570224147) (lf 100064886734902) (lf 101165136740374) (lf 5570224147)) (node (lf 34638307680295) (lf 864785693569187884) (lf 34638307680295) (lf 34638307680295)) (node (lf 52233044189259) (lf 125358553464916) (lf 52233044189259) (lf 52233044189259)) (node (lf 3416479) (lf 1130534359494672422) (lf 3416479) (lf 3416479))) (node (node (lf 711654513434574986) (lf 1026926274868150283) (lf 828753601907441700) (lf 711654513434574986)) (node (lf 864796144030826654) (lf 1032244) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101313240) (lf 1117018059967381604) (lf 15101313240) (lf 15101313240)) (node (lf 3244337) (lf 5534653800828964536328) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335431) (lf 3391851) (lf 8191020978444014092300) (lf 1335431)) (node (lf 3691372583) (lf 126452897923174) (lf 972886377069412422) (lf 3691372583)) (node (lf 5973352521) (lf 1008911876090232890) (lf 5973352521) (lf 5973352521)) (node (lf 69826438324327) (lf 1130493676355878932) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 95118293049477) (lf 94567328546860) (lf 7010456383720266088468) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 123155772080156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974726246480931749908) (lf 9150539929242110165056) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712130791) (lf 134703328296992) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981046450943836164) (lf 100064618692662) (lf 882790193923620890) (lf 10182981046450943836164)) (node (lf 105015642841255) (lf 9150539918246993887276) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224362949183415074970) (lf 126459138850916) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162383) (lf 138000521101360) (lf 3162383) (lf 3162383))) (node (node (lf 103914386186381) (lf 1026930675532202056) (lf 8781623046772594769956) (lf 103914386186381)) (node (lf 5033730115) (lf 1117018059967332404) (lf 5033730115) (lf 5033730115)) (node (lf 59930162520133) (lf 1103463281693196296) (lf 59930162520133) (lf 59930162520133)) (node (lf 3473723) (lf 675614716265152520) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 7969687071156861091852) (lf 4630618117)) (node (lf 401447) (lf 9150359765465805717532) (lf 401447) (lf 401447)) (node (lf 58829979607107) (lf 15301640250) (lf 58829979607107) (lf 58829979607107)) (node (lf 1933488) (lf 1130534358286712852) (lf 1933488) (lf 1933488))) (node (node (lf 1695889) (lf 1035922481624170540) (lf 999880487445200916) (lf 1695889)) (node (lf 16040468655) (lf 1008892086894460956) (lf 16040468655) (lf 16040468655)) (node (lf 5973270551) (lf 1035933475868033088) (lf 5973270551) (lf 5973270551)) (node (lf 1007675) (lf 134702523777060) (lf 1007675) (lf 1007675))) (node (node (lf 12282224791) (lf 116557561364538) (lf 909828290133966874) (lf 12282224791)) (node (lf 34638576115755) (lf 100062672109620) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826911) (lf 8486511196778003169364) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 1130512370872401982) (lf 3162395) (lf 3162395))) (node (node (lf 6375596059) (lf 1138794) (lf 891803991053746214) (lf 6375596059)) (node (lf 1613893) (lf 105565330604086) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 134702523547656) (lf 7449927719) (lf 7449927719)) (node (lf 3227973) (lf 738665111048454152) (lf 3227973) (lf 3227973)))) (node (node (node (lf 73735) (lf 3506559) (lf 7010510422517748121612) (lf 73735)) (node (lf 95669055742090) (lf 7822239228152575868956) (lf 95669055742090) (lf 95669055742090)) (node (lf 6375989319) (lf 123152416636986) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 134700241387542) (lf 2007251) (lf 2007251))) (node (node (lf 2214731785) (lf 116557292929076) (lf 8191048005539336503318) (lf 2214731785)) (node (lf 12953460881) (lf 1116987273641361452) (lf 12953460881) (lf 12953460881)) (node (lf 53332287332425) (lf 8265123239698251857992) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826975096895) (lf 1130496976098770982) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 972878684649324680) (lf 136347495383051) (lf 999890383049900064) (lf 972878684649324680)) (node (lf 69823350956079) (lf 105560230330420) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610177917086) (lf 1026940568922259546) (lf 122610177917086) (lf 122610177917086)) (node (lf 3260711) (lf 1103503967784779846) (lf 3260711) (lf 3260711))) (node (node (lf 10625756967207516225564) (lf 1117009265149542484) (lf 891809488611885104) (lf 10625756967207516225564)) (node (lf 1026937276495052932) (lf 125356540198966) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1108012517094375590) (lf 1130534357481406472) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3244369) (lf 972878683709308936) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548875) (lf 3375457) (lf 666609712812425228) (lf 548875)) (node (lf 3557138469) (lf 123154631475296) (lf 999917876880851032) (lf 3557138469)) (node (lf 48933703852103) (lf 8486529194683838267446) (lf 48933703852103) (lf 48933703852103)) (node (lf 109412288176133265261609002) (lf 134699570298892) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1155211) (lf 1008892084880637963) (lf 8191264172823892541452) (lf 1155211)) (node (lf 95119232770189) (lf 8265006121918684200988) (lf 95119232770189) (lf 95119232770189)) (node (lf 679955) (lf 119859653066816) (lf 679955) (lf 679955)) (node (lf 2007253) (lf 1103500666297057306) (lf 2007253) (lf 2007253))) (node (node (lf 14161191059) (lf 12214951990) (lf 7969849206241004863510) (lf 14161191059)) (node (lf 11437260579116744491030) (lf 8486403088396713525292) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 50033349713947) (lf 14228111444) (lf 50033349713947) (lf 50033349713947)) (node (lf 3383707) (lf 1130507971483648042) (lf 3383707) (lf 3383707))) (node (node (lf 981871590588432522) (lf 105560230330379) (lf 6494019616045590200356) (lf 981871590588432522)) (node (lf 175926223028272) (lf 1035944469373550644) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181475939) (lf 136347898544234) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 630578719991365640) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597579) (lf 3285391) (lf 7453160222693544607756) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 136348770959466) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125765) (lf 1116998268757737530) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826438291535) (lf 1130500273425743892) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 774704907479523466) (lf 94567328596012) (lf 693635711844433940) (lf 774704907479523466)) (node (lf 3288719399) (lf 10470015004) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237829) (lf 981890278997311552) (lf 121510599237829) (lf 121510599237829)) (node (lf 2039929) (lf 16442327072) (lf 2039929) (lf 2039929))) (node (node (lf 10537312389) (lf 1116992772475125814) (lf 972862187813208090) (lf 10537312389)) (node (lf 135802505322647) (lf 8412724198492798189612) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241869909) (lf 15435907174) (lf 6241869909) (lf 6241869909)) (node (lf 3293455) (lf 138001461477438) (lf 3293455) (lf 3293455))) (node (node (lf 990878240020267148) (lf 109959619084299) (lf 8191120071929467584550) (lf 990878240020267148)) (node (lf 6644359235) (lf 8456585268) (lf 6644359235) (lf 6644359235)) (node (lf 107598678076771388835266596) (lf 1103466580228128776) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277119) (lf 6125012661583527231496) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 747674506507845644) (lf 9463472261)) (node (lf 303113) (lf 900805692213329948) (lf 303113) (lf 303113)) (node (lf 113263322349706) (lf 1032250) (lf 113263322349706) (lf 113263322349706)) (node (lf 974947) (lf 1103472078725873686) (lf 974947) (lf 974947))) (node (node (lf 1302663) (lf 94567329153068) (lf 8191102047635353419796) (lf 1302663)) (node (lf 12819226791) (lf 1026906485403975708) (lf 12819226791) (lf 12819226791)) (node (lf 12618104422856315781190) (lf 116561655005256) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 893021) (lf 1103489671851704356) (lf 893021) (lf 893021))) (node (node (lf 12416376981) (lf 123151745236999) (lf 8191210137324945391642) (lf 12416376981)) (node (lf 11585104751532957909018) (lf 125351036928052) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701903) (lf 1026937270387376212) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293467) (lf 1103500668712976446) (lf 3293467) (lf 3293467))) (node (node (lf 10671579287) (lf 16644137080) (lf 7453277332776530870314) (lf 10671579287)) (node (lf 11953940565910847266820) (lf 8412580088802280210486) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 61029808136231) (lf 1103489669972656136) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211591) (lf 7010510420318724866056) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122439) (lf 9060171787) (lf 7010528436916257636364) (lf 1122439)) (node (lf 26941055131685) (lf 819740901202378780) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 125352782102586) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 1103503964563554326) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 123154362794036) (lf 82468741054486) (lf 5436088337)) (node (lf 3959857203) (lf 8412535047308448284716) (lf 3959857203) (lf 3959857203)) (node (lf 123709622493385) (lf 1008916274808094792) (lf 123709622493385) (lf 123709622493385)) (node (lf 14093884496544902398014) (lf 101166210834470) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 50029725442067) (lf 9329164346) (lf 12348686368) (lf 50029725442067)) (node (lf 69823216705583) (lf 954873077803057204) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018337) (lf 119855224012890) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162411) (lf 138002265931850) (lf 3162411) (lf 3162411))) (node (node (lf 2617548835) (lf 1008926172627337306) (lf 891817192172601406) (lf 2617548835)) (node (lf 6912811079) (lf 12214845494) (lf 6912811079) (lf 6912811079)) (node (lf 843877) (lf 1130485979237498892) (lf 843877) (lf 843877)) (node (lf 3375445) (lf 8191210127429340741640) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 6493920523659648335884) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 1117018059967332363) (lf 8191264200311683235902) (lf 125905692565667)) (node (lf 48933166964745) (lf 1035927978309894198) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 1130525561656688652) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 85769020735499) (lf 8781650055176219508748) (lf 1155085)) (node (lf 130304007577765) (lf 864776898818342940) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569923) (lf 12885770304) (lf 14698569923) (lf 14698569923)) (node (lf 991351) (lf 134701180551200) (lf 991351) (lf 991351))) (node (node (lf 12013756563) (lf 981884783653765174) (lf 909809593470238742) (lf 12013756563)) (node (lf 11437512784544503480342) (lf 119858310889516) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 104576584816600607743361050) (lf 14630600794) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260681) (lf 138000118448170) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 105561572507659) (lf 828759099465662500) (lf 15944730714125)) (node (lf 106115557171377) (lf 1026940568519524404) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 16845283360) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 7231790284410349322248) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7158066364012550996100) (lf 3359091) (lf 6125012663782550487052) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 9329164394) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118760746303684) (lf 1026930672914726970) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040911055) (lf 1103489670777962516) (lf 16040911055) (lf 16040911055))) (node (node (lf 385035) (lf 11543863340) (lf 765693303332274196) (lf 385035)) (node (lf 4228243499) (lf 8265123215508996046876) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406084) (lf 8486511185782886891584) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905708437720) (lf 134705073340448) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 954848892909928580) (lf 105562444922938) (lf 828753601236353050) (lf 954848892909928580)) (node (lf 9076626847213796245654) (lf 9150620983040286703660) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820701) (lf 1032298) (lf 6241820701) (lf 6241820701)) (node (lf 3227925) (lf 134703731900490) (lf 3227925) (lf 3227925))) (node (node (lf 990895282651824268) (lf 14630871130) (lf 891813892429758502) (lf 990895282651824268)) (node (lf 13624713411) (lf 954863182198292534) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260004) (lf 1103472077786349576) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3408193) (lf 101164196823048) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 3441021) (lf 882782497342226444) (lf 10000375941)) (node (lf 58827026571307) (lf 1026906483658752028) (lf 58827026571307) (lf 58827026571307)) (node (lf 1695823) (lf 1117009263874179130) (lf 1695823) (lf 1695823)) (node (lf 1007667) (lf 1130496975025029142) (lf 1007667) (lf 1007667))) (node (node (lf 1695903) (lf 3892740107) (lf 891794095449096212) (lf 1695903)) (node (lf 4362477615) (lf 85770363551772) (lf 4362477615) (lf 4362477615)) (node (lf 12618104422855913029654) (lf 126457259802696) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 2056381) (lf 1130514568150859812) (lf 2056381) (lf 2056381))) (node (node (lf 14564139159) (lf 125351036928011) (lf 747687700647411744) (lf 14564139159)) (node (lf 12953559197) (lf 8456192052) (lf 12953559197) (lf 12953559197)) (node (lf 105785658228184424664121374) (lf 116556689129556) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3490077) (lf 1130514570298343492) (lf 3490077) (lf 3490077))) (node (node (lf 14966579351) (lf 981901276328181844) (lf 7453340383171314171946) (lf 14966579351)) (node (lf 125908377215173) (lf 109963377180726) (lf 125908377215173) (lf 125908377215173)) (node (lf 127008828350631) (lf 1130514566271811592) (lf 127008828350631) (lf 127008828350631)) (node (lf 3162443) (lf 6494019600652427411464) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122313) (lf 774704907143184412) (lf 8191120057635816423436) (lf 1122313)) (node (lf 59926403964941) (lf 10469457948) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040845519) (lf 8456585274) (lf 16040845519) (lf 16040845519)) (node (lf 2056371) (lf 1103472078994309146) (lf 2056371) (lf 2056371))) (node (node (lf 11879456905) (lf 9329000500) (lf 828753600967917590) (lf 11879456905)) (node (lf 12282388643) (lf 11543199788) (lf 12282388643) (lf 12282388643)) (node (lf 14564368585) (lf 9150611991234194735176) (lf 14564368585) (lf 14564368585)) (node (lf 3187075) (lf 1130512369261789222) (lf 3187075) (lf 3187075))) (node (node (lf 85231410240267290920763402) (lf 12886007872) (lf 999903577189629984) (lf 85231410240267290920763402)) (node (lf 96114251527134608588390430) (lf 109959619084340) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12986944728738600517712) (lf 1026943868799320160) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309867) (lf 134704670638160) (lf 3309867) (lf 3309867))) (node (node (lf 6644097059) (lf 1117012563415990362) (lf 999903583229689918) (lf 6644097059)) (node (lf 127007083520195) (lf 954863183674900534) (lf 127007083520195) (lf 127007083520195)) (node (lf 8121000009) (lf 137998104789004) (lf 8121000009) (lf 8121000009)) (node (lf 3539285) (lf 8191237149027105013768) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 8191264170624869285896) (lf 155653)) (node (lf 11476983971) (lf 1035951068658057312) (lf 972886383511928902) (lf 11476983971)) (node (lf 1035941177416278150) (lf 981884781439172662) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030211084331) (lf 134702523580428) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 13490069641) (lf 85765799510027) (lf 7305766414088694906892) (lf 13490069641)) (node (lf 11068262641749675245580) (lf 1035913683047759900) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1513262256791076880) (lf 8265042170506912530496) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2007157) (lf 1130500273828397082) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 8456142859) (lf 792716003158392854) (lf 3422724115)) (node (lf 11363716796102272647188) (lf 1116987273641410604) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16711885001) (lf 1117002667207360584) (lf 16711885001) (lf 16711885001)) (node (lf 3285391) (lf 1103503965637296166) (lf 3285391) (lf 3285391))) (node (node (lf 120407194837147) (lf 1008911878707740736) (lf 118753162035232) (lf 120407194837147)) (node (lf 105565935550638) (lf 15435874356) (lf 105565935550638) (lf 105565935550638)) (node (lf 123709958095064) (lf 1117015861346893920) (lf 123709958095064) (lf 123709958095064)) (node (lf 3506477) (lf 1130525566756962392) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597573) (lf 3457383) (lf 7453151215494289850380) (lf 1597573)) (node (lf 125355869642884) (lf 126453166194790) (lf 7969885260326791331908) (lf 125355869642884)) (node (lf 5973286981) (lf 12885426234) (lf 5973286981) (lf 5973286981)) (node (lf 1941677) (lf 1130488178797658132) (lf 1941677) (lf 1941677))) (node (node (lf 9887652997286160605194) (lf 85770362912779) (lf 6125012668180596998164) (lf 9887652997286160605194)) (node (lf 8707709976289488486564) (lf 900805695837372444) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132995510293) (lf 8412670166292385923136) (lf 51132995510293) (lf 51132995510293)) (node (lf 974951) (lf 16443179040) (lf 974951) (lf 974951))) (node (node (lf 46732801187861) (lf 1035927978913873974) (lf 765696601867157530) (lf 46732801187861)) (node (lf 135802505339063) (lf 136350985551916) (lf 135802505339063) (lf 135802505339063)) (node (lf 9224371956933029675210) (lf 15033253984) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260685) (lf 138001058758704) (lf 3260685) (lf 3260685))) (node (node (lf 10478164980977407000588) (lf 981894679258415176) (lf 891802891542118436) (lf 10478164980977407000588)) (node (lf 106115490054320) (lf 1026943867054456884) (lf 106115490054320) (lf 106115490054320)) (node (lf 1876069) (lf 138004682154094) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 7010438362724686807048) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3375481) (lf 7305604284502109274124) (lf 4630585349)) (node (lf 2617548809) (lf 8043555121041219354652) (lf 2617548809) (lf 2617548809)) (node (lf 118760746287240) (lf 14227767354) (lf 118760746287240) (lf 118760746287240)) (node (lf 15973843120) (lf 1103500665894404116) (lf 15973843120) (lf 15973843120))) (node (node (lf 1187975) (lf 1026915279751708683) (lf 909808493555613716) (lf 1187975)) (node (lf 11879702699) (lf 981870489130188828) (lf 11879702699) (lf 11879702699)) (node (lf 6376071239) (lf 1026926275271098432) (lf 6376071239) (lf 6376071239)) (node (lf 1040507) (lf 1103475378200330276) (lf 1040507) (lf 1040507))) (node (node (lf 10256632915856606773254) (lf 1138746) (lf 765696604417376282) (lf 10256632915856606773254)) (node (lf 16711622839) (lf 954863182198259764) (lf 16711622839) (lf 16711622839)) (node (lf 15101304989) (lf 9150566961834990714964) (lf 15101304989) (lf 15101304989)) (node (lf 3277079) (lf 134705074077790) (lf 3277079) (lf 3277079))) (node (node (lf 6375612447) (lf 15435874315) (lf 1071957877524906022) (lf 6375612447)) (node (lf 15235342531) (lf 100062672142390) (lf 15235342531) (lf 15235342531)) (node (lf 7449927779) (lf 1103475376321282056) (lf 7449927779) (lf 7449927779)) (node (lf 3547567) (lf 828752500516749320) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 6272631652368769122316) (lf 13221798021)) (node (lf 90068884532267570048622602) (lf 7084369465202851627036) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5302214727) (lf 1117012562409111610) (lf 5302214727) (lf 5302214727)) (node (lf 2023669) (lf 1103490770423824406) (lf 2023669) (lf 2023669))) (node (node (lf 2214731789) (lf 1105972) (lf 828747003898052630) (lf 2214731789)) (node (lf 12953460911) (lf 981879282806980652) (lf 12953460911) (lf 12953460911)) (node (lf 6510288969) (lf 8486457146985404858440) (lf 6510288969) (lf 6510288969)) (node (lf 1941693) (lf 1130525563267301412) (lf 1941693) (lf 1941693))) (node (node (lf 101165137297544) (lf 7114014731) (lf 101166210138144) (lf 101165137297544)) (node (lf 69823350956091) (lf 1008911876090232884) (lf 69823350956091) (lf 69823350956091)) (node (lf 123160269373598) (lf 9150593986731289870426) (lf 123160269373598) (lf 123160269373598)) (node (lf 3277089) (lf 134703462613062) (lf 3277089) (lf 3277089))) (node (node (lf 53330676293649) (lf 1035944471856726100) (lf 909828291610361904) (lf 53330676293649)) (node (lf 954873085387358340) (lf 116560447045686) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1108016365720846534) (lf 1103503963624030216) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342667) (lf 882806691161735176) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548871) (lf 3539291) (lf 8781650052977196253192) (lf 548871)) (node (lf 15235113123) (lf 1117015860944044043) (lf 118759604551760) (lf 15235113123)) (node (lf 48933166964805) (lf 1008906379203444790) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076604459) (lf 1130512367516958732) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 221195) (lf 10470121500) (lf 8191246158425383026700) (lf 221195)) (node (lf 11068532859376786243596) (lf 7379562406379015110684) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 696403) (lf 9150485886046581620800) (lf 696403) (lf 696403)) (node (lf 958517) (lf 1130512368456482842) (lf 958517) (lf 958517))) (node (node (lf 10134659219) (lf 864791193073483830) (lf 999900282413105174) (lf 10134659219)) (node (lf 34638307680279) (lf 9150449846254446313516) (lf 34638307680279) (lf 34638307680279)) (node (lf 51133398212635) (lf 126458065109076) (lf 51133398212635) (lf 51133398212635)) (node (lf 3449251) (lf 1130500274902138922) (lf 3449251) (lf 3449251))) (node (node (lf 8043492070650799079562) (lf 1026926277485690944) (lf 7305658340891777351716) (lf 8043492070650799079562)) (node (lf 105015575691422) (lf 981901273039798324) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101296856) (lf 125352782151780) (lf 15101296856) (lf 15101296856)) (node (lf 3309873) (lf 5682227753418909384712) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597575) (lf 3457387) (lf 8781316788803793485836) (lf 1597575)) (node (lf 6912663591) (lf 126453166358630) (lf 8191327255104513048646) (lf 6912663591)) (node (lf 48933703852041) (lf 1026926274868150330) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076833871) (lf 1103473178103300116) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 6346382602072256233604) (lf 819749693805658123) (lf 7231817312605183361044) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 125354795368476) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 102762974726248130400518164) (lf 954868682575216704) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130743) (lf 134703462531104) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312403) (lf 100062672109579) (lf 891797393312579610) (lf 10537312403)) (node (lf 105015642841239) (lf 8265123224305089069100) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956382669815962) (lf 15301689444) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211535) (lf 1130522265537675312) (lf 3211535) (lf 3211535))) (node (node (lf 121506572230797) (lf 1035937874518523976) (lf 828755801064947750) (lf 121506572230797)) (node (lf 5570601027) (lf 125352782102580) (lf 5570601027) (lf 5570601027)) (node (lf 7315693637) (lf 1130484879457419272) (lf 7315693637) (lf 7315693637)) (node (lf 3506491) (lf 8191029983444245594120) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 8191048000041778364428) (lf 2483200005)) (node (lf 319497) (lf 774704906270769180) (lf 319497) (lf 319497)) (node (lf 12175256455500754599946) (lf 15435874362) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974965) (lf 1130488178931875862) (lf 974965) (lf 974965))) (node (node (lf 1302667) (lf 94567328989228) (lf 7969732111551181389844) (lf 1302667)) (node (lf 11745452199) (lf 8486529180390187106332) (lf 11745452199) (lf 11745452199)) (node (lf 6376022039) (lf 1116998268758081600) (lf 6376022039) (lf 6376022039)) (node (lf 2056411) (lf 101166076616740) (lf 2056411) (lf 2056411))) (node (node (lf 100615985488019) (lf 119855827861562) (lf 999900282681540634) (lf 100615985488019)) (node (lf 34638576050203) (lf 100064014286900) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338139) (lf 9150593983432754987092) (lf 6510338139) (lf 6510338139)) (node (lf 3195163) (lf 909831586185822270) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 16643981319) (lf 7969885243834116915238) (lf 4228112407)) (node (lf 55531042054213) (lf 7822284278442500816950) (lf 55531042054213) (lf 55531042054213)) (node (lf 6912794663) (lf 138001058430984) (lf 6912794663) (lf 6912794663)) (node (lf 3260741) (lf 8191093033839028895752) (lf 3260741) (lf 3260741)))) (node (node (node (lf 188423) (lf 3539327) (lf 7453232280287582666764) (lf 188423)) (node (lf 94569476931722) (lf 8043600157037493141532) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449731143) (lf 1117015860944044090) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 137998776270870) (lf 2007219) (lf 2007219))) (node (node (lf 3288473609) (lf 116553870114827) (lf 747680004065984534) (lf 3288473609)) (node (lf 864788446912544912) (lf 94566456131628) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769429) (lf 9150566955237920948296) (lf 66526963769429) (lf 66526963769429)) (node (lf 69826438225983) (lf 1130500274633703462) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 118759605059720) (lf 136348770959418) (lf 101166478606368) (lf 118759605059720)) (node (lf 69823350956063) (lf 1116998268757737524) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843297) (lf 9150612001129799385178) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 1130525565549002822) (lf 3309863) (lf 3309863))) (node (node (lf 87046201075363972919820304) (lf 116557293273172) (lf 972874282441506864) (lf 87046201075363972919820304)) (node (lf 1026937276696404100) (lf 126456051843126) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1108016365720617126) (lf 1103463281961631756) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3260753) (lf 999900281473581064) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 286739) (lf 3408225) (lf 6051198665889813790732) (lf 286739)) (node (lf 6778363941) (lf 1035953267949748324) (lf 891817185193279550) (lf 6778363941)) (node (lf 5436416071) (lf 1026920777712959542) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133265261412394) (lf 137998105182220) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1269899) (lf 1026906483658555403) (lf 8781559983183671934988) (lf 1269899)) (node (lf 130303739125901) (lf 8412580074508629049372) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698586323) (lf 123158187999296) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 1130522264061280282) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 954863185621057590) (lf 8191210135125922136086) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 9150485875051465343020) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608357357961290) (lf 123159932829786) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178761) (lf 1103489672254357546) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 1116998269764829248) (lf 828755800930730020) (lf 1286173)) (node (lf 175926223028256) (lf 1117009263874179124) (lf 175926223028256) (lf 175926223028256)) (node (lf 6778806307) (lf 137997837049864) (lf 6778806307) (lf 6778806307)) (node (lf 3424565) (lf 8190984947447971807240) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335443) (lf 3309935) (lf 675616915288408076) (lf 1335443)) (node (lf 127005875298467) (lf 8456585223) (lf 127005875298467) (lf 127005875298467)) (node (lf 110514274869385) (lf 13422362682) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438291503) (lf 134702523645972) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 774704907278172292) (lf 864785690750451723) (lf 7969687075554907602964) (lf 774704907278172292)) (node (lf 4228259887) (lf 8265096193911231774748) (lf 4228259887) (lf 4228259887)) (node (lf 121510599237781) (lf 9150566950839874437184) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147481) (lf 16844980256) (lf 8121147481) (lf 8121147481))) (node (node (lf 14295474325) (lf 100064618856502) (lf 6272631660065350516762) (lf 14295474325)) (node (lf 7010591510958326464662) (lf 9150593961442522431532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869853) (lf 136354877866086) (lf 6241869853) (lf 6241869853)) (node (lf 3326223) (lf 134703329247300) (lf 3326223) (lf 3326223))) (node (node (lf 990895282651873428) (lf 109960491941960) (lf 828759099599880230) (lf 990895282651873428)) (node (lf 5570650179) (lf 136347898544180) (lf 5570650179) (lf 5570650179)) (node (lf 125909316706469) (lf 1130488177992351752) (lf 125909316706469) (lf 125909316706469)) (node (lf 3309887) (lf 738665108095631368) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 765688905285763084) (lf 10000343173)) (node (lf 401417) (lf 10469408796) (lf 401417) (lf 401417)) (node (lf 119860593516682) (lf 1008922871206674490) (lf 119860593516682) (lf 119860593516682)) (node (lf 974931) (lf 1130493676490096662) (lf 974931) (lf 974931))) (node (node (lf 1433735) (lf 100064618266676) (lf 101165002522644) (lf 1433735)) (node (lf 16040452263) (lf 9150620974244193681436) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856315781142) (lf 119860189937736) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 1711434936395595868) (lf 1103490771363348516) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14563860629) (lf 123154362794042) (lf 891797393983979546) (lf 14563860629)) (node (lf 11585104751532957843482) (lf 126450682773556) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6376087631) (lf 9150611997831264501844) (lf 6376087631) (lf 6376087631)) (node (lf 3326235) (lf 1130522266477199422) (lf 3326235) (lf 3326235))) (node (node (lf 12819095707) (lf 1106046) (lf 855785095679164458) (lf 12819095707)) (node (lf 117111478853827) (lf 8486367065097252634678) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214782563297027211302) (lf 1130511267736879112) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227975) (lf 7305658325498614562824) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1237127) (lf 109960223064075) (lf 7305676342096147333132) (lf 1237127)) (node (lf 26941055131661) (lf 9150404801462079504412) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 1117019159478976570) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 1130525562327777302) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 125351036878859) (lf 999881586956828694) (lf 5436219409)) (node (lf 3557187619) (lf 819749697295401004) (lf 3557187619) (lf 3557187619)) (node (lf 136904298930389) (lf 9150593976835685220424) (lf 136904298930389) (lf 136904298930389)) (node (lf 14093884496544365527102) (lf 138001058676774) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 50031738724379) (lf 900825487650652224) (lf 909831583300042784) (lf 50031738724379)) (node (lf 69823216705567) (lf 1008916274136809524) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332689952801) (lf 1117012562812010586) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 1130522267282505802) (lf 3195179) (lf 3195179))) (node (node (lf 2885984291) (lf 1026940571136852058) (lf 909831590682116158) (lf 2885984291)) (node (lf 6912794691) (lf 8043735279319965663286) (lf 6912794691) (lf 6912794691)) (node (lf 8121016393) (lf 1103466580496564236) (lf 8121016393) (lf 8121016393)) (node (lf 3391829) (lf 7305793433487435923464) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1106053) (lf 3391845) (lf 828743704692031500) (lf 1106053)) (node (lf 125905692565637) (lf 1117018061242564708) (lf 972881979022901310) (lf 125905692565637)) (node (lf 4899528713) (lf 1116992771199942710) (lf 4899528713) (lf 4899528713)) (node (lf 7315742821) (lf 1103512759985618956) (lf 7315742821) (lf 7315742821))) (node (node (lf 24740957921293) (lf 85771235967004) (lf 5682272796012252938260) (lf 24740957921293)) (node (lf 103915728511117) (lf 109961632350236) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569875) (lf 136352327729216) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 137999715434528) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 1008906381149601846) (lf 972859988790345750) (lf 14161240211)) (node (lf 101717107957927) (lf 123156845821996) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066955) (lf 136354072559706) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 1103500667370799146) (lf 3326217) (lf 3326217))) (node (node (lf 18143888187405) (lf 13422878792) (lf 855785095276511268) (lf 18143888187405)) (node (lf 869299194305118384) (lf 1035947767908483124) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369789635) (lf 134701181263908) (lf 15369789635) (lf 15369789635)) (node (lf 3359031) (lf 7305577260705321746440) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3391859) (lf 6272586616372495335436) (lf 1089541)) (node (lf 1035927981061849222) (lf 136348502573176) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 972888033719779464) (lf 1035937872303685690) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911023) (lf 1103490770289606676) (lf 16040911023) (lf 16040911023))) (node (node (lf 647199) (lf 954857684640038923) (lf 101165002129428) (lf 647199)) (node (lf 7449468971) (lf 8412697168098940895260) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406036) (lf 1008911876761583680) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905708437688) (lf 138003608223776) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1237015) (lf 109960223064122) (lf 7305658335394219212826) (lf 1237015)) (node (lf 9076653869361651826838) (lf 1035922480751755308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 16644030584) (lf 15101305051) (lf 15101305051)) (node (lf 3277077) (lf 138002266783818) (lf 3277077) (lf 3277077))) (node (node (lf 1302559) (lf 15033491552) (lf 909828290939273254) (lf 1302559)) (node (lf 14161584323) (lf 981884780365168694) (lf 14161584323) (lf 14161584323)) (node (lf 1099004218327990436) (lf 738665113934135304) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440961) (lf 891787497707929608) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074117765) (lf 3473789) (lf 891789696731185164) (lf 11074117765)) (node (lf 58827831877675) (lf 85769020932124) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 116556688949306) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 1130500273559961622) (lf 811091) (lf 811091))) (node (node (lf 1695919) (lf 105562176487476) (lf 8191246162823429537812) (lf 1695919)) (node (lf 4362477613) (lf 1116978477951549468) (lf 4362477613) (lf 4362477613)) (node (lf 1777753) (lf 13422641224) (lf 1777753) (lf 1777753)) (node (lf 2007277) (lf 134701180911652) (lf 2007277) (lf 2007277))) (node (node (lf 12416360585) (lf 125353654517818) (lf 765702099425329184) (lf 12416360585)) (node (lf 12684992669) (lf 900825483422728244) (lf 12684992669) (lf 12684992669)) (node (lf 123710025195727) (lf 1117009264277127252) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522845) (lf 134703328395332) (lf 3522845) (lf 3522845))) (node (node (lf 14966841503) (lf 1008922873824018516) (lf 8191210146121038413866) (lf 14966841503)) (node (lf 117111478853765) (lf 7822320307239519846454) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805726941383) (lf 134699301863432) (lf 135805726941383) (lf 135805726941383)) (node (lf 3195211) (lf 7010528434717234380808) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4899020805) (lf 85770967089180) (lf 855785093665898508) (lf 4899020805)) (node (lf 26941055082509) (lf 954848888547131420) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978770998051014) (lf 136347898544186) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1859795) (lf 1130493676758532122) (lf 1859795) (lf 1859795))) (node (node (lf 96766755176584) (lf 136348502523956) (lf 7010510428015306260502) (lf 96766755176584)) (node (lf 12282388627) (lf 981879282807029804) (lf 12282388627) (lf 12282388627)) (node (lf 16711885013) (lf 1026930674659786824) (lf 16711885013) (lf 16711885013)) (node (lf 3195139) (lf 1130514568285077542) (lf 3195139) (lf 3195139))) (node (node (lf 85232590831888008332066826) (lf 12885426187) (lf 108857020432416) (lf 85232590831888008332066826)) (node (lf 96114251522628260181950494) (lf 14227767348) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12986944728738600517664) (lf 9150621011627589025888) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326251) (lf 134705073340496) (lf 3326251) (lf 3326251))) (node (node (lf 11208532131) (lf 119855828156506) (lf 1071961177267748926) (lf 11208532131)) (node (lf 127007486189767) (lf 954863185017077814) (lf 127007486189767) (lf 127007486189767)) (node (lf 991333) (lf 1103472078054785036) (lf 991333) (lf 991333)) (node (lf 3359063) (lf 891787498379329544) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 972852292208951304) (lf 286725)) (node (lf 12013854883) (lf 123152416636939) (lf 999907981276201030) (lf 12013854883)) (node (lf 1035941177349128326) (lf 981884782781349942) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 59930564976683) (lf 1130507969470382092) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 900799099506311300) (lf 85771235573788) (lf 7453340366678639755276) (lf 900799099506311300)) (node (lf 11068532859376786292772) (lf 85769020981276) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12396644407632502259728) (lf 8412616123096857378880) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 991349) (lf 134702523695130) (lf 991349) (lf 991349))) (node (node (lf 5570207763) (lf 100064618299446) (lf 855785094336987158) (lf 5570207763)) (node (lf 1387172460461588500) (lf 105564659515436) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1117015867454554312) (lf 119860995244116) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3318163) (lf 1130525563401519142) (lf 3318163) (lf 3318163))) (node (node (lf 120407060603027) (lf 1008911876090232843) (lf 999917870841004064) (lf 120407060603027)) (node (lf 105565935550622) (lf 868404) (lf 105565935550622) (lf 105565935550622)) (node (lf 123709958095064) (lf 9150621013826612281444) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522861) (lf 1130534363252768862) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1138823) (lf 3228009) (lf 666609716033650700) (lf 1138823)) (node (lf 1368103) (lf 1117019160485757030) (lf 972885277557784644) (lf 1368103)) (node (lf 48933166948361) (lf 954868679756480570) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676909) (lf 137998641659924) (lf 15906676909) (lf 15906676909))) (node (node (lf 86321394720901) (lf 85771236130844) (lf 6272586620770541846548) (lf 86321394720901)) (node (lf 8707655931444491223180) (lf 116558702215196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 102762974726248130400632900) (lf 8486457142587358347328) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798647) (lf 16845832224) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801122309) (lf 1035927979182309430) (lf 101165404782618) (lf 46732801122309)) (node (lf 101717107859607) (lf 11543756844) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 136354475212896) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293453) (lf 1130507971886301232) (lf 3293453) (lf 3293453))) (node (node (lf 10478164982626875768844) (lf 1008916276754251848) (lf 999889283538616356) (lf 10478164982626875768844)) (node (lf 1597507) (lf 1117015860944044084) (lf 1597507) (lf 1597507)) (node (lf 7315693667) (lf 1103458883646619656) (lf 7315693667) (lf 7315693667)) (node (lf 3391803) (lf 7305586267904576503816) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3408249) (lf 7453178237092054122508) (lf 1409392645)) (node (lf 319525) (lf 8412490002516081475612) (lf 319525) (lf 319525)) (node (lf 1663051) (lf 14630469690) (lf 1663051) (lf 1663051)) (node (lf 15973843120) (lf 1103503964429336596) (lf 15973843120) (lf 15973843120))) (node (node (lf 1302673) (lf 1026915282369413164) (lf 81369229426708) (lf 1302673)) (node (lf 11879702695) (lf 8412724189696705167388) (lf 11879702695) (lf 11879702695)) (node (lf 7986733145) (lf 1026926276613275712) (lf 7986733145) (lf 7986733145)) (node (lf 1007723) (lf 1130496975964553252) (lf 1007723) (lf 1007723))) (node (node (lf 10671546515) (lf 116557292929082) (lf 8191120065332397817882) (lf 10671546515)) (node (lf 16711688377) (lf 981884780365135924) (lf 16711688377) (lf 16711688377)) (node (lf 14832803997) (lf 981901275455766612) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 138003608961118) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 15436177510) (lf 7305766428382346068006) (lf 2080595991)) (node (lf 14161633475) (lf 1116992771199549494) (lf 14161633475) (lf 14161633475)) (node (lf 6913024071) (lf 1130496974085505032) (lf 6913024071) (lf 6913024071)) (node (lf 3178821) (lf 7010501413119470108680) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 6272640659568023879692) (lf 7231862348606289805445)) (node (lf 90068884532267569981440010) (lf 7379517370382741323804) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 119855223881786) (lf 6375989323) (lf 6375989323)) (node (lf 2056437) (lf 1130512368188047382) (lf 2056437) (lf 2056437))) (node (node (lf 3288473613) (lf 425995) (lf 7010456384819777716246) (lf 3288473613)) (node (lf 12953460909) (lf 1008900880973856812) (lf 12953460909) (lf 12953460909)) (node (lf 8120967257) (lf 9150539933640156676168) (lf 8120967257) (lf 8120967257)) (node (lf 1810621) (lf 1103512761596231716) (lf 1810621) (lf 1810621))) (node (node (lf 118757323341960) (lf 9329000506) (lf 891803990382395424) (lf 118757323341960)) (node (lf 35738356211759) (lf 1026926274868150324) (lf 35738356211759) (lf 35738356211759)) (node (lf 1008928926708908190) (lf 1008926171754922074) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326241) (lf 138001997496390) (lf 3326241) (lf 3326241))) (node (node (lf 10625612834976808796176) (lf 116557561544788) (lf 101166881570864) (lf 10625612834976808796176)) (node (lf 1026930679425286276) (lf 119858981978166) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1108016365720846502) (lf 1130525561388253192) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3178833) (lf 891813890416492552) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155659) (lf 3277151) (lf 5534689831825006821388) (lf 155659)) (node (lf 1351717) (lf 123154363039840) (lf 122058139484240) (lf 1351717)) (node (lf 4899528773) (lf 9150593966940080570422) (lf 4899528773) (lf 4899528773)) (node (lf 58830516477995) (lf 1103492968776024076) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 352267) (lf 954848892238331932) (lf 8781541968785162420236) (lf 352267)) (node (lf 97318390292645) (lf 105563585773596) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 900825487046672448) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 1130514567479771162) (lf 2040053) (lf 2040053))) (node (node (lf 10403094675) (lf 864791188308672523) (lf 7305766419586253045782) (lf 10403094675)) (node (lf 34638307581975) (lf 864785694911365164) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905995) (lf 14227947604) (lf 52232909905995) (lf 52232909905995)) (node (lf 3514795) (lf 134702523826218) (lf 3514795) (lf 3514795))) (node (node (lf 981871590655615114) (lf 1035933476740448320) (lf 747687703466000420) (lf 981871590655615114)) (node (lf 1581121) (lf 1008922871206674484) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 126452293779558) (lf 1859683) (lf 1859683)) (node (lf 3326257) (lf 630578716770140168) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1204363) (lf 3539307) (lf 5682272791614206427148) (lf 1204363)) (node (lf 30239724199971) (lf 136348502524010) (lf 972888576092667978) (lf 30239724199971)) (node (lf 5436416009) (lf 1035933474257109050) (lf 5436416009) (lf 5436416009)) (node (lf 69826438324303) (lf 1130494775867523092) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 702640716170477700) (lf 94561892663303) (lf 7305604288900155785236) (lf 702640716170477700)) (node (lf 1433647) (lf 10469851164) (lf 1433647) (lf 1433647)) (node (lf 119311307530437) (lf 8412697187890150195264) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781943) (lf 138001997414432) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408787) (lf 100064887128118) (lf 909811792090497050) (lf 14295408787)) (node (lf 100617327796375) (lf 9150566939844758159404) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 136354743648356) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 1130525564072607792) (lf 3244303) (lf 3244303))) (node (node (lf 121506572181645) (lf 1117002667811340360) (lf 7010528451209908797478) (lf 121506572181645)) (node (lf 6644342851) (lf 126452293746740) (lf 6644342851) (lf 6644342851)) (node (lf 7315693605) (lf 1103464381204840456) (lf 7315693605) (lf 7315693605)) (node (lf 3522875) (lf 693629111553441800) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 8781343810401557757964) (lf 4630683653)) (node (lf 3288637449) (lf 819740897712701468) (lf 3288637449) (lf 3288637449)) (node (lf 12175328513094792527882) (lf 868410) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 958563) (lf 134700240994326) (lf 958563) (lf 958563))) (node (node (lf 1433739) (lf 94567060717612) (lf 828753600833699860) (lf 1433739)) (node (lf 12819226795) (lf 1026906484061798428) (lf 12819226795) (lf 12819226795)) (node (lf 5570617367) (lf 105561572851776) (lf 5570617367) (lf 5570617367)) (node (lf 1007725) (lf 1103486373316771876) (lf 1007725) (lf 1007725))) (node (node (lf 819742003734659206) (lf 119852807700491) (lf 7453340374375221149722) (lf 819742003734659206)) (node (lf 32439015923739) (lf 109955995090996) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701915) (lf 1008922873220038740) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244315) (lf 1130514569895690302) (lf 3244315) (lf 3244315))) (node (node (lf 6375596055) (lf 16644104312) (lf 8191246172719034187814) (lf 6375596055)) (node (lf 11953868501719538221060) (lf 8043645207327418089526) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61029808365639) (lf 1103486371437723656) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342661) (lf 6272640657369000624136) (lf 3342661) (lf 3342661)))) (node (node (node (lf 319495) (lf 9060122635) (lf 8191102043237306908684) (lf 319495)) (node (lf 95668988559498) (lf 8264961085922410414108) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449862223) (lf 123153758814266) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 1103500666028621846) (lf 2056439) (lf 2056439))) (node (node (lf 5435957257) (lf 119855827861556) (lf 855766396733489174) (lf 5435957257)) (node (lf 1466419) (lf 100067101294636) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 981894678385999944) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544902529118) (lf 101166210785318) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 118759605043336) (lf 9060728890) (lf 104465953177632) (lf 118759605043336)) (node (lf 34638576148527) (lf 105561572507700) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690051105) (lf 1035947769519194202) (lf 53332690051105) (lf 53332690051105)) (node (lf 3424553) (lf 1103512763877933126) (lf 3424553) (lf 3424553))) (node (node (lf 10625756967207516225552) (lf 116556688949259) (lf 8191327243009885143088) (lf 10625756967207516225552)) (node (lf 1630279) (lf 12214681654) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 1130484879725854732) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293521) (lf 7305766411889671651336) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548883) (lf 3440993) (lf 6124985642184786214924) (lf 548883)) (node (lf 6778429477) (lf 125351439925259) (lf 7969885257028256448574) (lf 6778429477)) (node (lf 44535120453641) (lf 1026920779055136822) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288167125515646877738) (lf 1103500665357533196) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1400971) (lf 1026906486276390940) (lf 972854491232206860) (lf 1400971)) (node (lf 103915728511141) (lf 864776897476165660) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295916739) (lf 125357211287616) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 1130525562596212762) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013723795) (lf 954863182198259723) (lf 891795194960723990) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 900814491930394668) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825608357357961242) (lf 125358956118106) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211529) (lf 1130512369530224682) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236565) (lf 1116998270033264704) (lf 7010528450110397169700) (lf 18143888236565)) (node (lf 175926222913568) (lf 116556688949300) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181492323) (lf 137998776573974) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 5682263782215928414216) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597587) (lf 3342703) (lf 8781325796003048243212) (lf 1597587)) (node (lf 127005875364007) (lf 9060728938) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502125705) (lf 981894675969933370) (lf 119310502125705) (lf 119310502125705)) (node (lf 13503516619794991923246) (lf 138001058529300) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 139275) (lf 900814492534374444) (lf 738671705165398036) (lf 139275)) (node (lf 7449485359) (lf 8412670146501176623132) (lf 7449485359) (lf 7449485359)) (node (lf 119311307415701) (lf 981890280339488832) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693419988264583256) (lf 134704670638112) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14295408773) (lf 100064014286859) (lf 7969732114849716273178) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 9150611975841031946284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 15436071014) (lf 6510321749) (lf 6510321749)) (node (lf 3178773) (lf 134703463465030) (lf 3178773) (lf 3178773))) (node (node (lf 990895282651873420) (lf 14228217940) (lf 855785095410728998) (lf 990895282651873420)) (node (lf 6644392003) (lf 900819985864540214) (lf 6644392003) (lf 6644392003)) (node (lf 130307497435301) (lf 134699301470216) (lf 130307497435301) (lf 130307497435301)) (node (lf 3350935) (lf 747672307484590088) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3391869) (lf 101164465258508) (lf 11074084997)) (node (lf 1333091880531165192) (lf 981870486713958428) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 119860392116362) (lf 1026937269984591930) (lf 119860392116362) (lf 119860392116362)) (node (lf 974899) (lf 1103473178237517846) (lf 974899) (lf 974899))) (node (node (lf 1695879) (lf 100059182432267) (lf 7453340371076686266388) (lf 1695879)) (node (lf 16040583343) (lf 1035913684658733084) (lf 16040583343) (lf 16040583343)) (node (lf 12618104419557378146326) (lf 123158724870216) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 2056429) (lf 1130512369127571492) (lf 2056429) (lf 2056429))) (node (node (lf 12416376969) (lf 123154631229498) (lf 972862187813601306) (lf 12416376969)) (node (lf 11585104749883086422042) (lf 7114014772) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8523604059) (lf 1026937271729553492) (lf 8523604059) (lf 8523604059)) (node (lf 3375389) (lf 1130525565012131902) (lf 3375389) (lf 3375389))) (node (node (lf 14966579355) (lf 1032203) (lf 909828291207708714) (lf 14966579355)) (node (lf 125907571876035) (lf 864791191127326774) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526599) (lf 1103490769484300296) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260743) (lf 747672310303211528) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1368199) (lf 136348502523915) (lf 7453250294686092181516) (lf 1368199)) (node (lf 24741897609229) (lf 819740902544556060) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 126452293746746) (lf 14966972615) (lf 14966972615)) (node (lf 2056419) (lf 1130534358420930582) (lf 2056419) (lf 2056419))) (node (node (lf 9731940489) (lf 125353654517812) (lf 6272631657866327261206) (lf 9731940489)) (node (lf 3557187603) (lf 9150404810258172526636) (lf 3557187603) (lf 3557187603)) (node (lf 15101272277) (lf 1008916276150272072) (lf 15101272277) (lf 15101272277)) (node (lf 115457101795695841518534718) (lf 1130507971215212582) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 50031738740763) (lf 900825483422728203) (lf 104458973855776) (lf 50031738740763)) (node (lf 96111964126363120197550110) (lf 109958276907060) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332555735073) (lf 8486529217773582450784) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244331) (lf 1130525565817438282) (lf 3244331) (lf 3244331))) (node (node (lf 2886000675) (lf 1035947770391609434) (lf 104465953325118) (lf 2886000675)) (node (lf 6912860231) (lf 8265096208204882935862) (lf 6912860231) (lf 6912860231)) (node (lf 991335) (lf 1130488178260787212) (lf 991335) (lf 991335)) (node (lf 3424597) (lf 882780299124572168) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3424613) (lf 7010429357724455305228) (lf 1138821)) (node (lf 94569074278532) (lf 125353386295396) (lf 999903577189777470) (lf 94569074278532)) (node (lf 48933703852101) (lf 100064014712886) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742765) (lf 1130534357749841932) (lf 7315742765) (lf 7315742765))) (node (node (lf 80999653353768227677749252) (lf 1116978478555529244) (lf 675621310113693716) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 8265042150715703230492) (lf 130304007577741) (lf 130304007577741)) (node (lf 981901281160872082) (lf 12885934144) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8523800679) (lf 137999849668640) (lf 8523800679) (lf 8523800679))) (node (node (lf 7748434236364146507923) (lf 1008906378532012043) (lf 8191327228716233981974) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 125355869110316) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066907) (lf 14630764634) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 1130522265135022122) (lf 3178765) (lf 3178765))) (node (node (lf 51129505521685) (lf 13422911560) (lf 891813892295540772) (lf 51129505521685)) (node (lf 106115624304824) (lf 119853881704500) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369789603) (lf 138001460928574) (lf 15369789603) (lf 15369789603)) (node (lf 3408183) (lf 666607517010395144) (lf 3408183) (lf 3408183)))) (node (node (node (lf 872488965) (lf 3424627) (lf 828747003226963980) (lf 872488965)) (node (lf 1035927981531652230) (lf 136348771008632) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 110514207752328) (lf 109958276907066) (lf 110514207752328) (lf 110514207752328)) (node (lf 131407076245678) (lf 1130512368053829652) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647215) (lf 981879286095626284) (lf 855765297221861396) (lf 647215)) (node (lf 4228243495) (lf 8486484144393913319452) (lf 4228243495) (lf 4228243495)) (node (lf 9002984002601856041108) (lf 9150593972437638709312) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531563521802424) (lf 138004682096672) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2080563219) (lf 109955995090955) (lf 8191102050933888303130) (lf 2080563219)) (node (lf 9076653868811560468630) (lf 1116987273641803820) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853205) (lf 8265123246295321624660) (lf 14832853205) (lf 14832853205)) (node (lf 3162391) (lf 16443179088) (lf 3162391) (lf 3162391))) (node (node (lf 2214846491) (lf 15033524320) (lf 101166210482214) (lf 2214846491)) (node (lf 15235326147) (lf 1008906378532044854) (lf 15235326147) (lf 15235326147)) (node (lf 9003074083391570215076) (lf 1130493675550572552) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473729) (lf 74772159660040) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221601413) (lf 3506557) (lf 909804095509102604) (lf 13221601413)) (node (lf 58827831894059) (lf 1116978477548339228) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465223) (lf 1008926169741606970) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 134702523662358) (lf 811059) (lf 811059))) (node (node (lf 7600842271574581133446) (lf 105557411659787) (lf 972858889278717972) (lf 7600842271574581133446)) (node (lf 4362477585) (lf 819749693805723692) (lf 4362477585) (lf 4362477585)) (node (lf 6510288981) (lf 136352864600136) (lf 6510288981) (lf 6510288981)) (node (lf 2007261) (lf 137999715794980) (lf 2007261) (lf 2007261))) (node (node (lf 14563844233) (lf 126452897726522) (lf 101166075904032) (lf 14563844233)) (node (lf 1564735) (lf 12885426228) (lf 1564735) (lf 1564735)) (node (lf 123710025195679) (lf 8412724223781565628506) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178785) (lf 1103500669115629636) (lf 3178785) (lf 3178785))) (node (node (lf 999903581552459926) (lf 1026937269984591883) (lf 891806190077001770) (lf 999903581552459926)) (node (lf 125907571875973) (lf 8265042165009354391606) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941351) (lf 137997836746760) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244363) (lf 8191120055436793167880) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4899086345) (lf 85765396856843) (lf 909828289194442764) (lf 4899086345)) (node (lf 59926672416805) (lf 981870486714007580) (lf 59926672416805) (lf 59926672416805)) (node (lf 1513262256791076936) (lf 109964048269376) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1859763) (lf 1130494776270176282) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 136347495333899) (lf 7969741119849947774998) (lf 1204243)) (node (lf 100067571941522) (lf 1026915279751823404) (lf 100067571941522) (lf 100067571941522)) (node (lf 136904298930377) (lf 9150620998433449492552) (lf 136904298930377) (lf 136904298930377)) (node (lf 3219847) (lf 137999850012710) (lf 3219847) (lf 3219847))) (node (node (lf 85232590957989897477251082) (lf 12886040640) (lf 999907975236206624) (lf 85232590957989897477251082)) (node (lf 106115691372719) (lf 14630469684) (lf 106115691372719) (lf 106115691372719)) (node (lf 12986944728738332016672) (lf 1035951068054077536) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375405) (lf 138003608223824) (lf 3375405) (lf 3375405))) (node (node (lf 11476967587) (lf 119855223881739) (lf 891820490707484740) (lf 11476967587)) (node (lf 927851487757353094) (lf 8265123229802647207990) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 827465) (lf 1103473177566429196) (lf 827465) (lf 827465)) (node (lf 3408215) (lf 7969885227341442498568) (lf 3408215) (lf 3408215)))))))
set_option maxRecDepth 524288 in
private def p39277 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4eb673f8e8b0cf619bc726833f061e4ea45e253ab96820dc457a53a9a7520d841b88ccea753307c1b28bd6a74f4aa41a953a5a7264aa61c992a90f494e8e1b48bc48de71a842a886f2a7430bcc180539f9e9e11a47ac539b812a4e6a9cec1d507194e6e136826b006a036496153998a9e3a5a970c1d325c14e5604a86cd27294e5e04a86cd007e01047038e39272b043c0d48190a7270be41b8835290c7219443192b68e731ce44298716a6773a0c3068e8ea59f4b2c52182d90db60b5c99d92ce8acb15946da533b85ae290c16c80db03b2077431f933b0bc23ce47a384d11cc14dc6235846726e14e462ab8e74a71b0764191838c949b043c9774a4384964b2c16b835f0db61b649c6938b03aa290c0da813302ba094412a8dc31b7e07f410f4a438c521b0c9c88a41149a290c525868d05e61a5c12886f1252e0c029c8c0c7019a4e440ae92dd27264e540cc82551b714e5612a8db4a72709546d452dd818e033496e539181664e3e9c793911bde065c6fb5391833a0664712538f9c4e39e40cd8dfaa70f1a349c3538d868e0d141c2538b871a0d041c453899d620704734538785e64db29c2d35f1c9a06fc7285383837a3a840df81c11d064b8472d5381828a04240808e24a6ff098c06086ff0ee94df63668f1924da3c5a9bdc8430ed14de63b1937790861c629bac6cd1bb649b46ec53738d9a11a423693719dfa49b477d536f81ea03029b6c301252a0d4a9b5c8650f494da606d838ca6cf1b349b2c09908a94d8e07880ed1b714d8604980b0a6bf07040e38e78a6bb1e4c180535b90a61c82923c6630daa491c41d47138e261bca9acc6870e264ada9abc05d01594d564298774a6a711dc99c5351837e06649a7c0c101424d3639588510e3d4d2e049805301594d260a881b4a68f11a42368f628e131f6406087090e694d1639780c0a68703041fc872f2683210c3ea533f80de01c477d533d8d9a115299dc6db0cf619bc19d83a507094ce6366856aa66f00d413752e1812a4b8299ad26d1ed94cce3a18144a6630424382532da65a0302382c70501814cbe4218742a65b1d0c421872e8e0b1c14398478d81821ccc17087078e0e1e32995d3291d2e073c7265329838e072c73a53278c1a39a2992c08d011e3a0a991c05d043d4c86428873ea5bf030496f8714a63f0b4c03b832104711d464198750a63b1b5c323531b840a09ba98cc38f03cd4c5e982875ea62b0e641908384a6271dac382c7050e8a0512988c093015d4c3e0e38144a61b214c3a6530b821214440be53098db61b5c15482ad012e0b3c983c1ff04dd4c1642887d0a6071d3437fc8530e5900360be874d0ea21bfc382872d0fc20304006844c8df71bec980c75f03d1221e36d86d9012602540db889d04ba221a97fc38901be0e3c22d92fd83ce4bee06092df0ebd4be63668e4b812a063a70fce4b0332024c70f52f78db60e1497ac38d05920e92979c67b0cde01d403b833b25ad4bc606382eca5df075496152ed8e8a20cc3b552eb8e7e214438a52e98ec2214c39c4225812e08923b6c7070ed920ae433885910554b9e07981e6a5cb1db406087070e654b8636692e0844b0b3c13542218442008c11252e3812a4b8608a8192a5bf21443954e4b832a065c0cc8e4b1c3e4b7602d80aca5b71b34235846725b33dc49368f78a5af034c06a838ca5ab031c064838ca5a70b4c968c1fd04714b3e1d28388a59b016404352cb8dae190a964c0790772100a963c025258b00e410f471390c61c4c42ac8550da94b0e3668387812a064a1c2c38701b20e123d1c0db07111c4638887a28e170d4c3d287a70e261c2c3c8879f06024b061238314a52b4a543d252bf840e082434150ff845a43fa95ec4fd0d1e0d1c35f52bb8d1e13e435d470f8e1e213295cc12102cd4ade34b9298a56b21643c9470d90921c343de8392a5671bec3f38482a5631a941f984d2a55f1ab4956c68f068a1afa955c20300754aa638987b8a54f1a8c37952a58e261ee41ca52a38f724a86432879ca53f1414943529d83c60e5294dc13503694a6636286f28f2b1e541ca870d0f794a5e431929590ca1e42949c30324b71b5492d8794a5231a1c35b528f85e208b418a483f907e198a3fbc84b0fed201640288650ead4a361cc8648a517202c40d87aca513219440252878d1e1aea942c70d0f420c5a941c6631012212c41f528189a61fcc3fec8650ff949fe3ac927d90961e5293dc2eb05ca037a93cc35b0dd149de1668268a4eb21244258816a4e71a442dc86e3097549c63518369062949be010803707c949b604c847107821162935cd110bfa342a934d269200e10547ff5269885610647fe5267818e032c2b1526588ee076c2b1526380f20ffa930c7d724bf20cc3a2525d81a2035c01d481f8daa207c92dc84b10b5080e10082030d05496603c847107fd495e321864b0596495623d80dea4a711742425251806e04ea360c68f0d81493e03980fb010d493642887e6a4971b642c645659bb614446f345618aca036c2b052498daa0e4c42b88590f75491e4328854a48b0b44135481d90b22072921c5310a2d4906422923f90ca218a91ec67d0ce617ac2f282d504711266343869d0d6d125e24b8499007548ee34386b70cae0c0291cc6cb05f20d841a852378a621b242a684910a2948d627384e9190948ce65f84e51919) (ReplayFast.packedGroup 6 0x4ebc1af83a100ba4b4e14c80b0a4eb031c9708e23012a00840c18b4115b606746f982990159490e97085550db62c2c9d7835f074224ac9618035178a39649e78b41848e39522aac3710db62c2c9d7835f074224ac1878555258600d45a08bc5858e08e25a0cbb3279e2d047614a358daa211c42c88568aab0c3c1b8809512561b6c36c86cd01b215540dd8adb032200d411c8e2f033a38022aac1d7018e4b8404a86cd0aaa064401080ae8aab0c3c1b88a3514721b6c58593af06be0e7c0e1819524862f1478381631b8603ac2aa524386e21b6c58593af06be0e841cf892b0cce19dc36b8bd71766490c9d582131dca0d1c9e485fd2795490e58582e7275d1dc641c8770983b1c2c185892b16164ebc1af86db183a0dc41d08e7925c239441878e9f17ae3a746cdcbb31683084c1738b40983b258c3858b0b275e0d7c36d839f1cf2366c71392e11ca224b460e8db89f0b00840298ccf8376064260ec6d90cce19e41a38163183a12f475c8bfb09da1634606492d82021b6c3858b0b275e0d7c1cf830b183e0dd41b9892d1252258c361807b028a0d1c0b387451696307426e883305e61a5c35b8779108e21643c987a706020d5c108821304c5258e385830b0d9a258c04a810f03224b0c0eb8cce9b3f379c3668c1f180a35ae2a7879d18191556366836f06e235cc2a6855525f607b2667c6db16164ebc1af839f0db21b3409a834702c2161c63583711ae6356c6c98d8309c615347c24c6b8d9a307c6028bfb183a155c2718f84978b396478384c91e05258e3858b0b275e0d7c36d83a10e160d7c58593af100e36d41858963125728dc1b8892a92c7094c1268e7d17ae39fa403c6db02ba0e7a185c70b16164ebc1af8807061639344b186db02a60e7a4b1c30b0d9a38944b18e970ac21b643338679178a316427b84bc978b1b6c36c81b5150e04945ab49638d9a318c2ab8c7a8f3b1b642c4430ba5c2201c3668c6318f61b64185810f2586075c73a854f0b1231aa185c80725c2365c5e28c7b0d461b643338679061612f43ce8d9f18f11e763668c6318f613d42b0939086174b844038bc518f61a8c3858b0b275e1b6462c879d06164ee45ab834718f2258c26e84ed1ad5258e6cb8e710d6e058c4238db110b209149ae479d98b24b845ab88071b2e2f1463d86a30e162c2c9d782f106324ee43ce834710ca31e442284e30d6d201e5e28c7b0d461b34631870b16164ebc1af86c312c6333c1a38b5718f21a346cf8c59091e14cc27186b7108e216440385570a2d367e63d86cd18c61b6433386c30cf212f426e84f70d6e31ac2488557108e3c949214ccf8db60e7a4b1c70b16164ebc1af86db12c631e44b3c347073d258e3858bc5061e0c3463d86a312c6259c58593af06be1b6c3668ccf09c6316409a812f03223a2473f815d1b6a0e845eb82531cf9333e34386b7108e21643c9812106062d5a387c70f0ff12f5e16392d0948749d42be470b8e16290c7458bd70db2199c33c8ccf1eaa12f462c84df1ad716346354ccf8d9a318c63d8ccf18d6153c2b08f56999f140c2808c790c0230fa5ebc6cd18c631ec08792c303ae155c7ab4a438e162d5c4b3896314862f5c0ea8d9f07192f5e3668c6318f61b6c36c86670cf238940da8a87024a316425e84f7273231aa521c6db0dae293474487a51d0a2f5c73e82130486290c73f82a505a64c6a5ebca4d0f4a3a149698e7f049205746da47a587320e12385c6c30e161e94107938716951e966b593a50e161e9466781d5071a0b3c5eb83990db61b0c36b82a516962bd434682f304264db2667cccf1b3f0b5c9654ccf8d9a301460f838d03ba155c74b47a58e162d2c38586c305e60d4c3d287af10ca1f143c8886d199e367c60e4ccf8d1a199c33b86d7060217f41078cce9b3f307c333866f0d861afc28186f3181935ae3858b4b1b3e1c2c33386770d861b5c17983530f4a21943c88301041e085c667c5bb18291c2e9d286c305f235ac107870b070a367c9b68b6a8e171c2c79992f703aa3a22385d3c307321c2c1c682d726391c2e9e18ccf03aa077474b86a30d9a1b0c38553c39ad6333c35186cd0d863a2c9e88f27279e075c7ab870b868e4f2438593c2a79f02543668193031e1b6c36c80350042043c9e7821ea7a31b6c16c83a0a79f0a640dd4f2590b2201a6b5cccf05f21b0c792868d06a61e943d788650f8a1e444368301042e1b0c95386670cee1b5c2dd86cd0aae35aa792cccf0d864f3c9538f2510cd4f3e36693c38aae2e7a792c8590f4e4e4a385c68705f21c2a667c2f90d86333c6c986870d3a1c2c5d94ccf85f22ecc34693a5199e1b0c1a987a510ca1e441a38f331d1207541c682d305922ecc77a8f2504860c029d2c6670cee1b0c36b838f070a367c9e182f906a61e944328791274a2ecc18093cd841e085c9e5c5bb1b194e9636182f906a61ea442587a1274a092c93853c99b261b342ab8d70a78f1a7418a824b07254f1616c86290c894f0e1c783851b3e1b0c5a582f306a61e9443287910f720c041288392a54b4a943d253c1909621229dfc73301814ef674592e11cc54e662b09398a7770d041cf53b99cc24ede9708e88a76b200c40d886aa76721643fa53b18d1a0bcc18153a988b23d3a9d1c26f1e252c2e1c793a9274631ea581cb0316820d9458553afa75230c29d5d3ab1605)) (q (ReplayFast.packedGroup 6 0x10749e8c575090d4f363768638a79703ac9b18ea2a79311bc96d53c38d9a301c1b28bbca7733ac49368eaea75f1d943a281bd019a01ac366814501fe15340c8819503d14eae0de80cd00d61b340a281e701fe4eaa9d6c6cd08ce11ac734926d1ccd4eae0ca8190a6333c9c1878e5c8ed706f406380d90db61b5c1558e9d26320bb2316c2b903ee023c398876b018208cc2e1862d0c7e4b6c7c3539d85924e729d3c109038e023c1a6830f02f62ddc997874e8dff006c06086ff0df94c1e408877a9d933b247868097260d4e9619187a4a7330b2c31f4e2b83fe38aa3e5c8430f951f663db87d8a703024c148826aa6db1ed44088752a69b4d34060535f83fe087a9aec72d01814c0e1a680c1260605ea926c0c1090e493439553578596190a39cc04100d603ac0cb80810e7204a298fc0eb1d3d4c6e08181011cfe4b8472c52fb8d9a4e040a2809501fe064297bc1bd25f24e1293acf0d069a3c9a921c097061538ce2aa83969c57025c147826c9c4b0b543224d9b832a079a6ccd37903cd35ae0fe931e98f30d340bd4c6b95a62a541b28a82987f01ac0718c3e98b300fc0208e2b1bde1c2c7194c3f813e0204618d3770e452dde084814496af0d3413048498a6212442a685168feb01dc5eb479383aa0b241c446b78cf619bc0f5877325c2366c12a86b7067e07549e7824d1dd91ade0f5825318d61dcc6cd8d9918f201ec60e834104aa333c11186670dae19dc2dc86970d0e4b8404a86c300ee18043c986b709ba059c087803b07ae30fc6458d6b16ed1e4e423884910b2212c3c987f50f7a30c41c983cb0d9a0d946318b57187e0c0418383db0cc2048462c81670a6613742534c3198624e845b54da38c764b2a6cdc2530ee64b8472a8d9b012a07ac184806b00f61b6c33d866f0dae31e460e8e9d01d607046d1833f06160aac9ca8e2b008204040a2873f10a21c5430080809b471b6c36b81d527160b3c16482a49b37094c3b981eb00f6366c60e83411b460c840ea938b1d860b241248ec89b474b8433d866f067e063c12a8ec8831f025436d86d90d9a0b1c17680c701f2063c6cfd2c3021e06ea6cdc77303d6333c10f8d99a5c219ec337803503fa4bbc19f4d8f85ba0e5a667c0950db61b64366802100c201746674d8386ca0e4a666c2c504dd31e63b981eb00f631e460e8345176131e663581eb0ee601ec60e834506821b0c6668c791ad70d946b54c6b83d61dcc03d8c1d18f62ecc1a28d9325c219ec3378c6b067e0bcc3468a370d9a35cc04a86670cee1b5c6cc83010f361f143fd86010bee17f46818d8f1b1a08d42dd85b9079601941ed83d71ab600ec2478533021e360c2534d999766199c33b86d72799360e26e81669ad70bcc9c38353049e4aa2635c6c306be0c840ea93872716093c12282c91dd93076970867b0cde05945268338980b219c3d3c8590f4d2fee03580eb0382079c0a28b4ba65e1d8a494c1d505a60e223b9c9291c4a1dcc5a58db48ee71dcc12a8e848ee724a471287731697057c0a88e951c9a132474b8af58db21b3456dc58d0ac11dce3b98db4952f1f541fc4a878fe21edc39447738ee624a471281611d111dce74a84310ee529761dc83fe92c739f4496c0f905320bb23b9c06b125238940f5830904a609347448e7d1cfe01840fe83270642087c7268e8b04e20a64147935f1cf237dc741932501d600fc15d80810e2a214439f8773028a005413149299d1207ac73c892903864e141918e8a925324a474286db0db204840da8e8903d60d04496938f0e1639f407c8093061229747458a87064e0b1c726931b05da01b49c08e83264a09c43a282bb03ea20cc4b14a8783d63a241a08e7f275a0914539c1571b6929764948e850db61b6409081b51d1207ac1a0892d271e1c2c73e80f906120c8419182c91cfe3934176806f03e64e0413882910e8a3a0c99288330572258e3bc8262925b1b0c52e8a9715b62a1c1798365274d24a636d86d9024206d473c81eb1d120d04361892914ba2a5c5438391270e3a2c12183211cfd24a673c86db0db204840da81eb1d120d043338679271e024c49684bd12520e44745832302ce014c07b80ae925324a45b5492d82424e3c73c80f103d63a24184815b02c639349c28db500da4e0412782490e7e39f473f885100ba0c840fe87891d16087c15a839104e20b82494c12519511c2e04980f905324d5a2aad3c10f790c2e10282cd04dd07ae36d86d912c607ac0da830b0e1615541b88adb0d9a35cc71286670cf22ecc0928d5b097a13dc6c185610a9a3a5a2aac6db0db2258c0f581b51c4a36643858b0b275e0d7c1cf86670cf229cc5a5812517f612f40ad81631c9a24b46da41eb980a075c96180ff012a1b340c781950e160c2c4b18c1d15ea15544948b0b0386051439f88510ebe07ac60fc56d0ac13016385830b12c6307457a855525c21b6c58593af06be0e7c36c86670cf230147248da3125a367c1a38163097a31aa602c6cd180a155c60f4af58aaa307c3668c0525c22bd46cd81d71ad639d26cdc6db16164ebc1af93cf07412bd697086db16164ebc1af83a11caa2d2c10982e715e924ae73a86ed1ced155697086db16164ebc1af83a112560dc42aa92431cb22f5c6cd8e54a4874b842aa9243018e0dc404a86db16164ebc1af83a10db21b3493a819103762d0404a86db1616) (q (ReplayFast.packedGroup 6 0x1d8404084e503dd4c6612a8eeca5a74e0414992d2a5b74b4470087211cfe03ac0de80d9019a381c1a68eeb04de4e040ff92d39dda093c76152d18e4239fc046896301d606f406c80cd0332079c7038765069a20cc775872504d609c401f809e9c0f0424046931f02f50fc639080eb037a036c06c80d300d61b6c36c830f1d164c6404681091c0e06540da81b725a2079c02d83a10ec61d949c0884310663c4c38087190e620ae406092d30102006c20483f1074e0ffc7a552d3818e033402192d31da1381e1878e0692c70e3c4b18309070a4b6c18792d11c0d389e3908e8b0212023409e81df01d6036c06980cd00d61b6436680810e2a214437c801b074e11642b08f4f0b1a0eac1d88f491e9610cc1ff4e07a6661c8409e81df0d9a381c2b0856d1c4d381e06380cd007a00fc0578e069c4f1c8474580eb037a01ac040871910861d8c71381e8a633036406681f103ee4e8a713c0c7019a065c0cc8e391c4e381a968c309070a0c3c07581bd032a4c640f4876310861c6496893339ea2102406d80d3082e108c7a58a5d1e914c663908309070a04f40ef86cd183d4b4636d86d90e4206dc0ca8309070a0c3c745813d03be152c075806b0102010c12492d126314c7e366874d10a61d8498dcc1f03d14b6e1c7896306120e140758721037a1b6c36c8e7f1dee0234084836106d23bd496d8195036a05ec09a81610e9a317478188530ec2137c0f452db8e4239fc06380cd1516065c0cc8e2f1c02389e02d80ae92c703ac09e8721037a01ac4b1824d1cfe02345bb873f0e8a2144419871f0e623ba40608e2724eb094c7614e278e4239fc046838f01d6031c06c82db1dda1c2c1768e0104e200fc7134ee981b60364366867b0cee19bc9b993711e163c1c31f81dd067e3bdc9e18b0b08923bf493685ea9d93170c31f4e278332027a603cf231c563ba24b1c38f0e421b6c36c81b7180e258c04686db0db21c840db806b037a258c5bb824504921d0c421874f0212065406c8e2702fa05ec28892d11d923cbc12c81dd24e94b4606c9381125a3b9476381dd274e3b424b1c72101b2092412289631d09389e36d86d90e4206dc06c8249048a389c76d892d1e51389e06d80cd2679301e390819501d604f40de80db019a01ac3668e7f011a04245bb87450e8620cc42187310e9e05ec0be8c0708aa3bf2603c08d037a19ec33785111e0e077419f8ef716160d8c22480c08e4306f406d80d9019a1b3433d866f25c207540eb824d275a4b44390833f263e3bdc7838e9f27be4f84775939b04de09c401a8039032211640ca8efd0122301c1c893c31dda4ebc9c088331c021c9404f4c07a7be4c7c0f38bfb0eca4c6c4198e2f0e4a4e5404f8e008e434eb406d80d9019a1b3492193e70ed64b6c390476b811e0244268937c8e434f9c92192d1275a07540de806b0e423c4c75080eb180e0304397876b108600149994c07a486036c06c82c31e4618fc2f084d11e2d1dae9d692431d4203ac0ea8f1327ce4b440de80c701b2033403586cd0e561cbc42888430e3e1d7c3a18145275603fc1c7839103223c340ca82ed180e09c404f4721a7aa4b449d681d5037a01ac3908005272e051415d932c8e434f549f392d1275a07540de80d901a6033403586cd0e42064401a80ff028a1d14419873101820aec15e823b1c4e3d62390c07b0ed64f2c0ea876b27d206549f392d102e21adc0de806b01821cac3988c0710a220cc390875f0f6609d412e8ea31e4e07a42a8837ca7d30aec1588f268ed706549f393ad03aa06f406d80d900d61dac9ea8c0701820aec15e8f590c7e389e2f08ccf89a23d2a603d2d1275a075497081bd00d61b3433d866f0e561cbc3988851108620cc38a875f0e8602040a28101199e4ebc0f48551180e0ce41a286011ae9333e6fd93951c4d1dae0ca924302e21adc0de806b0136038c390827104b609dc060872b10a21d7c3b581fd199e087a390c0e327ce4eb40ea81bd01b6034c035809f187e1c8420488530e5a030426882bb057a3d2c7ac85e108094f9e92192d1275a075c0ea81bd018e0364066806b0d9a3d5c75e8f2101d6023c15d93e701821cac397885110861c7c3af8743275605141c7839101fe00140808f2f032239241768195272a09c404f8e1aa7cf075c36693e51eee49b47b6845f1efd4f9606d80d908ca11a47b68f8727af178431f52d1a5a2075c184824d1e0e4f5c1298ee4a7c718347bb52d1849a07540de80db01b2033403586cd25a24c7c77b8e9f26e24f7c9f08eeb273609bc1388035007207fc0c884591d86065477e809127c6214c390809f1c024e041278eeca7c71cb43b080c106ce079a9f0c24d27be4dc40ea8ef7263e06f4035808f0576030439588510e2a02042178efea7bf00fc0208e01272a38ba9eec06b008a10a404053718d9a4dc296dc46708de11ac96d863f0bc211547b153db85863c8a9eac0eb01de3ad2968c309275a036406993d504a64b443668edb24da134476b53d5a4860c240b886b727aa18349eb93d984a63b1a9ebc0d901a64b429eac309275a03640698239047e07f426893d304a63ba29e9c5e104a63b5a9e6c41107f14eb697081d71cea4eb40ea8e63049a39649218e5b0576394407581bd00d6023c0608733102220d439588510fce036406982531caa07f411d85c3279a39dc2f08e671cda) (ReplayFast.packedGroup 6 0x210c3a1872b10a21d7c0ee83f124863c4c9fd8ea08623399c78b8f4b021231e20b9c311274605cc38cd3731d7d05ce1f892431c4e182c05f817302ea06549ef8721264a036c069806b032e06646d0846926ce39047088f630e164b7476d8271008607d4130877710861c0438c801b01020e9c20483fe9b4305d496c8449189d2c2e42187008c174df42348f22862309940ee83f124864e8c1888605a7b6504a188c26503ba4e8c0ba81951c4e4f7c39083f124864c940de806b0d9a0304395872d0e5e214442988430e2a1d7c3a687750fba1d0c56292d324da0c4475f93191d624fb49f743118a6a05d40ca81db03ba389c9ef872107e2490c99281bd00d61b34361819703324f245bb8491061215842b681ef1b4a2c2c302860b0c1a3d3c6d0831096171c841f89243264a01ac1338b0b000e4ccc0404da586121b0c6d28f5925b22c2c307860706214f267118df30e165032969c1951d5e065c0cc8e3f1c1a1c2c96e92d31dad2b1639083f124864c940de806b01821cbc42187430e5621443af8e2727be3c4c9be8f23158a1c2c9ec53a3832a389c9ef83f101b6036431f93d71d5e0664706870b27a5099613292cb06f34f7c1f8872103be4c5471380db01b24f5c79c426587e2389c7249243282a1c8499281bd00d61b340ec9417069a0aec06082650e561cb442888530fce1d343ba93cd02f60054130826704e20de47b68f8724da4f8a1bcc72107e2490c99281bd00d6030439888330f66389c9ef80c701b2144496c86ed280e0de2724c0db01b21b3471b93c91eda4f949f34e37a7ae3db42308f6684cb06541f892431c4e50540ec941705760d343909325037a01ac36680c10e561cb4398885110a620cc3f387750f664f3471b8f6d1f0e3af4936819703323ddc7248e1b0c1a4b7413882649c6f505c15d834d0d9a144496c86ed06f238dc757926d274538de36c819703c631bc2c3815b02aa38da96cc6cd25b14f3671383f101b603649eb8f6d1d5e4f347b354178d9a3d2c7ab926d0a223d3aa0ad37d0a223c82a09cf13057a3d62713ce27259524ae99286cd2826319c0c081091255504e1a694119cb6503e2688f209c633a840cb8e30a81b396c6f98e5525ba4b4e0fa92d2a817036c06380cd0d9a11540578e110a22386aa04c23f05da0c241c78376a80f0e3c176540589a239a2a01c3f124861c84a00c6b726774cec74c53ff8c1a11429fec0c7019a02ba9fdc72107e2490c74181bd00d64fea562c3f124863a843908e83037a01ac36d86d91c0606dc0cc8ac51e424fee0ed8e5b16ee381c9fcc36103cd2b1636686ed0a222b129edc2bb27b54ebe18482389c4f036c06686cd1c4e119422f84551ee5389e71380db01b218fc2e1872107e2490c066806b0d9a10749d793f907f20e9c1d884591d614fe699281bd0faa210c39780c127ef0aec75053af80d6033406d81bd07e2490c390932501b218fc2e18e27083a4fd436693f727f2121c2b693af0faa210c39780c10576158479053af80d61b341fc83b10ac24eba9fcd3f71c4e4f7c39083f1248606f47bf8f1b1d22076c1a68e6d04a6381c76f819503321c2c70a53f780d6033406d81bd07e2490c390932501b218fc2e18e27083a4fd41af93df01a6152c0ef93d104a63b7c7a0832717ad4fd636687eb0fe2210c3db87d50e6a0fe406083a707620aec22c8f18a7e74c947418e9105764ea62ba924c9c4f389c75493df07e24c547534f03a6323af2713c41d01b6036431f85c300d61b349d4854b03ba4f847a88e2707f23c0c3e84c1f983e121a713c0090032389a9d4d3df07e24ea47ab93151e8d4ea620e80db01b218fc2e1806b2752076426893f2a753036c06686cd1ea215d424387eb10861f541fc83a707624ea29f9d3df07e21c840ef93151cc14fc69bb87eaa7df183422753ed85760d3400b80190302112c13353eba6ce3d8a9d7c0db019a01ac3668f7724da11647b683a707764eba188c311061a491a9f3d26d1eed4d1e9a38f7108ca3de29f0cf5703b6398a9efc6d70c954e9e39580c0a6e34fa415a8f1287e3093474f80eb0e4239fc04683f1037a01ac9d38f0726e2030439588510fce3bfc9e6c575279710bc24353c388ce3dca93ac34d18bd0fc612683f103b23bdc15d82b51dd63bb47159274a7734ee416082c31ded4ee678582bf1eb14cd699a8f76a75f4f347b053ad83fe091477253a38d9a4e8c75453ab8c1a318a9d1ceb1069a18342888c6287e30fc49d153a787e2076c9d1c24d1cb14e5e06c80cd03e207dc1378e5aa6e71b34234846d27714cf61738224a633077475443f1849a0fc296dc859107a198a969c27104c14b46060872b1e0721442b087e7196f15b424343f187e23a7a614c6cd27860d841b48c6692c71b345e78cb706e230a21f8c3f1049a3c0c4b183090f4a3bd24b1c96307e209340ee8f070e4239fc07581bd00d62ddc39f88510ebe07bc2ba8efe9e07093498c4e2f877212dc1f243f1849a0fc23d8c2e707410fc61f8813d0e42077c4b181bd01b201ac73f8ef702122ddc9688bfb0e8638040ca8197108638bc3d892dd25a63bac15d8ec3869a0dda1f8c13d0e42077c4b180eb037a036403583f11cfe3bdc0468ef525a2380496d8195032e38bc96e827125a63bac15d834d26321c2c7618161008607d478182610eee1dd442188530e32)))) (q (q (ReplayFast.packedGroup 6 0x23403581c919064ee4060872b0e5a214442987150e9a24ac06b872102e205cc03586db0db219ec3379425029e0cdc0a98081036a010c62c492b811a072403580c10e5a214c3a680dd01a21c840b8892b18f238ac2688e55048a3962641c1c908be1c84046806b0db21b342c48c8301820afc7838e9f285715d468a4c8388ea035c20b845f07de1c840b9807b0d9a19ec337872d0e5e214c421874d0faa182c9b99429284a509c0a78443066e0d0461b8cef06ca320aa14c5cd1e0e134472c542781ae19ec3379425029e056c19b542583920374068808d006a03fc086826f030205f41a68e308c170724390808d002e0ec40c0834d0c15506696582d702e60e2436d938b07491c8639086cd02e650642b55423874e0ec4a0d8f72a84305c40df93851d52507e198838ca83b03e4a01541b8d9a116604c8458a8331c84a09c47b259550363158c4ca80f11dc7b3540380ee0b1c06f53fb9c2a4e0478d47358cee19bc39a53ef884612029ebc2d527ad4f9e33b866f059618fc9a985eaa7971b340b985670ada0b549e553e3858e4f2e9e583f0a5bb01ac96e473585961cd29edc47b1f012a361c88a8c980f490c3668c06983f05cc99c4c079e36105c60f430b9e46025c1858f0b048a301a9e6d3cd1ec64f4e22e8f66a79b119422f8f729ddb0ad415f8eeca7931b34999c47b0ad5099e9e4808d03920d3498e86cd24da4f347c38f6d08da0af403580c10e56214438a872f10861f549e980770e6220cc3d9872d10a61dd41638f7f26664dcc2e1823b047e07c418482670c560df2999c0990d9a4cca9e9cf871eda11b40358f070ba64b741fc53cd8d9a49b47b684171efd4f260758ebca7030b149c053ada62a3d029d1c5751d5d4cce1d38456a63f00fc0514ac59ee61b642c48eb10aea31ba390d2cb0d9a1c8456252d388ea4d9a562cac525a60b2c16a8f2f04923c1a969cac51efe4b4c98f8f2126664e360df8ebca66718fc2e18ac51eee05cc9cf8f57071a4ccc9c6932988ba01ac1d89328a73f18fc2e1845d01de023403582bb01821cb4397885310861d343ba87d527da4dcc9c6cf6d27ae0934783537380d64ca620b83f8a63f2b1404b8c78a5a72b147bb8f7f01a211e47b692d31eae31e47909373263e4ca29b9c1730712105c5628f7701de0234035934705623cbc1cc8f46a68f1174713533386123ddc22e80ef011a01ac3ea87d7108620cc397874501820ae4783833116ee0992969cac508f23db420b80d108ba03bc046806b039231e479082bb1c4f0304959872a98f30c2c9694ac5958a0b5416580dd019e144436684551e52092477e4ac58d9a389c9b28e2718f22b1428881730db23d3c7b9838927be39242c48eb112af15d44ab4e49a4f60e649794e27958a144423c84751ec6389c2688264958b31e43668ac505761c8428881cb011a01ac7b980ef08c2030439588510fce39249938f6327ae093477e532788c203bc20b854d090d392604685111ee603bc0e5806b08c2030439588510fce11e47b184171c914c6e00280809c933dcc2308c530a9e120263cc17502f2392463c932705ae4c6c7ab53279cea05cc98d8f57071a0e24184838f17f63af263cc6cd0e4231e2991c273259d31e663c85111c9205e40ba817304ca3d3c16b838d07120c241c78bfb1d613926724931b1eae0b5c98fd38d1e8d4c6e1a68f21012e0c2c16892d384de4eb47834e498a2231e436687211c4f3d3c16b938d1e79381e04b82d104de00e4366847508b131e61a68ac58a221b34390860b9e32025c18582d10c151cd62f5863e8e43026423a84548c1709bc77e81ff048a3b6a1f8d3d71ecd05ce9ea817286f307f414c932282e70fc439080db01b21b3471381731d1a49b49eb94028623399c78b8f4b02120d340c0417382e6389c39083f124864c940de80db01b201ac366837903ba076c6d28e490e6a0c44936860b158a1d34429872d01824c649cf834d18ce318c703862f1d7d2b160be817f02120d34731460b81b2036c1f88e2703ba36943909243264a06f4035860b18f2030239ace4906f207740b980db0d9a0654562873525a649b49cf834d188d4b4e9b393468e6b06545628e4901b2036c1f88e2706f207746d281db02e64f7c3909243264a06f4063806b0d9a0304395872d10a2214c38a874d0eea1f7439a8f5924da4b4c0848181069a3d3c99993ff25bb002404052d39cc639a49f693fe9eb33d2c1a692d2958b392406c80db07e2389c1bc81dd1b4a490c3058ac49c93036406d83f106f24f5c9d1831086f30de49654e1fa4863c426d0c7311066203c7898ea11e423c8c376855b0aea3c6a39acebf1eb2387c1a6827103020054130437987e2389c724872124864c940de80db01b201ac9e683790fe207643db8da50e331cd406042659cea144473441739c4e0fc40de80db01b21b3413281dd03b605cc6d28da125ba0c4493693d7273e0d3498c8e070e314c6673b84691cd10c460ed81dd1c4e1c841f89243264a06f4757931f06214b769218f1727ae182a6d2cda505760af47a593d71eb136969218f131e2e4f5c9ed4da182e609940ed81dd1c4e1c841f89243264a06f406d80d900d61b34060872d10a61d343ba831124da4f5c63c8da102f600540848267264e39da6d0c26502e631e439588510ebe07740de86cd069a4c6c7544c798e5e) (q (ReplayFast.packedGroup 6 0x116c22f846308ba4b649eb93ea84cf0c2c163817318f2182c18582c7248605cc1338605071a0c241988b77180f0fc49654b77811a01ac78d8c07057a030439788430e8601ac5bb8e6c8c0b099c305830b058e490c390860507e23d449d58f1b18ce3e02302d4070c0a3c6c6038f511f0e319e366834d0dda319a603cf810c0b11e47b342678c160c2c9d6860b06160b1c921808d00d6099c603860501823d44a16808d0616490c163860b04ce387c603c06b0c7e3c6c2e18f5128460aec20e934284cf182c1859243011a01ac6d293150c0a03047a8872d10a61f7430593150616490c390808d180e099c23993db27fe3dca98ac47b1efd3696305830b24861c840358da51ea2182c70fc7210d9a387c1a68c670dda3e0270fc60b0616490c78d4da5811a11d47b98f511e360ec415d80c118b33164396460b86160b1c0b9860b18f30724a1048bf8aea27ca305c60b061631e445f9315183e3d1a45fc60b1c3e0c2c0b982c7071231e439086d90d9a152c2c494251c920b9c4fc825d117d182e63c830b058e02340b9806b0c163694060872b10a21f9c9cf93a327563d5c9a98f4aa757490c39081730d9a15ac7c3c6cd1eda3c847c3926d069a4eac7bb53a3a7ae4f2c7b6539f811a01ac63c830b058e182c6d280c10e5621443f392cb18f20c2c9eb93a327c5182e63c860b273e4b2aa16c72d10a61f74185924302e61b342b582678e4202347c38f2104ce4ffc7bb539f86160b1c9218c1f1eae1c843668f21273e0d34a168f768c174b2c20b830b24861c84046806b0c163aa493ac54b06e64ea2305c30b058e31e431f85c32486152c20b8721011a01ac36c86cd0b1249d498d8ea101820d34305942d92a2115293ac6cd0aea4f444f993f498f30c2c63c931524ea4b2c23c8f3896972d2c0f75275a4ea4b2a9ffc3b127fd387e18593151c3d49d663c830b262a11ec7a38c79061605cc163838d066211ec36c858906be50849218721011a01ac36693d924ea0304a12825f1ae6358e2a88d62a84b1b34633855118bd49d623a8c79061605cc163838d0662501439688530fba1c840469274a7ef0b9c05853d989a2396a63ccc7925954f0e79084771e2d49d61d8844c980f490c790872b10a21f9c6034c798616490c390808d00d611ec23a8479267231e47a58f171ec60aec060872d10a61d343ba87dd24e94ce60e481cb1ead31e6046806b2672030463c93c305763cca9e1c30b248631e478843738db215d42c48372a67331e420b847b0616490c39588510fce121c7a38f111e661c84366834d0aa2319a63cc47508f60c2c163924300ee02340358c79018218ec11d81fd27b20aec1298ed0a6374fdc7544c7998f20c2c16380770c16170c11f83271d7a13447284c798616490c390808d00d61b642c48c7901820dcc2ba8f5705763c821b9c6cd18be359c6b1825f06e63c4a63cc30b082e0b1c03b806b0e561cbc42888430fce1d0c30585c3047e0c2419393d116ee39d2305c72f10861f5439688530e9a4ca49b9860b1e9d0c2e0b9830b08b631e4965873526a64c6a63cc45b08be4ce41ff430b86164f0c63c830b059205cc1c487210db21b3499c8589049a3a7c783857513e639229e1c2c902e60e241cc8f40a71b05cc164838907323a9a63cd2cb02e60c2c164838907323d041858479059205cc1c4839918f23ce299ac1cb271931e618582c902e60e241cc8ef5061611d4164817307120e642e68f3d07624ca4390808d18f14c6e22d86cd0e6a49b49e18f7e86170c2c1268efea4eb4fb4226430b861605cc36694130ad53dc63f3848699071f4c495c8530fb91cce04b82c501bd0c2e49583ff0616093477b43ff8d9a118422e933486171ccc495872102e650c49dc8f710d9a49b404681c900d6030439688530fba1c8493a83ff06160d34633942d19050c2e39688530fba1c84046942506150ffe2048079074e0ffa93ac72d10a61d3439588510e2a0724390808d00d649d4a19834d26360602a16d3ff285950ce03c872d10a61f74390808d02e650cc226937c9ee31b347b68f710dda319c4fe834d1e2e50ce1628ebea8630724390808d02e601ac3668735059601e475f94311e0e3bac21782bb069a0304633872b10a21f9c2a88486a863072404682bf285f10bc96ec06b1c4d3afe04b826b1c1b0ba406f473392561ccc7a5847925951cce22d892b0e42023403586cd039238349dc80c10e5a214c3ee8ebf24da4b743999424a85b1bb47bb54258d9a50943768d1ea84b11347bb4733925601ac3908e0d08b602340e493b901824b7475f872d10a61d343988833101e50b4a1284090e66204441a872f10861da406b83a7002e00640c084030b8608cc1b88638a5bb1cb442987750e9a072404692d906164fb496e542d8392116c7838f0b0dda156c2ba8e9ea84b1cac42887e708b6120a96ec72d10a61f7422d8721011a113496c52758e56214438a92dc9d7f1c843668f6d1df63dc43768c67069a3c5c71582451dad38360e4845b01ba0344046847508f23d8c77d82bf01821cac396885110a61c7c3a687750fba113400493ed1e2e4e041358e0d04e2028a495c3ef1256395639a92ca99071b642c487210d9a3e1c75f830b0aea49d2495c92b1dee4b2c22f8721011a11d47a783b118f217349944c798fa6316642987dd089924ae20b845f05b2) (ReplayFast.packedGroup 6 0x37a60ec1730e7a11ec225880f183e307475e80f32629307e7b980f31d6130761a686d9117f1624459c5112849203e7a880f31d51156e0768db901e6377a0b9cf1911663c8c2348eeb00de03b46e380fb1d061cf499286db0db23a840b9855b01820394701809300a61c269a480ae8ab71b342b58f2308d23c842888da082e73a8478c8f2308d23bac037873d02e603040798f1a82e73c8c2348eeb00de03b46e3872f10861f540b993c307621c2478d83f90826056478f41738e6220cc407872d10a61d3475084691e261bb4288855b0ae605ca459cf1b059603b46e380fb1d063c6403a873d0db21b3475080f308964f2406f85891e42144445f473d8e7a0aec15c8ef68e7b4c9c789444b88f24cfc23d845b264a030439588510fce112c39e88b31d2239e474b857509092fee2888f469167116c23c933f01821cb442987750e9a1cac42887e708f6032c16582ed04e222cc1a68f511d523d5c7a58a73882a4f42459c261002a07dc0c08efd0a223c1a39ec6d908f6162407686db073e29cc076873d02ae379a39ec0ed0e7a03b41a681570aca509239ec1571ba1112e39688530e9a3c4c78c8e831e2e3c8428884c502e7509c78f40ed88963b6c0b982d3071a0c841c486db074a3c342258edb02e60b4c1c6830907120e3c667941301d91ade419873c81db1b3404a8173032603fc97c819525c203b435b8bfb039e3af235bce51038a39d212dc47b0e6903b607692d3259503b69ea844b1db605cc169838d06620c849218c1f01da05cc225838d00f63072076c44b02e60e2407686b718f23a0c158825f04b63a147c38e4905ce22ca7c3ce4d08f611e4633ce9709a23a3260fc44b1db605cc169838d06420e2436d8f0d074a1b3404a8173032603fc01a92f9032a112c169838d06620c241c4838f248601dc0358ccf18ce032c22d808f25fe030460f8e509e1b112c76d817305a60e3419080ed1d113bee3c9939d07320cea76dcedb2832112a76dc44b01da05cc33d866f05920e241c68399276e0cea73bc06b183e030270fc45b08ca4f5c7a54c1f80d61cbc4218743275e0512287cc1f1ced142e287850b248d112e22593de9b4b4fa49b88f0c999f1b6c36c86cd1b4931e6076940098cf396c5fd8ea08897112c9654c1f8c1a396a384cf230ba63baa225c0ed02e61b6c36c86cd0596333c16580ed02e61b6c36c86cd0e123b6c384844b18f2307c63380ed02e601dc9eb940324f63a34174818e98cf1c2422580ed02e619ec337873500f249ec4b1833f25c2093473f4c1f87de117c20b8735183e319a63cc6cd1375319e0768721248601dc9ea817300d6500c93d82e9031e3a5c9f98e788e1303b4633870918f1319e076847b0e4211e422d80d701a24f54165817300d61b346338e8d011e0aec97081930182399c07f872f10861d0c0a28f87061e3bea384c0ed08f611d470f92d9248603b423d872108b6035c06893d5059605cc366870925c2064c01a823b0b86099c15d94108e134b6492180ed08f61c8422d93d51d060aec38452d981da11ec23a8e1f01da11ec390845b01a20b2c0b986cd25b24b840c9803504de4b7415d9327857e3baa96ed3d52852099a96cc0ed08f61c8422d93d51cfe0afc2e6826688970b2c07681730db61b64366844b199f3a2c04a92f9032600a40878c2901da4ef423d847908ab333c7ab444ba7aa0b2c07681730db61b64366844b08aa3b6e7488da5812a4be40c98029021e30a676d80de88ab4f5422580ed02e61b6c36c86cd08aa30a49eb8e8d012a4be40c99403021e3b6a614d3d50896115461482bb011e03b40b993e70e420ffca174455a7aa112c61482bb011e03b403586cd08be307c39080c10e121cac42887e7264e3a5c7bb809508a9112e076847b0e4211e423a845b01ae034461482bb011e01ac060872f10861d0c2258f871b4a31e27c3c0ed02e601ac3668e8d25c2064c733803501fe05141848bc49b4b03b47c3444b9852023c15d80ed08f61c8422d806b01821cb442986fd08f211d4068844b25b236947b9444b811e03b435b817300d61b347468efb1ec6064c0fb844b01fe043c00d80411c7d4b66076847b0e4211d422d8f878e12387e7478f7725c25012614c2cb01da05cc36d86d90d9a30a49218e83012a4be40c9810f1c3e500c76dc0f90375387e0768e8325c2396c04a847b08f23c842688c6698b34c1438a494d812a2532614ce1f059603b40b98c290e6a01e41f78ebf26fa3c6c775809108ba0afc21793530e424b72614ce1f059603b4068847508f611e462c8c6718521c8415f8da49c3f038c07793fa9b4b116c076870918f33a4498a92e109a239b2633c0ed02e61b34746894d1e2d316607681730d9a39fc4a68eea985303b40b986cd1d1e3c644a6d33703251c860e681d11cea4b8474b47098122105c96e460b9e3238ac76d426780d60244384932881db099c07580ed1d46182c13380eb2719182e390826701da038c077894d0d9a3cac7a88f8127f60d346338c631efe18347b984730c15253613380ef01c603b4070872102e61b347958f511c2a4fec165834d0126253406f847b262a099c39086d90d9a01fc61b94250a0216124b1cc2912c5301e1a6830f1779099e13393de96ef0654057430b81820ec462c426786160b1c133845b0c0a301c302845b08ca182e9b38f728c0b))) (q (ReplayFast.packedGroup 6 0xec420a934284c305cc13092cb1eae03b46e88e011e9613442628e6302b23d52130c1732486098478c834d1eee3ac436c86cd0b123dcc56285750aae317a130d2cb267205cc1639243264a31ac07d8e0112a6380c1b9826105da09c41888f4114e603cc7534a7381821cb442987750e9a1cac42887e71e8e144471b8ea114e63c5a188c2c701f60bb4138924306e6254c36c85892672319c060872b0e5a214442987e70e9a1dd41888f7f1e36144471bc34d16ae00540c0431186223db420a848286234ce4921851112c60c9c1889425069a4f62130d24306e6380c700895318ce09821b9c2bb26363c8478d851106e5380e163845b08ca38da633c6d90b12490c7018f7f18ce3c6a701d24301e63a846338ebc92a71b642c480711e2e3db47b38eaf069a15d44a94e0188f24f5a130c6db073e333c07d933924864c9433386cd0cee1b5c060872d10a61dd417385bb1c023dfc78d8edf0a220982700c6770cce1b5c2dd80c10e6220cc3d9872f10861f5439688530eea1d3439588510fce1b642c492431c02380c163924300ee3c841a693ed2812170c2f08f6d082a0fe2701c6cd0a22380c130c34d03ea098410a8c609c071b34750857527a217fc6af4e018d9a3b1c7728e9d069a14447244ccf80ee0d045eb4c6b81da371c1a68e5496ef025c9224b0b980e4d2a289c07300ae021a286c5130a1a491a56dcbb906ca2fca0b9c17327bd29e639880c094c7055c19f48b388ba4dba305c45d018203d40798ea282e705cc06680d9037a182c7458e8f1cfe024403782bf1166112c74c8e2b270209ac2348e7d1bee09c4024895701ca39e2459ce7f116638ac1238e7c91673a3c748845d01b2036c31f85c3012239fc0de88b301e639e2459ce8303ee0afc03780ed1b6a03043978e8910861da40ab8233061e3932305c60b01da374436c86cd11662b6c79948b3916629e252ec05327f922ce3058f4f1ea211740b98ef716160fbc046813d03b64f84754880f282e22cc71582471da122ce77b806f01da37440de80c701a649d42048421259a3d22375c0e526a1182e9658b0b011a05cc0de80db01b218fc2e186eb1dfa01bc15f88b31cd20424187860b03ee4c4c119460b848e182a459cf7307de06f406d80d303b63ac460f8f7707fe030439588510fce4f44204842114ba3d6a375c17301b2033407686db0db21b3433d866f11660cfc5318e2b270209ac173896316ee06dc3758c6b1b862b6c77a4c6b861e2d02375c963177205d43754b778a223b941238f0694c719ec33788b3067e05cc04681bd018e0334076873d14c631ac667834d1c0239646e18eff1d3e01b4084805308ba03cc060872d10a61d345bb817a9c0303b436c86cd17720c3c6d88e6115b7058c56d4ccf818e034c07686d90d9a371c0298561010e31e6280858c98d71b6c36c81b718d60d345dc8c79061e3a7c7428e0098f339447428df298d73a847758e031cb606641878a6894c729e4459c17301b22c2c06380d3019a1b6c36c86670cf619dc33786d703b622cc715938104d609bc2dd81b705ce008c5318157010e0cdc0a8843512c64e3c2888c6b1dca16c47b04a63811a03b46e18da91bce36e42ad8dbf00de0afc2338a62916705cc0ed86d90b122c2c1f78ccf1d7e0d3445981db18f13afe36c85890d9a3c6c75094151e4215d45ff8d6706e2317a742c19914f5395636c858901da1b342b28de71bbe36e4724c57518bd333e0a5817298cf0d344594c1d8db216243668f1b1d425054a158f2096172c2c0b94c0782ba06d2585c0db1ca929e60ef817294c701249a8417382e64b2a375ca7714c60d94532417382e6025c162826f01da29e423d84790dd63a5c7468db5180e134472646eb82e629e423c847b012e0b1413780ed0dd637447ab8f4b180e3a1253cc097058a09bc0158ebe8dd702343758173012e0b14135827104de4e04715933f04b64f3453c8c07161639247344b0b84b619bc33d833f267e02349c08097058a09bc0f8826b04e238ac60e810916161444173896296173dfc7b68ee51c360ec402480e90146006c5858722983b1b341328c471a3e0dc45f34c07806a00ac33d866f02ae0cdc0a74a7981da370c6ef8dbf1b520afc02480e912af4d34051417382e64b2c375c9571d161bac3904957a6721bae9a9825a82e705cc965450b94c60da453c41738cf619bc0b9833f01da0b2c4ab8e8b1b6a39fc726807301f60c3c60e8e4d04b6319a1a5c6eb0696142a4abc17312ae333c03c83ef08f24d4c16586cd180e03ec06f8edb282e26ea76dc34d1289333e33d866f067e1cf4992825b199e3d2c7ab8e8589a2398a667c25b0e6a0d3499f86d90b1236841328ccf1c933d8c2688f769b431b345de94251e0e0c3c73a4ccf88b614441328f071d7a4c54084830f01e61c12603c67b0cde0cfc07686cd1b8636c46e88565180d255e165867b0cde0cfc0768dc71e263bac72d807301f60c3c4ab8c1d88f2244c06f49579cb6096ca078f1688974cec3b94173a5960b2c03a873d01da1b640b98db51d2239e407d80f308961cd406f93530b123a5c2ba89be82e705cc60e873526a6255c63cc0ed1bce055c7a349578db24d4c2c483ef059601d40768c790aca505c28880fb069a3dcc758895701bd31e636c93530b120b2c03a80ed0d9a50941a68dd11ea23aa407d857513e6) (q (ReplayFast.packedGroup 6 0x5740c993891e3239a472082bb00da04040a2874510661cc49708e6900da490c78c808f2712307c7b986050181064e36b86430032001c56d844b00ee03ec0b186d90b1a0d040ae808708120c240b886cd1c0210ec2b0872103261b3400392e10032112c0b1856124860aec72d8f1f09923c820c9c6cd0db2163497086791c0215844ac8091058e199c25e86770dae156c49685bb0326036c31f85c306f601b41f583a70eea210c39787eb01820fc475c8eb51d7a15c423f43f18d9a158407983f109a23dfa3bac06d0faa1d0c1fc8145020238fa0c9c0950d9a064c396c03707d5156e97086db0db206ec562837b00da4cb497d437b8d9a1b642c685611ce239d42628e668033112c00380ed1bb60c446f580ed2486371c306846905764b846d8806d1b72070c048855b01821cb442987750fba0dec0c7827104c60064227437b8e6220cc3d9872d10a61bf415d80ed25c236c40368db90386024418480950d9a0e3c1bd86ed1bce075c9a98193279e376407f810f1b7e0ec46d681f5009a006a188c0ed1b72070c04882c7248601dc04a86cd1c020c442e1863f0476036c01a81928e7b03b46e6444b800e112c7a780ed1ba2025436d86d90d9a1cf49c082c504de00d40c881bb02ba3cca39ec0ed1ba22b6c03980fb010e10240488ea902e24ef40e092e118ce1cf47a8880f08ba030439588510fce3ccc22e80ed1ba2058c7aa88078af21202225c00725c219ec337833f0896025436d86d90d9a254c9c082c5100d254e00392e10cf619bc19f895327721b6c578839f14e52b6e02a8ada94e705c40f592e114e63cf256dc0950db61b643668f8494e7143c5398ada95e3112c0b1815d0cde2bc463580fb00a602549fb4af18db61b640dd92f903ae06f40b881eb25c2025436d86d90d9a2b140dd819101fe2bc477e8eb11ef239a47208f771c220c3c376819d14ed2bc663380910a1e0dcc060872f10861d0c0a28a73861e3bac3068f0a92a70b2c00392e10cf619bc19f844b012a1b6c36c86cd12a64e04403c26f006a06440dd880702ba255e5788e6092a7001c970867b0cde0cfc36d873d12ae254c1cf8a7315e32b6c1878ef495b72b6c5e549538896199c337816312a61aee35d834892a7112c0b1815d25c2319c1c789531dfa4e247588c1f1cd23dcc7208f75061e04042bc8b4b0289254e22580fb012a254c02993f694e72d0472c49538db2112c0b1858d02ba03ec1658953011e01cc9708c6702e207ac04a86db0d9a1b5c1558ac503764be40c892f703ae008407f8087081229cc12e8da10892317c9c88c5294e71b345858b3115fa0dc45784957800e4b8433d866f067e112c07d82cb0e7a254c047817103d61b6c02b924f081229cc1cf82ed125a09c479e8ac512c6319c2248e61039a030462f872b000a21444ab87e709063852539c44b0cde058c5398c6ba50e0d22585cc6708922c2a633c06d00de3962585cac50db61b640dd92f71616317e060872b0e5e214442187e70e86120c0a2830f1dfd2c2e36d86d903764bdc7368df31ca2388c079804712ad29ce02b924f0cce19dc36b93cf01b61cd421a82e70b7208824a9d2e11e323bac75093831cb63c6c048806f061e117407980c10e5e210c3a18769028a01bc07f8015258608cc06d8ec8889705c40f592e1012a03b46e18ddb1b7236c403782bf0122070c18781731bd611a43068dc7273638ac9c082711b7e36a4072804912ad05ce048806f01da0b2c6ef855b08ba030439788430ed205cc11981f103ee09bc6e34173859603b42e1863f08f217346ec4007800e3a3c0b992430896380474683b108ca0b547458e8305764c9474884151cf201c40e180f301821cac397885110861f9c3ea83f90b8618fc23d93d11d2d22be21b85e490e300e41f547d183fa088a3a6c149023d0dce22e84691f01098606380cb0ad5001e9ef92cb04c205cc163847b1c0218fc2e180071e9e387c7a8880f0fa23d2a003c17304c2380492193250d9a07240038f191ee6307c7b182bb00e2117c20a92d0800f07240b982c704c211ec31f85c31c02490c992831101f625641b982ed04e222bc15d834d10e2001c3a68eb51d5e03a41d884151bf60fe449687d31d3a214c0fa877516ad1d3615d82711c02256407d82c70c7e170c03b80f301ca2a5c1f8895300a60ec40fa808716ae10243be87d907f1001e15d827112b20724060872b0e5a214442987e70eea2d5c00381f512ae254c3a68483082a3aba4a9cedf05323852438ce0108f601b403888711cce076ca01474d869a0aec4ac81c912a60304395872d10a2214c3f3874d0eea2d5c00a817b03c6494a457c95924863a8478d8f1701e61f4620a807107620fe495987d086e705cc700895924864c94163826108f618fc2e181c906221b6c33386770dae0e3c1cf82e7199e16ec1b9834d115e254c5398ac5952e3ad40748dfa952f03cc0728e1494e703ec36d86d91615256623293d292a70aec0e480c112a61cbc75a8eaf10860ec420a8a96915f01c44ac88af042a3b5a4a9c2bb01f6072403b80c10e561cb4397873110a2214c42188330ebe1d343ba87d50f664fb47618309178a008c0188087280610240f383f91eb10dce70092431d423c6c9e68f1701e6105403883b107f21f4442887e7090e15e40b18f1e862303b46e3855b1bbe376415d845d00e2) (ReplayFast.packedGroup 6 0xc2c55540af8db61b6400381b702e60b24337867b00320cec0ec83890d9a097c05783111d7902be36d86d9036e1b3405783118a222244185c151271d02be79080af1c35097e003933502e603ec337867b00320cec0ec92f30592024406f845b04be3a7c75e8ea100de0ae428892cb08f22b141858eae84cb1edc3f2425f800e4cd40b9866f0cf6006419d81d925e60994003866f0cf6006419d81d905924bcc0b980fb01be1b6c36c81b701221b3478892cb08f22b1499f8151271e29fc12f92fe84cb0b2407d9335012214447838f211c3601bc15c819901ca4bfa0b9c0190e7902be0cc82e7110e21ea00cc3090032001c16483990712031c06686db0db205cc132805302ba06d405742658db61b640db815d03274e3c55741738612006400382c907320e240ee80ed1b86159405880ed125a091c6df40b181da36e43b986db0db21b340db8da903322b0200cc019000e0b241cc838903ba03349d2938518ce02441af86db0db202c47159381044a33340db8271004605cc0ae92fb271e1cfc3a1885110861c7c3a781931cf24c2c781419384e2024413281931bed0996048810902fa502c0c9c0e5014905ce0768db51b7215946df8da9021201240cc80e5013e05f438f80c190a21d2a058c00705920e641c481dd0db202c406082b904be39fc45f8f068183001c16483990712077406d8e8325961cd41f78c1c8163001c164839907124e949c280cd016200640ee809106be05cc0c98ac5018239e4781815d0212119c288938f0019064e00382c907320e2436d86d9180e2972060c0db270a319c36d86d9036e2a5c0ae92fb271e1cfc3a2885110661d7c398862d03ce3ba406041738db61b643668e831d423c84288816302ba161c78f81b51c6215cc55d40b181da370c6e382b90c1a05cc6f54019800e0b241cc838903ba036c06393a5270a319c16c809106be1b343618e591c9a39446cb93971cea099423382ed04e202c472d8019057232cc1318d7318c61ddc3bd834f0726210c40887bb0ed21f8c42c823308a220f434f83b5076e198a058c007274a0b241cc838903ba39341328e510db61b643669381036e37cc0cc8aa88033024472d850f057218fc73685c301e64b94119400783263cf40038019032619ec33792e106721b6c1ce8f3312ae02c49218da48163001c00c81930e7a2b6c03981710cf619bc970833903d61b6c1ce80950db21b3436b89630892255c921834b2586064406c80c703ae08e40fe82a5016206ec0af831106f63a9a1a5cadb00e64b8433b866f006a043c11c823d02d2032416a88af010d064e003817101da064c1a593bd1ba2058c7aa8455000e05c49de8ea900323c9c7a781c100da490c6d283f125f10d2e00380ed0696376c0b18f7525c239a42648af51eed0d2e00c81932486369436d83a1000e0d2c0ae816306220dcc06c81d708fe0dec75c84c91d790dee0e6844b01e20e441bd447f88ce4f921bdc06d01220254366837b0322065497e444b9e5a1324797437b80da01dc01a80ff04720c241bd814486e7001c00c86db0742490c6d2834b0622025436c92f9037603dc1b9844b08fd0dee3a288330e620dea23fceb909922bd475e437380ee116c06f82d506e5112e00392f9032a00649218da5062207340368091089603c41c892fc8897006479684c915ea3cba188c0910032490c6d286db0742001c9708e511cba0e44225831108ca4c647008e668897490c03889911cce3804287434b81224b840768dc926c636c46dc806d039a0e441a58dad0202112c0eb8de708ce0304395872f10a2210c3af874303de0514184854d12c5112e07692e11b6201b404886cd25f206540f3876510661cc4060845b08ce15ac6f3434b81da371c6e48d950db61b3436186d7272a043c6d482a9258609d45818b0903ae2c3c57c86070c1e0d2c6f341938032001c970817101da064c9de8dd11e9e3c9c0b18f5508964be422ac1d709923d5a225cf551d523bdc15981c118ce0fc60ca8f5101e2024445985790df61caa0c9c00725c2319c00c80ed0326376c77e8f2927123ac4734815d061e03c41c88e41031e058c39f8f7510a21d7c0f785791ee5064e003801925c219ec337833f0db60e840c981630cce1aea1bdc0910c16030479580f11d690c469708e511cba070c078839101821cac428875f03de079c7388573032a39d40eb92f88327258c0b881eb0892024477692e118ce025407686cd1b8637249b18db11b720c3c0e6839101821cac397885110861d7c3a1818f1b5a043c6cd8190831f04040a240198896001c00c8f4f1e6605c49de80ed1ba22b6c03b80fb02ba38e408081631eaa021c2048ea903823d44407845d0af2063c5e2803525964b0c70081d708a9063e0368309028a1cfc4288f708033112c163924300ee001c97081710db619ec33786d700320e7c19c818f03d62f5c5e2823f0556064c01180350b864e5407c8087258605a420480db037a075c21b8f3d02e207ac4b1809501221124188806d1d4e3d0479c8f4701e64fd49e84311a5c202547368e511cea399c07993d100e24fd200cc007089601dc00c8bc5006a4b0c0b881eb0326008c063816302ba00e45eb92cb0db219e433384bd00ee021c33b86d71c0210ec2dd83ea8327112c921800701da376c6e383110c1a37aa00cc44b2486001c97083090032))))) (q (q (q (ReplayFast.packedGroup 6 0x62a6d4c5010b15369604f8a9703d136860e6830f0289366e074804b0145365e02f93608c8319043744d958a12158a6b1c0370222044c0b98ccf8bae17743414ccd8dca190a659c5470dd131ae1e283c30d05319e04782bb2605318e9768144815f02bc8fa4c5f877e0f9261fc311050d307e23087da968300fc5a04c1d80ea076406f4c0787320bb21cdc39b0dd12fee01f842316152f5e2168bc581022d5e38e8b4b8ee6121a5a0c19901412cc602d9360965b0e641c14b0f85960bb2585c95901012c2615e93449607016c9884af981f2017457c4afd869a07240bd4af985324d8257ac1dd14e52bc6086814e95b701941f24ac18b861002557c1e901422a5e9ad876094ff11dc0b94a7385ae495252ec4770809291639d872293230ee44b1c47724c5256638b935b0141255e179835092a71dcc24448bf8df64a541a848b380c638ba457c301256a1eec1c948878af207a200dd25f003521ee9b5885490cb0ee4931486187720f9242fc03907cd217634786e890b71b9432548598fb64c0242bc4a30255214e1dc817290a31c0c3c8484b87520fe2153c05326210a8e15386e50545212616b838a903f207c2d9484389a621063db8662907f04240df87230e4a4cbc3a5814503ce0c241c78382907b1b5441dc7c307290efe1df83bd0d0520e6975872a854301741509360906f118c2414835a5421e4219ec7430f9e15ea19ac3350cea0cf2419c0771ced0036048800c8e271b14389483180c64942133c46504cd20b60478b56905303bc9f7482788c24f42412c09127fd1ce6081873890431b149ac481b811630fa40cd2352465063e0e0818e9023117c9b9480f81164c7a405c6cb270d200e36593929003018410f47f98d8a4a9a040c06b0101186636386188c2b1b1c30a46178d8e185a309c6c70c25184636386108a331b2428c45158d9214522d9c6890b6505ee046817a8147022c0514263811e098a0bec08d02f90606046818087f301c41fc409f8116027a227c091089d05fe046817e846701bc119414580da0512226c0910899028604580a0814b022c05243058d1a0c12181c68d06050c1e3468306895b1a2c25644ab8d1612aa254c68b09510c0634683008ddf1b1437743518d960d4228dc6c90a35145e364851686af1b2c1ab43558d960d521a9c6cb06a5129e34584a68de31b1437846f78d8a1bda37ac6c50de91fc6425883e8fcb212c40047a190961e823b7c84b0edd1cfe42c873e8f0321643c0470190861c023eec843104d1cee421873a8fb721449d346f990a21be23eac85110611f1642887da8f871f143e147af8f8a1eba3cdc7c50f351e1e3e287868ebb1f143ae47cf903620623e4c81b10151ede40d88028f6b206c3fc475b90361d6a3d9c83910591e0e41c88248ef720e4410470390ca1c0a3bbc86510511dd63db88368ee71edc3f847698f6e1f3a3b2c81110691d2e41987648dfb214c37e474590a61f2236ac8610da91d0e42f86d48e7f215c36a473590ba1b52398c85b0da9198e42086628e0720ec331401b8e06006a380c70100351bf637e801a8df31be400d4377869a072415d83768e5f0b3c137472b821201b498747218a8e4a6a1a7c1bf069d1c2603b8bc48df71a349d046f38d922122361c6c50de51afe35592ba8d7b025c93b40b5812602d22ddc6910b7508e603b823888a7026422944578132115a120c077048108f603b823c847701dc11d423f80ee08fa137c09704dd09a604b826884d7025c135426d812e09b225ec6930979149e36685268a531b34294452b8d9a14aa292c6cd0a49100603c8400829f01d40a740ad812602b2059c093016516e634885b88b831a442e045bd8d2216f22dfc6910b7d130e34984c2897f1a4c25f44bb8d2612ea260c6930981021e03980868d771a3c35e46798d1e1afa0c6c0950319062e04a818a832302540c8452d8d9a14b2201c0790805101603c84048033111c00c4667812e33321ffc45f07fd18b607693748c1f1aac943460b87824962302c057249d15960768de68ab703b46f1450f81da377a23fc0ed1bb511560768dd888a303b46ea444b81da3722224c0ed1b8d101e0768dc287e303b46df43b781da36c21dac0ed1b510dee0768dd086e709c410f434f811a040c0cb817a86970a2c188c797036720e43c141b183661b9c0d8430b861606640cb90248617417c0cd90c484bf0e44170425b8fce12120c9c2b505c105ce03c8406816320443da40afa37a0c3c8844019800e19ec337801925c23bea00cc00700320e1499e8019015e001c3d281730e7902be0578773000e0b2400c838d03ba1e9436d86d90d9a06dc058825b1ae62b049c7819302be161c6b1425b800e0e340ee8bfa816303b42b280b0815f001c00c87a50e7a02bc0b9c053000e0b241c680cd070a4b549fb40af800e00643d28e8900321b6c36c8007036e02bc3d282c9071a07741c286cd1e221624173817314fe0974522417382e6064e75e81991c3505ce366942504ba2cc42a88b2c815f001c164838d03ba1e945fd4019800e0b2433d866f00320cec0ec8389267a05cc337867b00320cec12d80af0db61b640db81510325096e337867b067603ec04980530db61b6438440af800e19bc33d801906760764057935304b64b2a057c6db0db206dc0b9866f0cf6006419d80af1cf23a5c74885890aea) (ReplayFast.packedGroup 6 0x154450049218a9a155c5094919805e007c43d813b09fa1b0245dc0cf115700c411c488f9f221aec441c0d1019a026404a86730ad214b2440ceff0af90d5e29e852b0ce60a0e2818678837306e4489427b8036063a0dcce811f2222ec0dc82830d3a0d5c446827b214e40bc4788f4f0d0e1b2c36a873f0f36211c9d89291024213740b4427b8d0e033c04980970062025429a817505f21b2c8a0903f21ca09ec36a87af06a60c3c11c913a86af22ec0dc8f91050622344e589b704ba187c17c8093012e14ec1ab9071033245b2141cfdd1232248213cc6630f6a129a0dcc8bb01260254455827905060d6c0dc42839156223213cc88312323e44441869d0d0e1b2c0498097111e14dc27688812522211c95a873f0df60a0c13c907092330be434386cb012602541ad81b7036214bc09088e906061e6c85386d4910715b434386cb01260254497888306b642f47ad89190a6e1d0c3da81b7036215040909062a17b0d6c82a48ab91761a1c3658539115642f4497891910aa40bc944891b02ea1bca85ec8bb0d3a14e434386cb214e42a639f884709ce4a42455c8bb1f2214e427690a90f6a12840ca86cb012600bc00f88ab024a04ec2548655252240747958846915713b429c86870d96244c24c884711561cfa854c6870d9621343a18499125d427685e90a9033240727c8cf91213942ee181879b109e4a4284ecf8111753d3e29a89ba90f73de47a7834d10f51dee3bd87969f030d64049809705ce3e02832c2f106053e467c88944a0ab024c04a81b98a8e04d40dc4fdd86b63d627dcd0b7033240527c8c34713a63a0484e9055006209c400f821f1f22033c0188239012e46247dc824b23253ee604a8097226a033c0188239073241927c8c0cf006208e404b8213217e43147c882531f9d3e460498097048a42ec7d18f9107323f747dc830f0332220a862c15d1ef2220285fc097012a091c89c4a158bee17f450a487b8126025443d8f4ea17709141218fdaa13f496c37d5065a13e419444150ab908e4ad437d505584ba272a7bcc0971ef241540cc819b217541567bc8093012e40640cb9054a0cb024c04b906503324572853c61f139542761ad8093012a3d640d881b7024204d4297854111d24ec43cc87b5137e26dc84e89baa13f465c87b830f2311427624784a8a0c712a4247891aa05f026404a853f205d417e84e900f0332427a82cc4a9060641263cd87faa05f1254295487b90f60c3c84e8f87a1c206748174e81819a00bc0a7487b8126025489190a5033a40ea1abc6cb012e02541ab8e8110f53e166da82aa9f0318941544f7f8f661eaa7bcc093012e025481e9125033a429a7bbca0106e2246a7b9c2ab1edb007c018822291f71b2c39f48ab9156187c47d4f479e8e45227a7c093012a3d2e7a78f4b217e066c82c4f678f4e1e7a7a7cf4f22513d869488711109d24be30f892e98630bcc94945178a9e145a407c03f010230c440749bf937e13b44db4f5b923213b44904f59812602542a281b69eaf06740cb90489eab1fc44344e3f9c7e1cc27a8ce77094d3d3e855819d20813d2e0cb8199203d3d260cd90629e8f41f40cc916e9e730b34102823a9e5f4f74796d2eb028919761638f268ca7194c32e84d29e571a3495a873f05060c1a794c20b041a1a0a793c1fd04753c8e03781f30df13c7e78f92310aea460278fc5710af2460a78dc0f905224d8278bc69f0de13c4e23c84049e230b141344f0d851e37da431c86310890c6e2c985b286270c4c32b831a9e1700fc0504f07838e04240bd438385920e0a781d3f109053bfe3e7874290af013c42b4efd812e0b3c06f4efb85a608e277bc10102124042776c06500753bae2d08ee98d5e1a0a772c46d0b920fe276fc0dd019608ec01180869db7074c08a814e9daf0a7c768c0f926c13b2693e87bc9d8f0dc424c924125313b0e91f86ee9d7f0d7c1cf4ebd891a137c2544eb1891a3ac275cc5510d8615f475ac7cf10d53ac626f86c309521fdc4344eaf8a861ba2754c6ad0d753a9e087818a9d47125425d4ea189ea39d274fc65f0b653a76311864a9d23188c3744e8b8d1e0fb61ae86250dd10f8e1f1802507d93a2603283ec9d0b0eec1f24e7da50e19c42dd4e7985e21e6c1804e778f6a1d0a73ac53f092a12f2738c61d1be5398e24a84c09cc30d941aa4e5d87b6130a72cc2f106d20c5a39ac7350f66185a1dec67d0b7616e403283bd07c91dfe3bb877e9cab1ea493e93b09ca3138c72484a89c9b0f6c93945198a9e1462724c7b51c8321349484e3f8fee12a271cc697252138de16783889c63211c9484e2f8b3e167401d4deb8a7237aa711c4950a4938361718e0c9bb714cc6ed45558aaa0e5270fc1350979069609281a49c371e1c1454e1589c628d2328c6d50ca24a42708c85505e64dac1ab4e0385ce191a6fdc2f306ad37de0ff82689be702440478dde946b28d49484deb811a022c0f181a29bcf1bcc4048de3a7824a426efc5930c2d376e247851a9bb3024423487da9bab008410f4dd1877210cc9314a9783ce2a5c04f4dcd80be4c421bec34d06f9372603082229b8f371c6e1c1c71b85371e6e390e7039e454a6e3c1cd039207448754dc38396072488a4dbf808e01b40728db9031e4c8438f4db9833a027a6dac691044536c62a281ba98b3011420883f918b202026d6c1d3022a)) (q (ReplayFast.packedGroup 6 0x4b462f6841d01ae034c2b4891c8bdb4b746de92d10bda01e40b0929aa5bb36f496892d980f201cc0b08fe6a5a301e403992d125b23ffa968c5ed00f24b649128423245517b62f6877114164b446de52d98bda4b4e3b884e914154b462748409005a00741f284b700f201cc7ff92cd885e10c49154dbd80f201cc6de8f9d085e436a960c847276612b26dec41d1b794a9e016801d1f3f13dc1f241f983f607e43814dbd80e621d66de8f9e8bdb01cc2b688750bda3e7c2b692a6a567103c7fb52b18b3616ea953c5ed254d4abe44f81e313294a9e43a8073254e139480352a780e621d493ac1611fd11bae04686ea8bdb17b493a887500f210742188161245517b620e85eca1a34ad418345ed80f201dc12690d08bd317b433885e8a4eb21d486a807500e605b420487710a0e12dc93a529b885249de20e91fea4eb01e443a9273a40649662089200a48b12dc283512d885e3f9a82ec12b0942141a522c19d14894116822912d03364172822c19d032e4112748c6911d2148d634b86eea2bb01cc03c89852001320e641844c9f5f035c01684529f330ec42264f97908e4ad41804f8f842e1bea7c6cf8d1f323e240cc8f969f1b3e347c7819b1f5d3e360ce81971f1929160508a45025543b69198fe69b7b01e403984151f3931669d98815140b14dc2be49a780f201d403984151f4d26862fc8a0491930bb4325477191921dc443ac98523251dc692290ed01ae035406987711d520e2c43a89b124ea48d44ba48758a0a43b23b8d24521da137446486b90a0a13f41a28975134e268448888e10d1614dc178848d24b2457418087990f6a1f3c253857d0f2203cc47082f106021e5c3b886a910ea01e403b807300d2007401592a10ffa134c26a845f02860ea493989ad18b217ac8a6858f044636f43815273845a0c541b383910fb6095c38a93dca2bb083c10b82131352457445b52599342123435482f10a6e21d426e8069005a00741e583e9094e45343f987fb2766496495087fd0f36205411684d309aa0c04181857d062a117c1fa81430282013410880f306ce1bfa922c34721da232435d86ab130a464c92c9273248949d62828910a4e701dc2e691c2a4b314144d652558c4616e2928c48d2561493e1ac82e7074948ce20b842323fd0d0e35683430d75464e03c8073082a10bc800516d8c4e1ba2876c98521d943de24684a6a1db43dc957807900e6110c87648af85e222ba876d0ed119201e4039802d003a464c8b68413085a107c1f38ff4a32710ac488822d135a1aac8a6516787523162876c07900e6110c464919300f201dc4d3857922ce01dc03a84cb21d9464e03c807700e6104c2168fd491932614464477b8ef60c024c2c0d701a615a2464c8c9130a43de03b90f723a126164648985232545b6488860f22d9464e03a8077220243de126891c946f1d141e749858996232448e807700f209348e7491d80f201d4039900b1f5a132c80048f386d24722464c4dd0a0a13f487b83470d720d14927891d11921aa403c8077229a17ac2f6858f0c5223cc50789ed1206287c51b868b0a6e1234178919291e748cc4c28ec311e548ce377886b0f9e15ec29b898111d63b0e1b49232923b01e403b891d122a24d449285370d4217b42bd86291d86204a927c5c3119143de27e850509ba3aa4490924f21ee2492927c0d301ae15a49228ea90d761aac96b91fb249e0fcc515837112bd493e06980d70ad247ec28289b106e224f2922c079240d48d61b4856923f548ce17886a30ff2219c43492b50f424b0418051cb86d21fe48cdc393232f1f0c43651938c3a1b1c923518f8dd2151c1f2518980f201dc20e824d2395460e2a086e89f97463c1268fcaa3030924122919aa2db08b44d648c9919226b450289e3124a14dc24686a90af6205440b93b30fca129c20784d2919317e44d389a10a6e15ec2468815102e4ad49d987e5094e4ac41e5891111c20bc4180820f042e084c4d488c922bb189c2e050f79222247487b8914a29b01e403b91358b3617aa884c6a510824ac287bc537091a4ac42bd87fd10253e163708f84a1d715040dd50e5804a00b40198039092e12fa862c2d3283d147e28f8386a17f14440c050bd80da073c9df5063818a030c1dd806300754166290926c9f230ae4119477d81ee021a131c2630efa1dd431b4f7788ea0f2422947778eee1e42464c8c9256222da402c8050345195632a865720b13d6e2a285889d6314dc7584eff8dca1b8c0db8b31966206d2742c59b0b7128062dd85b900ca3a124e5c3d707be00ea396c0210e5924661b48394922713dc73a40b580be02d2469c68d213d23368d691bd0c1a471245dcf810371229e398927d0601223e27e8678837306e44a243578ffa13520dccf911226223c0dc83570a0619e446680d1019e033435588cb0c7e0e34469862b06e247f21abcf911fba033c066809706ae227412e838d114e0dc48ea43579f220344066809506ae14240ba856b229a22ec12e8557147522ee04b809522810d5e7c88e811176272c12e8099012a0d5c4fc48bb86be22ec7ee89189397033c0668097071a47520dcc1b913a5223e0dc888f13a524be04c80950a8214a2447c88f06b63e4406780cd071a0e7a490c6ab0d75223e4898f9101a2033c0668095111e158c1c68921229a47ec1b88f7702ea229a490c92113e6) (q (ReplayFast.packedGroup 6 0x4cb42544e779cee12aa9bec6ab0bc94dd63c88300a6e7141421d50d1a1a2211a56cc1e315b14dc625384d3081615ea728c48d1ca14dbe30e8cb8a6cf009411153598cca1ba29a9c4750c8d4d4627684ac95e32bc40b64dfb9bf64a5437d486390c64a4230cc5970c5618629a6c5510af94d2e0928e7e9ca3049434d8e50a6931a6c2738de30f794d0e3fd879b20c915562aa8498a67f08742df533d8d0e1a2c5ca533b86820cd299cc3651015238611788e0a66f05a421c8164a66b0494256932da0920c1a39ac6890e694c9e0438164a64b0b443225323821e04ea98fc3711006301437847358d8e187439a531b895219841814e118d96384239ac5930e694c66362869714694c4e1a48f42a6171b143638bb2a56722e43744ec78d463b1a6d2c0e51b49319e0e48c66a49b03bc926441b81ca106a7c2c6dd1f0947fe07581e886fb0aec1be4d6388f2358a133c0ef04cd29ce0498a72a18b01248ff50bf883a4aca801c1cb217d3fd607480a09b73011c6dc45198a6214625fdc0e917f520b615d882c904f03cc413482588ca209240dc03f10353efe22e90029d7b075c7df4e9983ae4c0a4eec0f913b93a3e0238ff48637187418d4e8d83b24312741c3690ff121260ee88489cff14dc75e418f80da063a703c08d0d9a0244747926d1d1a023c74192431cfe381c74c86770cde4c2a979c6cd032200dc72580db08b2075400348b981a601cc03c84550d9a035c979856b0ac9147e0eb851e8efb014c3be4295852a4c4a43cc08b011e226c43c88b911294c4e98993610046009413480dd08a54c56046808f1bf54c4e06480cb04d2239e01c84528eff1dfc473530f88f60b4406f530b8ba617bc4e24e1b88ee37426f9c495026a13024e4c219051516162798584938307f411c477f8c461dfc4e048b99be6086470d882e8eff189430d808b011e22e410c89c905161dfc6f952ff858e08fa97ec0350042088a97bc1fd04794bb633f85eaa5d74bac0404af195e205ba2b3c47b03ba159a7c8c1f71f2144ce030813aa09714cc29d8aa89e93412c7a49132a59b150c25e52a78d5e166c2f25269a4d210749665275824a3ac228fc11d0a3d29ce03980f714e549362168806854f03dc1535193892a149a86cc683077e41762d1803aa0070eac22646bd840a1af27fec051084216c41e84fbf88e614842b34a419f7e290410b8a469f7f084c10a8a5a9f57189417643ed8a8a0fb27cfc2c704753e6e15a80f524992776148805f0159269e0468109038e1bfa4d0c4e309ce2772117c07500e608bc4d0841d1f5608bc4d34f938a66123c2534aaf8dde4904948441b808e2aba117d2f71f361024016801d1f3e106c4d090d925ee4bf47cd8faf045e035c06984d10ad2464a6dec1e90e6f4bb43b3422f881200b400e83e70202102403b807300d200b400e8dbd0116011c8018fd71f7e11941d881c1033a03941f284a109ee13f4095905d0e6e4c8437c822f031d36f697f80731f26102403984d120124a9c6de927501ae034c062801d0ac61dc428384af0a564d847fe916ca60714840c65301843e16fa97fc0d501a64e2c003505d82021f6c39b905c952f039454b4f9b9f364bf620e89a0a5f74ecc25352f9893e1a0a97bc41b02423e72825c19d032e412a972c673250d4b4e2ad86e8a3131cf4374515d885210bc91149a1a2ba10bc4d0515da31226828a6c48d1c831a6c26987b71c81436620d8fff824249ca7fec0d3005206ac0c54ff5833a039405049a180e601e47fe89a108563ffa7f3ce7507c926864d084f71fcd2abe0ce8aae9fcf1024016801d07ca3e6a7dec0e5155d291602380e514893e76039807502cd268603980791fce01d47d38f9d1ffe3ef4204802d003a3ff48ae85751fea1ae427e8f9b07d245344d04ff580e601e47fe8fbd22ba15d43008a0a9f3b132427292d29f3701e40398875a5663fd42108ffc8837436443a807900e6106c9728fe68837436420d807900e63e6c0b08f9c9fb70acc7ed52b3882a4aca7cdc87521b23e6c20d52f380ea01cc26883b69fb70ae47ed4f9b80e6103c0b08f9aa1b310a486c51ff84fa028a86cc41d10ea106c03c91ff02c2436293bc6231d0921d620d9277083a01cc204802d003a0f9425b8874a4ef01e493b90db00f201cc2178f9ca5db1dcc2425277a4ee058420d5277881200b400e927707c94b663cd8306a4ef106c25b927380ea01cc0b24dbd805a007425983e48bdb1a6c948441b883601e46de85eca48b152c2c34dbd80f201cc20e92688bdb4b3403c807500e63ffc2648fa6883710246de85ed248a4b6493b84170822106c2c69273244d49de6de85ed248a4b64204807925da109c216927724454bb603c84092456108c93b9224a5b349142f68dbd081201e403992d91ffe3ff420f92771fe94b66039840925b2401c20592771ff14b660398409082610347fb9277a4e6163293ac02d003a1a4c34883e8a4e700b400e84b907c949166de85ed24e649dc93a816109ee102c0398fe50812491212dc7db04b54b469918448a537006423f52759b7a49cc0399274a4ef49cc96c8dbca4e736f493b8423079601e40b09272a4ef17b46de840900f2058427b9277248b00b400e83e48bdb36f42f692d125361dc4039924502c24b962078fe4a48b1024922529b8ee2102403c8161248a4a6a96ec2452341) (ReplayFast.packedGroup 6 0x6c2a71c5410a494a5637d83652529538617982f1177d4a5e94b9390a9bf08b493854dda47e1bd26bec22d1af9536e24e8526a9b3092ca6bc2551fa153562a286e8a9a7141c0b354d189ba533e2a2858c916f08bc45b54cd8ce6387a6adc6c50d8e356aa65c36907251c363868498a993140c30754c7885e36eaa62c6ad27d9530e2808444a9831a849da86ee814b4d6c05254bf8d564fb2a5ecd1d0a663442a5dc3cd19bd52e629b8d0aa1531a1c85454b7a4f60e9282ec5a120b94ed69da84d49bc71dcc3b348638d2e218a3bdc6c31bc621a21abc35710890c6e3bd831a9bcf139c6f34b3f8c42187459f54b5950e1202a59c0f50905504634e9410a963138c9d754af8ffa2112a56d0490955359e6b38d4ea57b151c95e54ab8a6e14c46a354a982e206d295ed2bd0ce6528a576c21715d9529e3559488907720ec36154a59d064a5e94b93e6a94704d427e84bca9433b2418153d9879a2dc2591d3d916455246a4886f2a93f16e4a4ec065043d526e94892410de1379e34d8de6a93311ec2b154978d0e4c62a4ac73f282f219ca0b549388e64d92a48c8090fee3e4aa0bc6a10aa2505aa47c505288152364e585b8a91716ec2dc92c580ca4b141f25489868a1aeaa43c2dd2395521629b8b7ca907032c2b454818e7e219c377547f8d8a1b1c6c9547d88e6114aa3dc3cb24a951e616a8238a8ef137c69354758b3616f270ac69b1c29507e31192b0a81f503ca0f54738c4617029f1c62327c551c6687861f163139e673c8b86967b2c5c2fa8b3ca8df008c01c83e49dd31a442cd8ee89ae71b1c6b946518ca21e6c180865b0cae28d2a36cd1b0c3e2c6a28bc48f0a2d51ae692861f163933962fb8ce4933b08bc4ce4ce58c023392a34c59f043d13c66a784f119d135366a68ca2a8cf0b741c94d4d89e23202272cd4d09be139c27253518a6e4d426a6cd4d09c6519a6a6cd4d09d2338aa33c4e119e913962728ce697671a5c34e869918352e7e5d9854f173d51962a8854d174545de8bb921f0af245ea8bbc5730ae245da8bcd179243a15d491052938d1a4a4aa31c6c90d8e35c2328c84f0ca1518609592e903d1517e1dd84529a7734ec30f8b26a66301b4998545d9a72187c592545b8a8e04d427d84c2a8b3188c42e44af8ce612bc943519ba3361bc2a2bc213060151562ab9234a8a717ac2f3945188f2498aa27d39106d2466aa26c203043d35ce36286c91ae5469610993e6959f1eec1cb41a783c62b3c0d34c5989be316287cd0f909a24692a25c27d060d51261dd8456a88f016c05654458a62346aa21c4fd28830d1c3604acf8d1a1d643ae927d0daa196c1814a49959e1884524451589221452a1fc1d104b550f61b486c2a8770b1c32254399a3a14c46934b998d5e168c3414a59a872296429a8b98a87314c429c8a56a86f34a42988d1ea86b1b8c32154338d0e28d2a18d1bf04923fa2911cc950a62324a20cc42b084a10649114a4394864a42a17c3bb00c60f9a9f0c62327c150b634b86991a6d291e30e861f148d4ffe06e93fea8572ac429c8d26a603348429c8aaca1b31abc86c4f1783c62462696c623260120ae3468d2c8c2318ac308882b1e2d50a63118642a83f507c68354278c3a342aa12c213050d380e3128e02a847190ca10cfab0c9122be1b488aea83f14c468454198c4a190aa0bd3d30ddd16a62d49246a82b14cc5bf53c18d324f02a09c62b0d3e1bbaa08c2f125b638c2a07c5330a6e34526b3c5330a6e359aa05c6650cd21792453c68d114d502628286c0a80f008c38454058d560d1c35d54018aa21bba9ffc0cb05da19229c1c4e1091a4e0a9fec53714dd4fee17886a70e054fde16c864aa6af4d5c3255399a732192a9b8c7cf0f6e1ed4350848d0aa24dc29fac6af06754fce10785baa6874d0c73f53ef868a3aa25aec60116b93d463458f50a75f4ebc24c4b6996d22dba9f0d30127c14fb627f9286a7d718a49f4c2d90c914f9e1788300a5b34b6436a53e5a56217a432492a70fe94f8e10792b0a7c34d4c22953db84320c1a9ecc61d27b14c0601c802526014d4e06e80cb26a518462cb862b0c2139e630f8ae29a5b39e436a4b239a5a188459153d98c3e2c7a9ebc269058a4c929a9c2ed26a54c061e483bb26014c6e27681250ca92a9e98d8aa70a72342298dc5370a762aaa41ec1e31079195632a931a96d318ac5b453d58c3a34ba9e9c6290c854f4630e8aaca79f114c23a8642a79b049432a90d0a797083c18053c9a716114a32cc7990f361ed436a865909554f0e2768d20a7831a3451a4c598aa2316473f48818aa222029dec3c108e2114a9dcc43b00b2110a41dc83b10d92fd65fa83691a8d4ede1a48164a75f0bc47cb53ad85ae191a9d5c73511e943468689290a74f036c1c54de38d2e378a9d1c6870d122eaa2aac3610aa94e8611789b0a73f08bc4d74975845e25d29cec6870d1a23f2854c69b21514e5e01a803704de037422c538981b2036c9c45395859e4e4e0ea83889c6738cc9484ddf8c3a377a9c8c6a306d21bc29c7c86b0ddd4a5694a895698631b2c3468c30a5174a2c6ed538d88ea0b449c4538b87920eec2dc420d841a07fc2dd538984de00e422c485185e221448325387a52e1bc29c2c1d3022a063298dd291108e4ad49d9931aa7074124254529d86be4a729bec59b26f94e060f181a6a65b)))) (q (q (ReplayFast.packedGroup 6 0x2c94628942506ca55442a787bb0f721cfc91f864d253137ce3628e390d2e213c3e192231be655443438c4f146a463c6244c4f8c3e313a8c7c531188d37ce71c8845247e211c95a8afb06ca1bec95b8ae70a9e2b9245bcb3d149a556c45b918f162a32746f98b9ea31f22dc59e8a4d2ab637ccab548b7967a2934aad88b7162a32745cf849518a20d94aa887bb0f721e9c91f93532a3a14ac2a58171231d4d4ea2f847527fd463e1a986578cae4a625cfd45d0d8a50e462883652aa21eec3dc873f247e193434686f1173e4a6245bcb3d07c20f64526955b0c4638e4422884f247e1f0c45b93532ad640bc24a951d0a56152c0c38aaf256e00ec2cf918f155e38e442392b516d254f49f986faaad738e442787c324462cecaa89520aad309cc4ab52238d0e488c58393191937187c64d5353949a188c9a9945eaacf38e44238c25256a546c5af556584b2255aa12cc6d174e4a546c04b3d967a51fc526933d28ba24f436a87872aca33445da8b431da20b74a125565949a2cf4aae947f28ba4cf449e873f0f7632746288b152aa30d94a33493d9a2214dc69348b792ea08bc49e88b6aa035404694552d81325542977c6db000e4bbc0db4b3d967a3a7259dcb3b2a59558e1b28352a5a31bb48d443f18896001c96883f0aac314dc6484d018186033c1764b4d86c22d3259eca4d259e4bc4aad8b6b0c46557469694e52ac20ef466681b70376043c1c394e30a96558c59e86011a01558e71c8697155e211491f918f25315586526955d29ca4b3c69692f12ab62dac31183bd199a327c71c8847256a06dc0dd810f02420e1ca71854b155e2da49d8953ca9b7061ca6d4d9f8dd2367c0db555f8ad214a2696cd2d08a54b3e06e92ceaabb188c93b92c52561556eaad8e9c89df339427684ef0bee33c2978c0d925e1556e52685470c46556c32194e5258a49daaadc62325622934a1494e5a9fa2c3aa69c6230b754b3e06582ec949b2dac311869106b64b3c2a294d5036e06eca728a4d0f614b3e1ad8b6b0c461a44a6985470dd25574311854729c9089611292cf04ea11227fac04b1fe95396348835b0dd219dc45c955b0b7d534e1ad8b6b0c461a44a7294d30dd2556caaec2e726120e82aadc35b036e06ecaa28800a93f19fc100949ea9a7534c3119546aab307541c354d3a9ca188ca698133043e00e42cf83e50b71555e12e8dfaa9a71504a728b6b036237541c380c70a26074ca694dd5806a3752aaac24923dd554e03285b8a9cb0d6c5b586230d22539437486770b7e22e645c81b703760254aa2810f149a018c0039551877600eaa72cb6b2852188c95885410b761704325859d24de0b941f2863f01b6018ca72554f86e22fc2aa6c00f0fb5552e17382ac97632ec457552d1844a4b42aa4c21f2a8f0b9c3255527aa4e314aaa2c039006a1b341c392ef01b6550ea0d80069ae3155c2a88d64965f2e845978c65252a35c2a9bd537069122de45b946712e91e563ca8300aa8304b4a88533d8d1a4cf2a9fc3372a6f056c19f553585a608ea5b5d53716d6188ca9a805d043e167c2dc536d85ae18fa1bec10315fa4db41be553d985e17d46114ed19da22d0a5cfcb9f174d39663518e58984331f41b08c20aa770d941ca5539a8ce3b2437d553796d6188c66485c0aa6b2daca3955338a8212740c3953328fa14aaa99c54129c6149c229818724b954c6248848d1a8954be9f388351cb15196a328b80973f2e7c2a7862b173954b62fb8b12a52b097494a552b8ce6514a664c2990c9530de2728ce1155e38e466490ab186d54a6357950d0d052f66a768bd8aa4f1bec5c5552586ca2edaa91c55118d9548630085f718794f0602080809a0333a46818d0119ee2dec29b86c70c3e4f04682551f842637ea8c0d46706ca2d427f0cfe11f8a46048c5551d892a538aa8dc2130df5359ea558d66aa330324063838897632d6412e8bb09da3364c12e8c7c96d7017c5b58ed11d392cee3008b3aa25b10548964ec78aa23b1a58acb15167717e459d4b3d967a2d0aa8bc4f70b1954563438bb31469543617d950caa27076c0b655118692543e0a48166a9fb0324065863e9fc353f47f04c758ac2125463a550d85fa00ea5b5cb6b05323a72a85c63f0c91526e16a823aa3d31a5ca4d4cc9a8ca2dd263ac5610a8214ac0c2856908f6192237ac6ef0dea1a7c63a836519912abe34b8aae9867470c7f6824923d12f66619837117b154268fb857922dd34fe2a88d3eaa0f060c0da550587ca16742dd550386ca4a646028354a31f0d94a064b6b80be463a5b4cb6916d55036a068c4eaa0314dc68954ff822a0592a7ec24f04863f428c7c35d0c461a442dd86770b3a463a507ca0f0a9a27f24aac94709be2552a7dc4df13d953e60c194f3825a06c291dc1b102ce074c0a483869b2312342554d6f9ade34142fc8d909adf339491d8f930bee35ba91dc7fb0f6a1e6c426923b29e318045bd52c1a5224b0467244f1a9e653c427854f78296059aa7acc5d0df62e5a61bc557186d38463468e109a9b13b45dd4c85990a323465584eb197d32166a684ef09da3212a79cd051aba13ac6c254f189de13b467b54ef86ca0d4269fc5571a7d3f868da91811fc1309e6138371179953b61b48365178d53ae3d08868927b0d9449e54e98222044c34154e78a8e06eaa6cd4d9236a09347f054e5870e) (q (ReplayFast.packedGroup 6 0x46047ec49afa746273a21ec48d0a6e01e403b807500e6474488f922d27c2219c43593b326e2129c4d783cb08794f8634a92990dde0c3c2e989310d5e289a9d6c69500f201dc03a92990dde0d7c31485e926761ac29d1c9bd27461dc2507c9bd0aa2283a9d1d48f273308bc9c34faf8a7e3ebc29251cd80f201dc2a884d1099228ac11691cca70f15444d8535387b64952992c55114794c662a88934948714dc2768a42a5df4e44a759270a5a701e403b91bb09a2470a968c07700ea19fc338833a9ec30bc47b08318a59b0be41b08314a58b211c960d3b321ed49fe03c807700ea48ee3578a4d0cfe0cfa911c62314170f6c74249a1934227a426f8a0aa3573ca413751a38bc2526a8ccc547294529ce0ee8a72a18b039c8624db981ca36e28c7c54129b51c863138720916f1b1445b4ea38a7e3a8a8c4c68d27450a0e356834505051436364850c8e0b01b43825181884601140404f2b80ae4aaa567d18105031b3c1408f2b159d460639f87310f7649f4a2583969d6b15ec75a9298a19b16849314feba4f652dc37286469f27018c1f24f07a61a3c1a6f9d27f276136c627b92cc9adf0b249d64ce5a94254ea645c1e30a7215f2644d3990c85321602f8063036131ee04a80990a5531d61b08392987f19cc33a811e986f03dc9b04c218b3a0f642dc4baf8a6626ea51ad5050b810df6644862b1915072e89b90cd234628d48cc91a903960df25cfc67f0ce20ce25b5d30d0e2d2d462ef868296770d6c6d84b2f891e12aa526c6af0bd528d68d192d123551dde2fa82a889df115c003413989de04e41ae8b6b026a539a390c59f043616ea106c20d04dd17d631e826e89df13bc2cd8623140249dc09c92b1043a0f941dc802d00660ef4937821b06ba29345b586910e422cec154860523124bbc2fa472189de166c311927702724ac410e83e5077200b401983bd24de086c107835d149a2dac34886d90a8215143bb86050bea1c843fa90d9065e141c0b647218bd617a4357862916a2141c9348c368beb0d2435790d9063a17aa277cb6b0c4604e41ae84ef055a0aa40ff877689df04e41ae8b6b0c461a442fa84ef0e422cbc51a4b51973e34f251ac60502720d743118a3489df0b642778a4d0a82151469e8c9d1ae231441b283930f7248fc5a845f589de04e41ae86230d2217d432e8605273e086c937821d2a5a4a6ca6a83e50772141c9348cde973f0d241c28bd909e117d6311813916d60d742fa4b5d984233425a8d2990d3e34d251ac6910a0e139496944ef82720d745b586230d2213bc5978a34967738ac13782d10c912cbea6a8db1036e367c366812d2ab2036c58ad365000d28d65b5813906ba13bc51a821b0c461a4428384e5162a0aa430292d2962b38ac3bb44ef82720d741388b6b0c4606542a284ef0a0e13948418a3504361ddc3028feb0c02206a51ac6230beb0aac15685f50b75244e2cf94d289e346dc1268fe289df188c27784f102722dac1ae84ef0e42086c10e8a4d0a8a188c283877705c61814aa0925d0c7e190a3bbc2a9264a09ba390c62305560ab42df85f585c6167c13744f18b3a16e2277c5450a8204e41ae8b6b0c460f2c27784f10bea00e419e820f1add13be1e58a4d069215142a0852f02720d745b586230d2e13bc01c833d0c96181428384e52476048496044ef82720d745b584ee8beb0d74277c62307ca008c10e833d85560ab4171826e85ef154419e413985ee49dc27783d90c464ac4032859b0272556c10f81fd09ba5334a2944efaaba0bda1dac365270e1bea17bc2f729a204e2143c25d050d0bde09c82f71a7a139c3008cf685ef0bdc1da813909ba04d473a43b589ca04e217bc2f70c4629341da42f7949a04e4aad82f709ba1c84277867d1c3d13be31185bb1baa0e1c06c80db25e2542a17bcc8509de2e7c58a41398c460bdc958927702724b144898a4d05ee49dc311869116d6556c09c87770be91e0627b85868eef333431d8a348beb22e4a6a43b58eee333217bc2f71a7629341da85f48eef539432545f599a22d0c5da8c7d1da20b741098c3f2a350ed669b85f519c10bde52682f7076912963bb861285ef293409c84a50942188c2b68195167638e442787c32ace2ebc71c884f0f86211c95a87810d2e313c16e94671b1e0db45a8821321a20c0414682f701ca011ca304699a5d204aa252ca4d0d322cbc99e8e39109e1f0c59d9567230238e442787c3108e1e9c95a84a506ca1becab48392894b1a5c6279319042643442528c448d3329345ae83b58d322c52112c44b044a0ed25d7c36523d24f141c94b5d8d2e4a44422923f108e4ad43118a4d27c22cec1de8baf29c6152c5579299281a0d94a8d8b5c975f1a5c9488847276633947c992b50d0e51b498c95212a36505259ec2f32ac5244e09a8912946b188c32592f114692cbe34c8b24946b15ac2c44699993a2e24628864d86ca084ca9c4139949a2cf409c92772ab619349a986232562083c63a8d3d1a761a1ca1b865129e104e63268b3d2ab6188c51a8d3d1a762c9c34c8495098216e42e0813928d128d63268a4d167a556c5938d3d1a761a6424a9353165d22de36586c718f51a663438d73286e28d434c8baf04261942326cb3d149a556c31188b724ee4ac410793530c9a31d624a8b2faa3a14ac0eb8c75259e15a2326c6c51be6517464e8b2f2872) (ReplayFast.packedGroup 6 0x7606b80d30ad226f403b8029003a00ac062813b032a154448e8771134247441178249048a47bc8d4821f04e20a6440d909883f750348e140c5818a283c3b8939d01ae034c2b481fb04f627ec06b80d30ad20db424889bd0d421dc43628121026a0dac49882f120ca1e4491f92890e061bbc91b8609145d0db603c807506da44321b5c77101ae034c2b489bd06824abc1b5918686db484c265920684f707ec48e86a1137a048403b84e723a2091486841fb8ee226f447e84e703f604d443e41fb91de034c0148195031a45640ba88d8818b035c0698569092a14fc29380d30052387c0c5402d8ce609ec1b6919904f61dc45078673130a0db42a0852702e226f43569319018a15cc01686b303f653ec4aa88030f4e1eeca9d436d818a137403a807302ce09ec3b88a0f130a19cc0698029003a04ec29f818b0a4d09ee4de80c509ce03140168673137a0db413d92ae86db03141b5c9bd01ae034c03c8075264a15a487a84cb22fd0d8e8cb953a84f7137470f89a0818b00b406281fb06c61dc443b89bd0d2a01a451e843d04f616044f485070a6e123420484d30f6e1f94435881725321bbc2be857b06d60db423181e51c4d0c9627d939e84f700b40628363087a1dc49cf84fb06c61dc4062802d03f6035c069856904f60fd43578a2707ee0c2403b8075220210f451e88fd10ee26f403989e9064a0d7c1b5836d066a05848b590d303ca048c38243259d624724090832502c90fd651e80d501a601dc498838b11e509ee06b80d30ad20d8c3b880c5147a00b40fd88fd273a26f406a80730b0227a413d893107160da42bf91ca84f7123429b86c510ee1a5403483090d5e289c1fa85d30ba21bbca60886710d64ecc96d87cf1cfe042c17a857d024e09ea2c0c02d018a0d8c3b8939f09f610f606b80d30ad21dc451e89bd03f619cc03c807700ea10f491691d1223e27a49f0886b0f9e322c70f889e86c70d8c062932513790d8e4de85510d5a1aac49a822f270e14142a88a2b00ee01d48e690fe83f726f44ca83630ee1031601681fb018a26f41b1c551133107ee0fd8a0f018907ee4de80c511ca07ec0f18363137907ee06289bd11ca07ec29c89bd018a23941b1c5510d2a4a4442392b50cc6228a0fdc695137a4a4442787c3072e21343e7858101ea01a41ca82b503a2118442387a710e608bc71340c5937a00b406b80d3018a15a44bd86952522213c3e1807700e607ec329836307260b646198325239215fe1248ff286c71a54948884d0f9e322c451857f061221143fe8847256a198c4fe84911bce13540e3872b0b8e1d041b18f068cc719942a0896f0df6546c10b88cf143e0d7431392b28ca7218c1b289408b8f4a4442687cf108a1ff44238f250a6212446f392370af61354046845d266107ee481886306ca2362062c6952522211491f81fb018a240c74188d4818b07ec062893510c60d9448340c58d2a1acc016807500e60bc406290ba8aff213c3e1884d0f9e07942bf80f5072d08c6080849309a907ee4de802d0d2a01d403988dd121a25d417881fb130213ec95c90ba83f71acc9488847276601d40398e7f018b04849db402da62e1fc406b80d30ad2275447289bd135e1acc1c78695005a031428384090b8e08c49488845247e4eb4948884d0f9e21143fe88471e4a4ecc343806913da27f4a558e7f091a290c36492370de615ec093941109aa134c07981c1076211940b88d9903f608ac4d345c7805a1a54357834126760d7c6b988630d0e27b4515896f091a4ffc17987f30f6a198c3fe85c70ca5031603a8073018a08c41a0816c846324d496b8914818b01cc805807723a23ebc909922107325552016c0d701a615a433980c500f201dc03a807300d200b4014801d1222102427d91d1223e402c9168e1f08b24c440c692312132456404883b108ca00fc07181c701021c5498293210fb60fe4118872a9223035c0698569137a1acc34a807700ea01cc9d0822f25222abc43189a3108e211442682c306be14c42488de71e4a1ff43e7933b1b8648dc26a84d30af61ac448885c3061e099c7ec5317a8da26ba70fc5471c3d1fc64de89af09ce1fc27d7c07700ea4744187911e8fe31fc406b80d30ad23eba4a3c0d300ea01cc0148341031604d40b247f1a94605c44ea88e5137a26bc34a807500e61fc498b834126760d7c94c88670f4e0594a2581211d62251a98bc6b30d6201e403b8aaf0c5217a296bc6b30d62170c1c7869525224ade2468537108e211442693b3247e1ff43e793711cfe43dc95b923509a615ec2be81250752070c23692d68fe31acc1c7869513da14dc24687f126761ac49d089350b8610249488a43108e211442693b30ffa1f3c73f90f709aa134c2bd81250752050c22f92d781e6079c98b83f88fe31234343869506be4b5c3578a2b12de1b2c179944b0f521f943f885c709a5528e06b80d30ad219cc01684530a594cee03b80752675403603c80732002174c80654a1964650ca6ccc07700e63f6489f8081032e3662a36c4e7137951a6092906490e74c54439410b82160404254544b85e60d4a4eac9bd0aa22752a1cc61b0b7e287aa1bc4fb27ff26f403a807313da4ffc73f4faf8ce63ebaa12c2f9062950563148aae86af218c18783570bd9503603a830f22194ffe0908164a7e7049409393a381d6079c9bc8080939f))) (q (ReplayFast.packedGroup 6 0x2456035891487e31b6c36b82a507e1245603680711f4d244637186e5036d24360fe8dc8920f1a4c366853f0dd1240e24686a10d86154426f93b491fb04040e0946091e714f42a2818c91df014c61b48e1aa860eec0034813a1ee1234940435186e20be41a8480791c2201c40948eb8a8e1302472c6e10dbe06d2470c19d102523760ce8197207523668f985cd236d23566658c2f06e22f52467c1fd06623bea455c1c301e61c62451c2d104dd227e353822d2599221e91c8361255121f68cb891890ef13d4943487390e6066c0cb905a90e7410c0ce912a902f205c8114815902a405a437d029216a06648644835a15a06648604817a18606648574815a14a066485c4813a0ae065c81f48078336449a3ffc213042a2eaa3fdc7fb1692084c57947fb842e085456f47f380ae51323f8c8ab01bd1ec602180808ef708fc11d8329257d1dc61ad81b684d33ca4134476983824e8a387c50903191bce0e190e68cc700fc0404655831617be01085ee86a70be41a946538c523332304c08f011a40f22f7c03707cd17562a195168ba31da439445c780ae088c10f85c58c4e16e22c0c0f3110d15fe97e814e8afb45dc8bc44cf840a0b3411c44b588e20f040b9443d8826201a1fbc3bb28f90fd616a823e8767049429d865486db1c3c2f6431986da0c645928ae30bee17f45908b1f283e083c5938e39108e4ad437d8afa86db0c6459284e909c62c4458c85f70bfa2c849118b1e86d71174241431986320dac1a28aee86d72c9c1b6836b07662c8494f8b112aba17fc58f43b38bf24a7c588436d95c60bc418c86710d562c842f9822d163e188c2dd820f068e2c1c938883527cd0dae1b584f90c1e4aec59086730ce217cc7268b1e86d72c4427e85f90c1e2c821abc06528a60c9611a821e86331b0418c84fd16310c6636083190a062c7218cc6bb091a2b8c3568aef05e21aac59086c109ba1a5459386c50d1a154429b8505162244249b885c5271d09ee273877a845f3d5494c40698d9a01a2115c3590f6108a627192c51c7107ee351952e83f30104081819701d605f45b580808283109c58541238ae607148ff410b822a3a6206bc4a3079d03562ea81410631031629f919280d3150442e402da76200768248e7e803726f406b80d30ad2007400d802d120613742f68845247e1b0c2a88aaf05862384437884d0f9e1ff442393b30d3601dc039806909f623ac29b848d1cfe43dc521857b09aa134c11881c101e6117c9a2870526ee0d5c4e7402d821600b400e801b018a26f40fc8123126a28ac1a080d501a60e2493f412389ba17b4422923f045e1acc03c80770aa21b0c557835f0c52048c1c783652a6e19fc2f7895e83f3042c016801d0036031426e80d701a615a44de816103f61544a0a81f883f7031426e89bd0bda211c9d992b5045e0354069807700ea24d44d8834109f627b429b90f707960e244b7833f0d961bec33f90a9041e085ca1c41f9845e01dc03a80730aa22abc0fc910122d63f640a190d283f301e403a85d3201a45fc88c90dd028703ac0c7804125d5042e016801d003613744de85ed108a48fc117869b0d0e035c069856900f201d4178810b0d8a1544361943d155e18a40918143061e174c88c414380f201dc03a91cf2202173c0a0c4cf0e05048e2a8869b09ba01e403b92b7024626b42f7859b0bfa26a2091c07900ee13ec2f489e28217007400d84dd045e26c427d89bd13da14dc4b785ed108e4ecc87b83cb091a4ad434386cb0df6504470a820f042e163ca1c40c589ba26f42f68845247e211c9d9822f01ae034c2b4810b018a048a085c4dd137a17b442393b3045e035c06985690216048ea1b89b0821717b4422923f00f201dc03a85510d862abc90391c306be18a42e683350bd22492062c0770aa207ec361401b803a035c0698569005a26f406a807700ea006c0908161018a1dc451e88fd021624c419a833b06be1a043618eb112d20e2443389e9128e1e9c09a84b50a4e512c44f817513f5042e0b0812109ba09ec51e853703f23ac4115830f25a5031600e89bd018a4c9200dc01d01ae034c2b489bd24e608bc00d87710a0a4e1a00dc22f09ba01e403b807500e601a49ce8a3d264a21dc47e939f09f627a429b801b045605040e0899503ca048c08594a50486472a085c995273e13ec4f4848d0a6e1a8443b84dd02861b0c75a886710d221b49d987e50f860e4c16d810b09a6117c3824143932a0d944b44123932a01dc03983f51fb2434c18480410102048c79641418a6e08ac43b822f00f201dc0398069071e0d04498814302820c3c7ec93f321a505060a082f1091a14dc93a8eb1024e08a2115c48d0d4201e403b807500e61354a608fad220244643ff846d0ba603ac9d9916721ed08a60a193a320023f640a186a10d8a0c3c11582290d863ad443380f308be4b6c1d986fe80373f04865916b22fe43d40208123003509ee19289e883f314dc2be881527663ffc73f40c58a0a4e6200dc4cf0d42154436285370afa205440993b3247e07e487b86c30752006c6d0401d9f3a00b400e8903018a09ec1b58121137a01dc03a813511464a1c51e869b217617b417782f1109e24d43e18341067e4a744cc436b937a01e403a84e7147a1dc426484c50ae643c213dc07500e605b2062c01d120604844de89ed1cfe1fec3cd93b112dd) (q (ReplayFast.packedGroup 6 0x226601394d1137d225e00f802f0276024c04a8541013214ac33e8911024200cc1f585bb041e225c26e858d137d225e474869b21a122462dc89508957007c017830b09d204ec090802711e212ac10783070f321ed444b8f6d24ee224244bc9db024200cc1e5935113e6151463c8f928957009c255801f005e0c2c274813b012a024c4888027256222462fb89f68c0f151463c44e9a05e26ea185c897004e0c2c255c5fd13e90c2e44b88f113f2024c04a81b111223d3c01384ab061613a427389a5119627ca185c093012a06c4448830b1ef2181c363886f09ee42a44f944ab804e1a1c0498095036222444fc8f4f0956276a44bc897113223a2255c1250955226644e8027012602540d8902f132e226472880270bee279244cc0270bee226244ec027012602540d8902f0d0e507c107889d111a1b1c04980950362265c7bc830b0956181c092909f12952276013902f132e22744f3931b279a282426e88f78a7a163244bc093012a06c40138897205e009c4da88f7024a278247bc0270bfa23da4dac9b506163de40498095036240bc4cb80270c0e270c4f0c5fd13c125ce5118a130a0225ca4e1c6c70d0e1d0c3da89b7891a138c25449b5804e17f450c486f9e9221ba4d5cf4f1119265e446853b136d25ce01385fb13690c2e04c8093012a0c2c4b9912f033a411a4c1c4f30b19225e2fe8896895725cc7bc86230d8e181c3a192930e621ed433082f324fa0c1c10785c1079612ac4a549738132024c04a830b2161232e2a184f31cb9231e01385fd0bee231ca0f88ca92db009c2fe89c292a32854013493b843e507a499d0a70631249e5d789b690fb21f4741491b806600bc24f4027804e274a441c0d1019a026404a955e804f009c0688033110605ca45dc2bb0e09220e0688033004e498c43dc6ab253d20f6049802f003e02540db813a89b71f9426d481d8cea19fc2f2480f8a02110a3f8c53910791f861798ce4811310748ae40278112009c4e945b39f72428a067d0512242066c85b4027a7de203c0668255004e034404c8031012a16cc2a58a81019e1f8491e860f0a56160c2b447e1924e28b48e5898e819f170c2f985f91502220c06880cf019a15a431f93ed285226aa2d9c027013200c404a87e10a5a14a491e86e30b651f864078027019a034406180cf0fe2093440e838b0132025c04a87e1227246c48d7851112a2260c1b0891a8fc3203c01380cd01a2030c06787f1049a207474080950fc244f426890e28fc33a0440780cf019a0e2c126802701a2030c3f887e121fa13448e3481d819e03341c58097012a46cc8e487e1227d205e26891ba901f0d0c45d450d81c6203a044c08927de274a057c19b20a5022604480af01a2033c066802701861fc489a86ab13a502be04480af0a1a189c2d9c0d11911143606780c311760bb20bfd045102d02be74e8089811225cc49d8a1d0be628a4344893301a2033c06680270186026404a87f10bd218a451f8a330d4618742c9838d1176265c740896d10f653b49c882f902ba219c05791f3236e452440e82470a1a05fc2d9499f8cea4bb243dc933019e03340498095071a3a044b681b110f6228249dc0c3003e021c282948f146e24ea4c6d0150b624082441c099012a19cc441853d0a5525ce04489d30d5a030c00f80870a0a4ab24aec25d232924ee06780c328451f8e7d5864281131f8c04480cf019a24ec5148a2d12c20d0c1c4898f06ca033c00f80310476088c7e982471f8d24ee3f18089147a17342f980cf019a00c450e8a2312ba0d0c1c4898d06ca08ec7e947e3811228f43f185cd138d242e1b887128fc7033c0188241019a025c04a8fcf1f660e347e988bb0fc30d3449d890b06d225ca044c0cf019a02243f086af07191f8604480cf019a0e34a4489d282ff0ec4232840f19060fe204ec19903d1022651e80710132024c0448097012a290ca538e8115be267c6e38ae31f423e2c7d18fad1f52144423583b1089a0aec288834d0fc61f8413293070ea21c64801817f013a00544164ae7a6820fe2571d4a71d022b7c0e685c300e202640498089012e13448028f951fbe119415d8ae326824d140728fc095c7026480283b108ca00cc00f83f90812103c1f38ffa95bf267c7d284d11fe5267e3558033003e2b44a5f887707d242fc4cf4ad181a203342b44a439202287400f8097006202544b68223042e3f1c7d8834d1f8528f65218a3d13a52a0606880cd0ad528f635586bb068a033c01882391faa007c51e4a43819e007c018823b1faa28f612382231f9128de06880cf0c1e18fa517c039006e0bfa515c62510b9289e5138a810a6e29f2513c5390a76315250fcca30a722a42507d4451a4927f631383e1267d27ee15589ed81f24c424f4c5390e7d278e9ec8b8293ab500c2f349cf8d1e1a4c27249bd946e1c5a4d8c2171aa926be10b8ad2935b2e9410a8ae69353085c1098b32934f13742c6465f8cbe0c024d1c6910d26352410b8b8e93434d6c74749858d221a3c4c28ad0933303bc8c0499588f617924c2c6910d262adc2768ac693031b7c2c6497b8dbe1b8461449758c7a19124b7c6df0cd6034463d856292d3132c2648f6a92bf1abc19f495587ea4bfc32249478d9649224a0c69306ba32ca49ac3c70a3a1162498d4e90075217e011885e924b189c2dd491daa1a436248cc22d2849) (ReplayFast.packedGroup 6 0x3b54438d3290b86173411d8ec090730b8c1738271008a21c441c82991dba108c04093770e3a1fac4a3836b1db1251e14c8edd03e61dcc4138ee308e64d9428485211cf606fc349808103f21c5438d8e2901821d2c02d813b032a16040be8ee102120554729483984e20b9c1718871008a07cc36f86e10d2620e47098dfd08460a3c49d80810e3a1dcc4138e19128e11ec1b58e0f08b214242908df5036e06fc0fc91331bd9251e41b8e1c907307cc1388933008a251c41c8edc928f0114349808110361c5c0ca819d26b644cc6cd8e4290e3011474d8eb3125a108c6fc88399b362544391472d9c4236e46f844898d221a4c011887087d31a4437082e90c4a383439980931ee507ce348868f05d20b9c01092fd0912251c086810f03e60d24096830907d2394c73d8e9b0e5603ac92f871b1266198c9888dfc87d312244a3812d00420ba41f480eb01c64c446fc43e983e6251c0b086df07d216344b043e985ce1a3c0f983490612251c0b0810f021a122474989331cde20e43d841f3891207cc0758ea483e7251c08684890d224bf476581f3005200bc706845b00f600dc010868f0d2605b479f89c707d23cd44da842313b107ce4a3810d1cbe043c743869125fa3b2c24480350dbe19ac171895d03ba3d142938ea501d61cb479a89b512da1c540f993211de21cac18487088e5b1a44349872c92db12244a3810d0d224bf4765810f1d0e3a940758e5f011a010c03580ff136a1c5437c84d107563cdc9368f3a92bb199433683390472270a4a3c48900f61a4497e80ff0d1e0b9c4ae81bd028e05941a48309128e38a47298e9b00820514075925f0e3624cc04049478912010c4ae866d0cd6051c08f82e70d1e122403d816506920c240eb81bd12da03fc36f8693136216242838409128e02047968e6a93b7468c321494792ba19b43358147023e12240eb86e10dbe541c1748409128d25764b684890d224bf401a82e312ba05240ad82391d96270e1228ef092bb1a4497e848912da00a40178e0d1362116c01b802112ba3b7471480411386116c348868f0d260fa4769842313b246024aec48912da00a40178e0d1362116c3478693008625744e389330102276638e8773196e141a4e3c4890086116c4e1c4091e0602024aec029005e383417486251cd6270c7b284d112ba3df24e1c4790c8526d649987b0936303bc0758eb292db25b4244869125fa094c77049ab8d1e4c4a4b6c48905ce137436f858d12d926960778bd692db01ec4b649a392c23b2a4b6c4dd0d224bf434789612a223b2a4b4c9611ca6132c76a49618d1e1a4c4b4896109be139c5ca496192d21a3c4b089a292d31a4434789691346138c10b8d7892d31a44347869309be139c4d8448985d21224173869125fa00a4017868f05c61894321896d0c76037c0a38969134a0d2476582471de125a63218147006a199433685e10e1226ac4da833902ba25744b489bb1cde13447c149bb8996131473949b5806a1c24014802f15ea0c844bf49ab828e1994336866b02c6057c19c81d5023d2696332866d0cd6257c19d81d5132f057408f49699cca25a47b4496d8c4a190c01b896d131f11e40b9496d85d21224312896d02c605640af895d12ff3d1472f84d11e6d25b617480210912021c34886930e5a10ea493c9270b9617347b749279e12172477c44899bba249c6db82e712e60c2407f896d021a043c6d78db3038e05143a48773091125ce34783491b95122607984890af237840b08dca92db0b9c174862512ba36ac6db80f30dbe16246f288270aea1fac3f6932f0e96071401081e9032e25b47438dcb022a021c72f816909a210dc79b496d8d224bf43478349061205240c78e531b5e268c0b181251cde25862718ba6928f1a4497e89610086251a4b0c0ef0d224bf4010827112c2020438b871d26b61dcc4b68ebb1b724c4470c496d88c2120a4b0c2531c512576014802f0cda19ac92b81db03ae047a4a8d3770101252e5438482928f010471449459e72197415549339266249c20486910d260f8c7ae49338852249c4998ddc927700e40128f849267249c20482e9010e01647ae8927084a3dec0b18f3e924f108420486910d260f8c217842b1ba63d7c0b18f349223244412682471f8924468c582531fa123e6a4f822091e3456c1268fb491d3094c1238fb691970d941b48bbe918f046c0c5489d86d2549244ccbfd18ba0d846564897868a0cd2448c88d0c9505ee08487230e3e1c9499780c10e961cac9fc817a911b03ec441c059010d13a6210922a8617008c01c83e8804f220c0138961111a25b4138801f006224ea013c891111a09c44b68883003e00c4013893b131d009e4468271004e25b4441830b0d0e0b742748897126628ec1b28946912f1b2430f86d50f0e0a1c9f189c6911b25140138891110625b4185897f138e0c6447482f3283e083c37d87910f364dac4278897111a05d4ab189d8912f0d747ac9055137e38e44ec48919f0225b40dc83411106007c04b8031043e507c4638a2511f22584109895c910717dc01344e98a12024c04a89ab124e04d40d844ab8d0e4922185c30b09d212ac00f802f0276150449780d1019a00cc441926318f215a2441c01f005e04ec2a080950132024c488852b0cfa009c44b85b9113224bc2a588910ce61794441856d0b1a18a40138aaf12e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd9462b48bb91aa31dc1b08c1a90e3305c663836118e51d063a08bd306e230b23a0c36906ca2f02396c8d506d20d945e146ff97b22d72244cbd907d30fa41b288cb06d235321f4cc2709da08265e88371185507d66558a99024a2db20f9c0390412534c1f54075891201d46db80750d1e0b9c0f983491d4907ce03980750cca19b40fa816302ae3adc72789b10996132419f8ead1d7607740f941f580ea3a920f9c47707d101d624481f30d1e1a4c17482e700ea0c241a4897303ea01540a880870276057c72f8409032a26ac0e08f3f01e615e42c087670ee610f42438f3708ba4ef479d457f87523b920fac2e70d1e01d418483491c6a09c40fa8e051b721c943a5819d091225cc36f86911e7e1bfc72f8159135616344d18581037a15fa37fcdb90e521dcc392874b033a011c072868f06921a4c0e08da50b0215b44d58507086e102479b86e188be120a0fac2e70d1e01d418483491c6a12244b980730dbe0ba4312829105321df40298f0f1d9631e404781f512c201344d58159086e10e472f89691e7e3cdc79a806d0382040479880f308be0ea415d86fe80eb122417382710e5a01dc438895d12e637746d780f3038201d40b28dab064236fc080818f1b9e369c3a0829105324d546e28dbb03ea22ec416845b08c236cc1f481d71bc901d6173848912ba21c46d78ddd12e601d4396807703e6199433686e105d20b8c3128161067224344bf8945047625bc01c845b02e525fe11a89da921b1994336887105ce12244ae897300ea058419c8daf1bba1cb403b81f30dc20ba43128dd708be25bc4a28235121a01846da490d8e5a0b9c244895d12e618943708945046a24324b7c1c101e61a4c0498291107206a46e281951b66023c084872b0e0a4cbc15e87631bd207a457a85751bc9257603a815f0e5a257403a816310e21b84312896f099e1c2472f8ecb1c6a0aac78781f100da04040c7804d0efa023c3a0843708721bf479b83a91e6925be396895d00ea058c43880770cca19b437082e905c6189419c89690046014c11d890d921a0aaa4b4c1630dbe021c63c84370c8625fc57a81dd12dd257602b883c90e301d42448159130901d636f858d10e201d43968f43139e020c41e89a2921b17d4321407580ea05b2438c72d091207cc348868f05ce0d24193832110e236bc0b38dcf121a36ec4b4869304e20a4441c8dc5035207d44ae8db292d31b843129243055521c60ae872d05ce1a3c1a4832710e225a4722487182ba1a3c173872d06920c84193807704e226c473789c71ea60704080818f05220a643be87410e923c74770840926aa1dcc0fa882d1d263dec0798827117621c47c149b185ce1a3c1a4832712d3189436f868f0d2616342728083107a25a47008642907b1a443e8472d89121994336868f05ce1894138872d1b8220f47808ef1069205740ab833f1c5a395c6df84c91bfe3c145398642907b058c778472d89121cb441e8075130b056c6e5407580ea0b9c244897302960fa422d868f0d2609c46f0898109ca10246ee80f30af2121c6e587e902a64d6c6d58db912c2369c14c8dba907b1cb40a881571c6a1cb4173815102b226040ab82e31e861b7c370827112c23b2c496828f03763814787819d1b722614391937b0be63e42396c271136226d4396883d02c6397c6df815f02c638d241ec1631c091cb64da883d13620b9c13889bb13c2270c3968e0b1cca36fc71e472d81e610f43f4935b09961cb24f0c15d1cbe132c79b49bb8cca19b44d589c702ba0cea4dac83d13621224332866d05ce09c44b98daf1bae369c19d8dbf1b5605842658de0887b117c21e483d9362122436f86650cda1b84347869305d20b9c312827100f226d41a4833f137636bc6d38dbf1b5620f40b08de10c862bd42648de4937719b433282e70d1e26c44da8349067e05740b189ba93b3009420049bb84e2271c36f86e103761a3c349858d138615e44dd8df11c42067455a84e3159126ee03c82e90c4a09c4321802715ea26ea4e3ce171cde36fc72249c39c26390c6df8e6a937726ec6df84c91c3126ee2648e46936b122436f86650cda0ba41738271067625cc7028e5f1b7e38d402a815f010e3d0c63c8f3f0af22fa24d8c299136a26c433686650d1e0b9c1a4833f0c4a0ba42448299048e01e40498dbb1ca61df421b8ee10c86132457a8ee2936b19b414c84890cca1a3c173941913620d2419f82471b763b540b18a7313763b824d8c2471d9525b6080870492bb257439548bb811e22ea4aec74112a34d54416493b80464c42244c253091124ce2308571134920e602d813a90370dac30687558fd224ac227448985c60b9c24480eb01c63a6c4968df8891324cc41c86910d260b8c17384891dba3d74496828f00ca24ec1f54489907207cc349827109121d544a88eab1c12206c0ca819d226638ea4a8c28f12761a44349894780ca0faa438c45b03ae0fa23aac6931d363b4c6fe881b032a0674714866b80c604ea244c8390d221a4c14c8ed300be12241dd83ea891320e414c8ed300be0a44762808f1d3601ac0f986df0d221a4c33582e31db211744a38081000a0104714813b0352065473d852b18ce0f8c24483eb037e3b3c63c83b910e21d5438c817d057a144477385671dc521c676a87d910e1251e22e87150e3a4c143b98827249a3b8c7708e1b0912) (ReplayFast.packedGroup 6 0xeac3aa4afb838a2892408c6af046a179a170c1c1202500260e6806d1376002457d871526ee4c149908145001e005c579902d1c02408c22f88111412170c1704afb9376010e21780808013073403689bb000600240028043028a40543a4932f0cba1f642e18811204617848168af388c60b0c9a24aefa046172481183a908be1024571c3f926821fac41342039376080c21e90228407102410188272055080e1e084090af213746f78ded088a26c4231902d1eee49b4128851d202a263c2ee82030b8d2b7e4dd9025139f117424048ab88f20054165802714311f560758080856722ac2c64267802a0abc15b8a192035005656f8f89002a102481380c7203a058c8148883083e4082015c4370c1500568138015139e408c22e87d4802b005480f81d903ba403c815802b099240a2015cadf04cd005681389bb05662b7c7c48ae3202600ac80b806f037a0afc00a900f03b6289481540158056405c037902713762b8c0de82bf268a4dec1878233002a1c12571c9cf2046036c048808d204a40441e081d303ae403c81584c924c610dc81449bb81e6404a159c5c3139e408c8138adf1f12404c5718435086e408481485791376273c81184b5204e00ac80b806f037a036481283ab09021fac3f387cb0fb63ff415c82b3202a4064786901a95c7273c81180db08092b7e01589f8937702444dd49cfa04e00ac80b806f037a273c80781d903a6076c80f90112056404c15f808d01e62b7c7c4841714492b7e4e7900f02b2273c80781db2056131481449cfa04e117c0159017037a404c07984d1205607740eb901f20223bdc15f830f139d27864b08f88937712d481248ab8dc6192a069c97f203d00ae015900f12c2034a015c02b13c2034a015c4cf2032023c06c82390072008c11f806d018e034c043901308122b7c2f089bb005640b48149027203e0af423180f30af22d2c4554adf81a6408c80e8163099640a24f0c9e1018e08d409e87d72036094480e901500ae144c11181630b3640a42e3843515bd278606380d91e4e08ec11f901504a2407480d816306820bb481489e115bf132c81140d39f1203641299015203a2704193900f01a6404a4f3c5430981273e046870481a73e2407580d901a640b44e78253202a270432e89e70612170c811841d09a240ac0eb90110e561d2492f87d90e3602040048811204d273e1028f8881a73e24069820584aa406a069cf8901d6081480881d7205611bc4e781bd01b2034c066806b1bde37b41299015203a07f44e084d10cba0c24194831d2046176c341811d13ee40849ee8f2f2a9a1c524f3c0d90bc23c9a102cf89040a273c7c48a23021202340de80d91065273e7c482bd056e406480d8e2b027d1f569de9024805717840158f89040b07f409fc253202900ae0fe82d3007200c401180870056408c4dd83fd183a05a44f38c07139d00ae1029019205a0af4047823503fa0b4c2e1803513b6403c01584d103ba40aa015d015201e132c81484d1205607c4018802b01be11cc8139025027e099e3ea8f88827f0ec403880432652099c3e9813f0df9276e0ec814e932b11cc81547d7a01e404c51b80fb058e009c18480770476170c3578a43010e10244ed8169266e10dc810902720460ea422f83f90fae497c39581452022134407f902b0076075c2d089951431276e07d82c70682058c7d590290996276c8114a43a03a0c8402c902102c640a4212901f00ae51d44c683410106321c67e8365187528f603b832f0d060efc08c8497093d113e1d5844e94770ec41fc4639859a406404782c720360b54816806d055e037406c80f508c61c649ae8775261a18dc31c860d0dda4094815856b0a1214848088ef7069a060251bc1c10386403c198901e9467032c06380c90186094c7c48a19138528b62b681ee94530e644244a2588c24ea2511c463204d287680e8d6b2029286603980fb01bd285629092e29427070c15a87da9413023c15d934493f3093480b49f7877e3bb24fac0f508161fac1b549f39b2a3efa4d5c41312d1254610281fd0546409c22f807104e2404c07989f306b20aac37181bb12a20e6480e4951840a406404781f1006a407c4d582bb03164d744a8901093e708140fe82a3006203ec8138023010e10241639019011e01dc7d5925720560e24413901f0ee60aec45549e7840a07f4151901d13c20e6411549e588c640b24f0c20503fa0a8c07d82c71f56380466682aa939f270c80a49c781f6270e128901a937710dc4dad2630196021a4d8c0f5090d26ae0e1901293470c9c80e4985a80e021a131c2bd04c524d6239893492ff0c8480e4973886a220a4b7c5d308da03d41248f89203a058c8149013087a104c3f5934107f20e9c1d884c512dd25a681487d582c640723c7c52126c91e2e22f90268f1303c480942e19e724062009c45f00e210541258251203a405c80a8d6b2026407c0e182e11dca0e9c00983b11f3640942ba896885c31e243c78251202a4074809824b202e35ac80f81c301ea0adc170827108be01c49a09345011e1e2a3c7c24b04a2407480b90151ad6404c1c8901e8f171af480c47898b92105415b80f508be1e2c3c4878f26821f543b98ee50c72121c1d383b10aa225be8128969a8fa40aa4b0c1572039257672a944a928b519c7649456921b15e42b89162900f201c84e48d5994a)) (q (ReplayFast.packedGroup 6 0x9c03980290026170c2e585c9202e408c79c9019204e26ec2318181202a015c0fe8f27007603241d383c101fe4094204881a8303271c00985c30b92408c81385cb202e3ce480c80272026005407f8409086a10dc81090290af21d542389403138503fe0438edf13b1004e009902681630adc9a2401392d2004c4e280ff204610544dd846d00e2009c809843d0fd61dcc9a083f90762131426590252056403c058847304ce1c62009c0ff2046004c80d80fb082a26ec2368629004e404c00a85e9280606040fb9021087240a421e87eb26820fe41d884c5132a40920fbc0ff204618a42f48181004e0054009901b01f6500c20a89bb2026010c577934120561fac239836b20490606009901b01f6021c521898481ff03fc065902727d6406c0c083fd0c0a220c8109475131a108466c41818c5203fc813901308ee40ac2ba8d23286a162207fc02700e600a407f901b0496094480b901500ae07f401d83b9078a171a07fc02704ce404c039801501f61ccc50c940320320b2480b808f03ee258480f806f201e070c1879027046626ec9bd8af281a711d41658a188163404c00a81c5037e40ac50a90108087117c205884a805f404c22f847b205626ac2ba89b08013407418483270642403c004901e805300dc021902300524044017845b08d611940c0902a805f2c1c3a8900f05c200bc80b80d3203e02c4164877881631d44807802f202e090480e830901a6407c0219023099640a400a882d049202c2069c751201e00bc80b80d301fe0c3c10142418ea2403c06980ff04070ddc382418184064092017c181205600bc166901905aa40b404780d3058e406c3c48751201e01b4169901f039a1c6413282410fb61d7c06e801520260e440e68a2d0ac5090601490110086408c2848521104a4092017d027160e00a4808811d02361d4480780d301fe00d46f78ded0bc63e2480981c10e8e40b4585802f04820c2438247478086408c3a8803504721f5c009901a8bc71d448078b0701a603fc01a83771066073480f80350bc50dde0c0902b0052404401b8091204a0b4623982038a421162017c035011e2872014c029005d02c60b18f888053080c8168029202e1d4480781c7011a010c81180d301fe2c1c813845f203a1344382902b06120c3c514901e805f406c3a8900f0052405c017830f203e0c2405880150719060602190230ea228ca017d01b0f121d1c01740b18f12080c8168029202e1d4480781c70086408c07f803701ba0b5c168901f20320c3c1a680b1030200ba101c029202e010c811876d06ee00a480b8751201e0b2480f830f160e080a1bbcb070086408c014901706ee1db64b7901a86ef1d448078029202e080c80e830f203e0ddc00a8b2c8407010c101902286ef010c811846d0ea2403c0e3808d01a603fc1848b070e0900a601a802906ee1e247cf901a86ef00a43a3803506ee00ba3a3c0430f16408a2f1c97f0471080e236802f8ea2403c04681c701fe034c38240298ea2010c0b8820305aa17648079023006e0084014802f006a00546f78ded09a240ac23d856b093a54a411c4203987e20742f2867d023d05ce08d811d0bc5010e10190170ea2403c021830f203e05cc7c487470612005480e876d105b2cb480d476d82e609247c447478592092480d420382e63e240218309006a1c24102417382e6170c02183090ea2403c01a901303821d1c101901e8e8f1d1c0b98029005e00541fe808501be0b24169901b0ea7092c80b4747806e00844da46398196498a101c30f202e08e431c902682e700dc0b9902713761d44807806d08b611dc81581cf01a611c481280910fb61c5401b84c9080640a42198437204246047c44043808611dc8158751201e116c0e79027137603fc0698471204a02443824043806e498c1018f890e8e405c102803500860b1c3a9474784060b161268f8884070b143a48773081210d421b9013204e40a42bc8adf0406406c02188ab13c90b163a8900f05c21d4480780ff0289010e3a8900f01fe010c16582c705920b148169017203e40642e58f910eda1d1c6d040438ea2403c06980ff005200bc00a80df143203848138f89202607040a2870524be000c38d80428ea7288c81685e104750dde184823c81631d4c058930703ee0c3c41682dd06ed1de6125901a8ea31d444f0901b058e1de480b49e192c2268e12a8f8892df25bc81347518ea2407c4d190170496406c9d2901c8ef309344f04751822a404407f80350ef22c843a88b5108f611d4593902a96a3268c80b802f169506060c084650a1211648124b4b802a092c126901b14323e22593d02520060d3450e4b218ef22c1c08a90110392268c80b806f011a046408b80d31bde37b453c902708be11748119025199e12d23bcc779160f26ec8134a1d84de40623bcd02d022a40440e489a3202e01bc01a826f203207dc1a68779105a407413881571f1209146ea90148ef3023406980ff0ef24d543a8935d030211b42348509204649b481249a3934628722f1c5db0bc61a0a50ec0350471034e58382af006a08e45838a1d205a0b0c0694a1d943a11ec815847920462c1c157803504de406415d901f1d1a28ce268900e943b2c1c1578029005e00d400a80df04de406415d901f14662872585c5d916a12c1e80b82b920320abc01a826e8eab118c8128adf0c1a) (q (ReplayFast.packedGroup 6 0x8ec11c849d1dd135ee23a84529af3127408f4a8b812e4c3a532c1d5118d142e2858a65151535c624c9241272120ae362882a81ff03fc043493180e601544984aed842a2bb26b7c05907d5354e688853b156135362718b968c8f11ec3234d479a8e06c26a4c1b103761504aac4d47a1d6074a68dc08f05624d12689c08f011641d262ec62718ba1c844e54cfd898a13248874ceb83ae11cc96180372835339633a867f0bcd2cfe59f8b370c3e362a65bc35d156132ce372941f195b0a5c3254cab8dce31e2654c2fd0e9930ee34f854f253125fe4bf8394913f30ec7b3889e994f0d849528c3a953722746214a938bfa2b4a548ca9309da2a42435c34902d11f265ac8a9b1511195e40687c90f5e21ac32b4ca598d2059a643cd6f0711320e16b838898ef094437d4ba39a8e04945d14c5d98ba16e2634c037004a04ea0d0c175024a068262ece2f043a17025adc72129192a6e0928c5a94ef2d6c545812518b9142e2858a6594ee299454d4c57a4de19aa532c37114c92d365a68b5a987f047c82e46578cae558a61bcc3723d130ee1b0835294ef0d941b08a76986f287c1b28a26943f287c29d8537152530ce33f82fd291930be653862b19512bce6948ab315e6344a5afcc9116be0ecc54741a19be60682615d36f19791f8609287e096a70afc15d91ac90e3065ca9d4305a0920c123f0c1e30fc11d063a0887095072d4c62b8c6915062bcc638466d8cea19b433d86812355276e08b89da8a1b4264286900a985320742954c1f82360642603c4910aae134a5ecc3710d852f5e1b887f897ab35c46ba4bd3825e04dc01d491d8292247204ec1bf013907e60df81f8887b03cc21e4bc38d425002143c61f050d2f0623194b2969700d45a54b2d8cfa2cb20d2c53b03492efe2328f98975f13ec4f247558cd21d52306c3450c19089698482249757024ca0e466381c6198a590c62516412e6629f8e228c13022c30441d383a64b8a5b5c0731e551bd691a86f496bb1a2c70a42798d1609e25a8c6250679194634686508cb31a2c32c4b4b804254ca596c49b2a5522e636d88b8964f043ca7f49c98c422722590c3592a95145e2998516960f0bec5cc4af38a764c6a577ccef0aa233aa573c06125550276072809c95c7017c1dd83e695bf075477e457f881e15fa521c6230c760ff49f24a37a1da480a3aac6710cfe19dc3aa4a3385a608fa517c5fd1aa528b6245867d28f6129a514c5511d69288e3128940862b1e8418a487d8aa221f248cc6a7123128761758e9c921715444854a158d564df489a92b105aa2702054c085015203f24fcc44510a6110a3ecc7d9008527d61ad93ba90fb078c43e49e5826e0f7425f49e18d420d946c191972531276609094a8938f1a448b647818a861e024e1c6931d5d26ee23d8c888343049429d81a0936b045c17f49ab811e4dfa4d1d50923f126566ea9132931b28bc63549858d1638fa4bfd2a3062925be1b88b0492d31b2c17c92da8ba3012c1e785d1014125868558e3892a3052419f48f189ce17b2474c1db0ad1215e1b286c2909749ec102482d88720f8a2b3c47b05ae159c0ee882d10960d6c42b8095296e0d041c648ab8072514a42bc84b00f201dc0ee82d708f60e341a092d1149a4db2425c2d703ba0e22419c1c103d120b63b883888acf15042a28566904b19fc17e82fb1396495240ec18b0322075c29247d798d6498a3c5c53b2669060614781808f130d841b88c8e8ef3160497488568edb043c0c6475598d6100a3a9c5fd19f91d466b88d848e8f189477f43c98792115a399c61d1a351c16346924884a7094c47887050aea3f2a382d191049a3f32129c8e904a6091c7ec85751fad183628285e38d5a19e2236c6252a8d11ae1ae81b487eb150c2c643c78c4a192a1e2c6e507390e9e3398681067107de03b81f687430a14188830086ef0f6c25f867d24a90b8639d812a859b496c8d242c584ba0d42133c62927d20e4a132c36928cd098e2fe8d7a849307742b442418cfe19c419b40b181e202c2102c35b0741080e0ea81b0827f03cc60f402f83fa1974110949d24ed004e02f952c8013004c7c489f9005e406c00480131f121fd409f40ff819208e2004c0ff202e004c7c49027001208120fbc1fd13ed002600980091f1103fe00982c481a71024305402f8026268a014c60d04c5005626787f50555004e00a8073004e004c81680d3005200bc80d82cb0c76037a017d0270052034c2e180ff2046004c816802700e6005422f84150ea60b5406f8475005e40943f583b115cd00a606985c301fe408c009902d004e01cc0148def1bda032407d901b204e117c20a81f7202e177c1289015203a015c4e081fd063a00ec58589f7074e0f1c81083f9204a4d044fa41f7819603240138b4a81a7009c0fb901701a603240658b4a81a703fc81181f7202e1734009902d004e404c03980150ea6406c16580d3204e037c812845f082a11ec1d88ae3205507de07f9023002640b4013901300e6005416a83f51e72526c7938a372032008c80a89c701be021c20489512026004c816902708f640ac2ba89bb08b6023c07f902300e2121c51287ed05621d2c80d81ef071e4b3a07fc1f7002640b407f8479010a10120fbc013205a22ac80d85e10ea5060602b935e81ff004c81688ab203611e40138073002a037c16a87528027) (ReplayFast.packedGroup 6 0x12a2669c55109ce2aba611ccd5153916a62d48cd297c714cc24794ad27612f26922871295371b8c322489d8aae2bba3fcc371247e4dac3fc854b06a605c40624789913a2f2444e87891845227654d8361113a2f8a67fcf2904d933ee2fe8cd899f326148548b7499af17dc67c4805900a146a66ac53519a9332612e8dde99432a7429c8cd698cf228c154429b8a8e545a00dc01b053505ce00d81729517006c54541f5803607d20f3c01b03cd05ee00d817a8543006c1504ae780362b9a5e9c01b17a5317600d8c5c923b006c48e4b5b80362d6a619c01b18652b7e00d8ade904b006c4124c3f80364172425c01b1095004e00d801293ef006c4fb4ba3803654a2594c01b1c5d25ee00d897a95fb006c7f54af5803654b2562c01b2a19272e00d89ca952f006c77e4a878036383253ec01b15e929de00d927a9483006c92b40df8036037a01dc01b0075125e00d8496947b188410c8d94805b04940164a3b8c3a33722d4c53b1539169e2468f5084f316a42d385ad04f1164610b859105e24fec9ba49ad8a0616324d4cce7297633ea4cec4fd250d26163658c34930712344c2401b803626724a0c125268524c67dd8fed0aea3fa2467c3ed26c122e629f8e62901f0424284817c80f3189c4a0407386ba0a9200dc07900e6203c00d488f86e644521b6c4e306da14ec44745a98b523d422c2c5430b09223e27190f6907b0dcc88947d98a86260a336c66d1b0e17fc67f466d8bf217cc67d42cf859e19b2181c6590606196c3308e768fa719c433984f91c991f4631184fd1cf91f262cf81fd0b751dde17992b50df64b6c107858f29a51dbe27384e316511d2602a80868b6726a44d640cf819e16ca0e5ca410395197632e819b0332431a32ec009032e418231cc6e3037517d636e8642819f033c0ce81972071171e29e8543093d13a621a92c881ff0ee421a863880ef015c0fe8077010e03240658f2701fe21940c0440f881e13a207fc05703fa01dc04380c91e4e03fc3028223030216dc10f877d19661dda14dc32f03ea28f20c7c5c7031d03fe02b8077010e032479381fd053603fa2e3c7d90e9112760458091208d126e56e8557158501de0fe80772936015c1118f9f043e189c32243ff88ba120454380a286f3023c045809120ed05ce1fe809502e50dce1b984d10992485a1b9d21909964882150cbd3097d095e2488ca083eb1b3434181e7893a126c01d407780ee07f40c0c0570446166c2e3417387f6550c1fd8173007505ee33e8c3e814b02943f4407783fa01dc7cf949b0c9101de0fe80570fa216dc10f8cc9086a079c21c807704ae05746b5818102f607d486f425780ee07f401387d100ae366c21a829b07ae176435781e7087220f47a0893102d107d626590da80ef015c0fe80731b3610d414d87d10bb220f403b8da70db222e4979407780e6015c0fe8d9b086a009c14d82370fa216dc1eb80772a1a272c35783090b86079c0428439081207d419c816915ea044c1ff8ac504ae120c3f59341265e28ec1508e6684af39a47ba84cb1ec507d60fe8073004e1f444e594f306e6366c30683db087202140f38057086a0a6c1eb950d043e08dc2db80770c520f2c41e820f044e01ec0ae8d6b068235e400385f505520b6431d8641280614bc0ef854b03ea2acc12b8a7d04522a2212bc2570d421bba12bc86710da4ad43e186fb1b0629420fac86f02fe3d2c265905f06f219741b2825703e919763e48257a46a21a43b7825686f3417c53b905f174605d47c3437383fa015c10f8329852e216a0c0c1e703024282150c72b1d2a132474b429b83fa4a9c11141e7804e07f402b80731b32088c0a489ca8303048419481810536015c87491052222071c8798da50206065c1c880f111de0a4c0f391030ec24c3457e429b919e2a5a0c0c027086a10240fe805700e619743fa82c7005e0a6c1bc85c304464a9c13883d7139601dc0a4911b222e40d42328a3b0fa64d6c6dc90f282f705ec21c8435230a132c8be417b80ae10d41948439038e05ec1508f5703020dcc4478daf1b56079a447c7f5005e0c241388dbf0996422a0c0c3291eae10e421a805700e636948748e6d222e40d488887f50302040c03880e51b42440c633846522350a8604282a106f2192a1b9c373111d36be07884cb23d50dce08087630ec24cbc986818f09960c248aa84cf15fa477a0bdc1c7243a44748ab8101032e05ec84b837923da0e4407881e70ec61d84997930d031e2bf418484cf23c105ee0cb81fd01ca011c1b9817b013e0e44138802f23d936ae44784cb072247aa6d2c1fd21d2441481a90f3037e0dcc1c89111152f35ac885488fa222132c90a4329911e009c21c805700e6366c54b835f107a07f411181690b6a16dc61989cb0652047434186cd2892001a54bc88f087210d454b8d6b266d2a5e888921509964872447c02703fa015c0398115111d0dce0cb804706e62a5a03bcda500ed26fe4df89d288b3118c2434077813211d422c8c3300ed369e1eb809513960474a944da588ea506a6d0c1fd2a5a0bf441e822302d216d41948683093a5122089c1131dd2088a6cdc1fd1b331fd411c82d50c91223e4e582228fa3015c3e845bfa26619ac2df46f3868a1ab444741c78de6071c0e081cd22511bce37981bf039243ba379c6f321c13656346853b024a4b6203bc0770076)))) (q (q (ReplayFast.packedGroup 6 0x72e349802708764ee41ea8ba2836f1a4c24b8ba2831f18ec0a9403d836e08d401e854b19f6170c18482bb0c5218ec700815309a6377434d9291155e072c4238845109a355c13193b30ffa1f3c502848d0a6e39fc87b84d5031e15ea269c0c719561404303858d0876110c3718dcd00ee192c5a892f0857706dc11b803d004e0aec06580db0c920bf67d58a40857733ec0db803d046e054c155c6490483031c3f141b7807a06dc0ee8cfb1b36054a0e8c5a103762d2c0998c3e836f33ec6cd803d0a96009c055862902a6076c4af82fd133e0fbc1fd8ac5010606dc6ee81cb955e45346ab41b78a02181ca61866b02cd054e2b4856b0a0223da055cd9b19ca374ca1a8c78807b33ec6d481b7007a054c11b81cb06121a6c948884f0f860d7c1c488b7037a074416c80ab1bcd06de67d869b03964a4442787c302a600f41af82372a324e4c3a381b70c5247a49fb8de6836f54643a3864282e74b0443340aba522213c3e188450ffa211c9d992b5048205cc6e181b7150650cc05586fb10c6134c2d788d4848305cc50f41d1916e1a6c94888472766192431481b71aae098c29b90a921ee16b40e6cbad07662b4a0dbcc370bad05ce6c18a82807b22dc67d869b039636a494888450ffa211c3438309007a2a9c6d283c705b205cc0e885d7036e12340558863039a13520e8c69b2522211c9d98dc504c6298c87b943303c616b456941b78d364a4442388b7154e05cc42287fd2766175c05584d282e71a1c517873e81574a4442787c30dda1544a198393185500f60a99243048208dc67d86af004e463c01e80cb0c760ff466686490bca4b3c7d58c3f010602ac21f8065055500f612081b70a82463c0a9924319f636a411a823703961a6c20486af004e037c05480e1010a08840b986290bb238042218a2523d22abc66985b305760c742bf822101be03840ca91e9155e334c0e885590b660aec0ad816121f225ec24381f50fd61fb401e93770e9602040f48fb48577467c8ca915f057646822bfc0271b9e03f405381e682e717d46668649175605ca0dbc14b0afd05ce01381b7037604cc61f81730bc909060a98cfb1b52072c34d86af004e09041e389b7150e21bc0a589f7183e077a531ce331b8927de0a586af136e4d94003823503be0f1c17480750322008497e811d26222c2c6668b50936f18ec1fe847d07921792437ccfb0d36072c6d4824106ba054c11a83c700ea08dc01393650152001c0a581df030621bca0c86290c8227dc0d6822316a121be1ae83c700ea50643208b0b035a127c9b38b50848335cc120447d8c760ff423e40a981be2a1c05445d7a3d2334c541949706ca30aa2bfc18503bd134e4db848d21ee08c426984d5028a49842bf41cb9b5237720a9ccfb0d361abc6d48ddd116e4a44423884f256a4ecc3e1815306be072c2eb86490c5237a46ab8de704c6123429b90a9094e16b45d68c7718e5072e1af869b1bba4a4442393b3116e072c32486291bd2355c1318d67215243dc2d68d308baf0d7c16c82c91bce33546d041cbaa320d7c34d8ddd2522213c3e182d905923eac6f393d323d1054e67d86af004e054c0418de114c60cda0a9ccfb0d5e054c4cf953f0885054e0e5886f05b2054c34082ef19f636a445b8ddd0d361a1c9de852529c614bc6428ddd2522213c3e184d9150650cc6c18c2a82a721bc0e586cd19f61a6c6cd8da91bba4a4442287fd0d5e009c19b833f2a7e054c0a4814b088a2a1c1108d470bae135c3418f01048e3b826a3c0270bce333433e8c3f00be351c9de8dad0a5921be67d81cb0d3636a46ee9291108a1ff445b84d7078e4ef4a50852f0a49072e67d8d9b1b52377401381cb0c7a21bc042808301be052c4af8de1933e0fec562486f99f636a46ee81cb116e1a6c4378de1133e37b417482409bc31abca9f8def1e0209346f0486f9bba21ba6f7c6af2a7e110c2ad83fb0d5e0cfc6678149093d37b667d83fb1b3636a46ee81cb0c7a18a445b869b004e037c0a5895f05f62b1443782ed13ef0bbc45b8ddd0d361a1ca0789f7190b355c24682791a6127de34d8ddd2522211c95a82ef155e51940ef8c1f06ba02ac9e58b5090df0f1c120d40f2941072e6cd86af0612009c96585e719ca19242fa867d0b46090419f953f02ae054c0a4814b03a6111461f89f7150e321402f8cff10de072a6f4cddd23d136862f3867d286a36826abc5fd1aad379e1c98dc49bcb18943224dd79bae353e2738d4e9bbf34fc91a4ddd8d6649ac6ebc5fd2785374e35788e9067d2896a8088b729410aee0e88071011e0aec5124dcfa7be2c2c6e5c6dd0c95372636c83fb199e04642e34dc79c02257a6e2c5fd198d370e2fe8b668bf74c042fd8ca09b830ee4a284db58b4636d26dbcbd302cd36d633e85a117a612f26d9c7530c0222726d7c5e90bce11dc8664cfb8c0233ea6d5c0cb28452a0e35985fd15051d4e30087529b4f01d4978417b83aa05ea517d427145d28ee51d8cd89b4b2c8c39f4ae795ce13026d0d3930a4d366e31d83fd0bd1136671c88450ffa48fc34b827b178615441af862919ca17a41f7895f027a13626ccc1dd01bd301e2ab869b247e1ff491a85c9180d361e29e8b2d1851135e357848b0cfa1a04526833f07de04f426b4d798df63b246c14d6b846a293266ac62923d112a636286c71b190c162468125060a) (q (ReplayFast.packedGroup 6 0x6c3118e85004e209435786910b360f7c05a872103ea488c2b08b5b029209c4553811d283e0f5c20483230986122c1b68629254e0fbc21a84d30c920a6457994650a19134e2458e39108e4ecc5168d3f1c81130e5d192f3132e156a191c149067601dc2ad814ba9d205aa05ac03d003612c408e9223283e083c3118e8507ae0f7c1e58a430b361abc0138825016a087c4ca87c9102244d4314863d086a059c0a580df02de0c8c07e954305b23ba424584c30d6a1dbc26d84d315e63532269c6c509b2134a26dd46b09da51c226cc6c5154e1a1c36a873f0f861e1c3cd8867072e0a34377857309b206741838b8089b3138c55a44d389ce2a4464d8b651b2a328a261caa7098234ec5798b9726162d72260ce39292e211c97d94708963188c74283df1486507c01388250682287492782ab043e0e040a587c912bd047600d803d2446507c3118e8507be290c2cd86af004e209434884dd087210cc89a92a7046a08dc31489cb03ea087c0a4856109623ba4a74848b023a0db405481df06424cda1b6d40f079613045798b9706da2982260ce39155e211c97d8d3e89630edc22a84d10ac911f6311925515b616ea1e2c1d519050a8661080270b7219f42cf82a0866319fc198401b80360e9e30085f719b50ce601385c10b760f8459440b3866e08eca4d82e501650cc6338833b06620ce21cec55119150cd6163877a86631f24a9a401b8d6600f409c862324ee507c032859b0d5e009c00d8c2128a62b1411a81b70076125c5e992f30e99006e032859b0d5e1a44013946f07ca0ef428384e5077244d403b855b1dd220c400d831d02d50bbe29b8d0c84f3154442b8c8b1509090629e86e8844b17dc66141d198f213646d4847b2869072e2fe81ca82a717f40a99301215100f601e818f8bfa063a0e6c0c508e60fea0e5c5f71b11063e2fb8d2a830b17f498041538bee35da09bc35b0a82061422041338bfa180466b40b3878a191201ec03d06821abc2368137070222dc05984d9019618ec32186e30266162463c854b1b5e15743a9833102a63bfcaac8021021e4c9a099c03d026e0d041c084d90c76190c37180cb016611b435981cb031e3bfc0e693bd08ee141c099833103a62cb429241cd819617a41988507026705a40b68133010d063e01e813701660d041c084d90c76190c30d818e839700f409b83410702136431d86430dc6186c66680cb016611b4357802707fa17940e5818f03a2365c477843e839715844db418f954e377434d88b7286504de01e8341004e0e744fa82eb116e02cc09b839f0dca1b9c65585890ea6152c520855f02a711b43598b23031e0902059c5d5016504de059803d1bba1a6c09b8341004e0e7453b814b0d5e0ce4177846d13ea22dc3438b23154e525c6ab848d04f2073209bc03d0682130a059c03d08da0d0405980c701b60e040a589f5073e089419a83a7173e1b6c37385e108fa04dc0e58753010e05b426e8152839713ec0e5447d82ca05a426084fb110502ce349803d116e0d04357802709a6136431d8da3199a192432186e308fa02cc09b812f187e179c40885e5065631ac5e940b38dc6186c26c80b30c7206d43be8b271dae017c45c95588167032c23680b309b6125445c84b10bde11cc61444db88da1d4c1108e4b1b66136c12085310a722aa226cc02714ee216c1d244d3807a0d04013839d14ee130e31d8ccd073d12c645c8655018911f601384fb07fa36d42f2439d90b60e72220cb310ee10fee24a853f1852043c29542ab804e29dc4ba80de84831a1c39f882110ce0d7c91a8653073d08960138ccd15fa0e041cf418fa09649aa0bdc0c72905054e59185fb292d02ae3ec856080cf1a4c36684950d0500f601e8cfb00ce02ac0ee818f03ba134c0a940ab80ce33ec01e84fb004e02ac0bd82351c020cc4190843b07aa2f4c0b4417b99f600f403380ab0c7a18ec27d8027044a11042218a4d133e30fc0428149025e05ec06f422599f600f403384fb0d26009c1fd8241018e0754062926d055610d4a7b8bd3026a12c45818b0725360892155ccfb007a019c0558241116e052c1fd8da90c521a6c1af84fb0d5e009c2228083158a0cec0ae84c30dc614bc32582d90556098c9a48de685571a1c378886710da1cfc3e1839319a630aa120ccfb007a019c055863d071102ae27d80ab055613ec055838882a7009c27d80ab0c924b2c34986af1b36179c50c867d0b4616842228baf123a36da055c6af004e08dc16485e7153636d2033ccfb007a13ec0138067015618ec0a981db08fa1f6491d84410ac208d42ec84970d9a072a055c0ab046e192412084d3846e36ac0a9406799f600f427d802700ce18ec269814b08fa4ee421d923b07aa238411a85d9036d134e67d803d00ce18ec6d4863d0c5213ec349802701be0214221844507de0fec700847d07ba2384229813d123a2e6424584d309b1136e2d980cf0bfa2b1a26cc69b04c6139c47884d7a95e135a269c69b09a6139c26c44d389a651542ab84db10d1134e2fe8d5e888313ec04183dd088111f61fd8e0112be1a045d78ac480cf33ec01e84d3046e0aac2698237259613ec35780270c92019c2f284431b6a286429f83c908f9019e11a823707f60ff42ed8bd3150e2eac50c81b704420f7403344d38d5e009c2f38ce50cfa0cfc5d78149187d0aee0138a87078d) (ReplayFast.packedGroup 6 0x17f4254873124fa46942d087d909ce2e922d0c4e3172115fe2af869d0bfa12a4a19455f803617f45f5455b803617f43fd865116910ece00d8a69003617f41d98b48892f17f460b447d8bfa12a21f0c01b0bfa2fe2195c68725220cac42343a78bee180466d83e119f6166c23e8721004e27f424b862718420e9c300855b00360f8467d859b124a083c5ed878916e21acc17893e7275e1e4495a881925421eec9e3455b88da0f863598cfb0272180423e855f283e083c311801b0d0e190c31d8d2d17b60f8426e855b184615ee1fd8e748ab7261442a86d526d61e6c9f38b8715c22dec1628b4e87c3180467d847d24ee507c10786230d6604e42ad86430c7634b42af83e1043e37540fe8d871846525c6218aa5162e340c5bd8cef04ba05d46fd455b8d6633ec09c86010abe507c107801b1942156c5ed455f9622187c66e455b930a1a1c36a879b27ce33e226cc2990c9102260448874895b44b47f4841d240511f667d801b283e083c23e84d90c0232046748bdd16e612b41788559915e092c294c791254249c226cccfb24ee0f2c35981390c0216a41148ce089a72e5c9d78bfc873b2f345fb839d14d5130626986610981135e26b853b0a6e2b2a26bc69b0239134ea4b8e391f2e39e223ec46d08f912b65ee93e716e5127e29d93fc88fb557467d423582c20e7a017c59b004e30842dc9453046a00ba1ecc35d138d053679c814c8703166c89a83b928a500be1ec802e85df189c5ad41b78ce225420b5c0c91b99053611d82c7054900f618e832f02d500be2cd83e1036d006e017803d00360bbc311864306fe11ec6d4402f807a188c00d82ef005e009c62e8643104a3a14357941f14860fbc15d814d1b5214040ee833b9b8e110a0e8c5f715ad00be01e862300360bbc32193570c96009c412802f05da4b3c07d94fd0c463a14357941f07be0f5c6ea821f1a5a1f2419d91351dd210cc2e3858c805f00f400d82ef005e0dfc06d834103a10dfe3118c8886af14f41bf402f943a188c321864b004e20943488e850d5e507c52182ab07ae0e04aa1802f226a257c19b8dc907350bbe00d803d0c46009c177854318420ce41ab8721092e0e9e5e98db086ff157c2c4433980420f841bf8338871314d468c4357807a0bbc1ab83a686ff308434880270b7219f433b867115cd0d5e3118c210d5e49dca0f859b06ad0cae363873f0c3e0c62177c01b007a0bbc3598139074e00f431183bd24ee166c9378c5708fa280474e803d24ee0ee4953863b283e1abc89a80770d22009c1748297150e0dfc1958a7d0f3a3baa1bfc6af226a001c77489c7063a0cbc29e819102d6160c0ef42ef807a55741d34279a59e3222098c13111d5044e01389cb165216e2059cd3b2865006e13c801b007a02cc05ac3db28b502ce0598113041e09e405a803d0036009c1778c5d006e2d2ca1683312522211c95a952706620e24a16837e871350b49488845247e2e1ca328aaf10c6504c5b4836516a90dfe948884512c2311c6038c4c85df0cc4a168149116e50cc73c8d3b12c2313c2fb8b00829305242fb82ee829317dc691412d8bee35fa059c27906b600f400d8a1d0226083c05a86230d220d044fa924f01660d7c1c0942d1baa365c1e583db0c8635246cf83310c52048429791e91c624ad49d984ad29e9044e01e801b016a09e4311811306fe16ec2cf86710cfa009c4128149025a047c0c18c8901ba08ec1c441138c4617042dd83df0682044a21fc23b293650ea1bfc623004e170448989ca84f3006c01e862304f20a861ed84fb054109e605a82790663138c273849e84f32a9c1bf80b509ae0cc41e5942d252221343e78845247e211c95a820f023a127ca7a8bc3185e17dc13c433186fe02d401e801b0662135c06e8f2701b6009c41286230d2216e433e86770ce2167421f84d318b910fe96787f30c92263c21f44d78662036c06e803d00360dfc05a8027104a188c2e085bb12260f7c3388b290476134e0a4838987120cfa258d291108e4ecc25690d116f9129e0ae8444893f17dc6a5437f816a006c01e834101660f6c01e80b500360d0405983df0c46044ca69820f249e2a9c1bf88b709b6138c1db85f711a62e4a245c0191e790dfe01e801b154e02d41a080b3249e0f2ca1688b7023a51c4a19411d891a0472198c03d0c4602d464442498bee356208ece49094d044e013833102922ca2059d24f143a009c41286230d2216e4a39867d0cee19c42cf83310fe602cc1bf8c1d0c8611e421f40b5803600f4911859b046e188c74286af283e0fbc10783d71486009c412811d096202d419189cb16b61f24408862908a6092435a836d06763ba424f85410226374c24584c389c6353a245c4e3076e0d941da857d171d0ede2738c5486774a6c74e4249807a006c3118e850d5e507c1f78027104a156c1248ee8864704b4a8742378d5e18f411b85e68493006c01e86231d0a0f5c1ef8a430b36507c911821f1baa1f24408849f0c7a150422988b702260924a808d3b0d3650ca124c69709ae38e2089c249272614a205ac03d003604743118e850d5e507c1f783df0b36009c4128691016a0c8c5ad872103ea0cec2b08113076d0fbe21a807722690ede01e859b004e188ca878b5a86db139c2718ca282270524089815d076e13242b2433b82921abc19d807702d61cf40894323807a))) (q (ReplayFast.packedGroup 6 0x51e0c1814703bd074605a81d109ba533c6ee41d18166061416c81490c5211b42d391e905561c346e241cb899e08e40fe82a48293506405940298c9202cc17185c308da09c400d84cf047200e40f884530b4e0e148fb91f523fa47542318028826f24b4a7c40b5816602d406380cb057502d600d80b501b602cc31283a7004e08d409b84dd066229042c54137874e02cc013813718ba0084988801b016a037411a823f01b61894236838b08b61acc1a481490ada190c52084790a02420c90692052382484c8fc808b01d201c415f943e8293006c05983a7016a061416c8027026e31740109311046a006c05983a7176611b4948884f0f86037411f80db071610240a481d1049217945af41498d66006c1a4814923d2218c8b7907d236e47dc079808b00de0b0457d4185878e02ca09bc01b016618941d380b5046a11b423e8137039608940c284dd078e190c16c847908760f2c11483e1145e0da4255418581660e9c05a801b046a072c23682250166189432186291ae2061211ac0dd0c4a18ec6cd8649199a08e449d8014816b02d4106c0b30c4a32220a4c01b023b17dc09a40b5874e02cc05a8149004e317401b87210d22006c34d86250d6649dca0f834908a60f2c107811d078e190c2808da905b22a1c38486290a96076c424858d09164cdc29781211ac60834258823509c62262106d235155e219c43693b30f86083411ad107099647ca106c20d06d2360c2718bba841b3644613411d816a0e9c059802718ba0084988801b0292507c10792770796083416c811d0986135c269420d841a18f4324420d8c4a083465982a8823b2a9c08e836d09c60edc6bc8b7c823b1a6c71c811d109a213c3e787c3073a4ebca658b608293009c62e80210e4218941ac82e71c064c4463340b5816618941d3801b0d66009c0a48349016a0f1c3218501130236a454381db249621ac0b68c69010635bc09d8d63087502d60a480b4830b0ecc1f040b59bba169c2aa91e90c524fa42d38ddd0aaa218c00d869b2522213c3e180b5072616bc2a88c2a829311b405941358e5a22ea096c17f0b9a02be40a88dd015e448a05ac49f143e31d451340b3816604d40c28623046a0e9c09a8185016a052469d9501116e02cc00d812d2a29092600d85f7183504c62a3935307b60ce433e8131165105260c281350c4602cc0a482358c86322423d8f5a8293061405981490662188ca4b946b0c8618a466941858166063a0a9d4b91a4104de35985ee826b0e9c059813518f21b8c6d489bb0c8504d609b83a702a6061426e813482a7054c05981ca82a704dc05983a7026a13740c28152844b17f41124185a6a60f6c1bb859f100251ca0a9c6c51646054a09ac185074e04dc1ed947326a6167c00d80b3176608d42978134846b188c19c821e830b02cc0c2801b176604d209bc137003602cc5d98aa7026b17dc09a413781660cc2096c12d09da092209ac32b1a6502ce1d384990c0e0e9c0598137244604d400d83850d6608842d38349233a139c2d94135874e02cc24c801b004e180409a4137874e02cc9118b23116e156c09b82350bfa34c211ac55f0d3a4a4442387a7108a1fe41a88a0f04ba13ca09bc5fd189504d61ad854728b604d46cb81ba8167126400d81370c46507c10780b30c86533c26e823517e64ebc5c540b3826e507c1078499016614bc00d86b32a02503c0f986cd04ce4ebc178876f04f612244a2836c84f7188c348927884cf52145c0413789320e9c3038ddd026d098e64f836118a508d63148aaf0a963d6a09bc3a70932181c09b41f397d214dc5f24137816607cc09b85a723d238e4423884f0f4e1f0c133801b0b5209ec2bf8bd1058a32f20f9c2630a6e355a09bc0270036126430080b3281e04dc1ad852f074e088416980dd0c760ff46cd838d0c861924384802303e63b5c21d82350c710b4e01380df07d215a431e93bd0a4a19cc33e82d30bcd0fa601380df0c7a17a4169c2d3109502ce24c83a70c0e02ca155c01b092d02ce15588b70166136c00d86870952507c107836d0ede0b7436a84ab0f360fa42ed93e71a9912a62d78dd6816702cc45b8b230ab50aae00d83a70bf6188ca0f80270932180452182ab0c8618a409b820f116e13043298d4d1a9e12a42eb46538d0e136c42a923f16ba377a260c5fb0167507c93b869b041e0f2c45b84c1016513ce2bf8ec709e5194632487f50bd1180606480c701960e3442545fb964622dc6ee855a893f127c5fb853914d517be2fe85ee8aab155454945efa4d614ec55645e5a9960e4c1cb836103c631ba2edc3e91132175e2768c108b5f3774a4b45a78036169a2d4c5fd1859169e2fe87408aab006c6e282631aae078c27685a70aaa125a2d3c5fd18e516865238a488aff17f459944f38bfa2bfa254d3e70f361a1c9d784db0da912661d38499244649dca0f83cb041e12a400d84f30afe2a9c2978b7d134e4eba2bfc53b29622952279cbe50a7629a2254c31909521a6c2798b870656138c5be44f38d0e46949d7879b09c651c46ad86d48953006c2548b451cf24c2c27185a6895329a45f28125060e196430f8bee893312a424c85fd163d126629783a70bfa15fc24c858d2601126626e8499108e4ad48d28a5b0a7614e45c884f3174915fe00d8bea89532c8c25483188ab750cc34e855a89530e9c2bf855f0d0e) (q (ReplayFast.packedGroup 6 0xaa420386cd0cee19bc9ef87a50cce4a6c00c837b089249b43168789069a17ac2e682e703d6097458942a98dae1c247128238844f19dc3378227049617ac154844a8d372edc1168c3c858b021c06592d505890b562cd86ab28a6270406e82d524c64df21b1c36310ad129630f825d094a4ec234bc2dd04260c4614383112a351a1e27e860e845f1f0c3cd87af045d19b65bd86fb188519866468ced1a0a2de45518c410cbb05d499c421b843a086c01d433f8ce219fc19f8b9e8cb325bc57b46578c46190c7bb847528be495232aca8915ba278454c4201840226d2329cb4d16dd19460678a751496297c5518ad504260fcc116918c8c8f03cc243464180e2024423293448c730fbc742462180ca017c19e4601870a001a2fec68d25b117ee10c82f3063517de22e88288bdf102c37045e9808a02044cc80eb22d1179667e888e8bbf10bc20a8fee882f47241268ff282ff3e342ed841702fd0c8e99b85b885df189c3578e852562166c1f7832305dd176e32e91310cba3d5c859456ba5e24b3c2b5430584260c122ecc62b0c3e0e2a192c6af24ee507c1c080650649175e345868d16e517263aa92c90b7116fe345868d172116be43686c28a2f0d942a7851702ea195a2d4cb2b024a292a2d3c5510d423afc38945a5842e085457244f3953e2dd461c84f319c516861e684ea85ef1b1417b417382e62f0a275c4eb0d3e0fcc2a888128b232e9c26f8b948833106458e4585921a469a196c32d1b2515fe06c80db0c7d14d695a87a70a69157e97a839e8ab719bc9ac455580724d9a29ad3b113b2512a28bc1750a2d143e3e28f70845308a429c853114d90c5e47e831689e70bcc18244ed8b4a0f72273c7d3257500be505802e89b71a3442844d78d42242a269c535100909a69cd8268898703cc57d413f875604fa140c6d305010c1629d830489831a342c844b18d4228a2255c2fb18650cfe19a833e89534f645be449f9bc6209a24ec621163508d61ae823487ff03a41ff4499950e3a72041c4f70105125e62b81668917188c13c8e9c891303743d140838af639d475183bb010511062a2835b0881120ea7485be88fb191c2b44459824a52b4a34416b82d609ba22ac0db08a511461538088886331b426f8c5a883314dc58c4411956214d468e440f9656137c59a43fb83c6329a1f4c6a90d4a306219cc33913510f86344881e87670ecc6c5400990e620d4004438d877e4be2104c38d119608221eed3d51a710f6e7898642878f544c57843b7876e0dc41b48c24876f2ee41b28bca876731c412e8b36874f03749d3439d8d9a460a1c6cc6f19820d8460843158d461bc418a886887171b14a4043778832103c913841524490d464fd82a486730ce41a88d5486db2264613836506d22eea1a8c3cd1a5d0ce61e68d108663149c29686e3279d09063668240865b15446c0432b8ac2484c169c7510a9a2f52162c6cd1629033e0678f8c848b0914218842508563fda155c17f1f1a104443980090556066485642aba18210448614245855610842149006819f033c12280ae85730ae47e842bb8576172c2e69208857746ec2e491c4857346ec20b91be8557489c2178ff88553182c94d428f913a2bbc2a68cf684af03ac0f742518a1e11442058454849328dc12492591fd10926919840b1fc9091e06e9368846b1b342a089c6845f2cf443893b0845329bc29a8bfe844b18745f5420d9a1e14dc69242078efa3f420fecc5d0271077e27184e7171d07462468256839b085c9f3411d81c60472099c1330cd903d607a84588397168c40841bd83aa392a0ddc5451359063e01b8b4a830b023424e4183865a276a0a4c6db0db2014c02a81ba82831a34567413f88ba206a09bc6c5045d04760258140816b168443c40b381e2284a055c1c5027d029636588d281070fec22980db1d4e073200ac0b3074e029431282a1002a063a014c3db28e50056059846d014a18941d38a0b0d26006c3598349002a0d742a381490c7a169c1c28f330c82020a00ac0b308da1acc00d8349014a18941d38a0b0812009c2d3838523ee0054014863b0c7a020c14b892d051e1fd4543890720fa47548db81bd26ca022c074806f05724d1c8fa40838c4a216c8f181cb049646da014d1f708da102401386490ca247f417182e9125a0a3c3fa83fd08c6037c83e91d5236e06f404580e9057a01bc7134015803602cc2368385014a18941d38a0b0b4e1acc1a4919d016a006c059846d070a029431283a71416169c3598349233a005442d829d20fa01248fb80e90d3600a431e863b04e2102411382390bc217642ef8039040e47cc0338453015647d42c291fb07fe1344a32855f0ae23d8200ac01b016611b41c280a50c4a0e9c50585a70d660d248ce811d05d2020c98880150169047612891e28053006c059846d070a029431283a71416169c3598349233a006c059846d070a1acc1a480a50c4a0e9c50585a70c920ba411a80290169020e1ee84fb0106111205ac247236d029605a8195016609c41d3840900361acc013846d069204dc0e8869118ba1c8401b823d1696115c0c180dd01b6116c1c5800707da06140ef892d023a47dc83e80e9014a120a0efc01b01ba036c1c594730662006c08e91f9236e467421c82451fc5060e1068137816611b405a83a7004e074462e8a43283e06141718137150d) (ReplayFast.packedGroup 6 0x46d48348ff501fe1c9c39487070ee62f048e28247236e0e440c9409b8002459413485a9237e038404d8fd101f603dc02c91b520d2022c06191c11c3610e48dd807108be09d417d815f219e06c402380ff013e1c7c15887db236e0adc2b391c485f7459404d8fd100b203dc83480c3238209d421c80fb000216a407080c701920b3c0c18a6521f644ec41f84da859f46d48b291b707462a3213ac1950332067489d90cf096e4c8a061c09b1fa203dc834800122ca031c06181950332231c89d40c381363f44000916504d246fc2c087670ee609d406183b9087a46ea13ad1bf22ca000413485810ec24d6c04d8fd101ee41a407080a084d3070c0e091b701fb060c87d40c381ee41a400086750d02030c7788ef50092011c8c590cf02222daa04dc07b01fa026c0b6416f833a173204dd16501fa43ec0e0807b00d600048df80e11c3646ec22f83ff01f246d404d93771a3646b4105816f012202348de913b0236004a0b7c00100f6459470d91bb07fe03e48da806b01fa43ec0e091bf08be038404d93771a3646b40b782cf236d026e03d809a82df01ec8b28e1b23760ffc07c91b5237e117c03580b30e2a026a07ec07b00d6459400085a9237e03840638183022e053c8db82fb01fa433c0b780411c3602048dd871508be0ffc07c8013236a46f404880b281fb00040638117029e0bec0c191b722ca46fc0aa9063238246f4048845d01fa0654335857b04c103f60e191bf0b0203f43b191b5089203e4834420d8a12083207fc0010cea1a040648ef104e209d407f420d9f7e46f207fc2692359026e7e885a90cc6026a07ec06b0166083204dc0fd20d1000613d916501fe3f4401f809b238200042d491bf0af21f5438b871d26b61dcc2d491bf01c2031c74780a10902433c22e85be8b9b106486740ff8136470400085a9237e038406380f720d245942bc80ff237217340ca819d0332433c89d84190eda143e8de850908ba143c7df45cd81ee41a48df80ff2372026c8e091650af216a40708ff512a61ca207fc5cd01fe46ea2e6d1bf22ca03dc834809b238210f43f4935b1d1e433c261c4cb02a243ea229c1990a1209563b6913a8137114c12a9069013646ec0009165237e117c2d480e102f615b424087e926b6136a229c25520d2026c8dd8fd1237e117c2d480e11e06198a1ffd0691fa200fc8df845f0b52038422487230fbe1fac240856d24ce142407080c71d1e02845df85cc85630d7c1c880b3074625da12ac0f71fa203e412a91b48137026c13dd06901ee03f607c94d8813716a48df80e1013646d407d8fd101fa20dc8e2827b096a0a4e1b591bc84f746fc00085a901c23bc477a8ccf126a46f422e84810ada05ea07ec4490fd5026e000809b1dea3bc406582d904f610dc07e427b94ba1f5c2ee8648800346fc8e1800103ff15d48b24001a38600048dd827b20d245940458071237e16a42618293237e11842f28fd101f646d415891ad07fe1fa49ad90c5231607fc45144498b521122149d1c5052646d407d8fd122ca16a48df88270fd611269bb86628527022c03891bf0b520adc261916484f700048dd91c304f6470c8de809122ca03e48da8071237e16a4149844923590a4e07c80f701923f841498df684f746fc23085a901c2121c8b280f71fa246fc2d480e108fe03e48da80cb056e0ac48e291ad08a600e44514001a386000413d91bd078218b483480f90bd518b68e1800104f646f41e085e51fa203ec2f5d1b5056e35ec8e245e5a37e11842d480e116ae16a4331427ba37e11842d483ff0fd61fa49bb892b26b617948da80f901f609ec83445e5a37e0ad48db85e520d217ac8dc825501fe3f422f5cfbf1fea14242888195037a44ea2f2c0f729ad0ffe2d491bf01c21202000d1bf23861184000906901ee03e48da83ff1fa245948df85a901c211fe03587eb0fce4ddc055800301010ffe2d489b1237d00068b2808b237e470c23085a901921794055806b00023f4407d91b50bd646f41ff827104fa09d423f918a8bd701ac7e880850c1517962d491bf01c23dc22d4d1bf019610242d491c1083e104c8dc88652375173686785bf883246f22d4d1bf019616a42108dd1237116a68df8415237514d60ac90fa89b73a3c0af90ce814709c4051447f9bee46b220cc195033244ec087930284f7198c7e842678f9251e2106c7e7249907ce3dd955082a710640a984db041a11fc34b826682a70054133852f154e503c366827b02a624f41a181f305e211fc29a83712a0114d610684190432097445f44198832005449e44e18a6a219a26dd561192911fe62485371889106620c8aa70a5e3a2c366940e889713849284259891e049426d40738d1a1b2c36a87af014a083c382895705b2096403943038d160c0a224c2b10985101e34688fa87e303ac42c434d8bca20f2173c0411349047e33e867f023d01ce312807285531a242df4251811e2c22123ca730acd089e3b0930d021205f40f5c5090ac103b62d48aea806700cc3ff821715d500ce3ff8b368033009401b803300721b3407682c500320aa4203806f03d6001c23f929b070a4b54123872f2ab20244225838f1fb60fc49638271263a0b5c53e8c1d0aca4cac9b184670f1907ae3668025006e00e49368af504a1006601282c50e7a009416280390552101c00c82270d35006601282c50072))))) (q (q (q (ReplayFast.packedGroup 6 0x46fc15c845f00b646e4077804b000a15b40008dcd20d22d5c33140c38a02001202dc0050ada030a025cef51de2001402590690002016c467404b800a065402591b902463f448b291bf033215142c68f5b1c360ae207ecfd1237e00fe01f842f01f9048e002804b2372057c8e0858b024602ae21a89908097012c07291648097001402591c1015643ec0af81950ada3f448b28833041a1d8a055c0ab0097055487d804b0306077e89d80050ada109c331871b0e9602f604e91648097055487d8195017a46ec206804b01fa060a05ed165012a012c0ca80050ada0004050871f0e4a1f143a581e9017a07140e191c3236e11dc82c8adf14fa46f4466844e82ab001402581950ada0284392874b1066459207ec66301c6256205fc1df0b2102ae0aa91c0813f3f4433194d912221c2c8344005a37e001405580fd2381001605f91b90156470404f8005086a048e0a891bb01ff132c87d4005a37e45940798123238602ac04f84091fa2001407f90690cc606640b6871d03b61dcc20c89cf237900167e891bf22ca02ac04f8409032a0664834800502d9066607986630e2e4d6c7854005832a3f4409191c3015647048df809f081206a489d81bf0b021d8c3b09377261a1f54002817d0a1249942214123815647048df809f0332065411390fb02a23f448b28409093e048a113c0ab099247020ccd165015602fc8dc809f033243ec0b68435102d06668df80ab238215c404f840902a206367e88109904e071407987eb0fda11fc9bb874b0cc61ec412b906905b6462c38591b4817f02ac8e091bf017e470c2b88461099243ec0a88fd10187266438e8773105102fe8b283cb0156027c05f90fb02a2111205fd1bf015647042bc80f3013e102405f80c32276043c0eb8e990a1e0632061c0bf018646fc05591c10af2027483480ff80022c0a061d1bf013e02ac8e0857901e610244a98766817f07048df80ab238206542c0876126b63fd483481a9044e44ea055d1bf013e102426e815f02aa45947e890fb018646ec21991b913321c543e280ff238602fc89d80ab29b103fe4cc871d0ee615d42308828817f11dc75e81d713e646f2055c9990e2e1d1438a9321004e01148dd81c100d603cc0008ef11dde3bcc77a808d02121cac35480bf01561f6c8e1846308ba47148de8a7d1ac60f048db830d01fe1bf40f8803b00c23ff48c540ff875a0ebc42140bf93321c54990872b0e3a1dcc0228001055e02fc07f91b70c8e15d48e184771b3103fe000836716a61da40ca819920d20a44a2340c3a2ca055487d81c102be3f4403591bf01e6027c204845f09a2470c01380ff227602340d88723268a02c48da80c3168241a2058c00101620ad48e28a7d236d030e0af80c283633f449bb81b081ff3f4404f84091d7a075c8de80ff26ee198c83494d9122206a438540ff804e00043f58641055e037c23d80fe848f2c0c83441b18cc641a4a6c80c395f2244204fd165013e057c7e881b1237246fc06191b9237e266438e877301d61b848dd860b052508369bb93dc83db0bc42949064813f470404f84e5036246e400081ed237e1d242b085091fa2266438a87c51f7e46f423995130ad107b68e191c10002131430791bb0806101433c802501b61ab40438af0836306c48dd81ed2382083426291c2841b07b404f91c109ca06c48dd84c30bc60f1a0f6c09f02aa43ec28381b123760f8c26891c30c4650a423d8921191106c604f806310c1064e26489632385060e0a88fd082df10f48b2409f813e1b0404f91c1237e45942bc811b802a349a07fc837238903f62bc916481c3182c8de40c38846057c7e8409f89f612dc8dc91bf0942027c8dd815f0c163f448de8423008a26641d589bc813f12dc8dc91bf0942102c1d4815f1fa201144de8998813703a44a580a0800309ec04d91c322ca07148df857508c216a407084810fda1d2c0f4809f219e459400080c7032a066412a409fa37e026c8e191650aea11842d480e1008e0674a5a80a08003027c061913b000241a407bc19922c9000604d80010186031489d809f032a45940cb90cf022220e2061c09f032a000406388c6813f459404d91c3038a46fc2ba80e103d2026c8e191bf0b52127a04dc0010b5246fc070916504d2026c8dc80c31fa217a402287150e2e1c6c060935b0e96027c89d80f71fea4e8c0f490690ada03e493391b50a120e440be91b7021203f207bc0f704f5027e04d91b90b52030c7e885e90e2a1f1404f8001237e031c08d818d1d32083207bc09b237216a40618fd10bd21c543e2809f22ca00048df80c7033205bc89d91bd023606342848fbe8187027c04d91650002031c07b9069018606640ce913b219e046c0c680550276057c75140c3813646e48df80f720d2027c000916504d23fd438f80c10186060c532826121f6203c89d40c381f6027c2d48085059d027e04d91b90002459413485a9237e03840ca809f2276030c07d80f7236a41a40258ff50e4a1ca43a587731782471412391b707460e4415a897903da31fc375857908be470421b91ba8187027c89d8195013646e4000916504d216a48df80e11fa217a40228bfb0e2a1c6c9d1906901821d2c07c81e9236a15b41c89267236e14240c1817d021243ea04fc195013646e48df809f1fa22fec13d409f832a026c8dc91650b5246fc07080fb01ee) (ReplayFast.packedGroup 6 0x46dc08a8edb14fa0ccc8e283bf0b9e00ec0f886f9020a041c42082308097024c00991bd08ca01c404880010fb60abc05880df236a11ec8e282511e3646b2023c043005600044414043802646f48dc804700861fa48df80f306d5011e8dc8013237a005c8dd8465000a433c2b691bf01e601442408fd10fd21fb49ad874b1d1e41a4153819502b220cc87d4043802646f48df892b03d63efa015c0430a0200aa021c409002646f400b91bb076211940388091000a433c0008439237e3f4407980410102009c0d887150e9e4c1499083f9057629f48db81c3016628248d68a8b03ae076c89d90fb0206065c1a78769110e0512015c0172372004c8de91bf01e610248dd802b2276075c2f787eb0fd24d0449580431f7e0aec28494988057004c8de91bf01e600148678eef1de617bc0cb81bf020603cc02783b100e202443f587e90fda4d0439d87cb0e024c343a5804302520f4417a859502fa124435285ad03d215dc9234017802646f470d91b9237e03cc00b8409086e3f444cc871d0ee60daa00bc0051c3611dc93183c3002e279c025401794ba248423b92630786009400080051c36141c45c88eb0ac64c440eb9069100e005a009c005219e459400980c320d1004e8b28013237246fc079804708e211cc8dd91c30056102c0e2857503d20654153818c808f026c8df9165008e00148678079013246ec936860b20b2142421b913b03f23f4204cc09b008e001404c8fd1054e23bc04f858301ee11aa04fc0991fa223bc153809b000a3af4235854126c902668df845f002646e41d4807100f2026c2a5916501e60014867804f088e3bbc779899922ce1c5406086a5013215b42bb8ebd2276023408181bf032e1ce40be834f0df2145424882f30b324a0a04cd1bf002646e44cc871b0e96117c038809b22ca03cc04c8005219e000402d80df055e027c3c7913a813f02340df819707e1026e8b291bf01e6004c8dc91c3038a15d401581e9032a0a9c7e88423021100ae00991b9008e1d8c9bb89991fa2026c01591ba8137004c8dc876326ee26647e8809d238501e600991b90812102c30591ba80270014867801301c641a2009c3bb008e017c03c801309f60faa009c0011b2e1c84009945f00be00049888473231e512203cc05f00024c446cb83bb1dea0f9403c8ae2808f00140749069017a014c04f8047237210d404d4047808e03a483480bd00a60004988409f813e470c8e084c5237502f604f80bd2385027e04f802528f9027e1fb91b901d241a40009311008f06548b28005219e4704023913b020606fc3bc91be808f470402391c30a42038487d84cb013d03f63f5843c81c3011c07091c2808f46fc8e0857101fa45940e280f303d21d9c3b98047104d03f60749069017a065415340f78a42075c1688037070d03a600290cf01c7030c8b240e18a42074a069c005219e030e0ce8016817b470400290cf1fa2010449991be8143019422183e481370eec7f3926c808f104c06991ba802f46fc0748005219e011c05091c1013646e420f84a31fea1744391801705c1026e05091c1237e00148678047017a46f422e842b013502f605e80d3237e45940cc8fd1086a182a05ec0a1238246fc00290cf008e46ec209845f0135028607e91bf01d200148678047017a46ec21b860b237a1174050871f0e521f143b9848501c2386c06140e18ada10dc30591bd237e46e47df85090ac2030e0ff91c2817b46fc00290cf008e117c05e91b90816026a05ec0fd000210e4441409fa4da46ea04ec4c509a214d48e0407b9d3a1814a69404b8002012c4b9804b077215b48df8005219e3f4402080ef00f6498c22d842f178901ee8df8fd101de001486780410ada0004204843301021c6c38e80270e961dcc03d848708b6118c42980df0c7a471203dc56d0b16016e00290cf03b6075c87d91652276065c419404b809646e42b691bf22ca016c7e88051237a1404305405b886e182c29a91bf237a1174079856d000a433c0e0841b20d20a9c0ca8737106501464cc93f10bed012e8dc91c1000a433c25186c1007f00546884005800a012c02d803f21f604348df83f502a23f4405e80e0807f012c002856d000201ec087913b01c600fc04f871b0e962c0c8b2809d20d100fe03d80e3000a016c01f8037006a030c8dd91b923823bc477a9165237e162c0798d6314fe47142e18181106e462c3f580510b621f2c3ee83d309c6180a071c03f2372016c21291c080f704f4025800500f63f4402a85d5027501ee02d807b02d9038641c9068808b01143ea40c380b6470401f91b9081a012c0008b0320d2030c8de80e121f605447e8811d0cc61c5426287c523862efc8b281db08a5038602d84cb2381030e000804b160641a402d91c101fe016c8e0803f2372012c0a88fd1098a470c08581de807f46fc01f91bb00b6470402580010826030c3f59377160641a433184c31fa1030e01f91bb00b605bc8e0403f80b647041dc803f1fa210d40a8819321f500fe8df815520d200fc05ec05b238210b4331871d0ee61c6c3a580e3009600142b6848108c211748e191bd1d3202f489d403f80960004123810f22760ee406184351fa246fc07b803e8187043487d805b0326470202dc1230186016c45991b880b746fc061812302be3f4402d845d01c10556000804b1605048e0af8fd12376)) (q (ReplayFast.packedGroup 6 0x3e340578f4b133203bc15f92de808b01142c440b18b36188c04c8755013a192c1cc8089100e2a72056c05f0c46170410e859b04f2192a055c0451eb5017e0228f5b013e140c2cd8065002a017c2ce809909ee3e4c01087550b3e027431180b1015a064405540ad802a166c2cf8623015902c604f85030b36019400a805f0b3a026427b8f930b3e027431180b1015b05949c280ac8163019400a805f0b3a026404f84f71f2600842cd8623077a140c04e80450d22056c2c4864b069219dc19a833f1562033c0ea88f2815b10fc0678ab081572c841a0843f0ca10286aa985ba813f01142c5409d813201143118691013a16eca3986770cfe19c402c878118bd027604c86230c0a192a04ccda9008b2a04311809f008a026454094930a96188c34880c701b6075c0ee81db0456001c1f68e9d05b2190c644941f24ee32cc57c80a10dd2270c3578583013a0fbc255833a814300541a486ff1e8e195204ec513092d011604c8a812926188c04f80db03ba001c022857f285101163118691283e49dc30786ab297e2484022821d070213d418e8c5e8133188c04c809c8137005464e8b891a722c9434b8c50813350a413080151502026c2a58623266629f40eb857f0882507c93b83cb0baa02842898639297e354c655839f06821a54a98933d171202645448c5b08b22f1a04ccd7301321ddc433954f0ded028699981d70afe524c540826114fa001c22085d50c46192ca0f927703b61a44055858311f2375496385c7199e0282055d41f0c461a441cd899502c9027e1308a40813b15ac325409b8c5250a204ccd7515ba2d0c76881752a3d020600a89d280f3126c32a407195da2ce41098bac80d700cc765405b99a236140f18adc80a71a842a8848d09be1b14345888113060bdc3a1838b0e26070c07987b708c60b0c4b684d480a3036c06580d11481012e06d80cb01ba034417e40478bbe485420e8ff0808b166c2dc8dd11429010e03283e709f2251a020ce8525622854032886080571a341664017997e360459a8c6d0d2e2e9a009cd350dfe2362005c0cd03ae047c01d400581920b2c4ea4001a2ca034c8348001000a01ac1034005801646fc2ba80f3002646f423381c50122096c0699069002e46e4000800b237e15d40798013237a119c0e2804321f601140028dc1238a0adc15e91b5235a27740ca8dbc800b46fc8dd80050572104c0154005a6ee46fc0798005219e01049e08fd0808b002c8df857501e6004c8de87eb24a5010e00290cf0202005c8dc800b237e15d40798013237a119c0e284850fd61fb4997874b028a132426881ef061247048dd838f06ce37441d391b6802f00040699069001646fc2ba8013237a01441034001801646fc2ba80f3002646f42338005219e102402191bb000246e402783ab00a212047e887eb086e1f2c06b91c08003010c8dd840901a641a400591bf0aea071400290cf000210d47e88047002d010e00580452372010c26291c0808b004c8de800b237e15d402880411fa1010e20480d320d2002c8df857501e60714000843903621d8c02381e880830274005402b82b2470200bc0410faa4de48ff400b802646f4005845d237d002e00b91c3005601148e28043236e070c00b91c12386004c8de8091000a433c000800b1fa2010407587d500f21c6c5a9874b1516016c2bc91be801701148e28043236e005c8e180050002012c005805316a62a2c0ed81688017005c8e091c3000a433c036800b00e243ec8dd80ab2372128c0404053a38601148e2847b008646dc0e180172382004c8de8091000a433c00093bf0e0e034c834809300a602640ca8197015a44ec13881d701be0b2c12f91b48133070c00991bd01221f6c3af8581237d011602280d320d101e60358078808b005c8e18045005700ac8df4045808646dc16181c3002646f40488005219e01147e8806b008203ac03cd2df0fa9011602291b9008646dc16180172382470c05591bb00e246fc0e18013237a024400080f30af22164023c1951b99011602191b70586070c00b91c1002646f40488005219e128c0228fd1008e01b400590fb148a41a403c8081802646f41d58005219e013c1e787c70f9a1f1435b844d025614240ca8197270a44ea023c013237a024400b91c1008646dc0e182c3008a3f4400290cf008e01e483480e513424d7203cc4090ef9011e00b91c1008646dc023804b81e646fa023c013237a02440e182c30756001486784a3009e4d143e583ce808b01ac21380eb25be0112021c0172382001486791bf0af2010c1738fd08087005c8e091bf0002470c0699069012629f48e2802b01e615e402191bb002646f41d88ee5268203f2021c001012629f48e281dd002646f423b804b01be2a5c15782c9235a46d407a87ef027e1d948dc8637077210d4560402ba382102420f8413237226448dd4017a386005c015804301a6011c15c404b8026000453981dd152e2332023c77d20d1010e00290cf2386011c7e8804101d6020438a80c126424ddc0218013237a005c8dd846500e20244069906900be01e487d8101038205143ed804b03ae077489d91b706de0d3a03cd1c30086034c834805f0126005c8dd8013237a11941d88005219e011c7e8804101d6020438a930507f21a949bb807109ba02440008ef11dde3bcc77a81db009606fc13481c32276) (q (ReplayFast.packedGroup 6 0x23c045860903a640c483d926d09a2344a09fc109271a04fc71b811f02760424003808d01164134827813d208104fe0849388827b1bb4508854d13fd04ee0848560826f022c047834520e1042e085890482574c544a1400786ba189403480071c0e288c0468091025625c44ff89ef1bb620343d78131a62a2412095c35d0c4a01a40038e07144604ac4dc808d0122146440687af026224e498a88de826302340488519101a1ebc0478e61128504ae0468091011e261c4f88c491a124a2c73041298f5e16ba003c1ad000e3a2a091d06f2136174c846411fa7124e5c1c340079c0e5514366811d0e5e09bc00380dd26c9047670392e10122023c72d8f190ed633ac7904115915a04363519502816b24e4484948712e102be05780b501d7140ca2040b5815e03ac5188e71105e1ebc05a896a81d7002450d40b5a62a23fa057c0af016a03ac4e8410b9caa4c52075c9b9288213f4282834702160d1ca20850509fa03ac40687af262a0432085c0eb10121f94471810b11d9043607588090fca252449f810b8a9a112c49089c481d7024491b40b5815e02340488a0d13e251042488b8109fa054c28d880d0f5e4c5462440af93a2042c04680910116023c05a8b81142231245038893262a1eac3d687b30eb6186473881a5138a280c68486bf068602ba05ac091011e02d444288db12e2259429c868d0e6a256c1a189090d460d1ca4780af249e27142a885d9116102d6366810d022a0474297853901d602d443f411d8122023c08e93ab170d0476046808f1c2104560869441011a022c08e8905114a4c543d6875b09fa045208ec11d06860234048808f1c222e1c46b8371291e184405789c4823b14e44454115834a27ba086c9d708da186c08a861f021a2e1a08ac61b1152043698a87a7282d042e347835b0efe0e72084c5410d9a3a2a083cdeb10fd038e0718b80820b0da42be41038dc60d44371816b0679034e0698b8081ff15cc2c240fd842e084c58f40f788064b2487240f5a4d24b2412240ef82920b12075c359145503a61ad896681cb002411040e3a7623122070d2dd1fd1035e36a83e10f36197a069c6fb189103463468705014a1b5416c820f0f5e559415240cf8b4635aa064c533165d030e3658776805f1abc01740c18a76116205ec53904fa09fc0d340b18d4212341b288570e2604dc43385ab258100661c286cd003213ba057c623015d02ae67a8d0518822a8c64681e306c5027e23686270156027c057d277283e28541dc82d4815731245c0929f0ce21a5435594d30412083c69180ab017a2f42055c6fb0f224a8448c409f815611b45c0809f0692189c1ed80af0162302c65d80c109fa1f4410783851afe0dcc0fd40c198161aa42368cbb18921b2c5c0868d1a1212343bb8867285218a49c88d7e816311b45c0809f069202ac62485f9016102f66068c11016718ac1da40b18d961a345ef8cf10d4e24643cf92b501621dda057cc49015611b45c0809f06921a340578bdf19e233cc35389190b2e1e7c95a896901631bec246820f0fa23422057c62708da2e0404f80af015605ec023816311060dda057c84903ba0e0c32240ad931e50a2055c46d0411027e390823d0c4e000400a809f0d821aec33894d30b72083c05583850412000446c8c0b1afe32ec12588ae815710cc2e4409f9afa303a04ec4b307c502663118131027101e610c85930c3e0bcc12e86fb1bf60c6c3cb8791009e06cc3d9936b13920a1c309861712ae039c0cd82c308d207249a740658c1e017e3119277142a10cc1dc82d5256100de11786d48013002429e8c790012188c030805f0a7a01e4032803718510196004853d0c46018402f85250aba3224a0f927700ca17541f2405f8c464e2c02f40798d22188c0048241046a0d6c03c8099064a122a04cc09d013201e400486910c4609041ad82350d9a190c74e84ab1dd2539204ec623001214f463c80608133002429e8623205e31ec63c83bc80f3002429e86230b1216342ae864b191201e4a0f927718f61fd470d8673226901e600486230a7a16242ae83570b1a1a44120835b070a005432193570c96322450c927704ce386c89a86ab06921bfc2784061892a0ef202fc0090a7a51f42c4405d824a0c0a004c0150d22002433786230ce216ec04f84f7013216e4a3780a1043e0fb428183cb041e13745c48ab10f163442022c6230ce2522a004c0990c46027c27b80090b720284a37805f013e13dc04c8623001216e4937804501420f942dd850302720ee404e8161041e064432582d913da0054330817f00f10116004809f0a06026409c86230b7213dc05083e5077216ec107809d095a00543304009813e13dc04c86230cee167c0048a35008a15141ec821e808b166c2cf8623087e026404f8009013a0174022938502ca017c33f8503069206f4a9f405f89ee188caa48a3480bb002400a809f024213dc3118099146a083c28184dd2a6252f402e932d1a21017604f85031711011604f84f70c46026400486770d2219fc62f859b0eaa167c2ce858f077a140c04e8027007632a400a946307d201740228b7880bb01146738ced154609645f0404588a20aac5584009815a027404f859f0042017c31185c1043a01842cd843f00ba02ac0c883c927ae0de404c875501620114373839f011232240ad845b122a071c54e80090bb6) (ReplayFast.packedGroup 6 0x17e466540918252255a047d469024a4e0a016cd27156234440168c50803b049400e8306811b1a8c98f408b80120f7203cc00300f1004609085fc801f005466f4003802a003c0018011115202d40018011011623046f587590fee274404688ad0de64d2c45e408d8006004405a808b118237ac3ac927d13a24f9ca3481cd041e22f43e888c48117004400189d100122314281860f0be62712008c0b5011a022c04782dd002202bc14486d303461d6c3e08d8e8023004410980b503c62e040088213042a002447a401185ba02e405a808d0116023c14287850eb637ac04881a50022247c2ea8916815f06cc3df8d8e81230b74045808f050a06cc3df80b911ae0994482401185e2022c04782dd04260e82001c0b700060234048808b002227fc45280af13de376c406875d017502be05780110baa2842057c0b5015e02dc04680910116041c4ff899b03c612442694107811a02440078deb0eae4a2428c89b9016f02dc0088970816f004400180b7114902e69f789d0816f00444e880b7017228447508121021502e6008808d011627bc05c87ad0eb602ee0d289048173004409840b7802202dc6f5875726d604c205bc0af133502d6001888a802302bc046808f002202d44b289931cc21ea43d6927d0eb637ac5038009142e3e3c5c340b5815e02d405b808d011e236c73088de816f04ac05ac01113a2024404787ab0f5a1ecc3ad8e710c32271405b80b512b6183c9f7805e816f000c05788df020e23d40048b80816b274435580af011a022c0d280b51316277c6f58877140502d6046808f0c4e4ac41078dfa8023000c0468091011e221444d80110c4a1eac3d98e710c3222544e292b1041e37ec43f4011800602bc046808f110a3984444400f815e25f2003c18f03f9000e4e880af03760424001800f000e00441a2808d0122022c0478f3d20fe452c8eb81ad272a47d41b2811e8023000c356800f000e024404788b100220d7c1a291d70d7a45c419b839104163c448f24011811a0244008834522950046048808f00221e4c9ca82dd23a50046048834523e9000e4a1800f00220e14300808d0122022c001893706c20d4c8a790870f5606ac0d687b31d2228847388a388007001c0078011070a1804347808d0122022c0478e6106ca1ebc8a791db210e3d3443681ab035a06a486b91750006486c94c851f0d2a33fa001c08d011e39843d7886d0006215c48f4003811a023c73087af0f521e841b281950d460be405b8003016a054c2b784a1062d02d636586d50c362172008c08d1272266c4c3890f10061ebc4368bd8801f0234007854b017202ec0088939121e200c6028bd6802302ec05c800f0a960234047801111b6043446b4011800e003c2a580b9017604541c280111d7a02d4046808b011e540c1b28dfb0d3e1a8c820820f0432271414a92b112450456046808f022a22c205dc00f0a96001c08480bb0245042600388b5127202340478136817702e4046808f0176312473087a703e502ee05c800700221af40078ebd1c0e11cc05d87bb0212519a05dc6ad0d1e0234048808f0f4e3c947308519129e147467f40b9800e004435e800f08e6266c4688971017602e4084c35f11d2225a05cc08d011e02e41aa40bb92e223444cd808d126e0d841a980b98f4e1eeca334011800e0474003808d011e004445a8137127100460078ebd011a023c05c8011070a24241b491428023023404780108173152c046808f0171003e0478109001e02ec045907b035a3c84003811f011e0424007813b127204f41c2890906d2477209ec34523b104ee003800f011e048c04686a12a0604dea8f88de8247023404788b51162234405cc6a12a05003e00380b90246003c2a888c0801f001c05c8123001e1544624400f8172003c4e2808d0116023c1aa87ab03661ecc09b8a070c3e39c414593e3140504de00380b90aa2048e0468091011e28444cd88d112e21b2c1aa87ab0f5e1e9c3d987bb1472187c30b83950c9e15bc36a40b9800e02e408e411f8356047a05cc5510dda02e208ec8d112e20234047951f1209003e2e181090176001c045808f096a003c05c8551023a344c26283f320f214144d9411d835606b408e811f811a023c4688971120a37ec10c94591441003e08480bb0b8612d408f811d001d047e045808f1a26174c833811f125241ca08fc1370279042605d80070d1e022c9cd86bd16ee4e54135811f01b2061c2918cff0d5a1aac0a784b5138a0424091813b027a41ac2e99084827b1bb44cd897106c224da09dd08f09a240da084c007023e15049cd82950356217205dc007017609ac13680dd11cd02ee046808f228e0424047808d000e022c05d8987142231244608a071cc2187c3d581b3285216cc14540bb811a023c05d9144821302340479147000e18a4046808f228a02e405dc575224902e60468091011e261c5088c491182281c730861f1efe1852008c3452281003e34781ab035a1dfc3744007828a001c09f8185011602440479077001e421ca8c8ade801f024409f808b000e003c84a8109027604f4849400f800e022c048813f030a0f14843810903a640cc09d909309a213248449091001e1414789400f81160244008800f017202ec2e185e120da0c3c6318232828b0424003813f030a0244045808f20ee037406d894c827f04ec0848007027e)))) (q (q (ReplayFast.packedGroup 6 0x642cd859d0b6a004c0569372802700640098e9d0b6a189ca14859b08da15fc64393ef0169004e00c86770ce2004c74e82971d224a1c00484fd0a91004e00c86770c4e166c2c7867d003611b4348823500523a44483864b005a083c2da800b002650a40558629012a05c46d6802703122a1c2448479067e4dcc08f80890bae2f6c06a83fb011a02ba016c7210c4e170431081028053006433e86e70096149400c859b0c4e50a49ab84750c7d006631385bb195a4fbc00c8009005a054c014846d0c4e16ec2e283cb041e006c390802f253e0f5c1c286ab087e50a4314898f001600ec21c857d0a160db426f81730f16194a01dd29f08861ae4000824d126100be0308a0124de0104a148e9d027614b42bf818a803300b401480090a92189c236802927de00bc00c885c805f4a7c0a8855a805b189c016855b133900b62e284e700f6189c483872108da002425984b90c1e4a1c07b843f0ac21ab41c292690f120a3c20b402980121714014815327de189c034846d0b760f2c00d8561070a00bc016803b285218a474e829929e615f40b8836d09be05cca488d1e807717141eb860f0c4e0284390925d191100b6307802c805f4fbc282805f005b01ec23683850c4e192c09b8135008d00a62579198804f16743908627043600ec31085c0803700249f7809e8027314c0048c4908da309453d81e308da30940048c4928523a7431482d9072e1ee491f8bc2800f00542368009193a314469e8b8906ca004c0038d350036083c014812b0289006e1b282f30166349c56c87948027002401640078026002c39080090c4e1a442cd9277283e006c35780a10796083c0038a4d0bce0e04219863b14164f2401380c900a21a0441280950a59009e01382ee800f189c390800b002600f4357859b046e507c93b869100ee0c74190802f0812290c505805b00ce24bc003406791c21a0c1c6891b028e02a202dc46d0026006c004800b283e083c93b83cb0c4e166c05086af0e421a44138805105a6032464e92a709b23744324850d05b202fc218813f1af23572017c03d064e0c74a0f80770b36083c93b83cb01421abc00d80090d2204e402882d30aca00bc283811902cd01460fa8067137e044201ec59b01421abc00d941f24ee002405c8381027201dc39e80b90d5e166c3488027005e141c2728119007a07d419540138e42189c00982670e121922009c05b043a11b41a4801500161c8400486270d220e1437f91fb05a6009c00381e7002649dc028821b018e290c32b852d03121262063c59b08da0d24063812309e1031e1a4800105d2092c8f1405198424e2c1eb8c690a5a141c6d6816880270e1437f8f3300261ac44c6805081570cc49c5852c80b711b41a480150e42507c492823d0b3a01460008d35070a1bfc009898f0b9647f2005c72100a2036c066804b0156002431385610d9a016ca2c800b043a3224348859b0d5607d202dc0150012158402880cd000e11b439080d903ba031c055854b0c4e1a4408a859b24ee507c05081f5041e1a5435786ff069208e48b7805b09e24a64289843910ce268c95a80d2822b014431380db19110146004862700a215a2005c1db018e1c8431389250b820cf42ce86211b9a06bc005404b8c4e0454004846d283e322406d804b08f904563138cac8157189c33f85bb065202aa088c90113d61e2c45040ab80122b44004856102f6189c33f85bb041e02842e286750cf611b408a81111106045c100832f13222b147548a4d1842001c25680aa822f00240b68165096e04640348506822319fc3138c5d0222045c19141158cea11b408a929f104a0d2208ac67f0b8a19d4441814b068a4a1c27e81148297189c33f80a108da00240038349063e2b14610814a82a300242738548829f075c520414b8a0e3292055c4e502a613cc05585ed108e21144268a9d256a48fc3e7866d269a2f0c0f1837c82932aac2a88ab281671a7c0594145991a33d45518d0503c620ea09fc009002a51da064c01b08da00240648d1f1aba31f456e8bb500b60682064c00908da18a4107813f01922a645618a8915920d9437d854f29ba1e42064c46d001203246a28c651aca1f8465a40c9841e11b40648c910cba316a064c00908da18a41078125060e1e443cc923f0f6a03241e5927705a61bd209fcb81172a2d645d08a5f0a2e2db209ec36905e21f0c3cd871107264f9c12192708277012c1bf41378c46047c02385f90f1102d6311811f008e02d40448788808f02d43118955001204dc2a08561082e011c147413786f6188c1ec827882630bc44a2412b802a17e469a40cf8e96033a06ac98514ce2a84529822d0d4a0bc49f387970f221e0c95080d482532e046c08b3506223122091c513110616f207ccaf901f2365c2e0411f8c0a22342e0411d8da60e5c1c9828d03863ef208cc69109050456937946f05fd014e76181fb099a1302001c00300a5044e0018858821b000c85e410b80063c8a084c0030df1041e0018718819f000c53c40bb9a722c9412e8c508173166c92a83d7004e0f7c56286af0d22166c05c80cf283e0fbc39e8ee90b6e044c08c94e9266d02e61fe80270d5e1a442cd8433283e0fbc39e83d707be2b1477480b91396072c0fb833705ae4fd40ec80df143a546205cc119029502de1099556816b101478983db01ba032ca1040af991e) (q (ReplayFast.packedGroup 6 0x542764113802a51fa088c0151aa5043600a8cb68207005437f40fb802a517207bc015285503c600a8a3e81df00545f840df802a2c9206cc0151711035600a8c9c819b00544e640c9802a2ac2063c0151591031600a8a4a817f00545ac40bd802a2e5205cc015165502d600a8b348167005458640af802a2d0a056c0151a7902ae00a8c7c815300546c240a1802a357204fc01518a1026600a8b04812f005462d4095802a2ed2049c0151511023e00a8adc811b00545754089802a297a03dc015157101e600a83dc80ef005469c4075a31e0072035c4950039007e07882b7003d01a682a809880cf091400740659b1a2ce46398cc70d2e2eb2030c0c50039017e18483b704c501764d78a6080b73c7c917405389fe5102028c0510282069a028c6d305024e043ac875b24fa1f0418380bd072d001600283ec809700143744047976a0bcc63e4045a2c644842889160805301e425240279b0609cca77401f88de044a00ec01d004e324a00ec029003a06ec00f40338492003a00fc04502a600a400f800f1a2a341c0098d17079a347c1a384eb0065011601492bd003900ce4908d18803f007c014948f008a00cc0138b63004e2f3c68f86c500520074282929f0c1e19cc658919903a21302022c60d005100ce0138029291e32ba013cb7f004e347c019804500961274023404b808a00cc0138d1f003a06542d28031252e22bca5281fb01e215bc0e2846f056e01b40894045809614bc022404b9a3e00cc0238733004d011e362868d007501160148d1f00660da4184838f003a0d743128e8b0ab60e1494f80ef06f500ce01493ef17cd00c617883690f2900be1b280d0804f345c00fc0130051007668f801d001200540198d6d0506007c281860f1ad21a9c1168b9b05e21a3455e8031004e00bc1b481ed0a8625fc0cf8bc880672dfc00a80331586085c013801d0bfe003c68f86c51b2a1f646a240338d1200c4013801d0506140c3078d1f0d8a17cc6018abf071200ea017cb9b157a30046a08d69024a08b40f64027802a009c0178cb50066009c00e8015196a140c30785f3196100be0148013003a140c0178b9b0c1e17cc5ce402f803a140c017860f1a3100be68f801d05061b3c0238045157a00bc53640478d9e2ef40178c60808b00741418be70d3e0d94179889f045a07b40cb897e80830f340074033802632ba00ec01d00662d1c68f8031170221f452b40338052004c00e8b9b1a3e29645c086ad0de6529c94f8b8d173a1684007401d805200740098d16803b00a49f780291a3e1b14346803100821e443cd92b5247e4a843dd801d0daa08a40a982f11d0649c425084fd029208b4019860f1ac1007602092b50f761e44950923f1a3e1b14018861d17ce0bc41b48e83272239649388395072611bc0e782c101e200740178636808307345f340339a3e1b1434687f11e2e2fd427e860f0be6300a018cc93004f009c014c0151a39009e1a180151a3a5104281948f001e009c00985ff1735009e0098027005200c46008941157900c6a2180131a8100a6a218347291e003c01489210be2350a014c0271a3e510c0a98347291e003ca2084dd079a00a410b878a805313ac4908abe804f510c0a9948f001e2e0455d8bff011e342200fc013180100763ba8765020e04340378312800b372c0028075063100163488271044200741388005001e1a443478015006637f476e877d298d0076138801d000a1a4433486650d1e04cc78886bd1155007600286910d260f8c00e80050d221a3c34980150671007676982771e2900160028093003e025c0188f851a0206e41a0801f012e00c40498f85002a0112002c409000a005400e80fb08860bac020830900ea1a443478221006601146dd8e9b02c2056c013401d8096005416c86df0d221a3c03a8c7900522cfc0198047003a04a2025c015000a1a3c6d38075259e2c3ca01940b124e34d2002c0150dbe1a44347800500ea31e459f8029008e014400ec69100ea1a3c019804b003901463478d2680971a4c0a9868f0d2201d459f86850dba006a00ec68f0d262ed46ae801d1b09011e34981530d1e1a1436e8ac900362b72014c6910d1e01d401982210dbe31e417582e50dba09ac76283b3176201141cc834100523b3c71488e5029e3b6c7718e531da20cb4036865900f2548a014c1211b3a1a4c0a9868f0d222cfc2fe4005800a03ec348868f00ea17d411080331c023b041268dba800b00a46d386690cca037c00286dd19110116348868f044201aa020c0750d1e0d2434882211d9600f600a8032805311e42fa40279ca6050c714400f8052003ca648026805b35e49e283b4804f003c0138345001e24840144027801e00a4a028c7f19c200a40078985005a00f40138b810d1a00ec3438152807b2f7c013c02d001e004c66c86890052183c01384fd02a6006a016c02d147500ee09e86d4805300a466d402f842e014a016c013001d00a600785f300263362013cb710dca1b8c36b800f004e33840168c7f00522c4410c8cdd252a30d2016c02d19b61b9437186d7001e17cc013402da80a003a014c6e5001e1b5c3718a2a804f516466c40198a760172009c0192886004ca478347008a1aea00dc6c5292900669f7862300ca3a7413c80138032009c00586271d3a047c00987210b3610fc129801a804f0064338929e8027) (ReplayFast.packedGroup 6 0x155c0304011800e002406c8015000a02cc04c80af00220a6c05a401185e6215c43392b50265002600380d50192036404f80ad000a08bc1b2886d0d42215c94c811b0a961e02003c0070012003600a80050fb20592003c007001a006c0418148801b11b4003803d002a01dc2c98113032a462400d801901b202b4066811b013e02ec0a480290d42546c1798311016e041404881730c6218bc3cb87910e06039c1ba87b3092600346644007800e00142369223064a04e404181130022006e23680fa803311b406f4017828a052a003c0070279004600d80d8800f046400286230542059a002c019002e044c0028153002211b400383410037037c01580ee8023004401080d90036083c03c40118042036400d820f000a11b4003835b044237543118113073e0e9407c80111a91008600d800508da03940a9401b8036006604a8017170202f40a98007003202fa00dc0170042084c002846d016a02bc01e862302a64cf4003801a8043009c766801702a6001c01085fc804f005c0a9933d000a001c1ad80a50156169c624402182a6001c0528114802f00fc06c8077001206040028021060e1e4400a8593015a005c179809e80331a2c01640178d8a1a2c24686a10e05001606c80d5000a00bc00c8017267a001c0a986cb10aa4dac20387bb05e6029401b80a1004e02e201bc153000e029499e86cb0e861ed442a936b080e1eec17990f709be047c01380a8805f03540028153267a001c089802f012d006606a800502a64cf4003803f0032044c017c73f10ce02ac0448c488033001c06a800502a6044c31282f300320d7401780f102560344107835f02060604390813929a6507c255814d036e3172017c36500e5006601f807501a9001601f80d9002e4cf400380190f36027c00480150d961b5404185330222001406f85fb00ed006600480151f1e03540048015002e001c0558019006e026410c802f0602208c74f403780121b1400a800500ee04442c98533042e0f82017c7870f8600240ca86c5002a15b410c93db01ae049c16e811c8033005c00380190125005e06a803f002e0362016c4d70005005e0168007002e18941ae803702a6044c056802f013d00de00480150c0e010200bc02d267a001c01b8017002a0104303800702a604ea00bc009002d00de08985370e7e219c1e58037114e02240234037841e51cc01e402d87964cf40038083005a00fc03d80370102022c0288053042617f2029c6c50cb6023c26f830480a3020c99e800700a61b1439f886700a1022e05780ed018a3162028c08300a2023c044d43d0005020604a8089011a1b144f481e302dd01ee01680d9001200f404180798252001c08985fc806f2e0405486c5018e02d40038a3d1b2a00541079472805b020c99e800701b2044c01680a1012e00dc03d402d82264cf406c8083000e00b439887f700ea045473f4075800e020c06c8c31022603643128083000e01d2016c113267a03643128083000e00b4053807580a604941b2810d01a100b60898083000e04546248731001249f400a8217060d002e1168314800f03ec01680790102002c003807503f900b6236809f015a00fc016808b023500b606c854f0da61b44179802d002a02c406a402d805a0d9406a402d891e1b440618119283e49dc003820f079600b44058be302e204842354051824a0142082d51b04260d2a00ec06b028a13ec0bf84bb07aa041400e414b903a052a0aac16902da3fa200ec14b28fa0072094c129007d014e02980a0821f0bc4351897e820b043c40e84551d4d017602e8155042e29c45638105152905565c08a51020a293a0a7c155102504560498125012d00b60a780d5015a036408a86e3013e0d940a38547007e123c2a2811b0da2030c08c92b1041e1a84016414f8a5e051c3648547267a1b543e1885526d6036404f80d5015a14bc05282f30dce1b8ca778d83005e09cc06f4115802a0454297814981b2027c0c080a4826703640998300814f020c6184053812a04940474021814e014c2ea803f014e0084029812501b1008601080a700a60322084c1090e3d029e075800902ca0052010c35b02422cec7ad8021074a08147ee8149014e29f4946414986b6048459d846d1eb600841d2820526c20d0496a40218a8a0d6c0da81d71fba29dc0a482eb08da2cec9b08021029d035e34480d68303005410b80d882ff01ac0a284bc82fb059c0b28c1282e714c408d416f8f76363a007c40b001d05b620a800e80fb01f4007407f80fe003a0b5c42f001d05a620e800e82cf17e400741658bfe003a0b0c421001d056e214800e82ab0fcc00741518a12115a0a7c509070d0076293801c829714ac00e41498aba00720a3c5410039051629f801c822f14f400e41118d9a007207bc6a7251d02c626f80b0800714dc00140838222045c04180f6818b03140f180b2828703640098b82828303540098c96827f10ec1bb800e827b04642f9801482772e0462485b30149001e009800681eb03d4007413797022574624413381b2086406f412b914e0252094c1250191048e06c80ad08da0d7406a85470236027c1b284e110ad01a6003835d00d1030e34f8c3b0186219a028c1e300a1005600a8d2e808f0054023411f802a103a045c015011502ee00a80ba802f005400b40ed802a03b208cc0151a69045e00a8410822b))) (q (ReplayFast.packedGroup 6 0x44014800b17d500462f98d3080170bc41b4800a8013050c01685f3170900160888004800300ac00080110ada00240f5806b00de0072004c0010022012c02f805b0af90006023800900c619cc02e80010979004602f85d517021754624804b0942538400b804700620044012817502ee05e46948557002a48848bd921f10ce4ad406980e3009a1a642c04025a2a2454ca258557098e13243d492851821004600485d502e20094090801080631754030817f02e20484012c57d026d004e01c805d00d2059401c8037004e011c0a982a909ba00c4314803b008a009402c80570c6218bc03980491d72004c2589275038203cc06792e6807700ec5c08551290e5064574403b8d8a00ec30d8642807300e40148d2a807300a4028803100522e1401ac2f1039a085c2ac4031805200c46098003982a00dc6048027008e2fe41128002806300a45f6802d80ba01a40b24029805600a431580070be63052014c0290c562e1a014c5f30c5600a41b4813105e218ac31986350c5208b401483691d86537c087879f0f42071495a87a70f7a4f9c1c9821105b20b7c0038de5118626ac4ab8afe8053001c02c4025800e0152008c03d0979000600880008043058c000400f80a62954178800f006252949f381fb252e22bc0f081e50ade154c3c8806d056e041c41592a10eea4f44a6f8636803f295410b8aac801f00c4a5281fb252e22bc0e2806d003d00360208d30800300ac0004005828e01da000c029004200b40008007001e15540108007000a0032007c001000e244411f823d01ba00e442f803480030084023802d000e0f8c0008065010e0094201804b001d019600080cb25aa1014007c05f23e2003c8f9405f80be01e45f9401b8036050202fc01b00bd010e00d8064800b010c002407980360eda03bce8b000901d6a62800480e7006c3a04071803604d2037d199000901a694f800480cf13fc0024063a50e001202ec6ab0009016e27c800480b3006c66240578036324202ac01b1311014e00d8a8e80a3006c64c404f8036325a025c01b0709012600d8cb8808b006c5b3403390f60012016c5050009008e0168ab68027006c6638903197100060029409000a4fbc00d8045000201bc011801301ba032c2898fe90066480c30584792416484416083a723ee0124a18807f00fa479c6ec892d05da1c7c05190808067008c00980cb0a260552009c00500260014022800100de008c01084fd1d121554110920124c609c49018033075205640af877d00ae442c86a908122e6088c080804f1b7207c40844049838645ca022c0050046248400293ef25ed008e0028013000a006c8d0802300923fa401085030b660384127800123ce0b1c176817b008a01c2024c005004213f40ac815f0efa442c86a9173020220b49009081148a03f44f14023a3420084138802323ce012484082a3049e3fa40ac815f221643548b98dbf0612133c121800080931df41278fe8804700140108f41004642043be829f053a038400082c70096248411d809d00720032011c00504e24684010804912420ba4171805102b2057c4468087221643548b99201004600940808db90476100c38f800124060ea40854051800a008427e80e1000208ec01c830b001901162a8920e802f07ac0a2806b008a001c023817f003a12ec0978016808f13f40024045800a01ac8cc403f8a06001200bd42f002d00f69728004805b00ac016803d1a12006c648887d03c60d8c5dd403d800a006c648802d1a12078c0158bfd172e0bc40098d0b042e0db43ca402d803600ac0168b9706da00145fe803d01ee53246ac403d800a1e7c95a81cd0026342a016c02d16f900dea648004805b00b400d800519223b0c2ab81170a96140c2c3402d97ca00ae9f78004803700141a3800500260014075948f005200b4015801b006e0d0c0b3817d159a35444a08d76806f0014a478164806b1004019402f8a9a155c694402d800a0d0c074924f002624845198221122200141ad80e9068600b4a20877d02be080c2af402da91e0012015c005291e0014009801b16fa00141a38921005a006c0758b8102a6510426e8165005500b600d84a9170500ae5d48bad0d4215440a740299242001200dd4430009006600c816b02c23fea00cd00902b648a2006c4030065002600281450a8607ac94386ad0d5619cc36094410026006c004815709d20e140154009805200149438673001a002400d80130d82151c42f8223003100a60148004801b00143719441001a00b40429357119100b6002800d00534a1c35586e30c86110c23c89f8801b001494386ab0dc60f6c00686e3112204fa013c60f000900663718009003227b432540198dce1b8c156801b003222340064019800a1b9c37186f30012006c30783511e7205142a181eb002612e4a2083d5004e036c1d3864302a2263c2218157005a1c3c01480190afa01740968134805b00d44514027800a183c013402b805215f43a085f3026900a6002944104120d32013c6e31911008636080048037001425f86c1250e1aac253801182ba03d2004c9e5002212fc02a80088033011407f805b2352144489b401180b2003600292870d5603d2004c06300cd001e0098005800e00240348004800f001c04d4009801a002400881230009004604f80ad01b20044003864d01a9005635092990a96) (q (ReplayFast.packedGroup 3 0x2c0038011000200240158003006a01a402e8bec800700ac00780070005003e00380110aa23b0c004400d800e35dc01a8c0a800b001c0084001800e0594000802b0086002400182f10022004c00a4001801e009c01f800d000a003c0138001004207ac0178018801f002c69b802b00120044009800f00060bc400ad44f252e090c977400f80560024008803500162fb2000c00107c500360b2800100460044004802b001e000ca3480150f22003491f80132721000e0058c130006305a00ac009091a0302007c02b14e22b4c00f800e80230044005803300a100460b2804e8017002c2f9801a8017001c01580090be6) (ReplayFast.packedGroup 1 0x280010066002c0038001000634dc350806700ea004c15982d900e2466a001c003001234dc015800c80070004019800b1a6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39277 : (runProg 6 (evenMask 217) (s39277,get4 s39277 0) p39277).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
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
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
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
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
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
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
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
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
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
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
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
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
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
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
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
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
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
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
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
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h43 h52 h64 h76 h80 h84 h90 h93 h102 h104 h107 h116 h117 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s39277 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,Z6866,(R u1 Z3 1)⟩,⟨(R u65 Z845 65),(R Z4648 u127 127),(R (R Z7743 u28 28) u104 104),(R u65 Z845 65)⟩,⟨Z1814,Z5482,Z1814,Z1814⟩,⟨(R u52 (R u20 Z2686 20) 52),Z6052,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨(R Z163 u12 12),(R Z4060 u90 90),(R (R Z6996 u28 28) u104 104),(R Z163 u12 12)⟩,⟨Z1092,(R Z4972 u93 93),Z1092,Z1092⟩,⟨(R Z2052 u38 38),Z5588,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2963 121),Z6245,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4308 u90 90),Z7224,(R u1 Z389 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5230 u93 93),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u76 Z2286 76),(R Z5701 u127 127),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3321,Z6434,Z3321,Z3321⟩⟩,⟨⟨Z625,Z4430,(R Z7475 u80 80),Z625⟩,⟨Z1585,(R (R (R Z5366 u38 38) u90 90) u102 102),Z1585,Z1585⟩,⟨(R Z2480 u64 64),(R Z5848 u117 117),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3528,(R Z6688 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3780,Z6893,(R u65 Z21 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4691 u127 127),Z7791,(R (R Z912 u84 84) u90 90)⟩,⟨(R u52 Z1830 52),(R Z5508 u127 127),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u62 Z2790 62),Z6102,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z269 u38 38),Z4116,(R Z7048 u104 104),(R Z269 u38 38)⟩,⟨Z1121,Z4997,Z1121,Z1121⟩,⟨Z2136,Z5609,Z2136,Z2136⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z6304 u80 80),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z440,Z4344,(R Z7293 u80 80),Z440⟩,⟨Z1372,(R (R Z5263 u38 38) u102 102),Z1372,Z1372⟩,⟨Z2336,(R (R Z5732 u38 38) u102 102),Z2336,Z2336⟩,⟨Z3373,Z6484,Z3373,Z3373⟩⟩,⟨⟨(R Z675 u30 30),Z4474,(R (R Z7526 u28 28) u104 104),(R Z675 u30 30)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5395 u90 90),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u121 Z2547 121),Z5930,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3575,Z6748,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3840,Z6923,(R u1 Z37 1)⟩,⟨Z969,(R Z4921 u90 90),Z969,Z969⟩,⟨(R Z1868 u116 116),(R Z5530 u93 93),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u120 Z2908 120),Z6148,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4227,(R Z7074 u80 80),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R Z5032 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2187,(R Z5637 u127 127),Z2187,Z2187⟩,⟨(R (R Z3123 u116 116) u128 128),Z6350,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u43 Z509 43),(R (R (R Z4378 u38 38) u93 93) u102 102),(R Z7333 u28 28),(R u43 Z509 43)⟩,⟨(R u76 Z1426 76),(R (R Z5309 u117 117) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2384 126),Z5762,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3424,(R (R Z6552 u28 28) u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4531 u38 38) u102 102),(R Z7593 u28 28),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),(R Z5425 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2612 u116 116),Z5978,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3618,(R Z6790 u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R (R Z6941 u80 80) u104 104),(R u65 Z69 65)⟩,⟨Z1044,(R (R Z4951 u90 90) u127 127),Z1044,Z1044⟩,⟨(R u7 Z1986 7),(R Z5560 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),(R Z6196 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,(R Z4266 u90 90),(R Z7173 u80 80),Z334⟩,⟨(R Z1206 u56 56),(R Z5196 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u43 Z2244 43),(R (R (R Z5662 u38 38) u102 102) u127 127),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z3206 126),Z6386,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4404 u93 93),(R Z7405 u80 80),(R u76 Z588 76)⟩,⟨Z1554,(R Z5342 u90 90),Z1554,Z1554⟩,⟨(R (R Z2448 u107 107) u127 127),Z5818,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3470,Z6620,Z3470,Z3470⟩⟩,⟨⟨Z768,Z4568,(R Z7678 u104 104),Z768⟩,⟨Z1758,Z5452,Z1758,Z1758⟩,⟨Z2658,Z6014,Z2658,Z2658⟩,⟨Z3666,(R Z6829 u28 28),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3737,(R Z6875 u104 104),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R Z4660 u117 117),(R Z7753 u28 28),(R u65 Z853 65)⟩,⟨Z1818,Z5488,Z1818,Z1818⟩,⟨Z2731,Z6070,Z2731,Z2731⟩⟩,⟨⟨Z194,Z4071,Z7016,Z194⟩,⟨(R Z1100 u30 30),(R Z4977 u93 93),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2056 u38 38) u56 56),Z5593,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6256 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4315 u93 93),(R Z7251 u28 28),(R u1 Z398 1)⟩,⟨Z1341,Z5239,Z1341,Z1341⟩,⟨Z2295,(R (R Z5710 u38 38) u102 102),Z2295,Z2295⟩,⟨Z3328,Z6446,Z3328,Z3328⟩⟩,⟨⟨Z638,Z4445,Z7489,Z638⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5371 u38 38) u90 90) u102 102),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z5856 u127 127),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3545,Z6713,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3801,Z6897,(R u65 Z25 65)⟩,⟨(R u20 Z919 20),Z4704,(R Z7809 u104 104),(R u20 Z919 20)⟩,⟨(R u52 Z1834 52),(R Z5513 u93 93),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2825,Z6114,Z2825,Z2825⟩⟩,⟨⟨Z287,(R Z4191 u90 90),(R Z7058 u28 28),Z287⟩,⟨Z1126,(R (R Z5004 u38 38) u102 102),Z1126,Z1126⟩,⟨Z2159,(R Z5613 u117 117),Z2159,Z2159⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z6316 u80 80),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4353 u117 117),(R Z7298 u80 80),(R Z461 u12 12)⟩,⟨Z1376,Z5270,Z1376,Z1376⟩,⟨Z2345,(R (R (R Z5737 u38 38) u102 102) u127 127),Z2345,Z2345⟩,⟨Z3380,Z6512,Z3380,Z3380⟩⟩,⟨⟨Z683,Z4490,Z7561,Z683⟩,⟨(R u1 Z1663 1),(R Z5403 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2563 52),Z5956,(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3593,Z6758,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R Z6927 u104 104),(R u1 Z41 1)⟩,⟨(R u20 Z976 20),(R Z4933 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1885,(R (R (R Z5535 u38 38) u93 93) u102 102),Z1885,Z1885⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z6160,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4234,(R Z7078 u80 80),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),Z5040,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2196 43),Z5645,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6360,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4383 u93 93),(R Z7353 u28 28),(R u76 Z522 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5321 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2396 u102 102),Z5768,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3430,Z6572,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4539 u38 38) u102 102) u117 117),Z7602,(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),Z5431,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2619 52),Z5988,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3633,Z6799,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z3883,(R Z6961 u28 28),Z88⟩,⟨(R Z1072 u117 117),(R (R Z4955 u38 38) u102 102),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1993 7),(R Z5566 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),Z6212,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4272 u38 38) u90 90) u102 102),(R Z7183 u104 104),(R u7 Z338 7)⟩,⟨(R u120 Z1224 120),(R Z5202 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u43 Z2250 43),(R Z5671 u127 127),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6400,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4414 u93 93),(R (R Z7418 u80 80) u104 104),(R (R u76 Z595 76) u80 80)⟩,⟨Z1560,(R Z5347 u90 90),Z1560,Z1560⟩,⟨(R (R Z2452 u107 107) u127 127),Z5823,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3501,Z6638,Z3501,Z3501⟩⟩,⟨⟨(R Z780 u12 12),Z4582,(R Z7694 u28 28),(R Z780 u12 12)⟩,⟨Z1762,(R (R Z5457 u38 38) u102 102),Z1762,Z1762⟩,⟨(R Z2662 u116 116),Z6026,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3690,(R (R Z6843 u28 28) u104 104),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,Z6885,(R u1 Z13 1)⟩,⟨(R u20 Z866 20),(R Z4671 u127 127),(R (R Z7762 u28 28) u104 104),(R u20 Z866 20)⟩,⟨Z1822,(R Z5493 u127 127),Z1822,Z1822⟩,⟨Z2740,Z6080,Z2740,Z2740⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4092,Z7023,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,Z4981,Z1105,Z1105⟩,⟨(R u57 (R u43 Z2095 43) 57),(R (R Z5598 u38 38) u102 102),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6276 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4322,(R Z7260 u104 104),(R u65 Z421 65)⟩,⟨Z1360,(R (R Z5247 u38 38) u102 102),Z1360,Z1360⟩,⟨Z2310,(R (R Z5715 u38 38) u102 102),Z2310,Z2310⟩,⟨Z3339,(R Z6456 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z650 u93 93),(R Z4453 u117 117),Z7498,(R Z650 u93 93)⟩,⟨Z1614,(R Z5376 u90 90),Z1614,Z1614⟩,⟨(R u57 Z2509 57),(R Z5868 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,Z6719,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3818,Z6905,(R u65 Z29 65)⟩,⟨Z935,(R Z4715 u117 117),Z7837,Z935⟩,⟨(R u52 Z1838 52),(R (R Z5517 u93 93) u117 117),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2840,Z6124,Z2840,Z2840⟩⟩,⟨⟨(R Z296 u102 102),(R Z4199 u93 93),Z7062,(R Z296 u102 102)⟩,⟨(R u7 Z1132 7),(R (R Z5010 u38 38) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,Z5627,Z2171,Z2171⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6328 u80 80),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z473,Z4362,(R (R Z7302 u80 80) u104 104),Z473⟩,⟨Z1384,(R Z5291 u127 127),Z1384,Z1384⟩,⟨(R u62 Z2351 62),(R (R (R Z5742 u38 38) u102 102) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3386,(R Z6534 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z699 u80 80),(R Z4510 u127 127),Z7572,(R Z699 u80 80)⟩,⟨(R u1 Z1672 1),(R (R Z5413 u90 90) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2576 52),Z5964,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3609,Z6765,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R Z6932 u80 80),(R u1 Z45 1)⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z4939 u90 90),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z1897,(R (R (R Z5540 u38 38) u93 93) u102 102),Z1897,Z1897⟩,⟨(R u57 Z2938 57),(R Z6176 u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4251 u127 127),Z7100,(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),Z5045,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2207 43),(R Z5652 u127 127),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u62 Z3188 62),Z6368,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4392 u93 93),Z7366,(R u76 Z574 76)⟩,⟨(R Z1469 u30 30),(R (R (R (R Z5329 u38 38) u90 90) u93 93) u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u43 Z2407 43),Z5774,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3446,(R Z6584 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4547 u38 38) u102 102),Z7627,(R u7 Z725 7)⟩,⟨(R Z1735 u38 38),Z5436,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2629,Z5996,Z2629,Z2629⟩,⟨Z3642,(R Z6808 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3918 u93 93),(R Z6972 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,Z4960,Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R Z5575 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),Z6220,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4284 u90 90),(R Z7195 u80 80),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),Z5214,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2259,Z5688,Z2259,Z2259⟩,⟨(R Z3233 u64 64),(R Z6410 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z599,(R (R Z4419 u93 93) u127 127),(R (R Z7447 u28 28) u80 80),Z599⟩,⟨Z1566,(R (R (R Z5352 u38 38) u90 90) u102 102),Z1566,Z1566⟩,⟨Z2459,(R Z5833 u117 117),Z2459,Z2459⟩,⟨Z3512,Z6652,Z3512,Z3512⟩⟩,⟨⟨Z811,Z4623,(R Z7733 u28 28),Z811⟩,⟨(R u43 Z1770 43),(R (R Z5462 u38 38) u102 102),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u52 Z2669 52),Z6034,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3696,(R Z6851 u104 104),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,Z6889,(R u1 Z17 1)⟩,⟨Z882,(R Z4680 u117 117),Z7779,Z882⟩,⟨(R u52 Z1826 52),Z5501,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2745,Z6090,Z2745,Z2745⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4104,Z7031,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,Z4989,Z1114,Z1114⟩,⟨(R u121 Z2119 121),(R (R Z5603 u38 38) u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z6292,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4332,Z7275,(R u65 Z428 65)⟩,⟨(R Z1365 u28 28),(R (R Z5258 u38 38) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2319,(R (R Z5727 u38 38) u102 102),Z2319,Z2319⟩,⟨Z3353,Z6472,Z3353,Z3353⟩⟩,⟨⟨Z654,(R Z4466 u127 127),Z7508,Z654⟩,⟨Z1637,(R Z5390 u90 90),Z1637,Z1637⟩,⟨(R u57 Z2522 57),Z5890,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3569,(R Z6733 u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,Z6918,(R u65 Z33 65)⟩,⟨(R Z964 u84 84),(R (R Z4719 u117 117) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1859,(R Z5525 u93 93),Z1859,Z1859⟩,⟨(R Z2850 u56 56),Z6136,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4211 u38 38) u102 102),(R Z7069 u80 80),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),Z5019,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2180,Z5632,Z2180,Z2180⟩,⟨Z3107,(R Z6336 u80 80),Z3107,Z3107⟩⟩,⟨⟨Z484,(R Z4371 u93 93),Z7320,Z484⟩,⟨Z1390,(R Z5302 u127 127),Z1390,Z1390⟩,⟨(R u62 Z2364 62),(R (R (R Z5748 u38 38) u102 102) u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3413,(R Z6544 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z703,(R (R Z4523 u38 38) u102 102),(R Z7589 u28 28),Z703⟩,⟨(R u65 Z1689 65),(R (R (R Z5420 u38 38) u93 93) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2607 u116 116),(R Z5972 u80 80),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3614,(R Z6781 u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R Z6937 u80 80),(R u65 Z65 65)⟩,⟨Z1023,(R Z4945 u90 90),Z1023,Z1023⟩,⟨(R Z1923 u117 117),(R (R Z5547 u93 93) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2943 57),Z6184,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4258 u90 90) u93 93),Z7145,(R u71 Z330 71)⟩,⟨Z1182,(R Z5052 u117 117),Z1182,Z1182⟩,⟨(R u43 Z2214 43),(R (R Z5657 u38 38) u102 102),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z3198 126),Z6378,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4397 u93 93),Z7392,(R u76 Z581 76)⟩,⟨(R u126 Z1541 126),(R (R Z5338 u90 90) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u43 Z2418 43),(R Z5782 u127 127),(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3454,Z6600,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4552 u38 38) u102 102) u127 127),(R Z7649 u28 28),(R u71 Z748 71)⟩,⟨Z1746,Z5441,Z1746,Z1746⟩,⟨Z2652,Z6004,Z2652,Z2652⟩,⟨Z3651,Z6815,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4055,Z6978,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1083,(R Z4966 u93 93),Z1083,Z1083⟩,⟨(R u71 Z2022 71),(R (R Z5582 u93 93) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2959 121),(R Z6236 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4296 u90 90),(R Z7210 u104 104),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R Z5222 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2282,Z5693,Z2282,Z2282⟩,⟨Z3317,Z6422,Z3317,Z3317⟩⟩,⟨⟨Z618,(R (R Z4425 u38 38) u102 102),(R Z7457 u80 80),Z618⟩,⟨Z1577,(R Z5361 u90 90),Z1577,Z1577⟩,⟨Z2472,Z5841,Z2472,Z2472⟩,⟨Z3522,Z6672,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z825 1),(R Z4636 u117 117),(R Z7737 u28 28),(R u1 Z825 1)⟩,⟨Z1788,Z5467,Z1788,Z1788⟩,⟨(R u52 (R u20 Z2676 20) 52),(R Z6042 u80 80),(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩,⟨Z3713,Z6859,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,(R Z6869 u104 104),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),Z4651,(R (R Z7749 u28 28) u104 104),(R u65 Z847 65)⟩,⟨(R Z1815 u107 107),Z5483,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R u52 Z2687 52) u56 56),Z6056,(R (R u52 Z2687 52) u56 56),(R (R u52 Z2687 52) u56 56)⟩⟩,⟨⟨(R u76 Z182 76),Z4064,(R Z6997 u28 28),(R u76 Z182 76)⟩,⟨Z1095,(R Z4973 u93 93),Z1095,Z1095⟩,⟨(R (R Z2053 u38 38) u56 56),Z5590,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z2964 121),Z6248,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4310 u90 90) u127 127),(R Z7233 u104 104),(R u1 Z392 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5231 u93 93) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u76 Z2287 76),(R (R Z5704 u117 117) u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3323,Z6436,Z3323,Z3323⟩⟩,⟨⟨Z626,Z4440,(R Z7476 u80 80),Z626⟩,⟨(R Z1600 u93 93),(R (R (R Z5367 u38 38) u90 90) u102 102),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2481,(R (R Z5849 u117 117) u127 127),Z2481,Z2481⟩,⟨Z3531,Z6690,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3783,Z6894,(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4692 u127 127),(R Z7798 u104 104),(R (R Z914 u84 84) u90 90)⟩,⟨Z1831,(R Z5509 u93 93),Z1831,Z1831⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6104,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4118 u127 127),Z7054,(R Z270 u38 38)⟩,⟨Z1123,Z5000,Z1123,Z1123⟩,⟨Z2151,Z5610,Z2151,Z2151⟩,⟨(R u57 Z3031 57),(R Z6308 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z450,Z4347,(R Z7294 u80 80),Z450⟩,⟨Z1373,(R (R (R Z5264 u38 38) u102 102) u117 117),Z1373,Z1373⟩,⟨Z2339,(R (R Z5733 u38 38) u102 102),Z2339,Z2339⟩,⟨Z3375,Z6492,Z3375,Z3375⟩⟩,⟨⟨(R Z676 u30 30),Z4482,Z7535,(R Z676 u30 30)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5396 u90 90) u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u121 Z2548 121),Z5942,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3579,Z6752,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,Z6924,(R u1 Z38 1)⟩,⟨(R u20 Z971 20),(R Z4923 u93 93),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5531 u93 93) u127 127),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z6150 u104 104),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z4229,(R Z7075 u80 80),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),Z5034,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2188,Z5638,Z2188,Z2188⟩,⟨Z3124,Z6352,Z3124,Z3124⟩⟩,⟨⟨(R u43 Z512 43),(R (R (R Z4379 u38 38) u93 93) u102 102),Z7334,(R u43 Z512 43)⟩,⟨Z1427,(R Z5312 u127 127),Z1427,Z1427⟩,⟨(R u126 Z2386 126),Z5763,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3425,(R Z6554 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4532 u38 38) u102 102),(R Z7594 u28 28),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),(R Z5426 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z5980,Z2613,Z2613⟩,⟨Z3619,Z6794,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R Z6942 u80 80),(R u65 Z70 65)⟩,⟨Z1046,(R Z4952 u93 93),Z1046,Z1046⟩,⟨(R u7 Z1987 7),(R (R Z5562 u93 93) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2948 57),Z6200,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4267 u90 90),Z7175,(R u7 Z335 7)⟩,⟨(R u120 Z1212 120),(R (R (R Z5197 u38 38) u90 90) u102 102),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u43 Z2245 43),Z5665,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 Z3207 126),Z6390,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4406 u93 93) u117 117),(R Z7408 u80 80),(R u76 Z592 76)⟩,⟨Z1555,(R Z5344 u90 90),Z1555,Z1555⟩,⟨(R Z2449 u107 107),(R Z5819 u117 117),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3471,Z6632,Z3471,Z3471⟩⟩,⟨⟨Z774,Z4570,(R Z7688 u28 28),Z774⟩,⟨(R Z1759 u102 102),(R Z5453 u127 127),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2659,Z6016,Z2659,Z2659⟩,⟨Z3668,(R Z6839 u28 28),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3739,Z6878,(R u1 Z9 1)⟩,⟨(R u65 Z854 65),Z4666,(R (R Z7754 u28 28) u104 104),(R u65 Z854 65)⟩,⟨Z1819,Z5489,Z1819,Z1819⟩,⟨Z2732,Z6074,Z2732,Z2732⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4079 u38 38) u102 102),(R Z7017 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z4978 u93 93) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2083,(R Z5594 u117 117),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6260,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4316 u93 93),(R (R Z7252 u28 28) u104 104),(R u1 Z402 1)⟩,⟨Z1352,(R Z5243 u117 117),Z1352,Z1352⟩,⟨Z2297,(R (R Z5711 u38 38) u102 102),Z2297,Z2297⟩,⟨Z3331,Z6448,Z3331,Z3331⟩⟩,⟨⟨(R Z646 u93 93),Z4447,(R Z7491 u28 28),(R Z646 u93 93)⟩,⟨(R Z1604 u127 127),(R (R (R (R Z5372 u38 38) u90 90) u102 102) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z5858 u117 117),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3547,Z6714,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3803,Z6898,(R u65 Z26 65)⟩,⟨(R u20 Z922 20),(R Z4706 u127 127),(R Z7823 u104 104),(R u20 Z922 20)⟩,⟨(R u52 Z1835 52),(R Z5514 u93 93),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2836,Z6116,Z2836,Z2836⟩⟩,⟨⟨Z290,(R Z4192 u90 90),Z7059,Z290⟩,⟨Z1127,(R (R Z5005 u38 38) u102 102),Z1127,Z1127⟩,⟨Z2161,Z5615,Z2161,Z2161⟩,⟨(R u121 Z3046 121),(R Z6318 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4354 u117 117),(R Z7299 u80 80),(R Z462 u12 12)⟩,⟨Z1378,Z5275,Z1378,Z1378⟩,⟨Z2346,(R (R Z5738 u38 38) u102 102),Z2346,Z2346⟩,⟨Z3382,(R Z6516 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z686,Z4492,Z7563,Z686⟩,⟨(R u1 Z1666 1),(R Z5406 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2566,Z5958,Z2566,Z2566⟩,⟨Z3594,(R Z6759 u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,Z6928,(R u1 Z42 1)⟩,⟨(R u52 (R u20 Z977 20) 52),Z4935,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z1888,(R (R (R Z5536 u38 38) u93 93) u102 102),Z1888,Z1888⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z6168,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z4236,(R Z7079 u80 80),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z5041 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2198 43),(R Z5646 u127 127),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6362 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4384 u93 93),(R Z7356 u28 28),(R u76 Z525 76)⟩,⟨Z1458,(R (R Z5323 u90 90) u117 117),Z1458,Z1458⟩,⟨Z2401,Z5769,Z2401,Z2401⟩,⟨Z3441,Z6576,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4540 u38 38) u102 102) u117 117),(R Z7613 u104 104),(R u7 Z720 7)⟩,⟨Z1712,(R (R Z5432 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u52 Z2620 52),(R Z5990 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3635,(R Z6801 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3885,Z6962,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4956,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R (R Z5568 u93 93) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),(R Z6214 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4274 u90 90),Z7185,(R u7 Z339 7)⟩,⟨(R u120 Z1228 120),(R Z5206 u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2253,Z5680,Z2253,Z2253⟩,⟨Z3230,Z6404,Z3230,Z3230⟩⟩,⟨⟨(R u76 Z596 76),(R Z4415 u93 93),(R Z7420 u80 80),(R u76 Z596 76)⟩,⟨Z1562,(R (R Z5348 u90 90) u117 117),Z1562,Z1562⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5824 u117 117),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3503,Z6642,Z3503,Z3503⟩⟩,⟨⟨(R Z781 u12 12),Z4584,(R Z7713 u104 104),(R Z781 u12 12)⟩,⟨(R Z1763 u102 102),(R (R Z5458 u38 38) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2663 u116 116),Z6028,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3691,(R Z6844 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3758,(R Z6886 u80 80),(R u1 Z14 1)⟩,⟨(R u20 Z875 20),(R Z4672 u127 127),(R Z7763 u28 28),(R u20 Z875 20)⟩,⟨Z1823,Z5494,Z1823,Z1823⟩,⟨Z2741,(R Z6082 u104 104),Z2741,Z2741⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4095,Z7024,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,Z4984,Z1108,Z1108⟩,⟨(R u57 (R u43 Z2099 43) 57),(R (R Z5600 u38 38) u102 102),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6278,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4328 u38 38) u102 102),Z7261,(R u65 Z422 65)⟩,⟨(R Z1362 u28 28),Z5253,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2313,(R (R (R Z5716 u38 38) u102 102) u127 127),Z2313,Z2313⟩,⟨Z3341,Z6460,Z3341,Z3341⟩⟩,⟨⟨(R Z651 u93 93),(R Z4455 u117 117),Z7501,(R Z651 u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5377 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),(R (R Z5871 u117 117) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,(R Z6726 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,Z6911,(R u65 Z30 65)⟩,⟨Z943,(R Z4716 u117 117),Z943,Z943⟩,⟨Z1846,(R Z5519 u93 93),Z1846,Z1846⟩,⟨Z2842,Z6128,Z2842,Z2842⟩⟩,⟨⟨(R Z297 u102 102),(R Z4200 u93 93),(R Z7063 u104 104),(R Z297 u102 102)⟩,⟨(R u7 Z1135 7),(R (R (R Z5011 u38 38) u102 102) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2173,(R Z5628 u117 117),Z2173,Z2173⟩,⟨Z3071,(R (R Z6330 u80 80) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z477 76),Z4364,(R Z7303 u80 80),(R u76 Z477 76)⟩,⟨Z1386,Z5292,Z1386,Z1386⟩,⟨(R u62 Z2354 62),(R (R (R Z5743 u38 38) u102 102) u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3388,(R Z6536 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z700 u80 80),(R Z4511 u127 127),Z7575,(R Z700 u80 80)⟩,⟨(R u1 Z1675 1),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2585,Z5966,Z2585,Z2585⟩,⟨Z3610,Z6766,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R Z6933 u80 80),(R u65 Z62 65)⟩,⟨(R u52 (R u20 Z986 20) 52),(R Z4940 u90 90),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R (R (R Z5541 u38 38) u93 93) u102 102) u127 127),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z2939 57),Z6178,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4252 u127 127),Z7104,(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R Z5046 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2210 43),(R (R Z5653 u38 38) u102 102),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u62 Z3191 62),Z6370,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4393 u93 93),Z7367,(R u76 Z575 76)⟩,⟨(R Z1470 u30 30),(R (R Z5334 u90 90) u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2409,(R Z5775 u117 117),Z2409,Z2409⟩,⟨Z3447,Z6586,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4548 u38 38) u102 102),Z7637,(R u71 Z742 71)⟩,⟨(R Z1738 u38 38),Z5437,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2632,Z5998,Z2632,Z2632⟩,⟨Z3644,Z6809,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3919 u93 93),Z6973,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,(R Z4962 u117 117),Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R (R Z5576 u93 93) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),Z6222,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4286 u90 90),(R (R Z7197 u80 80) u104 104),(R u7 Z343 7)⟩,⟨(R u57 Z1242 57),Z5216,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2279,(R Z5689 u117 117),Z2279,Z2279⟩,⟨(R Z3234 u64 64),(R Z6411 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z606,(R (R Z4420 u93 93) u127 127),(R (R (R Z7448 u28 28) u80 80) u104 104),Z606⟩,⟨Z1568,(R Z5353 u90 90),Z1568,Z1568⟩,⟨Z2461,(R (R Z5834 u117 117) u127 127),Z2461,Z2461⟩,⟨Z3517,(R Z6656 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z814 1),Z4624,(R Z7734 u28 28),(R u1 Z814 1)⟩,⟨(R u43 Z1773 43),(R (R (R Z5463 u38 38) u102 102) u127 127),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u52 (R u20 Z2670 20) 52),Z6036,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,⟨Z3707,Z6853,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,Z6890,(R u1 Z18 1)⟩,⟨Z897,Z4687,Z7784,Z897⟩,⟨Z1827,(R Z5502 u127 127),Z1827,Z1827⟩,⟨Z2772,Z6092,Z2772,Z2772⟩⟩,⟨⟨Z247,(R Z4107 u117 117),Z7035,Z247⟩,⟨Z1115,(R Z4990 u127 127),Z1115,Z1115⟩,⟨(R u121 Z2126 121),(R (R (R Z5604 u38 38) u102 102) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z6294 u80 80),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4340,(R Z7278 u104 104),(R u65 Z430 65)⟩,⟨(R Z1366 u28 28),(R (R Z5260 u38 38) u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2320,(R (R (R Z5728 u38 38) u102 102) u117 117),Z2320,Z2320⟩,⟨Z3355,(R Z6476 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z657,(R Z4467 u127 127),(R Z7512 u28 28),Z657⟩,⟨Z1643,(R Z5391 u90 90),Z1643,Z1643⟩,⟨(R u121 Z2535 121),(R Z5894 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,Z6740,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3833,Z6919,(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R (R Z4720 u117 117) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5526 u93 93),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u120 Z2857 120),Z6138,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4212 u38 38) u102 102),(R Z7070 u80 80),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),Z5029,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2183,Z5633,Z2183,Z2183⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6338 u80 80),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4372 u93 93),(R Z7322 u28 28),(R Z491 u90 90)⟩,⟨Z1391,Z5305,Z1391,Z1391⟩,⟨(R u62 Z2367 62),(R (R (R (R Z5749 u38 38) u102 102) u117 117) u127 127),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3415,(R Z6546 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z4524 u38 38) u102 102),(R Z7590 u28 28),(R Z704 u80 80)⟩,⟨(R u65 Z1692 65),(R Z5421 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2608 u116 116),Z5974,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3615,(R (R Z6783 u28 28) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R Z6938 u80 80),(R u65 Z66 65)⟩,⟨Z1027,(R Z4946 u90 90),Z1027,Z1027⟩,⟨Z1977,(R Z5549 u93 93),Z1977,Z1977⟩,⟨(R u57 Z2944 57),Z6188,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4259 u90 90) u93 93),(R Z7153 u104 104),(R u71 Z331 71)⟩,⟨(R u20 Z1187 20),(R (R Z5053 u117 117) u127 127),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u43 Z2215 43),(R (R Z5658 u38 38) u102 102),(R u43 Z2215 43),(R u43 Z2215 43)⟩,⟨(R u126 Z3199 126),Z6380,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4399 u93 93),(R Z7398 u80 80),(R u76 Z582 76)⟩,⟨(R u126 Z1542 126),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2425,(R (R Z5785 u117 117) u127 127),Z2425,Z2425⟩,⟨Z3456,Z6608,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z749 71),Z4560,Z7654,(R u71 Z749 71)⟩,⟨Z1752,(R (R Z5443 u38 38) u102 102),Z1752,Z1752⟩,⟨Z2655,Z6008,Z2655,Z2655⟩,⟨Z3661,Z6818,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z141,Z4056,Z6979,Z141⟩,⟨Z1086,(R (R (R Z4968 u38 38) u93 93) u102 102),Z1086,Z1086⟩,⟨(R u71 Z2023 71),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2960 121),Z6238,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4300 u90 90) u117 117),(R Z7217 u28 28),(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5224 u38 38) u93 93) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2283 76),Z5696,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3318,Z6424,Z3318,Z3318⟩⟩,⟨⟨Z620,(R (R Z4426 u38 38) u102 102),(R Z7458 u80 80),Z620⟩,⟨Z1578,(R (R Z5362 u90 90) u127 127),Z1578,Z1578⟩,⟨(R Z2475 u64 64),(R Z5842 u127 127),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3524,(R Z6674 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z827 1),Z4642,(R Z7738 u28 28),(R u1 Z827 1)⟩,⟨Z1794,(R Z5469 u117 117),Z1794,Z1794⟩,⟨(R u52 Z2680 52),(R Z6044 u80 80),(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3715,Z6860,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,Z6871,(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z4654,(R Z7750 u28 28),(R u65 Z849 65)⟩,⟨(R Z1816 u107 107),(R Z5484 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2723,(R Z6062 u28 28),Z2723,Z2723⟩⟩,⟨⟨(R u76 Z185 76),(R Z4067 u93 93),Z7002,(R u76 Z185 76)⟩,⟨(R Z1097 u30 30),(R Z4974 u93 93),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2054 u38 38) u56 56),Z5591,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨Z2965,Z6252,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4311 u90 90) u127 127),(R Z7243 u104 104),(R u1 Z395 1)⟩,⟨(R Z1312 u28 28),(R Z5233 u93 93),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u76 Z2288 76),(R Z5707 u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3324,Z6438,Z3324,Z3324⟩⟩,⟨⟨Z629,Z4442,(R (R Z7479 u80 80) u104 104),Z629⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R Z5368 u38 38) u90 90) u102 102),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z5852 u127 127),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3533,Z6692,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3789,Z6895,(R u65 Z23 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4696 u117 117),Z7799,(R (R Z916 u84 84) u90 90)⟩,⟨(R u52 Z1832 52),(R (R (R Z5510 u38 38) u93 93) u102 102),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6108,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4119 u127 127),Z7055,(R Z271 u38 38)⟩,⟨Z1124,(R Z5001 u127 127),Z1124,Z1124⟩,⟨Z2154,Z5611,Z2154,Z2154⟩,⟨(R u57 (R u43 Z3032 43) 57),(R (R Z6310 u28 28) u80 80),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z459,Z4350,(R Z7295 u80 80),Z459⟩,⟨Z1374,(R (R Z5266 u38 38) u102 102),Z1374,Z1374⟩,⟨Z2342,(R (R (R Z5734 u38 38) u102 102) u117 117),Z2342,Z2342⟩,⟨Z3376,(R Z6496 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z677 u30 30),Z4484,(R Z7547 u104 104),(R Z677 u30 30)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5397 u90 90),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2560,Z5950,Z2560,Z2560⟩,⟨Z3589,Z6755,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,Z6925,(R u1 Z39 1)⟩,⟨(R u20 Z973 20),Z4929,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R (R Z5532 u38 38) u93 93) u102 102),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6154,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4231,(R Z7076 u80 80),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R Z5035 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2194 43),(R Z5639 u117 117),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6354,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4380 u38 38) u93 93) u102 102),(R Z7338 u104 104),(R Z514 u12 12)⟩,⟨(R u76 Z1430 76),(R Z5317 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2390 126),Z5766,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3427,(R Z6558 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4535 u38 38) u102 102),(R Z7596 u28 28),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),(R (R Z5427 u93 93) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2614 52),Z5982,(R u52 Z2614 52),(R u52 Z2614 52)⟩,⟨Z3620,(R Z6796 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,Z6947,(R u65 Z71 65)⟩,⟨Z1047,Z4953,Z1047,Z1047⟩,⟨(R u7 Z1990 7),(R Z5564 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2949 121),Z6206,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4270 u38 38) u90 90) u102 102),(R Z7178 u28 28),(R u7 Z336 7)⟩,⟨(R u120 Z1217 120),(R Z5200 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u43 Z2247 43),Z5667,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 Z3208 126),Z6392,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z4407 u93 93) u117 117),(R (R Z7413 u28 28) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1557,(R Z5345 u90 90),Z1557,Z1557⟩,⟨(R (R Z2450 u107 107) u127 127),Z5821,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3472,(R Z6634 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z778,Z4572,(R Z7691 u28 28),Z778⟩,⟨(R Z1760 u102 102),(R (R Z5454 u38 38) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2660 u116 116),Z6018,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3670,(R Z6840 u28 28),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3741,Z6882,(R u1 Z11 1)⟩,⟨(R u65 Z856 65),Z4667,(R (R Z7759 u28 28) u104 104),(R u65 Z856 65)⟩,⟨Z1820,(R Z5490 u117 117),Z1820,Z1820⟩,⟨Z2735,Z6076,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4080 u38 38) u102 102),Z7019,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1102 u30 30),Z4979,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5596,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6268,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4318,(R Z7254 u28 28),(R u65 Z415 65)⟩,⟨Z1353,Z5245,Z1353,Z1353⟩,⟨Z2304,(R (R Z5712 u38 38) u102 102),Z2304,Z2304⟩,⟨Z3333,Z6452,Z3333,Z3333⟩⟩,⟨⟨Z647,Z4448,Z7494,Z647⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5374 u90 90),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R Z5859 u117 117) u127 127),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3550,Z6715,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3806,Z6900,(R u65 Z27 65)⟩,⟨(R u20 Z926 20),(R Z4708 u127 127),Z7827,(R u20 Z926 20)⟩,⟨Z1836,(R Z5515 u93 93),Z1836,Z1836⟩,⟨Z2837,Z6118,Z2837,Z2837⟩⟩,⟨⟨Z294,Z4195,Z7060,Z294⟩,⟨Z1128,(R (R Z5006 u38 38) u102 102),Z1128,Z1128⟩,⟨Z2162,(R Z5616 u127 127),Z2162,Z2162⟩,⟨(R u121 Z3048 121),(R Z6322 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4355 u117 117),(R Z7300 u80 80),(R u76 Z467 76)⟩,⟨Z1379,Z5285,Z1379,Z1379⟩,⟨Z2347,(R (R (R Z5739 u38 38) u102 102) u117 117),Z2347,Z2347⟩,⟨Z3384,Z6520,Z3384,Z3384⟩⟩,⟨⟨Z687,Z4494,(R Z7568 u28 28),Z687⟩,⟨(R u1 Z1668 1),(R (R Z5407 u90 90) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u52 Z2572 52),Z5960,(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3595,Z6761,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,Z6929,(R u1 Z43 1)⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z4936 u127 127),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R Z1893 u38 38),(R (R (R Z5537 u38 38) u93 93) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2933 57),Z6172,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4240 u117 117),Z7091,(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z5042,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2202 43),(R Z5648 u117 117),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6363 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z531,(R Z4390 u93 93),(R Z7359 u28 28),Z531⟩,⟨Z1461,(R (R Z5326 u90 90) u127 127),Z1461,Z1461⟩,⟨(R u43 Z2402 43),Z5772,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3443,Z6577,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4545 u38 38) u102 102),Z7614,(R u7 Z722 7)⟩,⟨Z1726,Z5433,Z1726,Z1726⟩,⟨(R u52 Z2623 52),(R Z5992 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3637,Z6803,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3886,Z6965,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4958,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),(R Z5570 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),(R Z6216 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4275 u90 90),(R Z7189 u80 80),(R u7 Z340 7)⟩,⟨(R Z1229 u84 84),(R (R Z5207 u90 90) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2254,Z5685,Z2254,Z2254⟩,⟨Z3231,Z6408,Z3231,Z3231⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4416 u93 93),(R (R Z7424 u28 28) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1563,(R Z5350 u90 90),Z1563,Z1563⟩,⟨Z2454,Z5826,Z2454,Z2454⟩,⟨Z3505,Z6644,Z3505,Z3505⟩⟩,⟨⟨Z782,(R Z4586 u127 127),(R Z7723 u104 104),Z782⟩,⟨(R Z1764 u102 102),(R (R Z5459 u38 38) u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2664 u116 116),Z6030,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3692,(R Z6845 u28 28),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,Z6887,(R u1 Z15 1)⟩,⟨(R u20 Z877 20),Z4676,(R Z7777 u104 104),(R u20 Z877 20)⟩,⟨(R u52 Z1824 52),(R Z5495 u117 117),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2743,(R Z6084 u104 104),Z2743,Z2743⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4099,Z7026,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1112,Z4985,Z1112,Z1112⟩,⟨(R u121 Z2115 121),(R (R Z5601 u38 38) u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,Z6280,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),Z4330,Z7262,(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),Z5256,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2316,(R (R Z5725 u38 38) u102 102),Z2316,Z2316⟩,⟨Z3351,Z6462,Z3351,Z3351⟩⟩,⟨⟨Z652,Z4462,(R Z7502 u28 28),Z652⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5380 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2516 57),Z5874,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3566,Z6728,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3824,(R Z6912 u104 104),(R u65 Z31 65)⟩,⟨Z958,(R (R Z4717 u117 117) u127 127),Z958,Z958⟩,⟨Z1848,(R (R (R Z5521 u38 38) u93 93) u102 102),Z1848,Z1848⟩,⟨Z2843,(R Z6130 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R Z298 u102 102),Z4203,Z7064,(R Z298 u102 102)⟩,⟨(R u7 Z1137 7),Z5014,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2175,Z5630,Z2175,Z2175⟩,⟨(R u52 Z3079 52),(R (R Z6332 u80 80) u104 104),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4366 u127 127),Z7308,(R u76 Z479 76)⟩,⟨Z1388,Z5296,Z1388,Z1388⟩,⟨(R u62 Z2358 62),(R (R Z5745 u38 38) u102 102),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3390,(R Z6538 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z701 u80 80),(R Z4512 u127 127),(R Z7578 u28 28),(R Z701 u80 80)⟩,⟨(R u1 Z1677 1),(R (R Z5417 u90 90) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2596,Z5968,Z2596,Z2596⟩,⟨Z3611,(R Z6779 u80 80),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R Z6934 u80 80),(R u65 Z63 65)⟩,⟨(R u52 (R u20 Z989 20) 52),(R (R (R Z4941 u38 38) u90 90) u102 102),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5544 u93 93),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u57 Z2940 57),Z6180,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4254 u90 90),(R (R Z7132 u28 28) u104 104),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),Z5049,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2212 43),(R (R Z5655 u38 38) u102 102),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6374,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4394 u93 93),(R Z7378 u104 104),(R u76 Z576 76)⟩,⟨(R Z1471 u30 30),(R (R Z5335 u90 90) u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u43 Z2412 43),Z5777,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3449,Z6588,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4550 u38 38) u102 102) u127 127),(R Z7643 u28 28),(R u71 Z745 71)⟩,⟨Z1740,Z5438,Z1740,Z1740⟩,⟨Z2639,Z6000,Z2639,Z2639⟩,⟨Z3645,Z6811,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3927,Z6975,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,Z4964,Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R Z5579 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z6224,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4291 u90 90),(R Z7199 u80 80),(R u7 Z344 7)⟩,⟨(R u57 Z1244 57),(R Z5218 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2280,Z5691,Z2280,Z2280⟩,⟨(R Z3235 u64 64),(R Z6412 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z609,Z4422,(R Z7455 u80 80),Z609⟩,⟨Z1569,(R Z5356 u90 90),Z1569,Z1569⟩,⟨Z2463,(R Z5837 u127 127),Z2463,Z2463⟩,⟨Z3519,Z6660,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z817 1),Z4628,(R Z7735 u28 28),(R u1 Z817 1)⟩,⟨(R u43 Z1779 43),Z5465,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u52 Z2674 52),Z6038,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3708,Z6856,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3776,(R Z6891 u28 28),(R u65 Z19 65)⟩,⟨Z909,Z4688,(R Z7787 u104 104),Z909⟩,⟨(R u52 Z1828 52),(R Z5504 u117 117),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u62 Z2777 62),Z6098,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z261,(R Z4108 u117 117),Z7037,Z261⟩,⟨Z1116,(R (R Z4991 u38 38) u102 102),Z1116,Z1116⟩,⟨(R u121 Z2128 121),(R (R Z5606 u38 38) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),(R Z6296 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4342,(R Z7283 u104 104),(R u65 Z431 65)⟩,⟨Z1369,(R (R Z5261 u38 38) u102 102),Z1369,Z1369⟩,⟨Z2332,(R (R Z5730 u38 38) u102 102),Z2332,Z2332⟩,⟨Z3359,Z6478,Z3359,Z3359⟩⟩,⟨⟨Z663,(R (R Z4470 u38 38) u102 102),(R Z7522 u28 28),Z663⟩,⟨(R Z1654 u128 128),(R Z5392 u90 90),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2541 121),Z5899,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3572,Z6741,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3835,Z6920,Z35⟩,⟨(R Z967 u84 84),(R Z4730 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1866 u104 104),(R Z5527 u93 93),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 Z2858 120),Z6142,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4215,(R (R Z7072 u28 28) u80 80),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),Z5030,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2185,(R Z5634 u117 117),Z2185,Z2185⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6340 u80 80),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z493,(R Z4374 u93 93),Z7325,Z493⟩,⟨Z1392,(R Z5306 u127 127),Z1392,Z1392⟩,⟨(R u126 Z2377 126),(R (R (R Z5752 u38 38) u102 102) u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3417,(R Z6548 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z705,(R (R Z4526 u38 38) u102 102),(R Z7591 u28 28),Z705⟩,⟨(R u65 Z1694 65),(R Z5423 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2610 u116 116),Z5975,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3616,(R Z6786 u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,(R Z6939 u80 80),(R u65 Z67 65)⟩,⟨Z1032,(R (R Z4948 u90 90) u117 117),Z1032,Z1032⟩,⟨(R u7 Z1981 7),(R (R Z5550 u93 93) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),Z6192,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4262 u90 90),Z7155,(R u71 Z332 71)⟩,⟨(R u20 Z1193 20),(R Z5056 u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2242,(R (R (R Z5659 u38 38) u102 102) u117 117),Z2242,Z2242⟩,⟨(R u126 Z3204 126),(R Z6382 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4400 u93 93),(R Z7399 u80 80),(R u76 Z586 76)⟩,⟨(R u126 Z1546 126),(R Z5340 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2429,(R Z5788 u127 127),Z2429,Z2429⟩,⟨Z3458,(R Z6610 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z751 71),Z4562,Z7657,(R u71 Z751 71)⟩,⟨Z1753,Z5444,Z1753,Z1753⟩,⟨Z2656,(R Z6010 u104 104),Z2656,Z2656⟩,⟨Z3663,Z6820,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4058 u90 90),(R Z6992 u28 28),(R u20 Z157 20)⟩,⟨Z1088,(R Z4969 u93 93),Z1088,Z1088⟩,⟨(R Z2024 u104 104),(R (R Z5586 u93 93) u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2961 121),Z6240,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4306 u90 90),Z7218,(R (R Z386 u80 80) u104 104)⟩,⟨(R u121 Z1277 121),(R Z5227 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2284 76),(R Z5697 u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3319,Z6428,Z3319,Z3319⟩⟩,⟨⟨Z621,(R (R Z4427 u38 38) u102 102),(R (R Z7469 u80 80) u104 104),Z621⟩,⟨Z1579,(R (R (R Z5363 u38 38) u90 90) u102 102),Z1579,Z1579⟩,⟨(R Z2477 u64 64),Z5845,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3525,(R Z6678 u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z840 65),(R Z4646 u127 127),(R Z7740 u28 28),(R u65 Z840 65)⟩,⟨Z1797,(R Z5472 u127 127),Z1797,Z1797⟩,⟨(R u52 (R u20 Z2681 20) 52),Z6046,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩,⟨Z3716,(R Z6864 u104 104),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,(R Z6874 u104 104),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R Z4659 u117 117),(R Z7751 u28 28),(R u65 Z851 65)⟩,⟨(R Z1817 u107 107),(R Z5487 u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2729,Z6068,Z2729,Z2729⟩⟩,⟨⟨(R Z190 u84 84),(R Z4068 u93 93),Z7003,(R Z190 u84 84)⟩,⟨(R Z1098 u30 30),(R (R Z4975 u93 93) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2055 u56 56),Z5592,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6254 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4314 u93 93),(R Z7248 u28 28),(R u1 Z396 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5236 u38 38) u102 102),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2289 u107 107),(R (R Z5709 u38 38) u102 102),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3326,Z6440,Z3326,Z3326⟩⟩,⟨⟨Z632,Z4443,(R Z7483 u80 80),Z632⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R (R Z5369 u38 38) u90 90) u102 102) u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2503 u80 80) u128 128),Z5855,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3534,Z6708,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3795,(R Z6896 u104 104),(R u65 Z24 65)⟩,⟨Z917,Z4702,(R Z7808 u104 104),Z917⟩,⟨Z1833,(R Z5511 u93 93),Z1833,Z1833⟩,⟨(R u126 Z2816 126),(R Z6112 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z284,(R Z4120 u127 127),Z7056,Z284⟩,⟨Z1125,(R (R Z5002 u38 38) u102 102),Z1125,Z1125⟩,⟨Z2157,Z5612,Z2157,Z2157⟩,⟨(R u57 Z3033 57),(R (R Z6312 u28 28) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z460,Z4352,(R (R Z7297 u28 28) u80 80),Z460⟩,⟨Z1375,(R (R (R Z5267 u38 38) u102 102) u127 127),Z1375,Z1375⟩,⟨Z2344,(R (R Z5736 u38 38) u102 102),Z2344,Z2344⟩,⟨Z3378,Z6500,Z3378,Z3378⟩⟩,⟨⟨(R Z678 u30 30),Z4486,(R Z7558 u104 104),(R Z678 u30 30)⟩,⟨Z1659,(R Z5401 u90 90),Z1659,Z1659⟩,⟨(R u52 Z2561 52),Z5954,(R u52 Z2561 52),(R u52 Z2561 52)⟩,⟨Z3591,Z6757,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,Z6926,(R u1 Z40 1)⟩,⟨(R u52 (R u20 Z974 20) 52),Z4931,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1871,(R (R (R Z5534 u38 38) u93 93) u102 102),Z1871,Z1871⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z6158,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4232,(R (R Z7077 u80 80) u104 104),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),Z5036,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2195 43),(R Z5642 u127 127),(R u43 Z2195 43),(R u43 Z2195 43)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6356,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4382 u93 93),Z7340,(R u76 Z520 76)⟩,⟨(R u76 Z1439 76),(R Z5319 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2393 126),(R Z5767 u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3428,(R Z6560 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4536 u38 38) u102 102),Z7598,(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R Z5429 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2616 52),Z5984,(R u52 Z2616 52),(R u52 Z2616 52)⟩,⟨Z3632,Z6797,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z87,Z3882,Z6959,Z87⟩,⟨Z1049,Z4954,Z1049,Z1049⟩,⟨(R u7 Z1992 7),(R (R Z5565 u93 93) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2950 121),Z6208,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4271 u38 38) u90 90) u102 102),Z7179,(R u7 Z337 7)⟩,⟨(R u120 Z1223 120),(R Z5201 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u43 Z2248 43),Z5670,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 Z3209 126),Z6398,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z4408 u93 93) u117 117),(R Z7416 u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1558,(R Z5346 u90 90),Z1558,Z1558⟩,⟨(R Z2451 u127 127),(R Z5822 u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3475,(R Z6636 u104 104),Z3475,Z3475⟩⟩,⟨⟨(R Z779 u12 12),(R Z4576 u117 117),(R (R Z7692 u28 28) u104 104),(R Z779 u12 12)⟩,⟨(R Z1761 u102 102),(R (R Z5456 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2661 u116 116),Z6020,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3689,(R Z6841 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3754,Z6884,(R u1 Z12 1)⟩,⟨Z864,(R Z4670 u127 127),(R (R Z7760 u28 28) u104 104),Z864⟩,⟨(R u52 Z1821 52),Z5492,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2738,Z6078,Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4084,Z7021,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R (R Z4980 u38 38) u102 102),Z1103,Z1103⟩,⟨(R u57 Z2089 57),(R Z5597 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6272,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4319,Z7258,(R u65 Z418 65)⟩,⟨Z1358,(R Z5246 u127 127),Z1358,Z1358⟩,⟨Z2306,(R (R (R Z5713 u38 38) u102 102) u117 117),Z2306,Z2306⟩,⟨Z3337,(R Z6454 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z649 u93 93),Z4452,(R Z7496 u104 104),(R Z649 u93 93)⟩,⟨Z1606,(R Z5375 u90 90),Z1606,Z1606⟩,⟨Z2507,(R (R Z5865 u117 117) u127 127),Z2507,Z2507⟩,⟨Z3551,(R Z6716 u80 80),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3809,Z6901,(R u65 Z28 65)⟩,⟨Z928,(R Z4714 u117 117),(R Z7833 u104 104),Z928⟩,⟨(R u52 Z1837 52),(R Z5516 u93 93),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2839,Z6120,Z2839,Z2839⟩⟩,⟨⟨(R Z295 u102 102),(R Z4197 u93 93),Z7061,(R Z295 u102 102)⟩,⟨Z1129,(R (R (R Z5008 u38 38) u102 102) u117 117),Z1129,Z1129⟩,⟨Z2164,Z5626,Z2164,Z2164⟩,⟨(R u121 Z3059 121),(R Z6324 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4356 u117 117),(R Z7301 u80 80),(R u76 Z470 76)⟩,⟨Z1381,Z5290,Z1381,Z1381⟩,⟨Z2348,(R (R Z5741 u38 38) u102 102),Z2348,Z2348⟩,⟨Z3385,Z6524,Z3385,Z3385⟩⟩,⟨⟨Z696,Z4506,Z7569,Z696⟩,⟨(R u1 Z1669 1),(R (R Z5411 u90 90) u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u52 Z2573 52),Z5962,(R u52 Z2573 52),(R u52 Z2573 52)⟩,⟨Z3596,(R Z6764 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,Z6931,(R u1 Z44 1)⟩,⟨(R u20 Z982 20),(R Z4937 u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1894 u38 38),(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2935 57),(R Z6174 u80 80),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4250 u127 127),(R Z7097 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R Z5043 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2204 43),(R (R Z5649 u117 117) u127 127),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R u62 Z3181 62),Z6366,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4391 u93 93),Z7364,(R Z545 u107 107)⟩,⟨Z1464,(R (R Z5328 u90 90) u93 93),Z1464,Z1464⟩,⟨Z2404,(R Z5773 u127 127),Z2404,Z2404⟩,⟨Z3445,Z6580,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4546 u38 38) u102 102),Z7615,(R u7 Z723 7)⟩,⟨(R Z1734 u38 38),Z5435,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2625,Z5994,Z2625,Z2625⟩,⟨Z3641,Z6806,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3911 u90 90),Z6968,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4959,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1997 7),(R (R Z5571 u93 93) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),Z6218,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4282 u90 90),(R Z7193 u80 80),(R u7 Z341 7)⟩,⟨Z1235,(R (R Z5211 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2256,(R Z5686 u127 127),Z2256,Z2256⟩,⟨(R Z3232 u64 64),(R Z6409 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z4418 u93 93) u127 127),(R (R Z7444 u28 28) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1564,(R (R Z5351 u90 90) u127 127),Z1564,Z1564⟩,⟨Z2458,(R Z5831 u127 127),Z2458,Z2458⟩,⟨Z3510,Z6650,Z3510,Z3510⟩⟩,⟨⟨(R Z783 u12 12),(R Z4587 u127 127),Z7727,(R Z783 u12 12)⟩,⟨Z1765,(R (R (R Z5460 u38 38) u102 102) u117 117),Z1765,Z1765⟩,⟨Z2665,Z6032,Z2665,Z2665⟩,⟨Z3694,Z6849,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,Z6888,(R u1 Z16 1)⟩,⟨(R u20 Z879 20),(R Z4679 u117 117),Z7778,(R u20 Z879 20)⟩,⟨Z1825,(R Z5498 u127 127),Z1825,Z1825⟩,⟨Z2744,Z6086,Z2744,Z2744⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4100,(R Z7027 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1113,(R Z4987 u117 117),Z1113,Z1113⟩,⟨(R u121 Z2117 121),(R (R Z5602 u38 38) u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),Z6284,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4331,(R Z7273 u104 104),(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),(R Z5257 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2318,(R (R Z5726 u38 38) u102 102),Z2318,Z2318⟩,⟨Z3352,Z6468,Z3352,Z3352⟩⟩,⟨⟨Z653,Z4464,Z7503,Z653⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5381 u90 90) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z5886,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,Z6732,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,Z6916,(R u65 Z32 65)⟩,⟨Z961,(R (R Z4718 u117 117) u127 127),Z961,Z961⟩,⟨Z1853,(R Z5524 u93 93),Z1853,Z1853⟩,⟨(R Z2848 u56 56),(R Z6132 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z302 7),Z4206,(R Z7068 u80 80),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),Z5015,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2177,(R Z5631 u127 127),Z2177,Z2177⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6334 u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4367 u127 127),Z7316,(R u76 Z481 76)⟩,⟨Z1389,Z5301,Z1389,Z1389⟩,⟨(R u62 Z2360 62),(R (R (R Z5746 u38 38) u102 102) u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3412,(R Z6542 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z4516 u38 38) u102 102),(R Z7588 u28 28),(R Z702 u80 80)⟩,⟨(R u1 Z1678 1),(R Z5419 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2605,(R Z5970 u80 80),Z2605,Z2605⟩,⟨Z3613,(R Z6780 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R (R Z6936 u28 28) u80 80),(R u65 Z64 65)⟩,⟨(R (R u20 Z991 20) u28 28),(R Z4944 u90 90),(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5545 u93 93),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u57 Z2941 57),Z6182,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4255 u90 90),Z7139,(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R Z5050 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2213 43),(R (R Z5656 u38 38) u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 Z3197 126),Z6376,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4396 u93 93),(R Z7388 u104 104),(R u76 Z580 76)⟩,⟨(R Z1472 u30 30),(R (R (R Z5336 u90 90) u93 93) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u43 Z2413 43),(R Z5778 u127 127),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3451,Z6592,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4551 u38 38) u102 102) u127 127),(R Z7646 u28 28),(R u71 Z746 71)⟩,⟨Z1741,(R Z5439 u117 117),Z1741,Z1741⟩,⟨Z2651,Z6002,Z2651,Z2651⟩,⟨Z3647,(R Z6813 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3967,Z6976,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R Z4965 u127 127),Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R (R Z5580 u93 93) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2958 121),Z6232,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4292 u90 90),Z7203,(R u71 Z361 71)⟩,⟨(R u57 Z1245 57),Z5220,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u76 Z2281 76),(R Z5692 u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3237,Z6416,Z3237,Z3237⟩⟩,⟨⟨Z615,Z4423,(R (R Z7456 u80 80) u104 104),Z615⟩,⟨Z1574,(R (R Z5359 u90 90) u117 117),Z1574,Z1574⟩,⟨Z2469,Z5838,Z2469,Z2469⟩,⟨Z3521,Z6664,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z823 1),Z4632,(R (R Z7736 u28 28) u104 104),(R u1 Z823 1)⟩,⟨(R u43 Z1782 43),Z5466,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u52 (R u20 Z2675 20) 52),Z6040,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩,⟨Z3710,(R Z6858 u104 104),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3778,Z6892,(R u65 Z20 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4690 u127 127),(R Z7788 u104 104),(R (R Z911 u84 84) u90 90)⟩,⟨Z1829,(R (R Z5505 u117 117) u127 127),Z1829,Z1829⟩,⟨(R u62 Z2781 62),Z6100,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z268,Z4114,(R Z7038 u80 80),Z268⟩,⟨Z1118,Z4995,Z1118,Z1118⟩,⟨(R Z2131 u107 107),(R (R (R Z5607 u38 38) u102 102) u127 127),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3029 57),(R Z6300 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z436,Z4343,Z7287,Z436⟩,⟨Z1370,(R (R Z5262 u38 38) u102 102),Z1370,Z1370⟩,⟨Z2334,(R (R (R Z5731 u38 38) u102 102) u127 127),Z2334,Z2334⟩,⟨Z3372,Z6480,Z3372,Z3372⟩⟩,⟨⟨Z665,(R (R Z4472 u38 38) u102 102),(R Z7524 u28 28),Z665⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5393 u90 90) u117 117),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u121 Z2542 121),Z5918,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3574,(R Z6743 u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3837,(R Z6922 u28 28),(R u1 Z36 1)⟩,⟨(R Z968 u84 84),(R Z4732 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5528 u93 93) u117 117),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6144,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4224,(R Z7073 u80 80),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),Z5031,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2186,Z5636,Z2186,Z2186⟩,⟨(R Z3120 u128 128),(R Z6348 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u43 Z506 43),(R Z4375 u93 93),Z7329,(R u43 Z506 43)⟩,⟨Z1393,(R Z5308 u117 117),Z1393,Z1393⟩,⟨(R u126 Z2380 126),Z5761,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3422,(R (R Z6550 u28 28) u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4528 u38 38) u102 102),(R (R Z7592 u28 28) u104 104),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),(R Z5424 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2611,Z5976,Z2611,Z2611⟩,⟨Z3617,(R (R Z6788 u80 80) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R Z6940 u80 80),(R u65 Z68 65)⟩,⟨Z1038,(R Z4950 u90 90),Z1038,Z1038⟩,⟨(R u7 Z1984 7),(R Z5559 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),(R Z6194 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4263 u90 90),(R Z7163 u104 104),(R u71 Z333 71)⟩,⟨(R u20 Z1199 20),(R Z5193 u90 90),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u43 Z2243 43),(R (R Z5661 u38 38) u102 102),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3205 126),(R Z6384 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4402 u93 93),(R (R Z7401 u28 28) u80 80),(R u76 Z587 76)⟩,⟨Z1553,(R (R (R Z5341 u38 38) u90 90) u102 102),Z1553,Z1553⟩,⟨Z2431,Z5817,Z2431,Z2431⟩,⟨Z3469,Z6614,Z3469,Z3469⟩⟩,⟨⟨(R Z754 u80 80),Z4567,(R Z7668 u104 104),(R Z754 u80 80)⟩,⟨Z1754,Z5447,Z1754,Z1754⟩,⟨Z2657,(R Z6012 u104 104),Z2657,Z2657⟩,⟨Z3665,Z6826,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4059 u90 90),(R Z6995 u28 28),(R u20 Z160 20)⟩,⟨Z1089,(R Z4971 u93 93),Z1089,Z1089⟩,⟨(R (R Z2051 u38 38) u56 56),(R (R Z5587 u38 38) u102 102),(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,⟨(R u121 Z2962 121),Z6244,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z387,(R Z4307 u90 90),Z7223,Z387⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5229 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2285,Z5700,Z2285,Z2285⟩,⟨Z3320,(R Z6432 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z623,(R (R Z4428 u38 38) u102 102),(R Z7471 u80 80),Z623⟩,⟨Z1584,(R (R (R Z5365 u38 38) u90 90) u102 102),Z1584,Z1584⟩,⟨(R Z2479 u64 64),(R Z5846 u127 127),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3527,(R Z6680 u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z843 65),(R Z4647 u127 127),(R Z7741 u28 28),(R u65 Z843 65)⟩,⟨(R Z1813 u107 107),Z5481,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u52 (R u20 Z2682 20) 52),Z6050,(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩,⟨Z3718,Z6865,Z3718,Z3718⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39277 ok39277)
