import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s27429 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15301959780) (lf 155653) (lf 155653)) (node (lf 95668720124038) (lf 136354475212896) (lf 95668720124038) (lf 95668720124038)) (node (lf 16040714439) (lf 693636807732150280) (lf 16040714439) (lf 16040714439)) (node (lf 17114718399) (lf 118759067353120) (lf 17114718399) (lf 17114718399))) (node (node (lf 9887580933094851559428) (lf 136347495596043) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4362477615) (lf 126450682986550) (lf 4362477615) (lf 4362477615)) (node (lf 23623114832) (lf 882809985133166600) (lf 23623114832) (lf 23623114832)) (node (lf 3162407) (lf 972885283060613162) (lf 3162407) (lf 3162407))) (node (node (lf 5704491029) (lf 10469572636) (lf 5704491029) (lf 5704491029)) (node (lf 864795044787617948) (lf 1117015860944044104) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1908841) (lf 8559964871516177481748) (lf 1908841) (lf 1908841)) (lf 3424599)) (node (node (lf 103914386186389) (lf 119858310889516) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630279) (lf 1103509463061299236) (lf 1630279) (lf 1630279)) (node (lf 13651140118577370775602) (lf 882806692101259286) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 702645113813434392))) (node (node (node (lf 1597575) (lf 94563771711499) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 8043618180232095678508) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 882790193923571720) (lf 14698569923) (lf 14698569923)) (node (lf 3449251) (lf 1044943972181000224) (lf 3449251) (lf 3449251))) (node (node (lf 1433745) (lf 1117015860944044043) (lf 1433745) (lf 1433745)) (node (lf 417811) (lf 1144040757645852726) (lf 417811) (lf 417811)) (node (lf 15504023779) (lf 130856380121096) (lf 15504023779) (lf 15504023779)) (node (lf 3260721) (lf 972891880533131312) (lf 3260721) (lf 3260721))) (node (node (lf 84023517438318590189256710) (lf 837755296490635292) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 140200686117023) (lf 1035947767908483158) (lf 140200686117023) (lf 140200686117023)) (node (lf 16644907236) (lf 7674584206371291693076) (lf 16644907236) (lf 16644907236)) (lf 3457381)) (node (node (lf 4228112407) (lf 17046683702) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 108864000188486) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147495) (lf 7674755344256643710998) (lf 8121147495) (lf 8121147495)) (lf 1026904286984699928))) (node (node (node (lf 2483200005) (lf 9328836662) (lf 2483200005) (lf 2483200005)) (node (lf 103915460059301) (lf 1144008871808499756) (lf 103915460059301) (lf 103915460059301)) (node (lf 16644776088) (lf 101166075904008) (lf 16644776088) (lf 16644776088)) (node (lf 3244303) (lf 7674728330355460833316) (lf 3244303) (lf 3244303))) (node (node (lf 5435957261) (lf 10200989720) (lf 5435957261) (lf 5435957261)) (node (lf 12886417560) (lf 1144016568389894202) (lf 12886417560) (lf 12886417560)) (node (lf 13134568226422339960868) (lf 765688905285763084) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3522875) (lf 130856380727406) (lf 3522875) (lf 3522875))) (node (node (lf 119309428007063) (lf 9150422815860589019164) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115691389105) (lf 134703462531080) (lf 106115691389105) (lf 106115691389105)) (node (lf 8523735087) (lf 8560172037099036901396) (lf 8523735087) (lf 8523735087)) (lf 3506547)) (node (node (lf 1335331) (lf 125357211287616) (lf 1335331) (lf 1335331)) (node (lf 1663171) (lf 134705745428584) (lf 1663171) (lf 1663171)) (node (lf 25233924200) (lf 972868789312208922) (lf 25233924200) (lf 25233924200)) (lf 85767544340491))) (node (node (node (lf 40133852209157) (lf 105562176651328) (lf 40133852209157) (lf 40133852209157)) (node (lf 3154468903) (lf 981886979388424246) (lf 3154468903) (lf 3154468903)) (node (lf 14832853149) (lf 936842186350477320) (lf 14832853149) (lf 14832853149)) (node (lf 3277083) (lf 1071957877524906022) (lf 3277083) (lf 3277083))) (node (node (lf 5570224147) (lf 83568655515672) (lf 5570224147) (lf 5570224147)) (node (lf 103916399648939) (lf 1144019866924793920) (lf 103916399648939) (lf 103916399648939)) (node (lf 131407277777123) (lf 936849886958714892) (lf 131407277777123) (lf 131407277777123)) (node (lf 3293511) (lf 972891882009526342) (lf 3293511) (lf 3293511))) (node (node (lf 102815008776339) (lf 1144000075715477532) (lf 102815008776339) (lf 102815008776339)) (node (lf 13624713411) (lf 1103490770423824406) (lf 13624713411) (lf 13624713411)) (node (lf 7315529777) (lf 7305649325995941199894) (lf 7315529777) (lf 7315529777)) (lf 3506557)) (node (node (lf 6778298403) (lf 15435874388) (lf 6778298403) (lf 6778298403)) (node (lf 120959836651660) (lf 118756651139080) (lf 120959836651660) (lf 120959836651660)) (node (lf 2105565) (lf 7674737332057157451802) (lf 2105565) (lf 2105565)) (lf 12482723851)))) (node (node (node (node (lf 286739) (lf 16644104312) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 139653278580836) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6510223439) (lf 765694402843820040) (lf 6510223439) (lf 6510223439)) (node (lf 17249067201) (lf 114361557975072) (lf 17249067201) (lf 17249067201))) (node (node (lf 11611021453) (lf 119856096297046) (lf 11611021453) (lf 11611021453)) (node (lf 106114751783085) (lf 123151745466422) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101305049) (lf 891820483057057800) (lf 15101305049) (lf 15101305049)) (node (lf 3162411) (lf 1044953872215113770) (lf 3162411) (lf 3162411))) (node (node (lf 86321931657349) (lf 123155772080156) (lf 86321931657349) (lf 86321931657349)) (node (lf 69823350956091) (lf 125351037157460) (lf 69823350956091) (lf 69823350956091)) (node (lf 8121032807) (lf 7305604288900155785236) (lf 8121032807) (lf 8121032807)) (lf 3440987)) (node (node (lf 846763051944411276) (lf 136350985551916) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 56630151028807) (lf 134702523793446) (lf 56630151028807) (lf 56630151028807)) (node (lf 2007219) (lf 1044936278686892054) (lf 2007219) (lf 2007219)) (lf 10200743947))) (node (node (node (lf 1335443) (lf 1026915279751708683) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 8412580083304722071596) (lf 24741897609229) (lf 24741897609229)) (node (lf 186922681647124) (lf 118757590777864) (lf 186922681647124) (lf 186922681647124)) (node (lf 3178761) (lf 828753601907441700) (lf 3178761) (lf 3178761))) (node (node (lf 1695883) (lf 1117018061242564708) (lf 1695883) (lf 1695883)) (node (lf 102266595197074) (lf 8043645209526441345082) (lf 102266595197074) (lf 102266595197074)) (node (lf 1892579) (lf 7674512144379207122956) (lf 1892579) (lf 1892579)) (node (lf 3424565) (lf 936853188446388286) (lf 3424565) (lf 3424565))) (node (node (lf 711652314142883974) (lf 85767678771228) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1144019871287689390) (lf 8486529214475047567450) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 15235375275) (lf 7305658332095684329492) (lf 15235375275) (lf 15235375275)) (lf 3424615)) (node (node (lf 12819095703) (lf 12482953274) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874309) (lf 1103509464806129726) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523800663) (lf 765696601867157530) (lf 8523800663) (lf 8523800663)) (lf 10469212171))) (node (node (node (lf 13221601413) (lf 125353654517814) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 8265123224305089069100) (lf 97318390243469) (lf 97318390243469)) (node (lf 1558312547387064394) (lf 765703198936973320) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3195157) (lf 828755801064947750) (lf 3195157) (lf 3195157))) (node (node (lf 3288604689) (lf 10201235480) (lf 3288604689) (lf 3288604689)) (node (lf 136352328261784) (lf 8412697184591615311930) (lf 136352328261784) (lf 136352328261784)) (node (lf 1099005867797004484) (lf 972867688861040652) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3375425) (lf 972886383914434622) (lf 3375425) (lf 3375425))) (node (node (lf 118759605084310) (lf 8412580074508629049372) (lf 118759605084310) (lf 118759605084310)) (node (lf 141300197695665) (lf 16443441160) (lf 141300197695665) (lf 141300197695665)) (node (lf 17114718415) (lf 972891878654083092) (lf 17114718415) (lf 17114718415)) (lf 3424633)) (node (node (lf 3422871587) (lf 688200) (lf 3422871587) (lf 3422871587)) (node (lf 14832771275) (lf 675616911396012040) (lf 14832771275) (lf 14832771275)) (node (lf 141303956185273) (lf 7453250302382673575962) (lf 141303956185273) (lf 141303956185273)) (lf 981870486713761803))) (node (node (node (lf 9740205143287027277830) (lf 1008911876090232843) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7449600047) (lf 105558888153142) (lf 7449600047) (lf 7449600047)) (node (lf 17114603739) (lf 891809487940616200) (lf 17114603739) (lf 17114603739)) (node (lf 3473693) (lf 7674728331454972461094) (lf 3473693) (lf 3473693))) (node (node (lf 14161191059) (lf 1026904284635660312) (lf 14161191059) (lf 14161191059)) (node (lf 102816351084699) (lf 9372062987713613070400) (lf 102816351084699) (lf 102816351084699)) (node (lf 131407277777063) (lf 7453376395475658784780) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195211) (lf 1044953874362597450) (lf 3195211) (lf 3195211))) (node (node (lf 8043618172539944263818) (lf 8265123215508996046876) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161600707) (lf 134703462531104) (lf 14161600707) (lf 14161600707)) (node (lf 1657385143260282928) (lf 828753600967917590) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 3408255)) (node (node (lf 125905692565637) (lf 15033172054) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449747535) (lf 738671705165299720) (lf 7449747535) (lf 7449747535)) (node (lf 1810621) (lf 8560226083593100328986) (lf 1810621) (lf 1810621)) (lf 12886040640)))) (node (node (node (node (lf 1106053) (lf 94561624227851) (lf 1106053) (lf 1106053)) (node (lf 102816082665643) (lf 94562832269356) (lf 102816082665643) (lf 102816082665643)) (node (lf 15101206735) (lf 891795194289242120) (lf 15101206735) (lf 15101206735)) (node (lf 1157564758855778496) (lf 936853181466918944) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 11611119757) (lf 136348502523990) (lf 11611119757) (lf 11611119757)) (node (lf 97318457409680) (lf 139646433148982) (lf 97318457409680) (lf 97318457409680)) (node (lf 17248821457) (lf 936857579513495560) (lf 17248821457) (lf 17248821457)) (node (lf 3309867) (lf 118759605272624) (lf 3309867) (lf 3309867))) (node (node (lf 85771907383428) (lf 139648446742556) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823216672815) (lf 1117012562409111636) (lf 69823216672815) (lf 69823216672815)) (node (lf 7047258185) (lf 765693303332274196) (lf 7047258185) (lf 7047258185)) (lf 3375457)) (node (node (lf 8117414155484147122316) (lf 589878) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821735768159698950) (lf 1103509463195516966) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859795) (lf 7453367393773962166294) (lf 1859795) (lf 1859795)) (lf 83571943997464))) (node (node (node (lf 1089541) (lf 1144008871808172043) (lf 1089541) (lf 1089541)) (node (lf 59926403915789) (lf 1008900880974020652) (lf 59926403915789) (lf 59926403915789)) (node (lf 65426780905495) (lf 12348293128) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293449) (lf 828759099465662500) (lf 3293449) (lf 3293449))) (node (node (lf 1433759) (lf 85772107743256) (lf 1433759) (lf 1433759)) (node (lf 20669825044) (lf 1026922976333332538) (lf 20669825044) (lf 20669825044)) (node (lf 1859747) (lf 7674521151578461880332) (lf 1859747) (lf 1859747)) (node (lf 3359031) (lf 936856486981271620) (lf 3359031) (lf 3359031))) (node (node (lf 1253401) (lf 1035913683047727132) (lf 1253401) (lf 1253401)) (node (lf 1144019321196232862) (lf 134700106678280) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15168258218) (lf 828759098391920660) (lf 15168258218) (lf 15168258218)) (lf 3408241)) (node (node (lf 35736342732825) (lf 126456320278586) (lf 35736342732825) (lf 35736342732825)) (node (lf 12101532530700077023300) (lf 1103509465208782916) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7986667575) (lf 6272631660065350516762) (lf 7986667575) (lf 7986667575)) (lf 774704907143184412))) (node (node (node (lf 1105927) (lf 102260219002891) (lf 1105927) (lf 1105927)) (node (lf 846773498580123788) (lf 9371927868729675431980) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14832853195) (lf 882796790993436680) (lf 14832853195) (lf 14832853195)) (node (lf 3277079) (lf 972874287675736102) (lf 3277079) (lf 3277079))) (node (node (lf 14026940557) (lf 125354526933016) (lf 14026940557) (lf 14026940557)) (node (lf 11585104751532957909034) (lf 9372062984415078187066) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1099005867796758692) (lf 7453232280287582666764) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3506497) (lf 7674737355146901635140) (lf 3506497) (lf 3506497))) (node (node (lf 85231410240267290920763402) (lf 981870486714122268) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1153027620231119024) (lf 1103478675661520916) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449976937) (lf 7305604289999667413014) (lf 7449976937) (lf 7449976937)) (lf 3539321)) (node (node (lf 12013838499) (lf 15301640264) (lf 12013838499) (lf 12013838499)) (node (lf 14832722061) (lf 747674506507681800) (lf 14832722061) (lf 14832722061)) (node (lf 9445854497302812229816) (lf 972874286870429722) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1116978478555529244))) (node (node (node (lf 352267) (lf 119852807815179) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 5637734454) (lf 16040468655) (lf 16040468655)) (node (lf 17114554527) (lf 1044931877552914440) (lf 17114554527) (lf 17114554527)) (node (lf 3211553) (lf 972886382303821862) (lf 3211553) (lf 3211553))) (node (node (lf 12013756563) (lf 1143997876692221976) (lf 12013756563) (lf 12013756563)) (node (lf 846779546229620890) (lf 125351037141064) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 135805726941383) (lf 8781559983183671934988) (lf 135805726941383) (lf 135805726941383)) (lf 3244369)) (node (node (lf 18143888236557) (lf 8486529180390187106332) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 134705744511008) (lf 1613893) (lf 1613893)) (node (lf 974931) (lf 972868789043773462) (lf 974931) (lf 974931)) (lf 83571943604235)) (node (node (lf 125355399856260) (lf 17046683734) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027448523) (lf 855765297221763080) (lf 14027448523) (lf 14027448523)) (node (lf 14093884496544902529086) (lf 101166210138144) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 1106004)))) (node (node (node (node (lf 1597573) (lf 94563637493767) (lf 1597573) (lf 1597573)) (node (lf 12550774955) (lf 1026915279751790636) (lf 12550774955) (lf 12550774955)) (node (lf 5839167571) (lf 1044917583901540360) (lf 5839167571) (lf 5839167571)) (node (lf 3227907) (lf 1044942872669356064) (lf 3227907) (lf 3227907))) (node (node (lf 81605370723245044590002182) (lf 1026940568519524363) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 1026943867054456886) (lf 1466419) (lf 1466419)) (node (lf 1859683) (lf 118761215098888) (lf 1859683) (lf 1859683)) (node (lf 3522861) (lf 7674728336952530599984) (lf 3522861) (lf 3522861))) (node (node (lf 47830836387863) (lf 774704903452196892) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115691405487) (lf 1144040757645852756) (lf 106115691405487) (lf 106115691405487)) (node (lf 136355080093924) (lf 118757188173844) (lf 136355080093924) (lf 136355080093924)) (lf 3514795)) (node (node (lf 2214846487) (lf 15033172022) (lf 2214846487) (lf 2214846487)) (node (lf 126457663250566) (lf 1103490772168654896) (lf 126457663250566) (lf 126457663250566)) (node (lf 2040053) (lf 7453376400973216923670) (lf 2040053) (lf 2040053)) (lf 83571944112152))) (node (node (node (lf 4630585349) (lf 105562444922934) (lf 4630585349) (lf 4630585349)) (node (lf 11068532859376786243596) (lf 981879282807242796) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 136904298930329) (lf 114354578259976) (lf 136904298930329) (lf 136904298930329)) (node (lf 3260685) (lf 8560081973902582349860) (lf 3260685) (lf 3260685))) (node (node (lf 1187857) (lf 8412417942723020161048) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578662) (lf 1008908577555513402) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 59930162274341) (lf 6493947545257412608012) (lf 59930162274341) (lf 59930162274341)) (node (lf 3391803) (lf 1044943977549987910) (lf 3391803) (lf 3391803))) (node (node (lf 18143619751945) (lf 837755297430192156) (lf 18143619751945) (lf 18143619751945)) (node (lf 175926223028256) (lf 134701180551176) (lf 175926223028256) (lf 175926223028256)) (node (lf 7315693613) (lf 118759605043220) (lf 7315693613) (lf 7315693613)) (lf 3506545)) (node (node (lf 87045020344130017658339344) (lf 12885590080) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12175256455500754599946) (lf 1103509465611436106) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2039929) (lf 828753601236353050) (lf 2039929) (lf 2039929)) (lf 864776894657298443))) (node (node (node (lf 581639) (lf 1026922976333217803) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 864793387331960886) (lf 3288719403) (lf 3288719403)) (node (lf 14698504347) (lf 118758396182536) (lf 14698504347) (lf 14698504347)) (node (lf 3522841) (lf 909828290939273254) (lf 3522841) (lf 3522841))) (node (node (lf 1812111379) (lf 8043555118842196099096) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124557991190806554) (lf 1026926274868314176) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 61029808136231) (lf 972870987395973132) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195205) (lf 8560226106682844512324) (lf 3195205) (lf 3195205))) (node (node (lf 120407194837147) (lf 85767679016988) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033746499) (lf 1103490770289606676) (lf 5033746499) (lf 5033746499)) (node (lf 7449944113) (lf 891795194289324054) (lf 7449944113) (lf 7449944113)) (lf 3391869)) (node (node (lf 15235080355) (lf 704596) (lf 15235080355) (lf 15235080355)) (node (lf 14832672909) (lf 882782497342062600) (lf 14832672909) (lf 14832672909)) (node (lf 1007675) (lf 7453340374375221149722) (lf 1007675) (lf 1007675)) (lf 11543863340))) (node (node (node (lf 1400971) (lf 119852807913483) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 126450682888246) (lf 12819226791) (lf 12819226791)) (node (lf 1144037465285836958) (lf 111063023042568) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3178789) (lf 1044953871946678310) (lf 3178789) (lf 3178789))) (node (node (lf 1946361877) (lf 94568469331996) (lf 1946361877) (lf 1946361877)) (node (lf 12685107357) (lf 136347495612488) (lf 12685107357) (lf 12685107357)) (node (lf 8781695141208057757862) (lf 828744804740546580) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490133)) (node (node (lf 1279039888305635340) (lf 105564659515436) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11953940559313576148996) (lf 792723702625468452) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1007667) (lf 7305703369191469744150) (lf 1007667) (lf 1007667)) (lf 102263641554955)) (node (node (lf 10846928735012479320070) (lf 136354072559706) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893198023) (lf 936830091722391560) (lf 13893198023) (lf 13893198023)) (node (lf 17249067199) (lf 891806189405683744) (lf 17249067199) (lf 17249067199)) (lf 15033491552))))) (node (node (node (node (node (lf 286725) (lf 15436144742) (lf 286725) (lf 286725)) (node (lf 1035923583015338118) (lf 139653010145376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1958095) (lf 82465519747080) (lf 1958095) (lf 1958095)) (node (lf 1153061708850118846) (lf 104465953177632) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 9887652990688889487364) (lf 136348770959444) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4362477613) (lf 136347495596086) (lf 4362477613) (lf 4362477613)) (node (lf 23623114784) (lf 891817184522125320) (lf 23623114784) (lf 23623114784)) (node (lf 3211559) (lf 7453376411968333201450) (lf 3211559) (lf 3211559))) (node (node (lf 5704425477) (lf 10469670940) (lf 5704425477) (lf 5704425477)) (node (lf 1564735) (lf 1117018059967332424) (lf 1564735) (lf 1564735)) (node (lf 7047274597) (lf 6125012668180596998164) (lf 7047274597) (lf 7047274597)) (lf 3490135)) (node (node (lf 103914386186381) (lf 123156845821996) (lf 103914386186381) (lf 103914386186381)) (node (lf 47833655337027) (lf 1044925281758674980) (lf 47833655337027) (lf 47833655337027)) (node (lf 2023669) (lf 891813891356016662) (lf 2023669) (lf 2023669)) (lf 702645106632753163))) (node (node (node (lf 1204363) (lf 981879282806915083) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 8412553061706957799468) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 891797393312530440) (lf 14698569875) (lf 14698569875)) (node (lf 3482023) (lf 118761215098912) (lf 3482023) (lf 3482023))) (node (node (lf 1695889) (lf 1144037459110920203) (lf 1695889) (lf 1695889)) (node (lf 3959873587) (lf 1144050653250650166) (lf 3959873587) (lf 3959873587)) (node (lf 1876195) (lf 6272559594774731063308) (lf 1876195) (lf 1876195)) (node (lf 3309873) (lf 8560226095687728234544) (lf 3309873) (lf 3309873))) (node (node (lf 84023517546408279848181766) (lf 864776894657511452) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 140200551866543) (lf 1026943867054456918) (lf 140200551866543) (lf 140200551866543)) (node (lf 16040878283) (lf 972867689397911572) (lf 16040878283) (lf 16040878283)) (lf 3506533)) (node (node (lf 10671579287) (lf 105565599039546) (lf 10671579287) (lf 10671579287)) (node (lf 57729796874311) (lf 114361558327376) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121147479) (lf 972891878788300822) (lf 8121147479) (lf 8121147479)) (lf 1035911486239457304))) (node (node (node (lf 4630683653) (lf 119852807667723) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 981879282807259180) (lf 95119232770189) (lf 95119232770189)) (node (lf 136354476007576) (lf 936838887815544840) (lf 136354476007576) (lf 136354476007576)) (node (lf 3260687) (lf 972885282657959972) (lf 3260687) (lf 3260687))) (node (node (lf 2214731785) (lf 102264782405656) (lf 2214731785) (lf 2214731785)) (node (lf 16644571321) (lf 1026922976333447226) (lf 16644571321) (lf 16644571321)) (node (lf 128108474425541) (lf 891789696731185164) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162431) (lf 972885284402790462) (lf 3162431) (lf 3162431))) (node (node (lf 119309428007061) (lf 9371783744745506291740) (lf 119309428007061) (lf 119309428007061)) (node (lf 141300197744825) (lf 111058929401864) (lf 141300197744825) (lf 141300197744825)) (node (lf 17114718439) (lf 7674737328758622568468) (lf 17114718439) (lf 17114718439)) (lf 3252619)) (node (node (lf 2617548835) (lf 126456722931776) (lf 2617548835) (lf 2617548835)) (node (lf 1794251) (lf 127557845344360) (lf 1794251) (lf 1794251)) (node (lf 136905775456473) (lf 6494019610548032061466) (lf 136905775456473) (lf 136905775456473)) (lf 85771235786780))) (node (node (node (lf 9739988966106397196292) (lf 105558753935371) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228243499) (lf 1026922976333217846) (lf 4228243499) (lf 4228243499)) (node (lf 1843421) (lf 118758664650760) (lf 1843421) (lf 1843421)) (node (lf 3375389) (lf 7305766428382346068006) (lf 3375389) (lf 3375389))) (node (node (lf 10134659219) (lf 1008889885857595416) (lf 10134659219) (lf 10134659219)) (node (lf 103916399583387) (lf 8412697187890150195264) (lf 103916399583387) (lf 103916399583387)) (node (lf 128108608643271) (lf 1044936278015803404) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408201) (lf 8560226107782356140102) (lf 3408201) (lf 3408201))) (node (node (lf 120409073901723) (lf 981870486714236956) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161584323) (lf 134704671146006) (lf 14161584323) (lf 14161584323)) (node (lf 7047094321) (lf 7674584207470803320854) (lf 7047094321) (lf 7047094321)) (lf 3539325)) (node (node (lf 6778363941) (lf 16643981396) (lf 6778363941) (lf 6778363941)) (node (lf 120960239304844) (lf 675621309442588680) (lf 120960239304844) (lf 120960239304844)) (node (lf 2105533) (lf 972886381498515482) (lf 2105533) (lf 2105533)) (lf 12483387450)))) (node (node (node (node (lf 548883) (lf 16643981323) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 136354877866086) (lf 1400875) (lf 1400875)) (node (lf 6510223433) (lf 792716001010696200) (lf 6510223433) (lf 6510223433)) (node (lf 17249018081) (lf 14497021984) (lf 17249018081) (lf 17249018081))) (node (node (lf 95118293049477) (lf 123151745466379) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751766673) (lf 125351037157430) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101305041) (lf 936856480001851400) (lf 15101305041) (lf 15101305041)) (node (lf 3195179) (lf 855785096081817648) (lf 3195179) (lf 3195179))) (node (node (lf 702645114753925252) (lf 125354795368476) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 69823350956087) (lf 136347495612500) (lf 69823350956087) (lf 69823350956087)) (node (lf 7047274569) (lf 7453178241490100633620) (lf 7047274569) (lf 7047274569)) (lf 3490139)) (node (node (lf 990878240020267148) (lf 139649520484396) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56630687899719) (lf 101166210834470) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023651) (lf 7305766419586253045782) (lf 2023651) (lf 2023651)) (lf 774702701744422923))) (node (node (node (lf 1597587) (lf 1116987274648551468) (lf 1597587) (lf 1597587)) (node (lf 59926403964965) (lf 94563637723180) (lf 59926403964965) (lf 59926403964965)) (node (lf 1531270608053633044) (lf 90162369658888) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211529) (lf 7305658340891777351716) (lf 3211529) (lf 3211529))) (node (node (lf 1302663) (lf 1144039658134208523) (lf 1302663) (lf 1302663)) (node (lf 20669939748) (lf 8412580091001303466042) (lf 20669939748) (lf 20669939748)) (node (lf 15504007363) (lf 8559955859918876213260) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 1044939579503476798) (lf 3473717) (lf 3473717))) (node (node (lf 83573018345606) (lf 981870486713974812) (lf 83573018345606) (lf 83573018345606)) (node (lf 1144019871287689374) (lf 9150612001129799385178) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15973761226) (lf 7674593213570546450452) (lf 15973761226) (lf 15973761226)) (lf 3457383)) (node (node (lf 1302679) (lf 119859250413626) (lf 1302679) (lf 1302679)) (node (lf 44535120437257) (lf 1103490773510832196) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523800631) (lf 891797393312579610) (lf 8523800631) (lf 8523800631)) (lf 10470121500))) (node (node (node (lf 11074183301) (lf 136348502523958) (lf 11074183301) (lf 11074183301)) (node (lf 103915460010125) (lf 8412697176895033917484) (lf 103915460010125) (lf 103915460010125)) (node (lf 1558312547387064346) (lf 792724797103849480) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3162391) (lf 828759099599880230) (lf 3162391) (lf 3162391))) (node (node (lf 5436088337) (lf 10201251864) (lf 5436088337) (lf 5436088337)) (node (lf 1531963) (lf 9150566947541339553850) (lf 1531963) (lf 1531963)) (node (lf 1099005867797004452) (lf 6272640659568023879692) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3408193) (lf 972891881472655422) (lf 3408193) (lf 3408193))) (node (node (lf 118759605084308) (lf 9371810766343270563868) (lf 118759605084308) (lf 118759605084308)) (node (lf 869299194305118384) (lf 134705744510984) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17114718383) (lf 8560226080294565445652) (lf 17114718383) (lf 17114718383)) (lf 3449251)) (node (node (lf 6644097059) (lf 704584) (lf 6644097059) (lf 6644097059)) (node (lf 14027415693) (lf 693631310173929480) (lf 14027415693) (lf 14027415693)) (node (lf 136904835801273) (lf 8781415875692177211418) (lf 136904835801273) (lf 136904835801273)) (lf 1008892087498440732))) (node (node (node (lf 1138699) (lf 1026926274868150283) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 981890277923356726) (lf 11879702699) (lf 11879702699)) (node (lf 17114603727) (lf 909823886718533640) (lf 17114603727) (lf 17114603727)) (node (lf 3490077) (lf 972885282792177702) (lf 3490077) (lf 3490077))) (node (node (lf 10403111059) (lf 981868287690965016) (lf 10403111059) (lf 10403111059)) (node (lf 855787295844221098) (lf 5772050504) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 135805324288199) (lf 7674737324360576057356) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244363) (lf 1044953874765250640) (lf 3244363) (lf 3244363))) (node (node (lf 8043618172539877081226) (lf 8412697168098940895260) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235342531) (lf 108859906113568) (lf 15235342531) (lf 15235342531)) (node (lf 1657384043480219696) (lf 7231871356900223533078) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 3441023)) (node (node (lf 94569074278532) (lf 15301640278) (lf 94569074278532) (lf 94569074278532)) (node (lf 5302214727) (lf 747678904554258440) (lf 5302214727) (lf 5302214727)) (node (lf 140753864720572) (lf 891802890870751264) (lf 140753864720572) (lf 140753864720572)) (lf 1105992)))) (node (node (node (node (lf 1138821) (lf 94567328563244) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 94563637575724) (lf 11745468587) (lf 11745468587)) (node (lf 15101206673) (lf 909809593067159560) (lf 15101206673) (lf 15101206673)) (node (lf 3162371) (lf 891820483057057824) (lf 3162371) (lf 3162371))) (node (node (lf 6346382602072256233604) (lf 136347495612427) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 864788446912544912) (lf 1008926169741606966) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709890961617) (lf 118760543928328) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391789) (lf 1044936280431722544) (lf 3391789) (lf 3391789))) (node (node (lf 85772108734596) (lf 774704901438930972) (lf 85772108734596) (lf 85772108734596)) (node (lf 69823216672799) (lf 1144034160575987796) (lf 69823216672799) (lf 69823216672799)) (node (lf 66527500738633) (lf 101165002129428) (lf 66527500738633) (lf 66527500738633)) (lf 3408225)) (node (node (lf 990895282651824268) (lf 688182) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 113263053914246) (lf 1103478677137915946) (lf 113263053914246) (lf 113263053914246)) (node (lf 1859763) (lf 7674728322658879438870) (lf 1859763) (lf 1859763)) (lf 83571944095768))) (node (node (node (lf 872488965) (lf 102258474139659) (lf 872488965) (lf 872488965)) (node (lf 11068532859376786292772) (lf 1026915279751938092) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1540295949585891398) (lf 107756703186952) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3178765) (lf 7305703376888051138596) (lf 3178765) (lf 3178765))) (node (node (lf 1695903) (lf 702645108377616408) (lf 1695903) (lf 1695903)) (node (lf 30239992635415) (lf 1035930175722291258) (lf 30239992635415) (lf 30239992635415)) (node (lf 1876069) (lf 972859992279531532) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 118760410644548) (lf 3408183) (lf 3408183))) (node (node (lf 18143619768341) (lf 1116978477548355612) (lf 18143619768341) (lf 18143619768341)) (node (lf 1581121) (lf 81372115009544) (lf 1581121) (lf 1581121)) (node (lf 130857051963562) (lf 882806691967041556) (lf 130857051963562) (lf 130857051963562)) (lf 3441009)) (node (node (lf 53328528777241) (lf 136351925076026) (lf 53328528777241) (lf 53328528777241)) (node (lf 12101532530700077023240) (lf 1103496271203270726) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 17114800375) (lf 6493992588950267789338) (lf 17114800375) (lf 17114800375)) (lf 85765531074567))) (node (node (node (lf 73735) (lf 102263910203450) (lf 73735) (lf 73735)) (node (lf 846771849111306380) (lf 8412724198492798189612) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14832853147) (lf 891803990382395400) (lf 14832853147) (lf 14832853147)) (node (lf 3293463) (lf 855785095410728998) (lf 3293463) (lf 3293463))) (node (node (lf 14027202705) (lf 126454038577176) (lf 14027202705) (lf 14027202705)) (node (lf 11585104751532957909018) (lf 105558754000960) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892455) (lf 7674593209172499939340) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 972886384317087812) (lf 3522881) (lf 3522881))) (node (node (lf 85232590831888008332066826) (lf 1026906483658915868) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1153027620096901296) (lf 134702523645972) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7449976913) (lf 7674539171474529533974) (lf 7449976913) (lf 7449976913)) (lf 3187075)) (node (node (lf 15235063971) (lf 15435874376) (lf 15235063971) (lf 15235063971)) (node (lf 14832771269) (lf 765688905285599240) (lf 14832771269) (lf 14832771269)) (node (lf 9187586568371679461560) (lf 891813891624452122) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 1116978477548142603))) (node (node (node (lf 614411) (lf 139646433034251) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 5771952182) (lf 11745452199) (lf 11745452199)) (node (lf 139653010899150) (lf 104465953177608) (lf 139653010899150) (lf 139653010899150)) (node (lf 3244321) (lf 8560181054193896308774) (lf 3244321) (lf 3244321))) (node (node (lf 14161240211) (lf 981868287690981400) (lf 14161240211) (lf 14161240211)) (node (lf 855786745484361882) (lf 126450682986568) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 131407143297191) (lf 1044953870201847820) (lf 131407143297191) (lf 131407143297191)) (lf 3375445)) (node (node (lf 15944730714125) (lf 9371972895929856196636) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734143692867) (lf 127551604064288) (lf 46734143692867) (lf 46734143692867)) (node (lf 974899) (lf 7305676347593705472022) (lf 974899) (lf 974899)) (lf 1105931)) (node (node (lf 125355869642884) (lf 123159932829786) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027448519) (lf 882786895388639240) (lf 14027448519) (lf 14027448519)) (node (lf 1720444884832141374) (lf 891803990382395424) (lf 1720444884832141374) (lf 1720444884832141374)) (lf 688139)))) (node (node (node (node (lf 1138823) (lf 94567060373548) (lf 1138823) (lf 1138823)) (node (lf 12550791339) (lf 1035922479140749356) (lf 12550791339) (lf 12550791339)) (node (lf 6107603027) (lf 84664543035400) (lf 6107603027) (lf 6107603027)) (node (lf 3293443) (lf 909835981346619424) (lf 3293443) (lf 3293443))) (node (node (lf 1187979) (lf 1117012563684425818) (lf 1187979) (lf 1187979)) (node (lf 450611) (lf 1035953265466703926) (lf 450611) (lf 450611)) (node (lf 6913040483) (lf 1044949469739221000) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 972885283463266352) (lf 3178801) (lf 3178801))) (node (node (lf 47832447000599) (lf 8043555121041219354652) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115691405471) (lf 1144050653250650196) (lf 106115691405471) (lf 106115691405471)) (node (lf 136355080093924) (lf 1044916484389994516) (lf 136355080093924) (lf 136355080093924)) (lf 3375461)) (node (node (lf 4228128799) (lf 15301640246) (lf 4228128799) (lf 4228128799)) (node (lf 1035941177349128326) (lf 1103496269726875696) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007269) (lf 7674737329858134196246) (lf 2007269) (lf 2007269)) (lf 981868287690473483))) (node (node (node (lf 1409392645) (lf 5637586955) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 1026915279752036396) (lf 97318390292645) (lf 97318390292645)) (node (lf 16644833497) (lf 14495776776) (lf 16644833497) (lf 16644833497)) (node (lf 3293453) (lf 891813892295540772) (lf 3293453) (lf 3293453))) (node (node (lf 1140957193) (lf 8486204919017992585240) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578646) (lf 1026922976333430842) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 13134568226422340206660) (lf 7305604284502109274124) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3440955) (lf 118761215950928) (lf 3440955) (lf 3440955))) (node (node (lf 1261025489527685140) (lf 8043618171436002656284) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 175926222913568) (lf 134701985955848) (lf 175926222913568) (lf 175926222913568)) (node (lf 1957999) (lf 1071957876316946452) (lf 1957999) (lf 1957999)) (lf 3359091)) (node (node (lf 87046200935750735069642768) (lf 12885606464) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14698537163) (lf 118761215451216) (lf 14698537163) (lf 14698537163)) (node (lf 206716307161192) (lf 7305658335394219212826) (lf 206716307161192) (lf 206716307161192)) (lf 85766739034123))) (node (node (node (lf 1237127) (lf 1116994970222805003) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 102259413696566) (lf 3288719399) (lf 3288719399)) (node (lf 990912328639266970) (lf 1071947978161569800) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162395) (lf 936849888703545382) (lf 3162395) (lf 3162395))) (node (node (lf 5570207763) (lf 8412490000317058220056) (lf 5570207763) (lf 5570207763)) (node (lf 105016045559987) (lf 1144019866924777536) (lf 105016045559987) (lf 105016045559987)) (node (lf 65427854647335) (lf 7305703363693911605260) (lf 65427854647335) (lf 65427854647335)) (node (lf 3227973) (lf 1044953873959944260) (lf 3227973) (lf 3227973))) (node (node (lf 102814874558611) (lf 981870486714220572) (lf 102814874558611) (lf 102814874558611)) (node (lf 5570617411) (lf 891794098334777364) (lf 5570617411) (lf 5570617411)) (node (lf 7449747505) (lf 936831191234117654) (lf 7449747505) (lf 7449747505)) (lf 3416479)) (node (node (lf 12013887651) (lf 14630469716) (lf 12013887651) (lf 12013887651)) (node (lf 120960239354052) (lf 891789696731021320) (lf 120960239354052) (lf 120960239354052)) (node (lf 1007725) (lf 7305793443383040573466) (lf 1007725) (lf 1007725)) (lf 1105974))) (node (node (node (lf 1663115) (lf 125351037141003) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 139646433034294) (lf 16040452263) (lf 16040452263)) (node (lf 139653010800798) (lf 114361557975048) (lf 139653010800798) (lf 139653010800798)) (node (lf 3195173) (lf 7305703380186586021930) (lf 3195173) (lf 3195173))) (node (node (lf 46731190542357) (lf 10469425180) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953559213) (lf 1026940568519524424) (lf 12953559213) (lf 12953559213)) (node (lf 9076843046387410583718) (lf 7305586274501646270484) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539285)) (node (node (lf 1279038238836817932) (lf 11543314476) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15369543875) (lf 1103490771363348516) (lf 15369543875) (lf 15369543875)) (node (lf 811091) (lf 7674638250666331865110) (lf 811091) (lf 811091)) (lf 105562176487435)) (node (node (lf 10847144907794593103878) (lf 139652607492186) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695947) (lf 118757188075528) (lf 1695947) (lf 1695947)) (node (lf 17114783983) (lf 101166881308704) (lf 17114783983) (lf 17114783983)) (lf 15033524320))))) (node (node (node (node (node (lf 548869) (lf 15435874315) (lf 548869) (lf 548869)) (node (lf 126455045701766) (lf 126459138850916) (lf 126455045701766) (lf 126455045701766)) (node (lf 1712209) (lf 738672804676943880) (lf 1712209) (lf 1712209)) (node (lf 17249067257) (lf 107764488110112) (lf 17249067257) (lf 17249067257))) (node (node (lf 95118293082253) (lf 139646433132555) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288702993) (lf 139646433132598) (lf 3288702993) (lf 3288702993)) (node (lf 193520556703776) (lf 936853181466918920) (lf 193520556703776) (lf 193520556703776)) (node (lf 3227943) (lf 7674737340853250474026) (lf 3227943) (lf 3227943))) (node (node (lf 83418980732527781374738436) (lf 10469687324) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738356244535) (lf 1144040757645852744) (lf 35738356244535) (lf 35738356244535)) (node (lf 66527500755045) (lf 6272586620770541846548) (lf 66527500755045) (lf 66527500755045)) (lf 3359067)) (node (node (lf 121506572230797) (lf 125355869110316) (lf 121506572230797) (lf 121506572230797)) (node (lf 56629748359235) (lf 1103512761596231716) (lf 56629748359235) (lf 56629748359235)) (node (lf 2007267) (lf 936849887629803542) (lf 2007267) (lf 2007267)) (lf 702645114081869848))) (node (node (node (lf 1335435) (lf 981879286095626284) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 864785691287486508) (lf 26941055131661) (lf 26941055131661)) (node (lf 119860928987282) (lf 909811792090447880) (lf 119860928987282) (lf 119860928987282)) (node (lf 3514795) (lf 1044949469739221024) (lf 3514795) (lf 3514795))) (node (node (lf 1302667) (lf 1117018060974129252) (lf 1302667) (lf 1302667)) (node (lf 12550824099) (lf 864793388674187322) (lf 12550824099) (lf 12550824099)) (node (lf 15369789635) (lf 828743704692031500) (lf 15369789635) (lf 15369789635)) (node (lf 3375413) (lf 1044953872617766960) (lf 3375413) (lf 3375413))) (node (node (lf 84023517546408279781031942) (lf 85766739247132) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140200551866527) (lf 1144040757645852758) (lf 140200551866527) (lf 140200551866527)) (node (lf 16040878251) (lf 8560027921910960783380) (lf 16040878251) (lf 16040878251)) (lf 3539301)) (node (node (lf 12819095707) (lf 12482838586) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453641) (lf 134705745166440) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121147447) (lf 8560226081394077073430) (lf 8121147447) (lf 8121147447)) (lf 1116976279532273688))) (node (node (node (lf 10000375941) (lf 123151745204235) (lf 10000375941) (lf 10000375941)) (node (lf 103915460059277) (lf 1026915279752052780) (lf 103915460059277) (lf 103915460059277)) (node (lf 136354476007576) (lf 118758261948424) (lf 136354476007576) (lf 136354476007576)) (node (lf 3293455) (lf 7674737337554715590692) (lf 3293455) (lf 3293455))) (node (node (lf 3288473609) (lf 105563317338136) (lf 3288473609) (lf 3288473609)) (node (lf 16644513944) (lf 1116994970223034426) (lf 16644513944) (lf 16644513944)) (node (lf 125909316706469) (lf 118756651302924) (lf 125909316706469) (lf 125909316706469)) (node (lf 3309887) (lf 7453376422963449479230) (lf 3309887) (lf 3309887))) (node (node (lf 101165338640532) (lf 864776895194464284) (lf 101165338640532) (lf 101165338640532)) (node (lf 141300197744817) (lf 134704133701640) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040911055) (lf 972886381095862292) (lf 16040911055) (lf 16040911055)) (lf 3375481)) (node (node (lf 2885984291) (lf 136352327729216) (lf 2885984291) (lf 2885984291)) (node (lf 14698504387) (lf 1103512766159634536) (lf 14698504387) (lf 14698504387)) (node (lf 136905775325369) (lf 7010528444612839030810) (lf 136905775325369) (lf 136905775325369)) (lf 85770967367708))) (node (node (node (lf 79791760533807327459983364) (lf 105558888153099) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228243495) (lf 1116994970222805046) (lf 4228243495) (lf 4228243495)) (node (lf 15101304989) (lf 101166881308680) (lf 15101304989) (lf 15101304989)) (node (lf 3391773) (lf 972881984257245222) (lf 3391773) (lf 3391773))) (node (node (lf 10403094675) (lf 1035911484024471576) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276715) (lf 8486529200181396406336) (lf 105015911276715) (lf 105015911276715)) (node (lf 135805726957799) (lf 7305766414088694906892) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457353) (lf 1044953874094161990) (lf 3457353) (lf 3457353))) (node (node (lf 6862900449933387776138) (lf 1026906483659030556) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235326147) (lf 1103509462121775126) (lf 15235326147) (lf 15235326147)) (node (lf 1657385143260479568) (lf 972867689532129302) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3359103)) (node (node (lf 10773348923200854310916) (lf 17046683732) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436465227) (lf 693635708220506120) (lf 5436465227) (lf 5436465227)) (node (lf 2007261) (lf 972888580521803802) (lf 2007261) (lf 2007261)) (lf 12886007872)))) (node (node (node (node (lf 548899) (lf 16644137080) (lf 548899) (lf 548899)) (node (lf 90067113590792198824411146) (lf 139654620758136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750363153) (lf 101165136265224) (lf 53331750363153) (lf 53331750363153)) (node (lf 17249018049) (lf 127555697704992) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537246853) (lf 125351037157387) (lf 10537246853) (lf 10537246853)) (node (lf 864788446912544912) (lf 126450683002934) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101272273) (lf 118760409694216) (lf 15101272273) (lf 15101272273)) (node (lf 3244331) (lf 891813893100847152) (lf 3244331) (lf 3244331))) (node (node (lf 85772108734610) (lf 126454307012636) (lf 85772108734610) (lf 85772108734610)) (node (lf 34638576148527) (lf 1026940568519524436) (lf 34638576148527) (lf 34638576148527)) (node (lf 66527500755017) (lf 7674539170375017906196) (lf 66527500755017) (lf 66527500755017)) (lf 3539291)) (node (node (lf 990895282651873428) (lf 12482723894) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 56630687883331) (lf 1103490771497566246) (lf 56630687883331) (lf 56630687883331)) (node (lf 2023635) (lf 7674701301061115166742) (lf 2023635) (lf 2023635)) (lf 837753097467133963))) (node (node (node (lf 1597603) (lf 1116987273641295883) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 94563771940908) (lf 26941055082509) (lf 26941055082509)) (node (lf 186922681532436) (lf 91262015504392) (lf 186922681532436) (lf 186922681532436)) (node (lf 3227913) (lf 972868789983297572) (lf 3227913) (lf 3227913))) (node (node (lf 1433735) (lf 1117019160485757030) (lf 1433735) (lf 1433735)) (node (lf 20669939732) (lf 9150449853951027707962) (lf 20669939732) (lf 20669939732)) (node (lf 15504007331) (lf 7231799293808627335180) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 1071961177267748926) (lf 3506485) (lf 3506485))) (node (node (lf 86871620378758) (lf 1008892084880850972) (lf 86871620378758) (lf 86871620378758)) (node (lf 9371810785588751483038) (lf 8486529217773582450784) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15973761194) (lf 7305676346494193844244) (lf 15973761194) (lf 15973761194)) (lf 3285391)) (node (node (lf 1564831) (lf 123157785346106) (lf 1564831) (lf 1564831)) (node (lf 57729259970569) (lf 1103496271069052996) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798679) (lf 909811792090497050) (lf 7986798679) (lf 7986798679)) (lf 774704906874748956))) (node (node (node (lf 13221666949) (lf 864793387331960843) (lf 13221666949) (lf 13221666949)) (node (lf 846773498580123812) (lf 8486484153190006341676) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1558312547386998810) (lf 101166210138120) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3211543) (lf 7305703377987562766374) (lf 3211543) (lf 3211543))) (node (node (lf 5436219409) (lf 119856968712216) (lf 5436219409) (lf 5436219409)) (node (lf 34638576050203) (lf 9371927876426256826426) (lf 34638576050203) (lf 34638576050203)) (node (lf 9003056068993060733092) (lf 828753600296828940) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440961) (lf 8560226103384309628990) (lf 3440961) (lf 3440961))) (node (node (lf 1269787) (lf 85767544700956) (lf 1269787) (lf 1269787)) (node (lf 1153027620231151800) (lf 1103490769752735756) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140203773452463) (lf 1044953870738718740) (lf 140203773452463) (lf 140203773452463)) (lf 3473785)) (node (node (lf 11208532131) (lf 14630469704) (lf 11208532131) (lf 11208532131)) (node (lf 14832722117) (lf 76967961526280) (lf 14832722117) (lf 14832722117)) (node (lf 9445854497302812360920) (lf 7305703371390492999706) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 1008892084880637963))) (node (node (node (lf 106507) (lf 1116998269764829248) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 1026926274868150326) (lf 11879702695) (lf 11879702695)) (node (lf 17114603679) (lf 936845484885409800) (lf 17114603679) (lf 17114603679)) (node (lf 3522845) (lf 7453376409769309945894) (lf 3522845) (lf 3522845))) (node (node (lf 12013723795) (lf 1026904284635758616) (lf 12013723795) (lf 12013723795)) (node (lf 855787295844221082) (lf 119852807913544) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 128108608413863) (lf 972886380558991372) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342667) (lf 1071975472529522768) (lf 3342667) (lf 3342667))) (node (node (lf 1286173) (lf 8486484144393913319452) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 134704133701664) (lf 14161633475) (lf 14161633475)) (node (lf 1007735) (lf 7305658333195195957270) (lf 1007735) (lf 1007735)) (lf 3506559)) (node (node (lf 125355869642914) (lf 15435874390) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449731147) (lf 792714901499052040) (lf 7449731147) (lf 7449731147)) (node (lf 2089087) (lf 118758261948448) (lf 2089087) (lf 2089087)) (lf 1138760)))) (node (node (node (node (lf 1204357) (lf 837764092583575563) (lf 1204357) (lf 1204357)) (node (lf 102815948431523) (lf 94563771793452) (lf 102815948431523) (lf 102815948431523)) (node (lf 123159329751184) (lf 936831191234035720) (lf 123159329751184) (lf 123159329751184)) (node (lf 3187075) (lf 936856480001851424) (lf 3187075) (lf 3187075))) (node (node (lf 385035) (lf 139647037456470) (lf 385035) (lf 385035)) (node (lf 105564995960976) (lf 1026940568519524406) (lf 105564995960976) (lf 105564995960976)) (node (lf 141302345441489) (lf 1044943972181000200) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440941) (lf 7305766433879904206896) (lf 3440941) (lf 3440941))) (node (node (lf 1237015) (lf 7084324429206577840156) (lf 1237015) (lf 1237015)) (node (lf 96111964126363120197550110) (lf 1035953265466703956) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8121032777) (lf 891794094777696276) (lf 8121032777) (lf 8121032777)) (lf 3440993)) (node (node (lf 1302559) (lf 704566) (lf 1302559) (lf 1302559)) (node (lf 1035941177349128326) (lf 1103509463463952426) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1728691) (lf 972885281718435862) (lf 1728691) (lf 1728691)) (lf 83568521052171))) (node (node (node (lf 1409359877) (lf 102263909990454) (lf 1409359877) (lf 1409359877)) (node (lf 11068532859376786292748) (lf 1035922479140896812) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1540295949585891350) (lf 108856349032456) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3195149) (lf 7674638258362913259556) (lf 3195149) (lf 3195149))) (node (node (lf 1695919) (lf 702645109585575960) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 102260353433658) (lf 34638307581975) (lf 34638307581975)) (node (lf 59930162520133) (lf 6051225687487578062860) (lf 59930162520133) (lf 59930162520133)) (node (lf 3424567) (lf 936857586492899398) (lf 3424567) (lf 3424567))) (node (node (lf 13745439023113) (lf 1144000075715231772) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356162593) (lf 134700240912392) (lf 35738356162593) (lf 35738356162593)) (node (lf 893029) (lf 891813891221798932) (lf 893029) (lf 893029)) (lf 3457393)) (node (node (lf 53330676293661) (lf 139650460008506) (lf 53330676293661) (lf 53330676293661)) (node (lf 1663051) (lf 134704671539270) (lf 1663051) (lf 1663051)) (node (lf 16712130791) (lf 7305649328194964455450) (lf 16712130791) (lf 16712130791)) (lf 85765531074571))) (node (node (node (lf 188423) (lf 102260353220619) (lf 188423) (lf 188423)) (node (lf 846773498580074636) (lf 9150611975841031946284) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698569931) (lf 909818389160312840) (lf 14698569931) (lf 14698569931)) (node (lf 3326231) (lf 882806693175001126) (lf 3326231) (lf 3326231))) (node (node (lf 114361021636748) (lf 136349643374616) (lf 114361021636748) (lf 114361021636748)) (node (lf 11585104751532957843482) (lf 981890277923422272) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 57731273252903) (lf 972868788372684812) (lf 57731273252903) (lf 57731273252903)) (node (lf 3547567) (lf 8560181070686570725444) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957989897410068490) (lf 1035913683047874588) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 101165002874900) (lf 4765294659) (lf 4765294659)) (node (lf 7449976881) (lf 972862191973908502) (lf 7449976881) (lf 7449976881)) (lf 3219847)) (node (node (lf 11476983971) (lf 16643981384) (lf 11476983971) (lf 11476983971)) (node (lf 14027366541) (lf 792710503452475400) (lf 14027366541) (lf 14027366541)) (node (lf 1040507) (lf 909828290133966874) (lf 1040507) (lf 1040507)) (lf 11543830572))) (node (node (node (lf 1155211) (lf 5772050443) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 119852807815222) (lf 12819226795) (lf 12819226795)) (node (lf 123159933730974) (lf 107764488110088) (lf 123159933730974) (lf 123159933730974)) (node (lf 3277089) (lf 972891879862042662) (lf 3277089) (lf 3277089))) (node (node (lf 1220629) (lf 1143997876692238360) (lf 1220629) (lf 1220629)) (node (lf 12953559227) (lf 136347495596104) (lf 12953559227) (lf 12953559227)) (node (lf 9076870068535266394310) (lf 5682272796012252938260) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391829)) (node (node (lf 18143888187405) (lf 11543167020) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 1103473179177041956) (lf 55531042054213) (lf 55531042054213)) (node (lf 1007715) (lf 828759098526138390) (lf 1007715) (lf 1007715)) (lf 94567060045835)) (node (node (lf 1368103) (lf 125358956118106) (lf 1368103) (lf 1368103)) (node (lf 1712335) (lf 891794094777597960) (lf 1712335) (lf 1712335)) (node (lf 17249067247) (lf 936839987327189024) (lf 17249067247) (lf 17249067247)) (lf 1106006)))) (node (node (node (node (lf 1204359) (lf 94563637493771) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 1116987273641377836) (lf 12550758563) (lf 12550758563)) (node (lf 6107619411) (lf 747682203089190920) (lf 6107619411) (lf 6107619411)) (node (lf 3318163) (lf 936857579513495584) (lf 3318163) (lf 3318163))) (node (node (lf 1187975) (lf 1144034160575987723) (lf 1187975) (lf 1187975)) (node (lf 483379) (lf 1117018059967332406) (lf 483379) (lf 483379)) (node (lf 6913024067) (lf 1071971067906097160) (lf 6913024067) (lf 6913024067)) (node (lf 3211569) (lf 7674737344151785357360) (lf 3211569) (lf 3211569))) (node (node (lf 47832447049751) (lf 8412490002516081475612) (lf 47832447049751) (lf 47832447049751)) (node (lf 140200686117051) (lf 1008926169741606998) (lf 140200686117051) (lf 140200686117051)) (node (lf 15638249700) (lf 828752501322055700) (lf 15638249700) (lf 15638249700)) (lf 3391845)) (node (node (lf 2080595991) (lf 15435874358) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453701) (lf 118759067967536) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023543) (lf 972886381230080022) (lf 2023543) (lf 2023543)) (lf 981868290979348504))) (node (node (node (lf 2483134469) (lf 9328820278) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511147) (lf 1035922479140995116) (lf 103915728511147) (lf 103915728511147)) (node (lf 15034163352) (lf 127550328406024) (lf 15034163352) (lf 15034163352)) (node (lf 3162383) (lf 936849888569327652) (lf 3162383) (lf 3162383))) (node (node (lf 2214731789) (lf 9371648634557661675544) (lf 2214731789) (lf 2214731789)) (node (lf 11437512780695877238806) (lf 1035930175722389562) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 13134568226422340206628) (lf 7453178237092054122508) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3473723) (lf 1044949475108126800) (lf 3473723) (lf 3473723))) (node (node (lf 101715094462613) (lf 8264979100320919928860) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115691421881) (lf 16443179016) (lf 106115691421881) (lf 106115691421881)) (node (lf 8523735143) (lf 7305793440084505690132) (lf 8523735143) (lf 8523735143)) (lf 3391859)) (node (node (lf 87046201075363972919787536) (lf 119859653066816) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1695947) (lf 1103509466014089296) (lf 1695947) (lf 1695947)) (node (lf 206716307161192) (lf 7453232287984164061210) (lf 206716307161192) (lf 206716307161192)) (lf 85771235688476))) (node (node (node (lf 1368199) (lf 1144016568389681163) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 102260219002934) (lf 4228259887) (lf 4228259887)) (node (lf 15101305051) (lf 101166478606344) (lf 15101305051) (lf 15101305051)) (node (lf 3195163) (lf 118759605190694) (lf 3195163) (lf 3195163))) (node (node (lf 1812127763) (lf 8486276976612030644248) (lf 1812127763) (lf 1812127763)) (node (lf 105016045559979) (lf 981890277923536960) (lf 105016045559979) (lf 105016045559979)) (node (lf 108203214782563847118798918) (lf 7674638245168773726220) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162439) (lf 1071975471724216388) (lf 3162439) (lf 3162439))) (node (node (lf 120407060603027) (lf 1026906483659014172) (lf 120407060603027) (lf 120407060603027)) (node (lf 6644359235) (lf 1103509461987557396) (lf 6644359235) (lf 6644359235)) (node (lf 7315726417) (lf 118757322391574) (lf 7315726417) (lf 7315726417)) (lf 3441021)) (node (node (lf 15235113123) (lf 15033172052) (lf 15235113123) (lf 15235113123)) (node (lf 114362766885004) (lf 909804095508938760) (lf 114362766885004) (lf 114362766885004)) (node (lf 25502367852) (lf 972885281986871322) (lf 25502367852) (lf 25502367852)) (lf 442379))) (node (node (node (lf 1155085) (lf 126452897726548) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 119852807913526) (lf 16040583343) (lf 16040583343)) (node (lf 139652608147614) (lf 14497021960) (lf 139652608147614) (lf 139652608147614)) (node (lf 3227941) (lf 972874287944171562) (lf 3227941) (lf 3227941))) (node (node (lf 5704458261) (lf 102265050841116) (lf 5704458261) (lf 5704458261)) (node (lf 12953559197) (lf 1117012562409111624) (lf 12953559197) (lf 12953559197)) (node (lf 9076870068535266164902) (lf 7674521155976508391444) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359063)) (node (node (lf 1279039888305586188) (lf 11543412780) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15369543813) (lf 1103496268921569316) (lf 15369543813) (lf 15369543813)) (node (lf 811059) (lf 972874286601994262) (lf 811059) (lf 811059)) (lf 9060401163)) (node (node (lf 88859811120685952352403462) (lf 125359358771296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714443) (lf 1044916484389896200) (lf 16040714443) (lf 16040714443)) (node (lf 140204310388927) (lf 891809487940616224) (lf 140204310388927) (lf 140204310388927)) (lf 15301927012))))) (node (node (node (node (node (lf 286731) (lf 15436177510) (lf 286731) (lf 286731)) (node (lf 126455515504774) (lf 136354743648356) (lf 126455515504774) (lf 126455515504774)) (node (lf 5436465225) (lf 747680004065902600) (lf 5436465225) (lf 5436465225)) (node (lf 17249067233) (lf 108863999754272) (lf 17249067233) (lf 17249067233))) (node (node (lf 10537279629) (lf 119852807929867) (lf 10537279629) (lf 10537279629)) (node (lf 11215908654132681342992) (lf 119852807929910) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 193520556703776) (lf 118760006991880) (lf 193520556703776) (lf 193520556703776)) (node (lf 3309863) (lf 972886382572257322) (lf 3309863) (lf 3309863))) (node (node (lf 86321931657363) (lf 119857237147676) (lf 86321931657363) (lf 86321931657363)) (node (lf 35738356244527) (lf 119852807929940) (lf 35738356244527) (lf 35738356244527)) (node (lf 57731273498697) (lf 828747003763834900) (lf 57731273498697) (lf 57731273498697)) (lf 3391835)) (node (node (lf 103914386137229) (lf 126455380754476) (lf 103914386137229) (lf 103914386137229)) (node (lf 47834058006599) (lf 1103478676869480486) (lf 47834058006599) (lf 47834058006599)) (node (lf 2007251) (lf 118759605059606) (lf 2007251) (lf 2007251)) (lf 10201653272))) (node (node (node (lf 1597579) (lf 1008900883591462956) (lf 1597579) (lf 1597579)) (node (lf 59926672416811) (lf 8043645201829859950636) (lf 59926672416811) (lf 59926672416811)) (node (lf 186922681647172) (lf 936833390257324040) (lf 186922681647172) (lf 186922681647172)) (node (lf 3383707) (lf 127557845188640) (lf 3383707) (lf 3383707))) (node (node (lf 1433739) (lf 1117018059967332363) (lf 1433739) (lf 1433739)) (node (lf 12550824083) (lf 864793388808405050) (lf 12550824083) (lf 12550824083)) (node (lf 15369789603) (lf 7305577262904345001996) (lf 15369789603) (lf 15369789603)) (node (lf 3391797) (lf 891817192172601406) (lf 3391797) (lf 3391797))) (node (node (lf 711652314142883974) (lf 85767544553500) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 864796144299262110) (lf 8412724223781565628506) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 16040681643) (lf 828753600833699860) (lf 16040681643) (lf 16040681643)) (lf 3359079)) (node (node (lf 1302683) (lf 12482936890) (lf 1302683) (lf 1302683)) (node (lf 57729259986953) (lf 127555697860712) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523800679) (lf 1044953870872936470) (lf 8523800679) (lf 8523800679)) (lf 10470088732))) (node (node (node (lf 11074117765) (lf 125351036895243) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511141) (lf 1035922479141011500) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794139) (lf 1044925280483049480) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 972886382169604132) (lf 3326223) (lf 3326223))) (node (node (lf 5435957257) (lf 10201137176) (lf 5435957257) (lf 5435957257)) (node (lf 136352328261784) (lf 1144016568389910586) (lf 136352328261784) (lf 136352328261784)) (node (lf 128108474179749) (lf 1044912086343483404) (lf 128108474179749) (lf 128108474179749)) (node (lf 3350935) (lf 7674737351848366751806) (lf 3350935) (lf 3350935))) (node (node (lf 118757524684948) (lf 8043645193033766928412) (lf 118757524684948) (lf 118757524684948)) (node (lf 106115557171377) (lf 114357464334344) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911023) (lf 8560181044298291658772) (lf 16040911023) (lf 16040911023)) (lf 3408249)) (node (node (lf 2886000675) (lf 139650862661696) (lf 2886000675) (lf 2886000675)) (node (lf 14027415749) (lf 666609712007053320) (lf 14027415749) (lf 14027415749)) (node (lf 141303956185305) (lf 7305676349792728727578) (lf 141303956185305) (lf 141303956185305)) (lf 85767678558219))) (node (node (node (lf 9740205138888510980100) (lf 981890277923356683) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468967) (lf 105558753935414) (lf 7449468967) (lf 7449468967)) (node (lf 1810589) (lf 882802288551657480) (lf 1810589) (lf 1810589)) (node (lf 3440925) (lf 7305793449980110340134) (lf 3440925) (lf 3440925))) (node (node (lf 12013707411) (lf 1143997876691976216) (lf 12013707411) (lf 12013707411)) (node (lf 105015911211163) (lf 9371972915721065496640) (lf 105015911211163) (lf 105015911211163)) (node (lf 131407277777095) (lf 972885281047347212) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162443) (lf 1071975471858434118) (lf 3162443) (lf 3162443))) (node (node (lf 8043492070650799079562) (lf 1035913683047989276) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624729795) (lf 1103490770692259866) (lf 13624729795) (lf 13624729795)) (node (lf 1657385143260479536) (lf 8560027923010472411158) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 3383707)) (node (node (lf 125905692565667) (lf 14630469718) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465223) (lf 81366008102920) (lf 5436465223) (lf 5436465223)) (node (lf 2007229) (lf 8560199061995336056858) (lf 2007229) (lf 2007229)) (lf 12885426187)))) (node (node (node (node (lf 77978150488493595035746308) (lf 17046683659) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994466657705893576714) (lf 837764092583657516) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12396644407632502259728) (lf 882787994900283400) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17248821441) (lf 891817184522125344) (lf 17248821441) (lf 17248821441))) (node (node (lf 11610988677) (lf 126452897726550) (lf 11610988677) (lf 11610988677)) (node (lf 105564995961004) (lf 136347495612470) (lf 105564995961004) (lf 105564995961004)) (node (lf 17248821465) (lf 1044942872669356040) (lf 17248821465) (lf 17248821465)) (node (lf 3260715) (lf 936849889374634032) (lf 3260715) (lf 3260715))) (node (node (lf 83572884127876) (lf 136349911810076) (lf 83572884127876) (lf 83572884127876)) (node (lf 69823216705591) (lf 1035947767908483156) (lf 69823216705591) (lf 69823216705591)) (node (lf 8121032805) (lf 8559982885914686996500) (lf 8121032805) (lf 8121032805)) (lf 3318163)) (node (node (lf 990895282651873420) (lf 12885426230) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 98531217785703672605851654) (lf 1103496269055787046) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023603) (lf 7305793441184017317910) (lf 2023603) (lf 2023603)) (lf 864774695634010123))) (node (node (node (lf 7158066364012550996100) (lf 1116987274916986924) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 981879282807144492) (lf 59926672416781) (lf 59926672416781)) (node (lf 47834326425623) (lf 96760244731912) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260681) (lf 972870989006585892) (lf 3260681) (lf 3260681))) (node (node (lf 1695879) (lf 1117019160754192486) (lf 1695879) (lf 1695879)) (node (lf 169328146415636) (lf 102260219117626) (lf 169328146415636) (lf 169328146415636)) (node (lf 1859779) (lf 7305586270103599759372) (lf 1859779) (lf 1859779)) (node (lf 3522869) (lf 891820490707484740) (lf 3522869) (lf 3522869))) (node (node (lf 86871553228934) (lf 1026906483658768412) (lf 86871553228934) (lf 86871553228934)) (node (lf 1144019871287591070) (lf 9371981940512506298464) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15973564586) (lf 7674611227969055965204) (lf 15973564586) (lf 15973564586)) (lf 3375473)) (node (node (lf 35736342749213) (lf 125356808634426) (lf 35736342749213) (lf 35736342749213)) (node (lf 57729796874249) (lf 134704671522884) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798647) (lf 1044919782924877850) (lf 7986798647) (lf 7986798647)) (lf 774704900767711243))) (node (node (node (lf 13221798021) (lf 102259413696523) (lf 13221798021) (lf 13221798021)) (node (lf 792728653582860428) (lf 9150566939844758159404) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12765696388194831515674) (lf 855775192826560520) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227927) (lf 7674638259462424887334) (lf 3227927) (lf 3227927))) (node (node (lf 11879456909) (lf 123155503644696) (lf 11879456909) (lf 11879456909)) (node (lf 32439015923739) (lf 9371972912422530613306) (lf 32439015923739) (lf 32439015923739)) (node (lf 1099004218327990436) (lf 7305658327697637818380) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473729) (lf 1044953873557291070) (lf 3473729) (lf 3473729))) (node (node (lf 50031738724379) (lf 85767678918684) (lf 50031738724379) (lf 50031738724379)) (node (lf 1153027620231151792) (lf 1103509461450686476) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1144045712428351662) (lf 7231817313704694988822) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3506553)) (node (node (lf 11476967587) (lf 15033172040) (lf 11476967587) (lf 11476967587)) (node (lf 13624713357) (lf 738667307118723080) (lf 13624713357) (lf 13624713357)) (node (lf 9445854497302812360888) (lf 7453277323980437848090) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1026906483658555403))) (node (node (node (lf 221195) (lf 1144019866924613643) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 1116998268757737526) (lf 12819243183) (lf 12819243183)) (node (lf 17114554575) (lf 118759067353096) (lf 17114554575) (lf 17114554575)) (node (lf 3178785) (lf 7674737338654227218470) (lf 3178785) (lf 3178785))) (node (node (lf 14161207443) (lf 1035911484024717336) (lf 14161207443) (lf 14161207443)) (node (lf 855787295844155546) (lf 123151745450056) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 131407143526599) (lf 972888579582279692) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211601) (lf 1071984269159415912) (lf 3211601) (lf 3211601))) (node (node (lf 18143888236565) (lf 8486511165991677591580) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235375299) (lf 16443441184) (lf 15235375299) (lf 15235375299)) (node (lf 974947) (lf 7674593214670058078230) (lf 974947) (lf 974947)) (lf 3539327)) (node (node (lf 1026915284114751620) (lf 16643981398) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731143) (lf 101165002031112) (lf 7449731143) (lf 7449731143)) (node (lf 1720444884832141422) (lf 1044925280483049504) (lf 1720444884832141422) (lf 1720444884832141422)) (lf 688135)))) (node (node (node (node (lf 1335429) (lf 864785690750451723) (lf 1335429) (lf 1335429)) (node (lf 11611234467) (lf 981879282806997036) (lf 11611234467) (lf 11611234467)) (node (lf 1728595) (lf 118757322309640) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 118760409694240) (lf 3195139) (lf 3195139))) (node (node (lf 647215) (lf 139646433148939) (lf 647215) (lf 647215)) (node (lf 105564995944592) (lf 1035947767908483126) (lf 105564995944592) (lf 105564995944592)) (node (lf 1153045214430691536) (lf 936859778536783880) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3457325) (lf 8560145030894435418160) (lf 3457325) (lf 3457325))) (node (node (lf 30238650343447) (lf 774704902646890524) (lf 30238650343447) (lf 30238650343447)) (node (lf 96114251522628260181950494) (lf 1144039658134208596) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 136904835916005) (lf 936830091722489876) (lf 136904835916005) (lf 136904835916005)) (lf 3490145)) (node (node (lf 2214846491) (lf 14630469686) (lf 2214846491) (lf 2214846491)) (node (lf 126457193447558) (lf 101166881923120) (lf 126457193447558) (lf 126457193447558)) (node (lf 1108019663920054450) (lf 8560172038198548529174) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 83572212531224))) (node (node (node (lf 2483101701) (lf 105557411676171) (lf 2483101701) (lf 2483101701)) (node (lf 11068532857727317475340) (lf 94563772039212) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12618104419007622332438) (lf 111055640723464) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3244301) (lf 972874287541518372) (lf 3244301) (lf 3244301))) (node (node (lf 7600842271574581133446) (lf 8043483061248158040088) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 65424633159703) (lf 981886979388637242) (lf 65424633159703) (lf 65424633159703)) (node (lf 57731139018789) (lf 6272586616372495335436) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359035) (lf 118760544862278) (lf 3359035) (lf 3359035))) (node (node (lf 18143619768329) (lf 7084387479601361141788) (lf 18143619768329) (lf 18143619768329)) (node (lf 175926223028272) (lf 82471626653704) (lf 175926223028272) (lf 175926223028272)) (node (lf 892973) (lf 936849887495585812) (lf 892973) (lf 892973)) (lf 3482023)) (node (node (lf 53330676293657) (lf 12885491776) (lf 53330676293657) (lf 53330676293657)) (node (lf 1486230763019452426) (lf 1103509465343000646) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 17114783975) (lf 6272640667264605274138) (lf 17114783975) (lf 17114783975)) (lf 837755296490422283))) (node (node (node (lf 319495) (lf 981886979388424203) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 9372062976718496792620) (lf 1433647) (lf 1433647)) (node (lf 14698569883) (lf 936839987327189000) (lf 14698569883) (lf 14698569883)) (node (lf 3408153) (lf 891813892429758502) (lf 3408153) (lf 3408153))) (node (node (lf 1543675923) (lf 139648178307096) (lf 1543675923) (lf 1543675923)) (node (lf 11585104749883086422042) (lf 1026926274868215872) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 56631493189671) (lf 7453250294686092181516) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178821) (lf 972891881875308612) (lf 3178821) (lf 3178821))) (node (node (lf 102815008792731) (lf 1116978477548503068) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033730115) (lf 1103489670777962516) (lf 5033730115) (lf 5033730115)) (node (lf 7449944145) (lf 101165136347158) (lf 7449944145) (lf 7449944145)) (lf 3375485)) (node (node (lf 12013854883) (lf 17046683720) (lf 12013854883) (lf 12013854883)) (node (lf 14832771213) (lf 101164465094664) (lf 14832771213) (lf 14832771213)) (node (lf 1007707) (lf 936849887898239002) (lf 1007707) (lf 1007707)) (lf 11543085067))) (node (node (node (lf 1269899) (lf 9328836692) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 125351037042742) (lf 16040452267) (lf 16040452267)) (node (lf 139653010899102) (lf 108863999754248) (lf 139653010899102) (lf 139653010899102)) (node (lf 3326241) (lf 8560226090190170095654) (lf 3326241) (lf 3326241))) (node (node (lf 5704425491) (lf 8412697165899917639704) (lf 5704425491) (lf 5704425491)) (node (lf 12685107373) (lf 125351037157448) (lf 12685107373) (lf 12685107373)) (node (lf 9076870068535266394278) (lf 6272568606372032331796) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424597)) (node (node (lf 1279039888305635348) (lf 102266124582956) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11953868501719538221060) (lf 1103478676735262756) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1007699) (lf 7231916392896497319958) (lf 1007699) (lf 1007699)) (lf 9060139019)) (node (node (lf 30239724199971) (lf 126458467762266) (lf 30239724199971) (lf 30239724199971)) (node (lf 16040730831) (lf 909808493555515400) (lf 16040730831) (lf 16040730831)) (node (lf 141304358887615) (lf 118758396182560) (lf 141304358887615) (lf 141304358887615)) (lf 14630469643)))) (node (node (node (node (lf 1335431) (lf 94567328809004) (lf 1335431) (lf 1335431)) (node (lf 6862972516324592599178) (lf 837764094328520748) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107586627) (lf 101165404733448) (lf 6107586627) (lf 6107586627)) (node (lf 3326211) (lf 118760543928352) (lf 3326211) (lf 3326211))) (node (node (lf 1302673) (lf 1117015861950873696) (lf 1302673) (lf 1302673)) (node (lf 417827) (lf 1144039658134208566) (lf 417827) (lf 417827)) (node (lf 6913024035) (lf 127557845188616) (lf 6913024035) (lf 6913024035)) (node (lf 3244337) (lf 972886382974910512) (lf 3244337) (lf 3244337))) (node (node (lf 84022336846697872777953286) (lf 8486276978811053899804) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200686117039) (lf 1026940568519524438) (lf 140200686117039) (lf 140200686117039)) (node (lf 16644907238) (lf 7305649324896429572116) (lf 16644907238) (lf 16644907238)) (lf 3424613)) (node (node (lf 4228112411) (lf 16643981366) (lf 4228112411) (lf 4228112411)) (node (lf 57729259987013) (lf 1103509463866605616) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523817079) (lf 8560181045397803286550) (lf 8523817079) (lf 8523817079)) (lf 1008889888475185176))) (node (node (node (lf 4630618117) (lf 5771804683) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 1116987273641623596) (lf 97318390292621) (lf 97318390292621)) (node (lf 136354476007576) (lf 765702099425329160) (lf 136354476007576) (lf 136354476007576)) (node (lf 3211535) (lf 7674701308757696561188) (lf 3211535) (lf 3211535))) (node (node (lf 3288473613) (lf 94568200896536) (lf 3288473613) (lf 3288473613)) (node (lf 136902151184537) (lf 1116994970223018042) (lf 136902151184537) (lf 136902151184537)) (node (lf 13134550210374361710628) (lf 8559982881516640485388) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3506491) (lf 127557845844072) (lf 3506491) (lf 3506491))) (node (node (lf 119307280507029) (lf 8412553052910864777244) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115691421873) (lf 134703328296968) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449927727) (lf 7674728321559367811092) (lf 7449927727) (lf 7449927727)) (lf 3424627)) (node (node (lf 87046201075363972785569808) (lf 123158187999296) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 14698504387) (lf 1103512764549021776) (lf 14698504387) (lf 14698504387)) (node (lf 25233924214) (lf 7674593216869081333786) (lf 25233924214) (lf 25233924214)) (lf 85770967351324))) (node (node (node (lf 1630343) (lf 105557948629003) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 102260353220662) (lf 7449485359) (lf 7449485359)) (node (lf 1810651) (lf 882798990016725000) (lf 1810651) (lf 1810651)) (node (lf 3244315) (lf 1044936279760633894) (lf 3244315) (lf 3244315))) (node (node (lf 3422740499) (lf 83568521297944) (lf 3422740499) (lf 3422740499)) (node (lf 105016045559963) (lf 1026926274868330560) (lf 105016045559963) (lf 105016045559963)) (node (lf 108203214782563847118798886) (lf 972874285930905612) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227975) (lf 972888583474593862) (lf 3227975) (lf 3227975))) (node (node (lf 120409073885339) (lf 1035913683047972892) (lf 120409073885339) (lf 120409073885339)) (node (lf 13356277955) (lf 1103489670912180246) (lf 13356277955) (lf 13356277955)) (node (lf 7315726385) (lf 1044917583901622294) (lf 7315726385) (lf 7315726385)) (lf 3473789)) (node (node (lf 1351717) (lf 15301640276) (lf 1351717) (lf 1351717)) (node (lf 120960239353996) (lf 936825693675814920) (lf 120960239353996) (lf 120960239353996)) (node (lf 2105589) (lf 7453376403172240179226) (lf 2105589) (lf 2105589)) (lf 1138742))) (node (node (node (lf 80999653353768227677749252) (lf 136348502523988) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 125351037141046) (lf 1450033) (lf 1450033)) (node (lf 1843297) (lf 127555697704968) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 1044936280029069354) (lf 3309861) (lf 3309861))) (node (node (lf 46731190509573) (lf 105563585773596) (lf 46731190509573) (lf 46731190509573)) (node (lf 12684992669) (lf 1026943867054456904) (lf 12684992669) (lf 12684992669)) (node (lf 9076870067985174806694) (lf 972859992816402452) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408215)) (node (node (lf 86322065875085) (lf 11543429164) (lf 86322065875085) (lf 86322065875085)) (node (lf 125357547602052) (lf 134704671260708) (lf 125357547602052) (lf 125357547602052)) (node (lf 679987) (lf 855785094336987158) (lf 679987) (lf 679987)) (lf 136348502523915)) (node (node (lf 127005338427555) (lf 126458870415456) (lf 127005338427555) (lf 127005338427555)) (node (lf 1695943) (lf 1071938082556772360) (lf 1695943) (lf 1695943)) (node (lf 17114783935) (lf 936845484885409824) (lf 17114783935) (lf 17114783935)) (lf 15301640203))))))
set_option maxRecDepth 524288 in
private def p27429 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd47e786290ea6184c32d86810d12003c36281531f8e3eac107849d083e0b3c2d782269fe704f47f346eda002018a362c06f01b205bc0a84697895e00ba347c7370d2d062e0628fce825b016c0964189831617a40c4419f833e1a3c7f981b88d1f067c02b82b51ff90e6e02f839a8cc31a3c33043518e1e1b121a5c3510bc60d2a363c6c70dd940f63a9865aa07707cc0fe503981ae04cc08f5037819e0a5281ac077034e40ca7d2c05d1f49190e0e6827b040102663218098a023015c808503381a60fd405b46158c2a020a49bc921061624da818c26f066140be05b80cf032540b636e8628a0570d641dc502984c23eaa374c7550dd13f0e04c8fc30241409e05180b50521000615a8000840f017410350258066020a811c0a305294086316868ca03f0f940298359074a0e3a323c6470131407602981370241406e04f80b10521089e1138f0a9feb04dc7fa463d8c7a026280cc1f303f51cf63ad873d0b01405e184898c8d0f014c34350158c5a1a7a7d8c0c300d3014c0344687806e018a004c1370186096c000c05300021c3c34381f90012000c7d8400180a618c43298000a0270884146501181ba067403882cd056a05447fe864f0cbd3ed600780991f6a185a348c70f0d21403e05a84148db71d0c36d500d839e0942093c0e3024d04ae02d812aa0170d0414a500981c6043a30ac6150131401e0238243200b073c0f5463f8c7e0262801c0cf051940067eb81b89fff18b431b4ffd81ba047a7fdc41d08950836038820c9ff30c2419b4ff78ed21ae63ad86b89feb014c06181990372047c7f9c64f0ce51a3e396868e9fd7033c7f5439380be0fcc1af83929fe3012c087463b8d221c3c31d4fef8b3e3d5a7e5c075019e09247e54fed8e921b327f5c249052116f62de8fe98bba1d1c3ad87589fcf016c071812a8c4b189437c4fe58b3e16f27f1c7690e0f1d6c38347498e961d22322c64501313f8638187190ed91bd63ad86f48d930a7415646b7866e1b2435b45f38b5217ca7efc29d05553e5e151830f05a51d963b387651f2d3f7614e82d30d6e1d9c3a285bc9fb70694198412780b606a40934fd98ea61a22342c7430d093f5e339862d8e8618b27e7c0571f9d049602a80991f8604927eac7670d6d3f4e1558fd19f2a16f27e7c03500c518d63aa86349e1716042ee8f0b0e753f3631385f29f97011c0494fc980e2015c0e38fc7041e1a2e34187550d151b8602b8fc68c3b065c0b880990102185631e87530c65001634086870c2a187431486e1000919063208098800b001403346df8e861b7a7e3c1c703f500060318001023d1a7614386350eaa1a727e2cfc30131194632880988c9f1d0c3274fc38c9e1d0c32046518c86194408f46a38c3a1a8a002c005071d192e3a9864a9f83015401b80c3026e3efe0318fa981323ea43144fbd84f2080602e82009f771cb43304fb9833a047a7dbc7530d0119763aa865c8dbb1d4c36e4fb58eaa18fa7d9c66f037505a603b81689f63047c0318faf8c961d4c31446498eaa19227d6c61d0d0d07ce34380990c3a19120f6c1ed002e07ca7d5c1c703f11a6e14380990d363ea63a9863c9f4f017413c8fa5839a080239ac5670c47188c39a4fa39e0216ea7d0c05f06be0e5a7bcc019005a07aa781c5f10c4f1d9431387578eae17720b5c07702d50cae2cf8f0286530cac05883289eaf102c28a8f5683b33de435b41d783ae07642cb4f9f85fa3d82312c6250e9d3e760d984829f37021c1f14f99829e05da7cbc59f1ef93db67b686b69f2b1d1c353c75b0d4d18863a486211f271b3419b4f91883210a27c7c5ad071610ca7c6c0b508f53dfe2ee84851efe1d627c5c7170c4a1b4419c4f8983a600ba364c6270d913e1e24184190e2a3e1637b84289f0716ac2f946b18ece1ac27c0c4810dea3dfe3ad87129efb17542f946a98d520ce431086cc9ef71d947bcc7670d493dde1568f358bba3cd43544f7582360aea39fc73f0b013dce33386f78e961bda7b8c5b30c053dbe37987058ece1c127b6c7670e893dae31086b505753da62198f678de61bf63b386fc9ecb199c7b1c74b0d513d862338087031d3d7e2d8811b08693c4e2c28f129ebb0bf42f54f5b84ea087a7acc45f07860f6a7abc5bb1eab12043a4874b0e293d4e30285ce9ea310642134ce799ce08b474d4f4f83a2073c1784f4d839e090410f4f4b863a0bb27a4cc990746324a7a3c2f705e13d1604f80a308e93d0e1ff81ab08e91b0e3a986c29e83182479fc2fb0bd53cf602f83928ca31cb432844e389c613ac2cb4f3b835604ba79cc0a9015e00ba79bc5dd0e3e3cd63a5875c83a707440e985969e67017c1fc83929e6316cc2394f2f81d21092796c46307bd174e2da85d29e5700ac0884f2988c60f8a793c5990b661742792c3f508293c8e2d985b70a313c86138854e9e3f124424585ea88ef0fcc1cac05f06be0e52239c477016611ca78ec3f307253c6e2ee83370eb21d6c3654f1988ce3c5e17f85ea9e2b161c789c2fd1e23119c2f54f0f88923c362ee87051e171d9c3ab4f0983aa087a38ec75b0e3908ce1198f078bba1a5c39b875e9e0b118c2f54f038b7a17c4780c7451dff1d9c3b24efd8b4616fa77dc0f302cd3be62d285be9def14dc141856a9deb1764151830505a108260ea827304113bce2eb841d08913bc614185370465) (q (ReplayFast.packedGroup 6 0x832891c28b05f602241284fc584b20714111820e8347068c075812e86cf0fe41b3412383323f140915121834a0b9c13a8326a23f0b9c7a6511d89021c4c38a86f50e9210b4214839f0ae216ea14bc30304160baa147c29701420a3a366cf630d99446e1878ef91e023df288cc4670122064a88ad11506a5445e2018f20a22b41f424b5113893612f2886c41922194446241910f8e2e1db2886c5f308521bdc3b5411381ca0592086c113002a0432885c371084d442629a8756a20f0c0c1a64f1d84ee3c72882c4030a9d440e15f85d086cf0d9c1cd51018cda05ea87fc29b0d5e0aaa87ec6f90eb943ee37a871d097615ec21350f9883243de37a8426a1eb0c2416a50f38a7617ba878c6bb1ec61b22877c2191e8d43968728428a1db128c29550eb8e261202874c4a7005d439e2ab85eea1cb1be4871c74f0b7d438603780732182106c7c28708a1bf167c2df50dd8e8e16fa86dc4a7094a00ba86cc42901ea064a86bc2f70bd53fb67f68338846b0a0c11a50d5820205ea869cfd50cc5434610c852ca19f050c0c650cd8bba15b42df50cb8eae0a747ea82d6a193086417550c7853a0b5a862cfe90b7d430e2ff82ec82f301bc03681b502f10b66151830f05b1430620d844e9fb709d41738fda800f190400381faa17f01cc1f6863ca17b00540f550bb88ce3e7c17e80b7217301d40c750b788be116a837c1b920de01fa85ac04b03e140b61c7902d00cd0c5612e8335062942ce2cd81f0a16312a429550af88ca064a856c03907420e3c81680649d373a7c678c3a11d3533a667884d919d142ae03b846b08d202dc00e8166a153068415a811ea14f027c14850a5806e019a34bc4b10d2d428e2238474a1430fd423d44f18056039c074839b09df13bc2788596a13f0dac1b48596a13b09bc1a09094a1370fcc1cd5099867e0a4a84bc41b089142560698294a12705c40dc50918066018a847c4c70a4142361a385eaa11700cc1d59086a113128c264508780ca421631586350101420e0d68326a10309bc14a507f863602da83ec26f035a40ca33ec1c5041e19f40f2507b8a9e41e62548530a0ef038c0975075825200ac79e5073837641c6040906f8c6a19c2836cfaf06fd417e201905ea0d70ffc1cc5069894614c2833c4a909f541967eb81baa0c70d7c830c3ff1e79417e30090489f8f00cc05d8fc6a0bb0a74168505b8142027c1935059805a07c282bc66f0372415615586a70d960cda829c24b0bd541462e584d30a3d413e15182d31faa1d5a826c35f1e79412e2cc85ea9f6718f47d9504984fa153a823c48d082941160b68110a08717e42f550418b0a14c281fc01f03d50e5620083949f9b031412c82231f9940e61aa838e850b0a143a1502b816a0c9a814c5350dcd409623382fd03194076300847aa033180413e832ea00306ec23f843a9ffb06a4096463981ba065c3198639207a19d40a881b905960ccc1934ffb8c5a01a27eec62d00c53f3e1af837e9f9b071401b820f1f9340840314fc780fe18ec1074fc18bba3ee636983389f5f0d941b185969f2f08840494f5b80c63ebc7ad4f2784fa17dc197468d8c0a3c9a33ec67d0d19189e31385ee9f071d7479dc71709013cae07181288ecf0064795461580da18523b1c05720311d862ea8fcc8ebf16947ee461d817a1872002c05900091d6e0cc8fc08eb301cc8154755833240e23a9c199203900260cc80088e9701b4812474384c23f2239fc5d91f2d1cde02581ea86571754195472d8baa3e0a395c05b1e75019e029806680c7014c031406580a60192226c5d7089911262eb844882a301bc0a841f980ae07e2041c06d0105083e038820e82a701bc0a9415580de05521c7c059071d01fe036807e876f01cc1db439180b20e420fec05703f907ee02b81fa82430154090412380aa048a08fc055023d02060368080877301cc1dc45ef8baa17ba168c5d905a1113e2eb844e8897175c22542d98bb20b6216bc5d905ad0b562ec82d485a7176416945f18baa17c2394c74b0e7d1c7e3a587288e031d2c38046b58e961ad238cc74b0e3d1b9e3ad87588d271d6c34946658eb6199230cc7430c3119f63a1867c8c7b1d4c31e46138ea6184a36ac7530dcd1b4e36a86d28d831b5436046af8daa1aba34cc6d50d3119b636a866c8cb31b5432c47178e321c5a385c7190e151c0e38c87028df31c6437c466b8e3219aa393c7370e551b9639b86e48e431cdc390461f8ece187a387c7670e4d19fe387867e8ceb1cb433a46178eaa185a36cc7550db119ee3aa867a8bbb1d8c2ee475d8ec217723acc7590bb91d063af85dc8e771d742ee45818e82160230fc73b0b01003e30f800e8c37186c00746198c32003a30bc617001d184e309800e8ddb030c02986ec9f57015c8144f5b81ba01547dc46c5832e1b127a9c5d71ff517ce2ea85f29e9b01e47ad4f338b323d4a2e9c5990ba53c7603c8f4c9e13017c78e44cb8b36132a102c05d0409080e02e8202843f01e410f4efb80f23c222e6c5990b9904be02d812e812701d4049412980b604a2264c59b099113462cd84d0899b166c26644cf8b36133a2e7c5990b9d17462cc85d08d1301dc77d416780ee059a0b2c07702c90e5e02f83968733017c1cc4127827a049a340c3671e65082602e82088cb7181c2f542278192065c0e3806f04b6015c06c813902de) (ReplayFast.packedGroup 6 0x3cec3b651c3866646ba8e0c30b0e5a46fe19b91bd8da61dba8ddc2ff223146e6230815f031946de35382aca36b04dc09c8cfca3673d8c38a51b190060dfa3d1c38b0fe91e863d188030f4146be056809d052943ee17a834e8f2743ec3c951ad88c217aa8d4cdb30d911e463d1879107161e623fed1a90b66172c3fe480380be01748d547fd80be01743fc87f50fd61fc420c84810e261c5437a87011ea23e3c1ba88030ffa46ae25084faa35302bc2d9809d00be00840088f33082a3ad48d4837f23421fd41c587eaa35331ec02f8eb51d620e843f551a78022007c0f851a588323e3c8d1c4810dfa1c428d0c5171005467e057809d082946763ed87870fe23d9e20c919b1ece3d7a8cdc0fd1f2145e62f39178862b066c18a519984b61d8a002c00503f51b6e36d86eaa32f10041cd51959be60e946fa51938a8a12a427a519184be02fc320518f88ae05aa0ebc1d704014636049918b85f23c428bfc07100de31841738c26a2df0dbc2cb516b813a026c1b0804d005d45a6077812e822705fc089428589b201cc0e382850ec544b60c0811291db0bfc0c790af01ca05aa45cc8ed117203f44ae48ed81f20404476510180b6051a3c9c78102021e4a87dc0f901fa1efa85dc2f50bd53cfe3078f3ea0f315c42b99186a0970dd487d4f1d894641a478e852a9aeb0f0c1f0489b8946084c296480d85fe0244128480786160ce23d8c07b00f241e2399cc4d1caa0e8472b42cd859a0b3c17d807b00ea01e4834853110020944129852f093214d413f81df0a76159c25e87190e650b3616685011aea1ec444d880710191ec66ba87b1100f142440347b18f6220326bacd750b6a203403d8079209535d603d80791aea412e2879069100135d6166850111362032457c5b5113718342e748839ec60aaa3f1cd751c960ad474542cf859e1f8a424c07b00ea3cb23d8c0a9014e01ec03c858b0b6a16cc3d8482f81f63e42167c2cf104b118c41242cf859e212441787df05461764441889b0a6e01ec03c8531093212a478585af115d36c61818602913701ec03b8417083642dc44d4cc199820f72688c4671a0f0bf4682c60d2095340e24d8f0a99ef102c8be4cc18152026c20a4849909202a404d807b00ea45ba424c2cd0bd21834053809b109132e61548596994b44b4241484985220d4a420ceff0be1209603d807920d201d401380131a0516062c086f9084d207e23383de8f63153c29942cf859e17643d888138b4a16fc3a385370dcd1ec642486e70e8e16fc2d18840859f0b34409881f059e1ec403a8023002601dc08881011a26341c0b88ca4859f169417e8824859b0b3440682cf0fc632e44098cc119ed340e1bf83e099ef0a8c2d2881f0f6204041568cf58d5e1d442df4cc19026169417e881f104b16fc3a386f500ea01dc0c7818908c203d43c2882499731f7c17d807500f2094c0ef85a510a616fa65ac07500f20942651c4bd10ef1c84355483d853603e415647ab85360ab2167c2cf0fc51e7617e9168859f1e743d580a70442026c14882ce906b44042ee42cf859a2034012822100f6004c03c82cf107a21dc65a42cf80f601e41679069106a22243a38ef90fbd222635382aa90ef41a40f747c39e6a3f7a3d5c7ab22d61f0a429c7470d4e3f7a41ec07500ee08a41118cb8906b078c40047c380f234143e1817102e634423e1cd0500ea01e4651816f19811e7605480a7014a006c03b90ba859b0afc6d882cc8f2f36cc3c2c41b08510b3615f8785059a20d441e829d055a1ab437c8f9110811e163c280f902021e5a3c2c78501fa1f0a166c79d00460afc009810b22fe01e403b879710a60a8c15686a50d6221dc2d8811b059a0aea3cec7ab0fc6008c15f80130216029c012820122fe462c3ce82a300f201dc15686a5231a0b3408d82b51112053c68142cd99ee0b3467a518d85461ac47ea82d3029e22242d88f748f3b0a8c03b879d055a053c3528cf51a063f5415a82d2a31701ec03b845f08b6105c1519186a3131ab437c8428a30f10a48c2c2ad1b671abc37d4db180ea008c0098077021e062265ac07500f201dc65a8db1044a36ca8c1c07500f2094a8c0c013004a07aa8bfc0a5004604ba270c4e10b2d45f63a086230ac945ee17d8075002601e40128f4122f342cc12947358e6a1d028bbc7410e4212ea682c07500f201dc65b8da902ea34128bac013004a07c28b9c7410c4615a28b8c5d90dcd3dae7b5876a909301ec03c8539109145be20a83dea2db0a747bb516b8046004c0884849a0d221228b4c07500ee11940c751678c4a10a28b2c7290ed53e167c2873aa2c743f421351618b761d1c8afc71d0dce15d425e515584da45528aec56f0af610ca8adc6a70dce08c4158515983b607742cb515780e209643225155839a080a8a9c0570386184a8a8c0bf01922f328a7c1a505ce05928a6c5a70be1452e75983ab1d7545262008398a28f09ac148514584d608ec8a1c1cf043d444e29a91128ecb1d943a251418836112a89fd12b016e01dc178513d9fd23be289dc2831e3544e62b391378c461d3289acfe3089544ce16085d09997096412d8cca8c77071c03f863b041905460ce80dd02a144c6369870ca25f08940c58fff00fd44b638b875ca25701e413a80b6a25303c40b54fc380aa3f0a810d0210419449e1129125838e08320e2c1c50452))) (q (q (ReplayFast.packedGroup 6 0x7f41e38f1f015a007c00e80110c8a044417f821f20d11916010801106fd135e112822d187d0d7601080110b360dfa163c1fd091a002c0fe82c709ae1914056809d00ba016c244848f06ba473c0988143189a303459e8c310bd647c460f80dd0ff20984132825b18ba31cc632823d21311fe61ce8c7517ae01746268c7f234e31040e180cb00b630340cc83e71f860e2c3b1471b815a0274148435d858e0d74005464587460d761ae8c7a89af0b1c005805f06ba31da1c8d15d09b90b1e0fe800b058e0eac1b8848d00be0074008839123ed0b1e0fe800b09fa017c02e805b00a2008400882c7091a122424784d7018619140a1871b06fe166c2f591f10ff23ad46c28dd71cb60e9c03780dd1d7a469c71e803703861a1c314864b0c260e0c3a947f98022030c02f805b003a0e941d78d831d7206648d38e3b0d0e18bc33a904503751c6e7578eb08c8b473c00544db99ea1b2226bc05f06ba38241d28e06897f384c1d28e148723050c087435d8286473a1add0650d0d0b1e00e80110262043a15bc2ff104d07f627e87f8824b15cc15640e18e8e1a9c3d540df856a3b1a006c05f00ba39c2005c4fd0ff2002c02f8bf5001a350c1d78d471a8a031c69e8b5900b633ec02e8d2909fa027401080110912123c68a8199026e469c1bf8d1f0bd612cc01b81c30d0e18ac317867b0cea07940dd81bd044205b419983010126329c0b882291a120b8c696400d80be002c8cf848d1a89002e057809d00160e941d3800d1a9a411c6a5400d89fa1fe400583a116ae0e9427e809d00ba016c0108011001a33f46958d3f1a9212242478d17018606648da91a706fe34842f584b3006e070c343862b0c5e19ec33a81e5037606f4110816d0666024c1808ca902e208a468682e31a5d003602d848d19fe34640a381370f0d002e27e888f00161ff42218bfa801701745f5805b17c62fbc0288be703322fec2468bf91a7a00341f383a3073a032c2e5800b071610bc21880df024a03840368073178e0f3c5fb412580ba2fac056809d04ca096c5f8900b17d903860cc80990c8a19d47d680e081bf2fec5f785cb166601745f581c30396037c5f4871b0e8a131c25f85bb114903860cc81fd02360b1c19981bc81bf072c0e4861e80172ccc02e8beb00b62f8c028877d11220adc1ad8265056a190409286df0016037c070839109b6135c456435b912a2ffa15bc4d904ce190436f839100160d741ad8125056e0acc456c5bb0c3e1d12447cbe700ba2fac02d8be316622fbc02f8051004200440cc814723ce1224246848f08722fe469e800d07ce0e8c1ce80cb06fe469c2618be90bd6070c4568bff09b2099c44784ff0b6e477c5f882b50eee40ea456cb3100b6051c244848f091a2fe469e800d0bd60084008837f0986032c1ce83a307ce10e40988be317de02bc056809d003a007c456838b111e4784212845508d23cb483d8245231a087a456c53b00ba2fac02d8be300a21df44488123112b2fc419586011129223e456887d111e10bc218842b0c4a16ea8f0cb3109ca47842cb44fd815e027423f840b09fa481c20a8bf8a40f11fc903520b85fa042a904c39f1915481e90387fd081613f4057809d082a110c64c5207881613f4057809d240e105463d5207828613f4057809d0816105464c52058942132a901c5210a3e12842675201871207ea8fcc06f0c3913f627e8501081647e47aa85c0a3ff002415982aca3fb099400051f98ffa202288ec4c7216913f688e91f9081602bc04e805f09fa47f420a8ee0a3fb1ff48f244fd874e44748fc840b0ffa02bc04e91e5082a3baa27cc4fd0b1613e288ec40b015e027402f911d082a350a88ec40b0ffa44725abc0210022166c1bf8b56a3f73adc1d38ebe9b03360409b8e04a3f3102c057809d23ce105475d51f79d6a47d61d08eb0a23b202488e87f0a3e7061c04951f1803a00440c08110a34f131c8d34dab81023f7431b4cbb997636ac0b98cc2997705d40b78cbaa3df017c02d8d59026a34528f6c59f0bdd47ae1e1852a82470ad41328122a3d302441f151e78ffa10ea8f2c1430885478e055801d02ce462c0b551e1803a007c15482f50585477e05680ab067a0cba444c8890e8d2f965e58be7178e05c45f24bcb97962f340b98c1a979705d40b78bca98f3078c29c84c097af01b40398bd7079e31e2816ceaf18ed003602f8bfd07462fd2001c00d000640b28eec05f00b630641d18c10a3b7017c61e83a31869476620587f89e6716cc79951b985f246e28eac4191f1d47361c58d34a343066431e4d3d80be46841d283ab1a79468602f8bf5073a2fca6abc05b1aad3abe1d283ab1d5d4676205879e8ffb1ff43fc840b0fd5415614d9054a15b0bdc1934eed86aa42b23fec7fd233a3bb279dd11310ee0aaa39cc5651e761ce2776d1d5239a18142e680af0156027402f805d00b6008400884151932368c73a8ee10fb61fac15a83a11d963b5c80c8eed09b246841bf51d780ba016c62c8d71026e37da8eac0af015647528ced1d7057e46743fa51d78ffa02bc05591d70c0a11ea8ebc0af015617448eac5b308f5355e6898d5717de016c8e9c1331819355e02d8c311a27344c09b813919f1344e68981351aad474660a813317f1473e00e8011021d1ff63fe91cd815602bc23d51cb85ea0d328e4d1c51ef9471e29e85eea38b) (ReplayFast.packedGroup 6 0x14400e824504960bdc0b28ddf1b6a371c6ed8dbb1aa20d5c34380d70dca18aa425c463091e17aa32ec1750cb91e8604e80110486024a372c071038e185a338c03b0cbb02f4040410b80be324c02f800b00b6304408581331869042e5eb865d08c6042a32ec48f17ad042e005805f18ee2f5c23f8c3502163244065865d168217aa32ec05f00b630440cc80d700ba314c05680ab0dca06ec33986710c9e19748548c83067a0c9c16582df0d8a308a372c05f02ea2f6c055809d00be0074008816d02de229404943b382ea41ca085cbd700be016c608800b186a04cc1d9810b0dca10e402f8c950a2a2022372c05f192a31dc37287a50b8a142c28887a08dcb017c28a8c948767017c5eb8c930a02017c2028c7707661b943a685c100be172c24a846300b6304402e8c531682212c15a8c83213a31a42f580ad01560cf4193886d05ee20aa5ebc05f23ce324a5e9c05f186630e41ce8c34979f017c5e38c8919220ea464a4bc7912a323c1ce8c9a975f0e7462b4b5997be0e745ec4b5798ce0e746364b3d892a17aa599c05b181e0e7460a4895874648223f2c2b500111f5609b8775a0ca018a3b1c22d0105189625084c88c3b096c30e450780ba315c0658c2c89fb46bc1a4c3492119135e1a091ae892318942e04389815600740b582f902cd0d1e35782b0858f2fbc69a83a51a6d0a4e0da8486850b16ec123cf95055907f605680ab0c1e181c19741f9868e46ba0f9ced3075a3b920e2c3a1074e3b6a08bcbb307562eaa085c05f1925002e00581fd058e07cc248824708c6045c24b83a108c6141c24880ad013a016c00e80110bd607140a4810b24160a4a085c01d00220bfc08541c5815a1dd208bc1f303fa0b1c248849703fa0b1c0f9824716660e8405680ab00ba016c08b8e171d6636547358cf1018604dc0cc825b00023b0c8ef833d064e180416f82dd1dba377474083ef09b201bc0e38762822f07f416381f3048e2ccc1d380ad0156017c02e805b022e47ec7138e791b4e3a9406181370332096c0008ecf23be0cf4193860105ba0f1c7778e891dd20fbc1424117801607f416381f3048e2ccc02e805b003e045c6ae8d7d1ae2447412d8d65038a2254659822d0fa9071602d805d1ae2070c06180ab00a2007400882f705fe44b40858d55026201bc0cb86870c523edc900863c822f002c16381f309fa02ac00f81171c0244740618137033238dc34386290c5e3f6433a81bb037a0ccc0e282f7225a37440b883d519bd07160b6805d1ca222541808cdf059605c46e882e31cfa09840e2411780160b1c0f984fd00ba007c06281171bee475c88e81991c5a00dc031862f0cea06ec0de8333066a39940fc82f705be22546e0817119a907e605680ab064d045e0f98247058e002c1e3838907aa08840fc811700e633ba1c4c00b07121f52260c53903c60ac443b84c08713135c3f241f984b6007c1e38117198a33bc88e83eb0eb6332208bc25b018a014400f8033010618dc316868500c604dc88e8ded03860e2408b81f896670e8428384910bd5141e1ae8bae848f07f416381f3092222b400581fd058e07cc24880ab00be017402d848b1d6e36747388e1f176a030c09b819916663b942f582471d3e096c0008ec9067a40642ac8ee6848f017c00f8347048e391c01b805f00ba39c4056809d00c618a43158fb70cf60a4c0e18221047a079474385070e6f09843704247848e1cda599c1f3058e016c02f8d9d03fa387c09b80c309fa2ccc769803900c6016c02f8d9d1c3e066409b80c300ba39c405680ab013a0144314862f0cea06ec0de816d0666425474f825b066a3b24197901921563b9c6f190bf02e23b7c1e58cec96671404163805b00be367400581f31c3e066409b80c300ba39c420284fd015a007c1b8911d0762391c37186870d4e18bc33a81bd066642548ff8e9e8fcb0a0c3f2486d850621b226bc01d00220bf408844918c1e135c248805f235e3a7a248c60f074a12448d78ea089af017426b83a51666181c30780ad0156016c2488e231b46002415a832f1d952cce2488e7489af017c75b860b0c1e0b0a0f9c2c703fa002c02f84d71926017c7a4801f1932327c1ce83e7191a118c88e8c45092e017462c81c300b6305c05680ab0c1e181c8d78c3b18de032c0f9832f190d07ce12d819900a20ad419a81f90ef607ca598c7651fc922b6231849689af0b1c26b8c7c914b308c34ec2f702c9135e0fe800b058e135c5a4869c8713096c0e1822d0711225604e801123e50e2630a8083071218dc34281fa8d3b1a74248848b00be324c61d8c8d073e327c2f580ad0156480c3ba8c6f112a1f9414183350faa42b46434895803a004417e82bf02151dd61a390948d3b0074008801f0e6e42cc34e8f1e89af07f4005835d1e3e135c00e8011003e1cdc34ec2ff0221135e26b802100220dfc34dc4a3099519162d985cc89af0d741ea83c703fa002c16384910916007c88e86452176135c78f834718dd135e199827f09ae0bec12a44d789ae4544056801f043e1dd434d8895188a00f434e8082912b017412d825918911a6e8a8805f00ba016c0288bdb179a2f745e48ccb03320fac34d44d7815a007c110821f09ae2f3c1118bd28c8b007c005911d06ba0f540fe82c7015a425478f864505ee31bc3ea888f97c208b462247f99fa21eaa322c00b06ba)) (q (ReplayFast.packedGroup 6 0x17c02d80011ab2035c02e8df301ea042c8f780ab003a062c12d86291fb2192c8548e0f001a05b40828cc31976453c0b28df90596449a082c00b0216000402f8e07001a05b402d8d5901ae03d48f7805d1be6062c314864b215218c4351862b0cf63edc12d80c5006a0274008809304420a1c19c86d3020a38841d783ad1c3a0f54709410580ba017c6f991ef16d6016c0828deb04861e1c6fc814720a21b82082c2210386079406fc5350bb9003602f805b1ab2035c07a91ef00ba37cc0c586290c9642a4707862b0cf6192431a80c5006a0144082800d1c3a037c709837301021b946618df9200e37ac8a980730796386a06fc05f07aa0204661400d80ba017c6f980c5015a02740108011003e10141d583af097e38848d3837f1bd612cc0e1808103ca330c110822307b2024c6fc821f223e0be40c640018016042c01a805f00ba016c0618139092a000406f800d033235b46cd8d7907560ebc205818b1b1e367c315862f0cf619d40df805b00be01746b680210022469c1bf8d610966070c14181e4801b042c005813900be017402d81171cde366c74e818b001a3b8208bc10b001604e4061803508161dd206fc0010216030c005803500be016c06f840b022e2f6c6c141178016042c00081170496470c0cf424b80be016c5b0846709f9067e09c803502a3066437640df80021254085800b00be017402d8eb51cde366c06b91af06660d0406f8ff4822f09fc00084950216002c09c80c301ea017c02e805b00a21e040a28147022e092c7378d9b1bc218ec0a882cb051a0ccc1a0819f1d8d0a3602d805f1b3604e401a800d00b6017c6cd805d1cde030c05680ab013a1a1c722828d049245141108ceb1d0a01fc80886391d8d18ee0cc80d70272030c32f903d0c5a193c34390a90eaa0a6c82b424b8216002c09c878107560ebc3d684390f7e1f143e881af8832168c2dd90f70e8d045e085800b0272045c3e587ac822f007405581650596017c02e8e6f022e09941308ec7229e3a1208bc05b00be366c02e8e6f0272030c01a8011003e00343438e4503d60884124823b19d618ec742400d833204e4061862f0cea06ec23f91e680031254085800b0272030c055809d00be017402d801d002205b40ba816f001a39bc6cd8ceb1bc20664049816504420b2c0008fcb047e39147428687038609848104001803a02ac0b282cb00b6017c6cd805d1cde3a74436818b000218a47638fd9229e4494742400d801605d40b6810b0272030c02f809d00ba016c028801107561e9c0068b611b0635b46578d8f01260f641e7822109fa36646bc886d00e60f940c586290c6218f435181af050d003600e816d0156002c08583ab075e1e9c0b2816702ea092c02f809d00ba004408b800d171a395c6678e671ce6117c04984fd079e3934736807307ca209c3d082e71c56398c12e875a904f017c02e845f171a172c27e908f0499045e005816d02160eac08b87a68f27117c1ef4117815600740b384950216002c07a805b104e045c0a28792822f117c08b835d09f9045e02f811709f9209e41380ab003a2d9e22c8166904f21b4055801d0332059409c80c300be2d9c203882696cf01c40398e8305ce0004762486d80be007412d826504c23a548a78e7a904f066409c80c3006a01447df47a782de04e4061805f00ba016c0288b67197636ec6e98d511bb606641ec83cf1bbe13f403983e51b9a062c12d8fa884971254085800b00be027402e805b00221e9c4368bd902da05bc5ee83ab104e32ec6dd8ddb01260f3c122824b1bbe371c6da807307ca3544130875a97bb017c675869d1bc12f6e0cc87d497b3042c00581390f4e125423f80c3006a017c02d882700c618bc33a81bb0332065c6a8482787121a74413486d892a17a42f187a7092e042c005813901ea02ac00e807d02ea1f2c17c818902d6209e22c8f2c8f971e0421c87bf0f8a1f4420c85a308661c0c87147a7892a1e9c41347ad88161f2a3d3c7ad0216002c8ec8139018600d405680ab00be017402d8e6f1b3637840cc816f0dda1e9c7ad833305f20ad45ee47ad80be1a743d691d919d50b7e05680ab05be0c9a413c4950216002c09c80f500be016c75a814523391eb600581750d3a209c08580350156017c00e8bd908162f6c0b282f705c61eb44368e8497b7017402f8e6f015a027400f82f905fe0bf410f8e8517b60a3474e4bdd864e3b1a5edc1750272030c01a912e97b3066406187d4904f002c02f805b1b06366c657840b104d1a76055809d003a00440c1869d0125209e056805f00b6007c0ba87cb05f20bfc10f88271ae621b6112822910d9125605780ad0156027402f805b092a06640cb819b1b0635446c58bd907120cf416f832d08d210525ecc4950332016c02f8b611e3e467a24ac0af013a125420a4bd79ffe062a436c5e90bce017c452886d1c651256085800b0272030c01a84951fba19ca59ec49316792296008903e90db02b404e83490519125623f810b001604e406180ad0156027402f801d037606f40b68175066621b465d8165092a0bdc16f8ce5066a0a3466d4495815605b400e805f0016042c4368cbb02ce11740ba805f169a17ac24a8cec90db05b41ea83cb10da017c452848d1769229623180f500b62cf40a3879290db02740b68011012605bc09c80c3006a02ac02f805d00b6) (ReplayFast.packedGroup 6 0x41a411f8c6a83fb159c87c8730833f16ec3a3874d0ea21bd431186d30ace14dc19b842710363cfc43041238196066423f80510efa2244090864f02463f0c339825b037a067631085c0819b0f9c06b8051186e476c0398359234e30ac02081c3001e1b1c1db40978262017402880cd092a315c61c803b00da035c0cc80bd012e1972066c49506ba30e45ef83d9019a13f463640cd87b2066464b83eb00e6017462b835d0262035c02880c904b618ec32882b5190a479c23f81fd037606f40b783330bd60b7c613401d841a0d740d083cd09fa007204bc6370c6a193c1a18121012e0e0c0cf401d8ee608341e783cd078e0474000800b01ea02ac00e8315187230bc5e683e723b603341a8819d183611641c4819302cd0d4601d805d185a096c0288615045a469c6154315841a0f3c1e3811d0262002c06b800101560174028801d03320c545ef8bd117aa032c205825b0c7606ec0b68b6717950c560cc811d0262002c06b800100ba014401d8175017a19c41d9863508160d0c62b825b18d909262f385e3013a004417b918c841b092c24a811d00020c54106806d00de2d6434e8c27073a3082106c31500020474318824916ae096c5e980c9033204c400580d700a218ec1a1820d19160d441aa80430dc9083608e8bd3049200045ab80c9033204c41f3840b041a06f21a8c051191631841aa80430c2e070c621824111490d0e32683870c7d0c56000811d0c6209245ab825b049606845e980c9179e172c0cc81310016035c028867b16b21a4418a839d081606f431d807118be401c90143158c62096c5e980c9033204c406b80ab003a0d0c85482b50ca6193c1a88673062a06e4165816d02de059461343439916010c1aa8bcf0b962f4c0cc8631112a04c406b8051190a19241a185210a3e128433f81b90c7632145a3806f0efe45fc3bb875f0ef119fe5a280ab013a0074008816d02de024c2678c2720a6117c0b346498332035c028877b0c7606f40dc847f0cfe192463086e50c7d1a4608e824900022d5c1258bd3066a08341f38b45190a212c324420d823a09240008b57049606845e98335066619ec5ac863104b603240cc8131001602ac04e8051003a0044351839d0816320436881bb02da05bc0498c21044205948a782cb18be071c106869122ad1b460cc80d700a218ec038806f18be448461046a397a60cd4318825b01922f3c2e581990262035c0288c8b190a0d5402187730c7618fc3728c61200219fe00e816d02de453c613467b80020474318824916ae096c5e980c9033204c400580d700a201b40ba863b037606e423f840b066a322c6428355033e192605780ab07de407464e463b8ce619bc327863d070f0e1c0904249823a092c0d081310002002c24a8bd3179e06642e5871b235e480c110833304922d6401d81750c7302f4837463180ba2ebc6284493815e02b404e85cb212a10542908291092617fe2cd8f3e823b047426bc24b092b12348cf40078332030c06b818b04b618a4316864b1f6e1d4c1c58387000d047600580010342092c08e82dba3ce092a08ec46308fe0e841d283a702620b6c08e91af006a027402e8021002237fc7518e991c9e030c0cc837f234e12cc71a868703861f54315816d02ea19ec66e8f9703c90476098811c86e70d745d6411d866600d43ed87f10fea047408086ed16da13f46ff42db88fe0e9401a813101ae017402880c500c60b6c314862f066619d43ed87730fea04741c18387037a184c31e81f71be90b6e062847f074e0e9401a813101ae017403186290c960b6c73b8e25177a42a40cc87d5091e17ac766816f05be37a216dc0c5026200d40318629074a0e8402e805105b6469c3b987f51cd238541c3825b23410b6e062803500c618a47db864b01ae01741b9835d05b50dce1d283a11cd23854720825b06e50b6e06b80c5006a018c314864b0c5618d47db847f074a017c02e802100220dfc26182db232a06643ea865d091e05bc66985eb0d3a36fa16dc25b2152123c2f582db074a384471f83738ea6070c1c581fa85b702b40558021003a0cbc19384690bfe0b6c21285968497002c07a91010496002c09a87868497002c00080f500b6092c0a38373070e1e621b9c24b001603d402d81470ee230ec02e8c59034200041b982b5190e125400580f500b6051c64c840b0f3e118c0fe8496892b066402e8c59015e0274028909d18de096c06480990cea105405680ab013a11fc0de81bb066605b40b7832f215630a21b9c7710332017462c80d7015a027402887550c9a0dcc32880cb017a032464c8be118de0f54646835500861b94631823f05210dce02e8c5904b6099463784d7190d0a3619d84870e2e1b42125c00b026630ea0d0c00b01ea355c005805b01ea05143c3419f807601b406b81990cba02f431b86330c9e186431e81f7023d045e33f81e480ff08b403f410b85060cea082c10507560eb477141059da20ebc76a400d875a2eaa000c10b0016017c0008e07001a37f4082805f16d213f41eb83d9022d041602f8035198602ec082819f0c6e02020cfc05f198602ec07a91ef006a3f7208bce1307563872082c05f198602ec02d8d5900ba37cc07a91ef006a05b465d81051c1e06848fe4105803a02ac0b282cb015a027402f8341229e37e4809805d00be37cc0e3826101763f24106400d8016)))) (q (q (q (ReplayFast.packedGroup 6 0x432a24ac1011069124e2ea859f218911e67f485c0888706d47bf44318a063cea1ebc46511d90ece2d5911a871301b48c84387880213c2091c40502450e1601e876283e70e9c44a41c5838a07ca1b9c45f1ae90d76060808086a30304845434987d61d6202dc3e500b50d0e0d38b66800f033c003433d8076197218ac46723d10b8e281911285bf0c2c39642db80aa1d5215bc0bb0e950ace17a8f4a815b069c056426d8c0a1912133c6051ee1092e1398efa849301bc03890c6848b100c13b80b6841b3d9415641fd8baa175c44e41f983c608da0fbc6951ec61a6415585790bb907be18e8602839709b410341bf805200540f841a1839a08120cfc5350975000e0628002800b04b483b814a8007000c002418b80960442057c511015d048e1d2810481e714244e940db95e204044a940cd93a202be28a8a06815b03cc8c740ab839e07ba04bc0c107d2185203fc4ad005d01762cf8fa30bdd016e1ab83b880a3139c8cb4021895e0f04295401d91f2078c485401184320932007c2fd001718241a64007847e0124049400180b60004003800b001e03d40a38d5d02721e1a007c05b182d000602d8007000200440078c03015e027420a83a500b6356a007c01d0022016c00381a10002002c02e807f006a0e841d283a70272008404b800f233e35bc65884fd0cba2f5c6bd400f8042016c02e80510bc2117c8f1800f07a60f246b58d97195a353c6c8849300da0fac30e8d76801f017402d800f1ade36946588d53079a469c036865d01b236840668d62812f025c1ec83d7001d025e057809d082a0e84010813901860e9402d80af01560174028800f1ade0f3c27e85eb1b4235ec03983eb06b2096c0c586290daa18f41dc819b088e36342fc847880ff002c003805b00fe2f240ba801d002203d4057809d012a1eb420a8c14812b119c0c9407f800e016c59b8b3500220684000919f001e30541ec83a323ba102c2e584fd113e302c2e087470ac21b9a00ec011000e0004057809d003a0dc41d08415166500760d0801100b6001c000800b00fe300c607801d182a0f541e38bc9182600ec1f583590cba18cc36a83b6803b001c02d805d180e0684000800b07ce477406591a7180a01040e181f91816096c04a801d17910256205800b02ea08b415b87ac80ff17a42f3805b01ea00d41d283a7233e003c6d291a71ac6356c8da80c30d0e18a4315863500fe13f46bd407f9f6e016c02e8d6f0386096c0fd838500fe32c434e8d5300de03648a9407f82ea01fa010c05b06ba2d7a008c48d0021007600e805b00a21a7460083cf01b2304c6018359032e3ed200ec0ad00b6007c038806d00de30245e48c01048a0b8c10f4011800e025402d8c1523ba00040078011234e3012008c05b000e025460a81a10002003c1ae846323ba172c0058011003a302c1d1805d180e014402081c310121dcc3fa825b07160e0c2d181fb0b761a0c3a286170dfa036c21a4011a3ba118c1ae847f00b600840088c0306fe469c2598c05012e13f4605409780b6017460381c30262096c04b805b00ba301c0e180410196027400886330cde19e432e81e517920884141809302da06fa04bcfb70f4607ea04ac001000e003c02d800b01ea00d41d283a71b4a356c8da80c3234e358c34386290c561b5431a865d19620f3c6d083eb00bf0d641db400f80b62ccc1d083a51b25001e000805f012a025c1d084d7097e0b6c12581a10002025c1d083a5074e025426b8ed90b960dcc02e8e69001604d40078051000e3a64244801c812f0254007824b001606840008097026611042e58c3d073e30ca04bc00f0496025c3fe8442812f0254007824b0342000404b87a50b9612345e34097801e092c2dc8440812b092c0d08095012d03fe20d8426812f003c12581a10002002c07f8097026a0084008837f0246200c2e284408247017461e812309aa30b2091c0fd10f9047637a8713090d03fe0058133012f003c12581a10002008400880970b8a46c43c84097801e110412540958b96003c220401d86920b22007c24b00160684000811d041a0d7400e8097001e01f404a85e108c6117c8f1846717961eb2066c63306b2454a04ac00b0002092c0d0811d003a083404b800f00fa10141ef400f8002002c0d0824b023a083400e8097080a0d7402e800f0a0e31545e8840b00e60f6404a84fd189502561ec805d185a0d7409880af015a02ac04a825d04be313c62d860108f6123c2f58249067a0cb204ac19906ba035c05680ab00ba014431d81bd03760ccc19a816f189e307419782df2085003e00580010342092c08e820d003a025c066820d04960b6c00580010342047400e8097080a118c1ef843908fe0e8c1f3835d0262035c091838b070610c4217800f012a03fc039806f184a123c34e85ea81ff032c0cc83e701ae01441a186510dd20acc2b0919903960edc5a18f0a812b002c00081a104960474106801d012e032c0cc83e706ba04c406b8051012a01cc1a1863b0ca21ba40de81bb056a0ee40b783372262112a04ac4fd18d5003e000800b01ae092c09881a1023a083400e809707ce0e8c16d843900420044091842f08620e0c065819906fe118c23f835d06e2014404a826504b6099c0cf86550cee1d540dd81f7001e03fc3f8419f80020e0c20283df07460f9c363819f10fe07f429b882b076e) (ReplayFast.packedGroup 6 0x3a4c3f28e5e9ad7024440f44f1861213c416a4d6586120c2c52f4d6385523eba6b0c04d021d299e552830f14cd2996185830914c935665428ac11dea2b6a6abc46102b2116a6aac6b50ed5354e232877c9aa3039c07485969a9f119c1f04d4d90a63f92392c7250ef134ee184861687af02dc04283d690070c1482a409d9006128c10c853100f614b417f809108ce187440683c104a609c40f38295013a00bc0ad818e9a5f17f42cb48038b3634f410c84a30a6214b41fe8d2f1a76163c03d82ff0122119c30e880d0782094c7a08c071e42200c263841507c50c6618c907e9a7b119479f4d3b85fe0bac5ef8345101934be17f808505160942696c465092d34ae0af845a9a533a4475d855b1d813486050809f065d347e137832e9a1b168c2de4cfd86160cda67dc1e312f9339e6738e4298a331443ab4cf58b5233742f74cf18b52107489a85ee99df182c21c910299d70be4192815705d92fae21c82c096bf106c5af44ab86462fac17544118826104405b407f895601fa672c15f05d933767f084348c8b167c3224cdb8b4616945434bff8a72078c5ff4cd59b6610aa641cc510d492106641826c8e5f21043974cd38606333e2d4841d226a3df2665c08d01290b8e38c82e28eff0a6c3bf4cc583c6262a5b5c1e316d5330e14d85b10e5132ce8888f7c99631b9c365810a995f16a42d58a148e4b3dec436467b83c619ec11b469983c631e411b86990e4932b61418ef719531b3c19b4bd5850644ec37383030e622f541334ca38a2225ea64ec6a70cad325e2018266991704f40c64c8587f611d2641c2ab0a02328a640c0fd18492fb62d98bec8737427c1cd4c6d81fa4612635c4c9009e07aa634c5bf1e0217c2367c6230d9d319e201847498a70a0c6294c618b6e180a629cc531e36317629d830304cd316e14189b8979f2f3c7794c57850626f2224c79108913156141873498a70a0c8b94c518e0a112a627cf811ea1312e7c080fe98931734621c2bf087930fe20e8f5e986f0a0c2b34c2f85062e72616c029005a1092444c0fd111130ae051847a89bf1d3439384de984f03f43c24c2585363dda611c6130dae0de2610cf550b7d307e7869140983b15c48b14bff97fe1abc15585790ae6431260dc5370b7930562d285a11501304e14d85a50571006e03b801b1815303e60382ea9757167c5d54c0d8f223d4a605c2ed05de01e46034c0980ee01e41774c07854a0a9c0174c058b4a168c5344c03863a0d32600c40b1ded2ffe3a890cc97ef0f845f8c0d108292fb6302913297d709dc3014be98f223bca5f1d1c523d92f868df85f08b8b03d42e244fb89f613dc200c4011e792f7e2cd918a97bb0534227467b8cf61a52157d189055d2f6e0f18b8d971a45825ecc5150a0d2cce2eb8b3297af1b2c19d4bd58a76159a5e9c0f5029a06325e8c22d05612f3e3808708979b0a0c0f19054979701140494bc9836605da5e3c1e313052ebe0f18988975b078c4c04bab8b42168c592420d8b260baa0bdc29b01f208340bd4b8d8ae61c6a5b6c30b1e352dae7b1886c8c4318842dd4b699eaa3f925b0c30b20a92d7e20e8b0a96b317a4232816705e12d5e0f18978968f119c7cd47ad8f5a16ea5a1c0fd08512c4e3578b12966f0dd42134b3585320a5a599c41b22c52c4e2b982aa91db03f43a946ed836a1bb245ed1850859229620c9188913f0a6c2d7861e89a31344265837d21d119c638b87030df216a420c8670913b106444ad1890f552246448875c8f8b1f1477c48918df2466a444d1852335196608d86fb0cb204ea282c5a10a0921fe29d877890fb078c436c29b05550db61b6916e868f0d1c2ee486185ea3412425c5870bd520d687f85dc9057105c215482782021d4a40dc1b51f8120261858fc08ffb09fc1264753a0f21d4a376c30b0dd91fd621d8e5c8fe3077c15545058a0a16ea3edc6ad0d5e1be42ee857708551f567dc876e8fa329f41858b128f973cdc25e47c5853622223dfcf731f211e9e35387a68f5b1d1c3838ef287e30fc420a47a78d920ab414d8a628a1b143450247a59f2a17023d1c5ef0aa612023d0c0b3065d1e7e17d8d048f33168c862432d84ea069419647918e0e43aa3c3c14d218d1b9629a86e48f0300ac00c810e8eef1ddc2e0477f81fa0ab23bec5990c1617aa3bdc0f523751de62d5830b0be11dde23387470dea43623bac70b0ee71db42f747718bb245b23b2c3091fca3db482e47238df21c8a3b1c6c91f2a3f923afc5b709fd0dbe1b7836109911d667bd85f08eab0dc426447538b7e1d2e3a386a70dea135a38dc8890b811bb635487aa8dcb143c23c41258dce1cec3a38f63024a16ea348c51709421a42370c49b0a0614d48bb46258a2e1892368d0fd08551a8e2e58c308d3b169c8e346918b6a13d233fcd3b0ab634da33dcf63056119de08080fd11791976080865c8ce3109c219839d090119be20d90c11ede109a32ec1b50f561b3419d463b883218ea32ad14b18f9194e00c81f08c9f160c2f54631883218c2002c0050291192686381d91fbd19163b285be8c7f04047c8411d820206d408e8f908c770404318c5a321c903860708ef8848f0a6c08082471df118761be81e9099d185e29e914c8c2b3d8c3d545c583be0ac2283c5d50dce1d1c7f244fd820210b46d982b089e33fdc2f844d7885215fc15644bf8bb2)) (q (ReplayFast.packedGroup 6 0x2a8e185830914c529965328aa2a0773be454f495f85ee257a478c67711e140be23383da8ca3035c3284111808a0442810c04d02212d4e2cc82c916a54076464810111613d2e2cc82c317493d1e0248f4a97d717345f585ce92bf3d1c0d282ea917722ec07e895ea033069c2298168a02f31ac0f64da79b4e405c0db81b311fd405e4df81b11211369e46788c5036a22c2570cda7016d2b6e5428ac1060a2b6a563cac715220c145704b5796ae270280acaf701b63e42647c3a5073a323a809c43908e540260269008a02301ec03c807705de0bcc2f4859508b5402e0808f76a0030a0c35b4f6d9df23db477a48019f5220027ffc4650cb5201e40382de9b4f02a4052847a8bc717842f18da69a7f0ebc1d68d3e9feb01d4011801300ee063c0884feda1fa3e42454c5351f5222a2701c537227535fe70181371afd041628083a7020932ee05480a700f601e483d852e994f32ec6534fe983be20d27f0c0a7014a0b3c1934fdd88f6117422d4fd7861e1d827e7c17103753f2e03c80771f853f2603c807705ee0bba7e1c2f505dd3b562db84a91da90aa6016802b05513b662508ed89f7300ac2108e739ce642da7d6c2f7047e09bc17881a5016d3d7e17f8f5e87770a246ed841107763cb27d4c07900f641a27cacb4b1f2a2ef27d1c27d0a593e6e1fe9048856f3ffc15b4f5b874a0eac7ad48df91be04044594f99877a14aa7cbc10111f53d6e7ad8bb69f2b0e945db4f7b8b12179c0128079002601d46ca9179059d3dc606380c5173507260e181c905553dbe2d28fd110d93dae027905906fd2f1e5e389fc8afb15f41554f698b3616642904f5f9bb60d3a5edc53917b53d6e5d8804f1e953d560e18f5384b607ea5e8c0c717a1255e08089569b8316946e04f4b8b363f3a7a4c10112113cee2f285e7205d2ab62f2858701522ab423a4f37895214b2786c4a90a8614b23fec3051dea0cdc10587fc9df70c14774c5d91e353b660ea84fe9b630cdc29d8db09dab150c27a4ed18bae1cea766c40307f642c2664c1a719913b2e2db854309ed007e0168025003e005c17c8c0e9d073a0c3434ec7a0fa099a66ec5a919ba3df236dc357076e1b6c1bc4ec588323da26f6c30f05460b4268ac21905de0bac2c980f1068614c2323c19b0196191a684c3f307311ade77a83050d6d201e8de8806994f34246534d0fa0ce153a684cd1502e23422655cd1b195605c46874daf9d5a37b20b9c17502e636ba6f6ca070a06282a5d7cbaf140d15ae6f6856a9d5b143c2848a049d4b00dc03246a18cea1a82751cc7d026e361a750c0dd02a53a7617e818e9d33456410f4e959a960e946a34e93888e059a742d1591e993a0e80a82869cfb16e42904e7b8066019273bc5370a6a28ca539c5a314e539d615182d29ce7069c0b2412d835604b2737c07100de32da6b1c02d0056358a01ec171007a020215ace57056a3a9a736c2ff1aa539a6305849684e7128428b84ca83ab075413982009ccf09c48118f209ccb0fa424042bd80aa015c15e4e6384f6081a728c0fd236d393e29a8b8c9c9b45947be4e45809e3362720c7130ed2439c240400384b6000a71fc5ab1ed61cb271bc2f905da16248c547d980f201d412787d89c6b03640cb815283bb087c0ee852a9c67128c29646e38dea1b8a717c8a50d9138b60628066860f0c1c19b4e2b89524342711c59505d9386e2c7815f05f2430a70ac52d0416431a708cead09b23a9a707c15f05f20bb2700c3c3216d37fe0a78f529bfb04043d54df9853a0b4a6fbc419086506e606181b91fae01926f9c3a11db137b689b85ba9bd704d40998c3c8c3f176414e861e9bd3459c2dd4de185460c1415c4d5d85ee43226a7d0d1043208325ebc13317ad300e3048c029a5702446a7438588c234aa008c2f7002102fe05f8384959b1754566465180aa19421adc0c306b52f5e0cc8d5c97a30eac01c8064845f2f442ed822f22b62f5a5e8c6e70e761b2c7b18bd10675376e1458289016d31b68cd829d18d915362db854d0c05374e08086c89ba3168c86e4dcd8c0609dc25582ef01e2059a6e0cfed0b7536fe20d80fb08523dcc7cc4dbb86420c7c05b4c0385ea300a6dac1b5090536ce6c882909b4f01dc85c4da580ea01ec1f04aad80ee01ec22d41c5838a32345568c9e80370be405280a7065e006a66fc09f19bd368e17e90ae9b43129c0f384ca9b37064c0c780e51fe12a8e5518ae89b3300bc0ad8c0a8eb30c243ac8fde9a27344c61891d317dd364e14e8d929b2f088c19b4acd8bae17645664d9580ee01e41784d7d8bc6064a66fc16b031d336603d8d7c999306b41764229999239f466f82291c6d33266648223045a3362664ccc9044a38ba6c9c30905a5364613582710a5935ce25184cb1ae6363e02784c886bb00fc1ae4c6b8b2607446354d8d834a05aa6c5c029217935f61b0802e982f305c68c8bfb026e33fa6aec0d70241305e6be8c17027235726bec133026a30ea354c6a9055535ee13c820295472b441828aa286730c2419c4aad873e324a532ca65155935e64d089b5060a271a3f5c7eb202e263a6bbc0ef0b2d35d64f280ff13f535ce2518531200a132a5d5cbab218935c60d581488fd70c2c18789a2800300043f54c698b3e31a2556caad061e29ba6b7c3091efa3fdc16a4d6d884e03fc20c8b1c8fcb383463f8d891d56) (ReplayFast.packedGroup 6 0x1b3c61b4c43988647f623491fa9887310c8fdc5d71399310e8f886091886166422f90ba9887310c4ea91f1063a0bd4304856d0b761d34311834f04fe47c418e86090bb6159c29d86030b1647aa621d1f1063a310c30485b70a86180a621d1f123f614041368c43180547ee8f882f50c1236bc8fbc59b23e7117c2f551f18bb226927c5cf8b090d47be28e826c9e1f175c7874d778002252c10c90ad0a5e164c4af906e825335dc0944151806e05421bbc35506ed225608088948e47175c2de419f8e46067a6cbc3051b2e3bd28f4c535218932fe14d8cbea3cf0bfc048825498c3181c63051e3860a35fa8f0c5b50ba1137e24d84de8ebf12a42a1875e893f127424f4ee38936140c25d4df3843a0bc264dc21921de0bbc2c48593035a17ac79390d0981b053c60641238246326c6f98ee2a3bf16842d2899c992b14ac29882771d31323e181800a8247048c6478c948fb71a0487646d18fb60ab42bc857f0da1477625381cd0995476e23183daa3b31d447f251d7a3ae143c06651d7815e27528e9d20506fd32f603680731979473e17b82ea8c9b193436c83789523168c54851bfa37e11d28e3c5972387108c210802e9d833b042ad8e90a37f11f43038602a37b262414189c4a2df128c8b791328317062c81084cea36f42b41fe90d0a363011c0f851af8112439a568c5d50bb22b42107c1c704c2083a8d4c4b1042e14b24a5c2f704320942122c0790489000e1d280029287027c0598414926f24dc4a5894290a7214c2dd51a7863a468617a82ea9e033be47808778a33f175441a519d83c61f0a8cbc035018604e4031425980e209643205195843238ca3eac7d50c2d3a6e74d8c6e8e233d4437183b087230e443888480a3230f0c858518fa13e13fa8c6c51f0d35462628f90889b7f06cc6df51858a6a45c20b4c1a702d145fe35d86f70f0907663d581d91ce932fe2d2828492c3150c858417382e6331c0b78cbe91e301d412746778cee23c407c8960a2f3082c79b517399b60a128b7c5472161320e0a78c830d91438e490810114b924d649a8101150924de4a589368d4314d433e41bd81920a1c35081bc9297438c4a5830f1245424605d9090a2cf46a43c24e75860a39d2871c309060a24d26afc0f921c615fc7bb4d1b9a3637ac6af4aab820245b230ac6150ccd099613282631c910ce60b7833895472a8c555516581da06a28b0c30f0e592a462d2859f15213b860cb8ee0986f14dc61b5057835a415a7dcc5a90bdd323e1d18c8e877f0efc7dc4d1585ee345201ec0bd007943de0628068a1b316148b04ecb88c643da73dc4a91d9539be05d8e7a955b02945564e3582de38d200dc027003537360368e6e901317544044d99864637325acc2f91b311a6629c869883f314e40fc467b8a7219ea289c45d16b1006e009801a8a1b144c28650438d020e4c1ef4fcf88b243627c4c04b1f113b8605e8fce868b0cfc1a285ea9da7410c7708ed2a05b40b475a51618b16164c87f515d84f2081a8adc2810a7e159a8acc1b5051943ae35a82b898471b9c20590ea88af165422b82b2893f126c24f8c22a2af14f48be46438b6a1a448d586432409454e79283f5013e11ea88ac5a906123fe48de8f7ca197183c23282fd222a432a8a8c4630cb531460a78c50a27344e42dd4bd388361e145e9844aa29b155419b514b8a6e1cea864c59b0bd51dce2d4841908661c0c3b94ee1a1923b828a2c1e3086135fe6bf8c72a277066c59851378a6a252289ac46f08e202da899c5310a5609dc2a75131809a0dfa897c11b193944b618e854304cd449e6f88d69026e3132892c16f194944862d285bc8afb1d042ee87210d5e15f288fc53903c6457a2bec57d0979447685585911c01446e18485f2a15306640dd4151826e0542121c4a3215641cc1b98047048642a2387c4e91cc50e462d686fd0e1e0e423c0c04d0f020dfa84fd09f1e79444e13c908291df00a401684d106fd22ee45d810101f223ba836c04920d9444630790baa207063c022818ca2031cec2ba84ba993b03e409d8c9d0f5543fe84f839694d3359453450fd8a620f3c12949d393a6140c28589d093a7274c2888a04a1ef160c79f4021805a087c13b8020a1d30b9c05650e784320bdc1294ca99952159a872c56d08f1438e07d8f84a1bb17a41a650d9834e3212866c1a702d5432e30782fd0699432682183ab19253a8e0698f249c173a8c705442d820246a421650c385fe056c1788243031142f635785370bb942e608391baa15f06b423d50ad843214c2855c3c30a6142a604980d11eb142662eb8c1ea11f04c40868d12a0ef032483b508d85fa0d3a6bec5e11af9422e0248cd8a0ff153c1fe8530a0fb01d417c907c847f033c11f9146a0fb02346cc504585ce453c88f816b08c2411283dc2c10586172c0a3504980720eac824426b891a3c9211dc26b047541de12f8640a0730f9c1ce9038a0e7128c267405186be0142837c27120651a1e2fd859685230314343423b84760a420d4c1a9025d0d5e1f28357076d35de0768d769fbb06b430085271fba11f2833c23b051d41960cd825d0c79416603882630c81415e1fb8601091a11ea828c2fb04a54126063806689c31394270504585fe02140c95043a08632341d28ed6a0870e741d08c98a07f0c244d34aab953e2b9c1828ace95472a8c536830f1555))) (q (q (ReplayFast.packedGroup 6 0x14848eb809523ca2f0206dc9d501b609168eb8a7281b70764117846905ea2c0c57b8afb0832168c2df91d70e8e310c37a870701b611945e9400180020912629c001238d307e00091c2981f00047c44c0b8002432a603c001226923be00088ee80ff000403f4bdd800241f25eac00121152d660008e44966700048374b0180023eb21ddc00107752bfe0008f5e95e3000486d4ae180022b82575c0011e752b5e0008ec6956300046074aab8002376a53bc0011b7528ce0008b589463000466c431980020c62208c00108210f5e00083d6945f00046034a2d8002302a268c00109a1254e000912a929f000489f48b5800240d225ec001206502de00080b6805f0004017422f939226dc5188243045e14d439d8f63120204043d58990845f28c411781d904862bfc4a980db036a12f4333873b02fa39dc03e894b04fe197453b44bd8dee3e4457b422f946212f4302859903b228cc23190d70a6a090c117843904da1404517830304ce14ec62a897a845f090c29a875d0df219ac45a88c7048606c407d817d1f2208bc51648b5848622d4448894e946718142cc81d901b628cc73b8a5b88c6435a519c2430e763d8c3d58a76946312f48d781d8944b18148c549518e763d8c4a2c77b0f5523a634b90d0897b12f438cc7190a6a27542d1824321891c6612186e515f112f65818af7097a168c1218753218a03d48dd8e768acf040471744ff8d0213fa25ecb0305472bdc06d863083b327240ec82a30ace11a4474845f0f3e090c73b84bd1e6614044a2873b0e321bdc2378951144a0dc463c4a258786117c5fb8f5892a3245c31f8a2c928b0a8c0ec845f0ace1e7c73b88e904861cec37b9014897b0a8c2b384bd134923a61518d110acf25444d282430ace2b5c90789448acf289429a88e9134a0a8c2b389a50546090c51285350bba1abc4a88a311ba6253a518c2430c0a14d43ae86f91f2204048f84a2592a2269406d8e2f15ed254615186050b323c644d281d91cee254451885991e322894121919c946323a415189a50c0a166478c8e7703b225442b3c2430ace4674651456784861b9c3898731145e0c0c133853b18aa159c5188335090528be1218e0312f5254630285991e3239dc1218ad71466314c3ae84050df22bdc4a68f5091d311a40ec44bd857e23a2151c1d904860a8c25e8af50a6a11a45808af908321b9c8b1871306e212042028f58929b0dc47ac4939866e082c13f880c8eef090c23c44bd8546090c37242a396062bc40ec882712a60a8c73b82ff01220f0c4b08af71b5e10643bb42a39606090c15144b7887239a2169c467010e337a0c8c2ff012234ac0c883b517b90a8e3cc8af683b3090c64d81d905462bb45578af10a6a2bac20e8c511a222532151c1d91936090c1698e77134a0a8c57d919d145d0a8e73b89391a22106c25b82a323fa12f249cc41b048631447c28c1f12a603d40a6902491d3231c63689ca897b090c4a785b11e1e340c1da8961121912de8fd892485a7076464d86050b32090c17d8f1922a212dc1698535097a2aac4a844bd8c0a166478c853505f6106c25e82bf23f614d4121894f00160c0c3ab873b1e1e24947ea8cc3076a417424c820b0a6112f630285991e3214d420d91fd048622d407e8f8485a72bec06d895315fe0a740a78dbf22fe23a416982bf191d12de2cc86051e32090c55889390a6a402c14d8a5a83b3272464d84bd134a07644e6853504862ccc25b87c283b316643028afb03b23c641218ad7146629dc56ac3051c0512f664d89a524022f5457d8ad5145e078c29a824318aa1d0429d84bc97ab106c8af8e7717aa090c51281e30af92f5673b897b04862f528afce7704862b5c5198f0f18aa1d5c1da853b1faa099c181915f20b948062cc860504863c649008afb12a2483e29a8aaaa40316643028f1903b247c429a91fd883647ee1218c50a3e3166478c890083b32b5c06d8953029e076453b515f841614ba64dd1d713aa457c539c5350486448429a8a731935457e5588b0322be39dc14e8a770b4a0a1407a91bb01b5457e64d85a315ed12f634787210a6a3bc425e820b093214b2801c09104a537a617d83528a6712a42a185329937090c2de4c439bd22c0a577c2f71935083610c820d21591ef66c890028bd317a41738e008bd30f0c855852f0952417a121c2430baa275a170c40308f5090e2f485b30c0a16648fd91f10f7a00045778fa9094647cc170824295df0be48d647bda3f611a42f48c4323e2176c8fe920104ce34542a187bd15a625345788aef14562bcc6da850303c6457c38947bd8bd24804133854323e247f48fd847108de16cc30291ff0af215dc90787bd12a948068fd85e90c0a166490091f0a3fb47c42f491af8c0a16648c547bd800247c42bc87bd12a647f405b8431122e077c8d7520f8202461a8fec57912a6483c21845e9a3fa17a48fbc5b71db3150c8768e330d023b622f4d1fd23f6485c2fa92110bd247da90bd1fb23fa485625191eaa42300048fd91fd1f52128c2cd91f10bea17ec2f5918905c342ac1be821d05c2471a8fed1fd087647ec90892138952150c8f552119b5e14645e1520f83c6254a906c5970d2f000434b52018c024802905c559066d255e4ab8af4a4130a0c4bd52078a8638aa901c28f172d480622f83c30a5e0b742f551ff8646152c30146cf8216) (ReplayFast.packedGroup 6 0x284629b897c922f245c6fe8a1098af315c4c0521f8d3616e428f521d87162e82837d06f0dcd3eae1168cec99b3319c66c47d98a021a6a114c07504521f62345c5431c65083e7d5868b041d486e4b0851e89ff12a427f5219894616dc2a184fea42f086c05b45498a96152405b454d8c120c7c2a6521184160ed48344d679ace25828eec6090b6e150c4b0860307f60c8423a4d6788a23d024accd6712b210744ad517f8b4645fa6f7c5370a6a26122face010b2217d48f54d67883610644b14205840a427c8ee4c479bde359c09b8c46a41f0a0c4bb5201825e051a8fec501211112ee28884baa3df150c79b8c61042647ba79ccf391cf5294e29a8a5298ab14dc62a51fb88223cb2588c36d07c12c2e5858dff16210b8e171873aa3eb0df426751f18bae176455451d18a6214ac2a59142a36b46d48e851ef88da0c9a8f2c21f1e9a02c405a854b237d4786293860280431a5c010802e99b338ec03c869719b200ba875c40322651b6e20586da9e73092c7864a238a6a14dc5114a538a6e294a0bbc1b102ed28a629b853514513b0e2d287229d2b3a545fe4d7186f600ba3fec6e70bba1b2c36087fc865f0bac1978d0185d606941784a558a6e14d452a4c199a0230645fe4ac789622b1a643cc871d8535961c58eb6800b35c400248db8a6e14d446d43f187e20f82563c697158e01e471d47a1816a1e82010c0211d7d2b1e34b8525014e3ce2534ca69158d2a9e2d585f121d61daa534ca69061e359455346278baa189a81fc53714812b6e56d8a67a07e299a76bc5311dae14aa764c51508f1321e64383a11d91471e274852c9597175c2ec8acaa387175c2ec8ac89e0714f47814f39895e38ec79c854e9d7f0f042984d8998fe383409b8d88888b14848eb84449bd70f048344cc180ea01ec6604445888a3afa68dce25074a3882680cd1b027204dc6804c9980560dfa646cc8d19320ea41d58c9e993332641d68eea983337ac60c50ed8d024524876509f83aa1c3c719502da05a313283fc60d23c140b672b83a51cb53b6e83f852c9daf09dc10f4e3b8a5a14bc03d8696991b3b6c76b83af1919313e4ff8c4f13c1316671d83a51c79048e0918c589ce3477c2de4e6b83520d32275c4eb213d048e73583a11ce10416082812298eb40b463a91f518f51c863908eb2a363264c08d89d89d5f145c4574c759d5e0e7463a4dd7829e375a390cc7d07423ada25dc7410e420dd425d857b22c5429e1a9834d206209bc85346a3987a1a8c61d4d9388c2432219ccd9306721b227d9c19b1f6546ae7ef8a60a33b16ec880c7470e921c7488041918f0a03fc07a8190a327077c7b750c3806618e273ac3051cea05bc6e04d6b862a28c46b5501197b6284a0b0c38b1d71008e011816099cb40446724957863a255a477c02511dd134625284d09a5b183c6964ee38a6a3b8a25bc465096d083617b820ca04b0d8c79744a5894a409265ec06f19793efe0298fbe9c9b17547265045834a41125f5c60b17d53f762018fdc960301d45804d9981623662321c5170c85419615390c291df005c4774f5b81924192741c3af1eb530260628e828f8717643e14ab198122ac206dc58d01b536c63a886d30e9a188c1418db1186d253e1928323129d463e2328da301ca3a720c8c371032144be3cc89949ffb3ff41a64c51883a31420d4c149225e06a262dcc5b12f945fe2d28994a2bf0a6c45e513f94fe209c49751358b4616945454c698ab231a2897c14b01c6052254dc1a51e4d28b62d285a1153508467ef886d14c5058e0b185951991058e0b1845a82c30bdc0158015156228b41088161016d239e07e88e699cb0be45178ce49af31fac6bc48bd820222f2648c29b20152556284895494f7142453c41f38b7229ea082c10503e632241d48c90a25747740f550db8b3e17c2865c30b13ad422e2cd9150a0fb1f144d0506f8aee109a27bc101114901fe03f84f6a0db050c1a6503585fe4322819c46b016d40961bd84c8a02b011c0258192a00712848d5835f09f53eb647f89a3029e26f27aec4650c1e3d72079c51501e53e261d383a317f12b062ec8ac098d7164c63584ca989f313c4f64cdd82023e1208ac41919ba443407a8115028907760ee852e9ebf3d244ee4c2b813e30aa79dd0f90ed136166c2813718f53b1e12691b104a139de1ed906d07bd39162cf8c208d9b3f7c3668ff895ff100c57f455d8bae1e62146c55d0abe0a32720c82713bd2f8e7208be30dcd376e2ea8f0297c715742a88be2855f106408082ae9b7f150c6d74d4f85ee353a53dd1d714f536ee1a0801094f7003c53d874713a2090c8144d03858a3afa66fc12d1b0d33661e2852a99870bfc651c09108ce063a64dc60f2119323e29a850698171e74605419188ce064253dc5bb1fca169453d4c678a8a151c05b43f98a8a464c1fc90b089ff13fc8584c4392022c0e4c888c713962bee0d9912e95f300043014af782ae2aaa4abcfe114ed0f5e0b58e9c85470c7c1eb424584fe479a117c2ff20050766154909e81b716442ca918e801f036c0ec822f001e300c15f843d225a47ba06dc1d9045e0c74007826705ea150c8f784891a09003e4e481d9045e036c0078243048a2c0c57c85350832255c7c2424581b60764117800f048a0a8a539c31d0c12319c301400f863a0bd4304918b001e16241a791a1047e)) (q (ReplayFast.packedGroup 6 0x494010815103a3119c8bd82fd0c12193c7a0858903a23c4c04891bb1d3a03941a982cf069d0d4e6c6860123d50746304831d19d62bfc3014151824a00840e88321063a3f8425981ed095e16e417e860906a60b1423385eb097a3c4c0b681a302a20254043871d12ad05461a9814302a112f617e860906a6119c0b690cf191605461998150895f12cc01081d10c12049423382fd0b720d042f58521174907460108609024a0bf41a781d1010e18247898db283a3049417e85b9004218241a682c50bd20d3c23380951d3a3fd408381d0859f193c30181a704e212f40b5845907bd074630485eb0d2e193c2c48d910c06406c45a83df0786149c8d3816a80430084092809108ce3a740e88585059e3f6c1a2880c888b194c60741d1824a008404884671d3a01dc17e84b3059e06947ed880d224608bc1449031202a07c40e8923087772bdc4a542cf824a00842dc83bb096602448dd8221066605b41678521026211147068eab19c6066c31c803318fd111609881431c4e3b3c6798c9f0336430a0a8cb6316922dfc0a88b6e804300842598125088a12bc1818b312459111609282fd077600841708472859f0b142224021859e049423382fd0a523c4c25884a90f4a17a40108107031a057449e45e98212332a294c4b3024a0bf42f491eb0a76017491644af85fa164c6ca84b1095e2f745198529009a0252294c4b1095e164c23391a117ba14a41f04a5187860e12170c467078647ac0b182e0929b14d423c47a58952049449e8591078638046ab815d0f4a023434b45e9824a119c2e087470dea1c1c5ed853522e217a249ec535159a2eaa3d2c4671afa3a740728d6106e605aa2f4ca2117a6287a1ddc12508ce17a43d280911d3a069c1dd8c0707ad1e9609284b30f3a11a4235846d0f4a02840438413168e368c8fd804d07820dfa3d2c9570a9248f22f4c125066217a21ddc46701223a740d3879d077611644068c9b04ea47ea198c4670122183c7898e9d231e1e7460381a7066205ac1dd8c9a8bd317043a3911f0e0e1bd4092860f08ce0bf42dc85eb1e2a1e942f4893c8f4b12cc3d2493d8b120bf46648c9b1c1e409c23e47a58c1e3c4c17e84670bd61e748538331058a326c80d90271b221484575906d178117a618185e9166229045e98a50866306b419882751f45194e0168652895712ac519471d8a923e62372c14f22810ace78681d51cf5049628787a5024a0acc37285a50b763dbc0ef808f160214d465f810117b642dc89046e58b4a16ec5ed8f6f0e8e1d340ef871d0c46023c29a86e50e46246a372c3c3129e25841b88ee3123d0ace49e81250f4a0acc29a86e5129a32fc2d285bb0e8e1ae473a8535020244842eb8ab6929b169415991f10b791b9629a85a50b761d3c38b87470d7232fc0808469129a39d48ce83711eb21b9455c494da30a2a9249ec1250b4a1e9429a893d191e16f249ec4690b4a16ec890894d0bb21014610893c96031d3431185351e7e253e1e1845f1eb20dcc6d2840501a2159429d84710a5e11bc90b46e5836a1014243412597b61e943728b010a6a2e340ef8125011e285c2eb92252021023e17b821921ce023c0448ebf00ea28bc5588d01129e491e2a483bd0a5d04965ed8125020208345094b01922614d4903820d126224ac2d087228dcb491c3d286e50a6a049408090e314fa17640a785bd097e2c0460a52478f4a0f0c4b091df0b761d1c29a918521c60492372c6e512412c061058f0c80230bdc10c801121ce3afc03a808f145e2ac43d08b00a48b023c1bf51018936227a197c219065d43966fe8946a16f175c51c44ab843a2ac2159c50f05661e9491d853521ca14d43d285bb0e8e12ac37385d70bb2323c4138ab6895712ac79fc3712201323e2eb90b6980f118c4128f3f0b12161418c47a5991e1e92255c60905f6117c1e191f306e645ec2c280890a62084c60342b397b612cc29a8b8d003a209c4be40078c1e0bd423185eb0b06162418e82b3234e12ac30181a70a4e10448fd83db000e0d3a4a6c94d220146de29d8e2a841b0f0c856820d0b2217a218cc2191aba46dc8918318a4872adc6fe893a8a8f08647158547065d3ba61818ee8a3df481c8f7519da33a15bc2b69176a483175439d45078a0e33145c6523f8ea6264a142c29b0baa3dda092c1250ada15e41424ebf895e3afa5f1c5a917c53f5e2d48fd68dc31764370400387ce000a8b7c0b522dd1a8611586a0a39316a48e44b01819e2c028bfd17f218934b617e8d2d20da368a91ec2fd0c124234301901b204e160c7ff8474a4770c7468a457d8a6a15f291cc29b053a263291bc31d05ea48d6304834e98c3150c63046e58bb21b923d2c9a112221e944f252338b4a2a1257bc219041a3f0c6a783fd15ed48c610c90d112be319c76d522f8a1e282263cc50f130921de43b8c78a45b262c5ed8a0886db09f41a742a985520db2915c2fd2359307683787470b7615b460e506f8dea41ba0c5cd5103150f5e232918f07ad48a62eb85d914c1489e2dc909e8e97040483c874b0b754896080812499ab040466a8dfca43317644da47a58f4a37f285bc5d91275427e84f92190a3d3aa61e190eb23d53a9e17b821921f91a1e1e191eb2156085c0178c1f216e03c434342b7856e42420dec25d066a06f2639cea71d520e94639522384c219f2910c1a7016d) (ReplayFast.packedGroup 6 0xeb472f4019803239721c3c16d02e236e40728b66803303ac7308df101a2333404d8b8907263b8c6938ea7091a418c6fa8401070e30ac00c8af1001d3b8e315863506790e4e0cd83929d4f395c3178675071203ac7308c4d00a637c40688ccd01a6392c05c8ea707d6396424690571f9e394c6dc833521253a9e314806d1eb60e4e82b8e52871331346f8809f072503ae62680d1199a00cc6f880b907123a9c39980eb00ca0fbe098912702723f9c69340eb9d4e395c1f780d31c96097c626805301a233340368df1017218a4075863d032e36e2753c0d31c96097c626805301a233340198df11d4e1a0472c83ed23f236e407590909d4f028c04f813120ea449a74ece6f072704c475340eb8c5618d431480d31c96097c626805301a23334019806d1be202e41c98f5b0c7a394c0cc8d6901d6020c040822502da453c7244393813e028404d83ed1cb211642088f4487130e4c72b83ef01a6392c12f8c4d00a60344666803300da37c405c809f1dc60e243168fbf232e04c474e91269dc737c40cb81991b72068c6b44eab867a349a753d12702723a767958d269d0f18142d990830c052d765ae85ea9d033de46c58424886710cc34d4be18b5e0c2c29e8be088670f0c2194e758b363c423c3c20b0f0d328e0af8aee85af16148f5422f8d921a947ea829d05fe08bc10582d7029a328a739c3051271398e0ae84231c0109160ef82449ae316d42e64d05920603e44644c6792a600048df44d182620ada1e0c46701220bfc2518fa909a2128c30e8fa905fe46ec65180e5078208bc83982171ae10f067d484c70782079a268c4cb09a2366a5d5cdd30d4a1c147ea90c12422431a2e2cf1b0bba09fc35791bb0b8a479a2b4c3030c0614ec7bf83350ad124e68dd80f50d921a943538fd50d9624e482e4b6d975617c20bec0f9107a06cc0be47ad8b363d723b6c45f0b0e16447a08ea88e5317545b6444993fa112448589eb0e521db438b848108162742394cfb90d3a14ec50290b11c5626bc39483c313e911264fe89eb0b52319c5038d051f721a7429d8a0521620ed41e189f5083a11242ab87ac9a0b281c4f5876b0e923bf2633c9eb13be3324504846705fe34144e08c670de63bfc7dc85f3223614ec1818d4f135d319e3bd8f908f631ec46334e1792fa222445f4e0da1962642499ce0d1265367e780855519f936768e28fb88a0b367c2e58d9c89bf168426f8504991b323470b83a7074630e270bce1d075e30d2578caf10991385622384729bd707b45d78b809aab034c1ef4d31a1a64352697c2fd0b3618247884b138a6e33722a3c5dd162616f218cc4a30c3a0bdc10c90d1215a37ac5588a2f1f360c642a34d018b6a3402348c4a31d4e41ca15cc5ab0572355439644fb8942145c2da84fb1f4a02d413d8f3d0d21346e18e8d1a96871a9c37a8b429a37027468a4b43855a15fc5a14cf183be1f6214bce03052e08ca27fcf3703aa13fa3edc7db0d212d566909080867333c44e041e98da61abc360833883cf07a40f3802e8cef175433b8b54991b346c61e4c3389b20fbc8cc470f8e1e34c2528d1e51e190716646909b0389257e619839f075a30d2171c53505c5193618e83bb1a2914a617c8461078629440b185870b223c7c2944433a0d245bc8a142db8832169c7dc88f119ea1da43b5876d0dea1c0438b8f910866120c02182db071a1932344c6811a123e841ed432f85ee166c10684a3232a086430e8ebf156228bc13e90ef12be0cbc3448d2e9c27183c70741d983b23cf2707c59b1e0938360808a829beb139c8a44db3904e27226d2cdfd1391368e80589c8985b00e40328bd1018637d20e9cc2d03a50f261e485ea9b43099c23685489b2b084c1294d8d92fe0a0c4dd4d5b98c63a1c1d08e809aaf150c27f4d31a226099a619ce13074e30ca695c0b5204530ee70b8e1f074230ea64cc015193109be13782669a2f45747318266826b345c61c81351ab5153e8268eb687ef0fdc2a74d0d8b4616ea680c5170b9d33c6141898496d322fc14188c489a3129485c8da1005e07a426844a7894e079c26745539f021e1202ec5d51a1a01742a98b689997117c3cf4cc98b32181478c4bc3978616f264dc371191f077c8394c8b8a6e262261bc45508e92f762518eda97b70f0c7394bab8a7648525d3c537171b1d7438191d496ff1204887869c96df12a412591c692e725cc0808b16946328c41ef4b63878a12f2394c29d0b5217540a7841d19e237fc29d87090e1a1ca436084991c2905f67b2817c969304044f14b018baa15ea57fc19f22c515ee8b1857b22ed2bde04480d495d716a44f64acd8baa4862560c1e3117d2ae62d4862687830f046954aa58a6a212a397c72f186d12ee29a84ba92af1754560494d8816472249ec5d51f0523c679d8fb8916b17548ab484b8b5a14f431347a58d02410c1f0419f8aea15dc1218b370a22067a2f0c5e121b908568f590ab1c0230ac0d38000803f085400f40278026009c1bf8da48cff1754781463980f223c22fac021096616e4290850f05862e9c4a645299e5a14ac2988087000112f6875852a895f0f04017435381220bfc233822f23ce46ec0c78213042e42540728295103e45ac1f142e186a60be4528859105c10d4e23382f906a6212c528435382be17d2010c50f00410b3e1de83f7205d054633f8d308043))))) (q (q (q (q (ReplayFast.packedGroup 6 0x333401f8d6901ae066408f863d008a069c0d68db91ca60c34362403f807633340118e57072600f46938c4d006a030c0328629035601140cb803e808b01d400a8e5907d60d6436e838f00b201cc00c863d04ae02dc20180aa807700f469381750075010e00c804307ea011420a4043802a39640118e5707d60d6472a8045008618ac1c98c2d1899011600a848d23b5010e36c86e9007a349c02180151cb20ee41bc84470966003c2394023803200f40119063002a011421e83db08be3d0c0a2402387fe411a00ac681002a33346f8803d1a4e05d402f8e5500860e4c626873301cd005603e803d1a4e37c400a8db9032e036403783fb0796396c02f8e5500f600645c5802304ae02dc0d68e5304d210041324023873a0f9c1aa80590196010c31e86411f6a1b5c36f837920720784171401587a239745c48015030617ac2478fce802b0fec00c807b034e02dc22c834302d200540498023064611f203ec6811cad017e01e8d27079e33341e3803b02ea37c201dce5b018200f4693803b072636ac626405b867a3332022d0630d02476a01fc1a31b7100f672e803d00be00fc23187a4807f00f401f848d1cb500fe202803d08c6017c01f868107b500fe03e803f008a017c1af90211f42016c8e9407d807a006401f8bcb171202ea02fc03d189a11fc72b807d1cb640b41f380c7081e017c37840bb8912123c829407d891a00f201fc03d08fe0e4c0b6803f199a05fc6f88db9032e01f472a80bb1cb6032c0dd86730c5a2f4462640bb807e33340c380ea80fb00fc6668187007a03a4626803f199a37c40bf8db9032e00f423f839302da396c06581bb0ce618b40718fb0807f00f4232816d00fa00fc72a8c4d1be202ec72d80dd208640b205dc0bb1b720604075c03d01d32e2459e8e5c817737c46268033017600f40b6847f072641c477040e3a0c640b201fc0e9007a038c6b4803f02da11fc1c98df120e242a2071ce5d01c604fc09540e9817a37c2073ce6f0176421206ec0cb072600cc843405f989a0e4c7fd403d9be2017c72e8c4d018600f472a80390fea0e4c3b3810d027e35a40cc80dd1e12395c399835500ca18a4315903d0daa1b641bc84b3001e428480981a7088e36e4750834902e239641e58ccc81bb397402f810d027e35a4626803d1caa00e407a83931716396c0758bd1139618a431586d901ba39643408e5706aa0ddc21783790a6a3e1206ec6d506ad017e626803d1caa0e4c0b6805f1cb603741a88ccc81bb03ac0b6817f1b7201bc0cb80cb07260064626805300722f440dc86290c5e0ccc33a81bb081218f412b8281052a392a01ece5d007a017e00c8f24807b10f46f88c4d0876418c816803d2262003c1b18365042a404a01ece571cb60f9c061843b072603742638e291d4a18a431586d50c6a017c72c83cf1f9e333401e8db881bb397c79985630aae392c73082710806445c2da8d0e80b703a4073835f1712016a05cc22d056d02ae29f8e60814745d4222405b89c60e5a00cc0a30156006472d80b91be20d2c0898e55189a0e2461680390c5218ac317903d0c6a19d40b38db900b60d740dc81bb199a11fc0678f451c96111c19a81531ca6037412c405b80b633346f881671b7205bc69380a301ce0e1c08841678226395405580190712313461686290daa0e1c0518e5b013e03c40b3834307c9016e0898e55015600641c48c4d185a18a436a83871be2028c72d809f02e208946dc8e5901e2059c223805a870f044c00c8b468227044c626434b833606647298259a2ca35a2112c1750695044e6f883ef1ad206641c480530146006472d80b920c6395c1f38225019e392c1c3862d04b239240ed811300e601bc72c8db901e22f52089c0a31be2418c72b8225019e392c02983ef1ad2066400c8e5b07ce02e41c483870c5a096472481db0b2a027c1cd8e5320ee39841728fdd01e2044c822439b9be2418c72b8225019e392c00c8e5b07ce0e240298f5b0c520e6a1f7c0a3013e03b409743e5888e016c72c439b989a0e1e0558fb086970e1c69340a38696028c72b8df1044b333462680330032396c1f380ab01722bc431b86eb0de2103c23f8f45088e02e404f833d01020d24112434b8156033c6268e4b072643dc31486dd01460e4c1cd8e551be2033c7258c4d0032396c72b83e700b202ac2ad8e610696394c82f84d3203e0f3c72c434b86060cd47ad834b10bd0e6e6f880cf1c96313400c8e5b1cae0f9c02c80ab017200e4776806509a618a431686d50ab6398482f8e53033641641ab8b671c910e4e6f883ef1899028e00c8e5b01462e242758e5f0726333406785631c950e4e5c480a309d6397c83180191cb63a747258c4d0726155c73083e5073617ec79043e58032396c03e80ab01722e2427784551cb20f94207847f0a8630aa1c9cdf10de21bbc316863507263aaa22ac4551e523d1274ec0191cb62e240518e9d09d713ac8354e9d8ac6397a5b3c5271cb12bc6055809f0c5a3a72200c5271cc10e4e055809f1cde04c47959126844b349c1c38e58815702ac0518225209a3952112c0191cb603ae1d58c4c8157006481640839fb23f1200cc0d1199a31341c4909101d639846f880d1199a034c72580b90c5618d400c8ee31a4e313401983931cae1ccc1d3804d1cbe02fc0418e290442089426380ab1c910e4e8318e551bea) (ReplayFast.packedGroup 6 0x2354464882711620f0469782c9087e0e6e1478b691d210e4e4c781b511f50e3e486899d22be2782128c95f04a10e363cb87aa815716b4055409385fe024a1c4c5151a190b8629482e0845301e411443878bae31421bcc60f1a5908d629b823486e712a456343658202106c641435b887200121a6c0f917910af629b8ec8822b272c1b989a5022a0e1c463411586e6269414e89cb06b60d944e48115001e27444eb8467057a341c4db42bd8b521064184911b0ec239343b484b521f104561bc89cf1392272c1b989a506b60d9415e89d70b5204544db8309222a47242b08760822b183417e82bf069a0c0c08a42bd86b60af469789b6857b0d6c233833306ca18141b989a506b640d44bd82bd0a6e3bec4c8437986e626941ad83650486182c232837913ae16cc007903512f60e24677899115aa26da1c4c35b06ca0de44eb800f0c16119481a897b0a6e0dcc4d28243118e45b407e89c8870f31b44e4437986b60d944c88d5305fa0bfc4db82bd23810dce1c4837913220e1c1b989b6870f0d6c1b28599070d0de61c48379118e0d6c17c8365060638344db8331857e0cc21c4c3650b3228941ad43878c1a462a1bcc99113963d9c4e4437393ae1fb41218e0312f60dac29a831913a10dae373876905bd0d6e1ad89d706d626dc48082431322383414d89c91bfa402c35286a71dfe1b2c8a6877886d70d941b589c906e610e44e588c71ece26421b9c9cb06b6275c4e789011392040412185a91fda3e4437986f51dfe1c4c3d1436b86ca0dac15f899105361834480824306e625ec29b8da286e70bec735436b86ca264414d860d1202090c463883d1ec6310c4e7837312f60bec4e4900b0a6a383c4e8435b86f224041ad8c0306d50d6e1bc890106b6273c1b282bf16050de64e4899105360d6c4e78901136e090c32e900b0ac204744e5435b920226446d2800f120211a44e6835b04863d8c8a5897b011e27240b389a486b724040ef89c913220a6c1ad4377a40e4014345436586ca27541bb83c11b6624021bbc24312f614dc1bb850123ae26447f4869a86ef14dc3bb89d486e7090c8a5436b934a272c2b389c886c716945b0830b03be0d8a1b2c71913a10d8e3ec862086bf33bc5f5435d854a3b1a1adc2af13950d667d4835681871bd438380c28427150c786920704263a1a1abc3c1065d0d262d7853d06910d561478e9e86a3316462040c78b6a0fe4063434b8b6a145c80184cc86930c2c39743438bae452a060c5430b6e008c060433d9eb203441b943318c1a0d32191c3bf0d0d07de29b875c82eb07dc29c81e3050608e479a82b102ea32c20fbc1e30a7207da186c59b1e810b8e14189c685a3352c1d58d40857b48244db42bb911215e4448426b98ca172c638426982022772132cb4b04b32edc1d08bb084a3388470c83a1187908b62a488e8844b2f3c61f41fba4723dda0f7c7910dc9078627d82728393145c6b841bb8bae1b9a0dccd91206d068e87182b0832304043684133826630420c0cd8f099505c60b88f79213505c684d847702e105fe86c84ce82e30dac2674167829e2eaa0a9c31b21f504ae4ba81e31335047e6628a08822704fc804411195822342075c01d178e06d45ab40e98bd6162417540e786fa0dec2cd82f923160b840af8a2f19ca181c7b082f10f4206b44a940e38b5210642ea8ca51fda24f43ae86270ec2066c065870307d209a4328843481bb077c15740db87522fca060c59b0a8615342db80c081b3104c5a340c789421324826864281831a2c766824b01b63a6205dc0bb1bde14d453f8a8b0c7618c43bd892e8177036406085a50a6a16fc3a387510d4e1b4c0718d9f018e16942df87510da637bc29a80e10f8a077c04780dd060a02ec19b40e38a6a2b646fe913681b337bc2d285bf0e8e03363538944818337bc17d80c108ce02440c980f501c1030629a80c1018e169429a8def0b7e03843e2874703be1ae404780dd019a14d42d285bf0e8e1c1c07080d90202242a06cc95d161237fc58640cd8c120bec909845f23e60f0c3b6845b0b0a1e1c29840c792e60382060c5351bde036422480c71bde0bec2d280c1026216e429a847f08c6183c06685211ede16ec3a386b9180e17ac06e8b710e7e44ec0b7835b1695037655d8101127d03662d285b923ae1fe2063c5ed1bde0cc429a84488187106c0c840c18a6a030c07a80c11171030e070923e818346ec29a853711b623b451d40bb8abe155419582810a6e169414d8dc10ff216ec02087470e9a1d1433e86a70d721c9c35882d118260aec15e81c901ae079433c864b1f6e2f5c0fd80ab0c2622ac414808f10b102ae1c6849d09b9024e045825080fb118c3be406584e6017e28b84a509f5016e0a7873e80871184651403f808a016c0218e4f007d01165ab80450506016c29a8043007e25fc02f855d1759017e77e874d0c461d1c1418535233a0dc429a850722e2253c4bb405b86720116021803f051e0b0c5cb8def08f1010e01f82c318f20a3c2878339172e143c409899a807f0a3c8de81ed175e0b0c718403d8af2210201dd2390559008e30481ee803322fc70188c4802b37c472e8023002a40b400c826a802b00f469383930086313401a80c300ca18ac31a801507aa016a00ac393007a349c626803501860194314903d0c96005472c80231cae0fac02c80730076)) (q (ReplayFast.packedGroup 6 0xe846a481711a8903de46f80f901fa249a02ad01b02a5001607b839d0d3a1da4353800500aa1eaa002c05501ee09a4002907f1f420ee44c88c0b021a47344ca43b9a0fe09a47d0839d01ee0ee46b28990877303dc4e583a915110e76346907f00aa0e741348fa1000a0ee407b8d6511ea34e47f38e0a8773272c00c811b1b0e3f9c69c439d8d1a268216dc44914110a167738edd07423282134d07f022a1c84684865481ef41fc07b89ff05b61834346907f00aa03dc134828514f2272c1ce8303061e472c559439da21a2bca16dc40b0d1a03dc8a98eba850b2cbc582840b1d7634243904269a0fe0dc407b89ff189e052e205811481ef41fc30685d101ee14dc0a5907f0c1a17447658a4714360d6c7b388dc82973b2c51e40f79816015483f868d0296175407b814b0baa09a45468c9112cd09a62ea8419050a3374498414b964a2a8444e8b1881ef3094540405581ee015483f83b902960d6c134414b88fe052a134c26912dd052e30685d10b1641fc3468ea908e503de02a907f1a2222ea02ac05501ea03dc0b6814b1a0903de07b8055120503de02a83b9119246c466f405581fa040402a868d11ae0ee4488405580aa03f41ad801880ab03f40808055073a241202ac2db0c1a17442ce810101ee040c07e8055073b0ee400c40558536242429e84190baa1a741d488f119ea1da402a873d0f76127a16dc3bf07a20e744c9810112520f9416d892c87cb0e744c9810101fa0d6c459439d87a20efc60583e5073a27721f2cc0b07720f441df80fd11c20b6c47143d1a0fe2a0408080fd12620ee447243bf8d1a24d434683b911ce2a121dcc2fd03520cc216dc53d07522a9416d439d875229c21c9c90b11fa1b84486438787262662137c27104dd085663a811483df14dc611416f9fbe26b20a7ca190042287202ec05d0b5208540b785b5029e14d40f78626829f017410a816f0b6a053c4e8840b1b3a07be29d84fe82df05bc0a7839d0e261da47ce9161070e2ca44e88b15081607ba1c3c8050a6a0e1c0718b0e873b05bc0a785d50e0e40a46ff8b28842b01742cc814f0bda11fc22f83c3042a3aa42c9858b18563c9473b42158786117c2cc84a91d9a16d410a85951cee30ac20a405d82de053c02e85ed08fe282c254839d08be0f0c8c882150a76161c2c685951cee10146ce439d80ba0ee4389876922c22a7429a8387073a2bf21dcc05d0baa1c1c8148dff165505be0a78aa5075227420a7c16f061e01740a7840b07523674240853b0e261c1c6ff83b9242a1f6c54b43b98e0e1a9c90a8dd31615053e0b7830f0b520ee43b485ef0a76128c90a852d041629d40a78dff0e1a1b0486343b982de0c2402e86a70e0e37fc8b88dd30a6e2b4c5768af5199628aa0b7c5a90be61da435386b9196637e40b786c880bb17545f1805c873b102c240439b82b63afc8c5869715622a6c2964389894610cc28b8ea886d716941a5cf630e9221b467885ba80bf128428b854d00be13341a588ef04010d5e18c8d1b06ad0d9607e8d0482eb382c00c40658baa0daa00cc06511a20e241cd88c500ca23442cc8019119e118c305817511ae17541b290d711860c2449c88b103d2037a1b2c17511ae175400c88cf0c16166403288d1117e044429c87c30e76230c7b1918b203a0ac20bac019119e182c2cc806511a205d41dc88b082eb00644678469119a118c305859902ea435c4618365119105d600c88cf08d223342eb839b118a01940ba88d080330e7400c417582ea22fa00cc39b08fe00646d388d7118a019446885351012230200cc06511a214d446b85d507362314032873b0e823d8c34783bf11860be400c8951118100664628065117e044400c8ef1166a0aaa1dfc5d506121f0c2e28110873b166403288d10c0a0e741dcd18b1992230c45f8111077d0e7603288d111620e7446185d9053a14d480588c8873b0e6c23f8da700ca23441ce8ca50bae15e4466820d242622fc8a288d2873b019429a88d087370e6c458839d11aa0ee446b83d1117e332c46688c906ca48ec46143d180ca23441ce88d50772235c1e888c311820a6c8a2912d11a50f4603288d103c60efe29c87c2877317541cd88b100ca234446488c10a6a32421cec39b00ca0494468439b80ca234468883898bea23520b0c5110229031e232903480cb0e7403288d50b3604540b084690c0e23342eb84630712435c063438980ca0e2416488d51196168c46184db088203d480e91bb073505860b08389873a019446a81150a2a1eb4458874b1191058646b806511aa045428a88cb05920e24469851f21da05821c4c8cb00ca235408a83890ea21b4c46088c51e020ecc67e853b118638ac5b440c7857a22fa032c0c700ca234a063c39d018e235c23488cd022a118c46488cb0b36175c3058ba7117e39b486b901d22ce230a063c39d08c6045446588c9018e145c4698689071614f41dc88bf0a6e2ae21dcc39d1cda043480e8d450b9634d2063c0c711960454469838b0a7a1dca1cec8c9073a232c1df83b907820f4446983e511ae46bc08a88c30bb22e321f2c3b910950f4625085b50a2e09cc3129003030244aa1dfc8b11192232c1ce83d111a6045446483bf119d0f46139862503be0dc427e43bf881646921dcc537078222fa1d4c40b16fd0e761ce88d711aa2324467811521be1d3c33888ca873b) (ReplayFast.packedGroup 6 0x5744084183861601bc039844d1fc61cb20b5c2e1009905760fb870b08990136037804d02ba213441b873f1fee45820aec01f009a05ac0ae87e082d701bc038842f1029042603886930469013600f804d02110576184806f00e20b5435e868f00da08d20acc837061220ca084c06d00e221bc418840f10b90136084804d003e05640ae826700e201bc6e28dcd0a461ef46d48dc3066a205c4268537097d0576026801f02120564300807100de372c296806f00e212a4258880506ce371c26c8d7b1b6d05661fd85b30b32149c13381ad186e3a12084cfcf009b181400f8599009a04240ac801f00de01cc0388dc904ea0774039806f00e2372400f81591e9a076c1258dbd0a8637546f288050b661664037807321fe172c6ef84d51bcd056600f804d00de01cc038826702b237246ec85250f7a36b46e783350fcd056600f804d0c0a1664084c183030a17aa026c5b30b3201cc036807119ae32f40268267015a149464a404d8b6601b4039807119ae32f42cc90e91d09007e084809100de01b4038801f034e06b465e8cb70a4e099c239401f8212007c0488c851e62166465e816b225202b4014859708ea01b403980b508060ffc25481591009007e00f81571985007e66191af003e0b9c68f880c803f007c0ad80910b32462c0ae83151ad601346be415d82ba119c1e383e9129505760358d77103d0566674820319a1042617f8599021218148d6410988c2024417f818f185601ac048846102b20bfc21a8109032505660ae815905fe0dcc21e802f07d6085c8d48d910f623b6a21ec15d06e605640168cd916c510d60ae846101220bfc0c98ff104aa365414a4325a1de086415382ef064a08b2219c24910990e261b990ac83f3041408a417b9cda03dc0bd8d530c1601b403882f9086607e4428884f071216d40e485cd10b214041ba869883f3182c036807104921aec35e87010d1e07e421a886510d6217c43191d50392201221ac06d00e2103a219c06f00e601c440b881d1042205440882490b621afc6b7870b106243042348822885f20442d58d6e87130be4427885500de01b4402906b071633b40c18de282f710e46a982f902f61fca1a6c2350a6e3c1a0bdc42f01fa43841a68857102a11a41c4817a885f01b4038878f0f161e34207c2490d7a0e16347823482f701b403880fd0cf60d3442c40f781ee05ec405433188c61e7a0bdc005087201bc03683310f2a103c3e0817b10750cc6002843906620e142078782870b0cc41c286fb0d5e1dfc3da840f85fa354a1c2c0fd21c216643078f91110e48ac3e34331844a199c7b186f70202135a112c06f00da43520e8c1f916d61a5207bc0f71016074419883850f2a0e140398875044a20ea200c43d00090e16039806f21821c3436087090dee43843068599184e0404124878d23161e0a198c331110d0d368788248866307443cd887923361bec357877f10850746037806d057e0744443887110f210642398c0310ae092435d86bf0dee19ac59b90d5113234bc3e441d1857e18342cc806f00da0744386866d0d8209241a6833110ea43548c587c686630afc30681d10e1a1b04124834d18060bd40378331110a441c6674331883a0afc30681d10e1a1b04124834d18060bd433687090e021bdc037807300da19bc86a8371070a20147c7887319a60cc21c2c5990c4a0e148c587ba870b2cdc8c587ce869b074438487010dee214442a884f08362cdc8ea88591a0220120e8c06f00e605f68608ef310e903de07b880b02fa117c430417d8c1a16640be885d0baa0744428806f00da125491587b683a314dc665881482fb09247ea85d900de01c425f910919960e2429b882881ef01bc036840f01ee05f442d82490d7e19ac0e887d321aa22020e8c17d10b6092435e868f00da01c41a688a703f20744416434d85fa18246c9417d8c120bd418e8457112605f43e9815f070a386c8f082ee82fb01bc036888102021efc86a40f780de01cc200817d085e0d34086883310c203dc22984511a150d3620087a9085e01bc03682490d7e19ac86a834d0f2910be3d4806f00da04c4219842e82fb1ea4037806d02fa10cc3c4842f886a0924428810121aa3dcc217443580de01b435f866b21aa1fca219c06f00e6300c43082bf08a6114408687950202342a217c2bf180621447c88854881f01bc03688a108021f344ee810121aa1efc44544018b32182491543f98b7200fa1f8cef50e8637821f3c467205e0f8c04683e687df117c7a043e981a60fc209ad1b50269004e00983e887d7403412a43e9804a3ea40f8918287cf01ec25743e59eee0a744d943bf858a002a088c36502210e760ea81cb0499054e050900e800b344400282bf0032054c1ce88fb1ece240a1cec3bf02a6001415f80191a220d9408683d1073a26621e8cafb1ece27721dfc005057e054c68883bf00320d94231879f07a223ec4178c6d0df6263435782f50562384c09543d19ece00621dfc01906ca04348d8812d19fd0ee62d685b11339054e68883b908c600140a989eb057e043400c89d901fa1e7c0f6897f03c6348a1dcc005057e00644ec8905021a0ee20a9c005057e0434482801913b2054c1dcc3b913d1054e30681c9000a0afc08689050032276407e846302a50ee607e839d83663462134c87710f9054e08a879f10c22fec91c88bd0756))) (q (q (ReplayFast.packedGroup 6 0x350c5fa83af1a8d0e764ce89c313da26c40ef822110da1a947ea86b10b620fc21c2c10107190dde17c877c86e70be425543678a2e16d45f543558946434444d8e86869b3ddc2bf8f84826b16cc6248f32826704d460c8c8d075e0e8c0998bf4867f0604802432f8a6e283a18dc4630bfd0c562a3856d0af23f4a177ccf713b90b8e25084cf079a25820c5c59b0315038e6f18ddd074230a200fc01f01c50b6600f8c3285af007c3234099803e026216ac01f0c350b3e00f861884eb007c3ad426b88061804857424b9d62131c71e424985c6262a11bce330a4108d62358c66844b0b5c8f941a183420e72106c5cb18e9046e0e589f503a227ec3028115023610e40e4906b13ce083462b89f707160d52106c99713f61814063890703ba276a101cb3315ad07f654b896d161e077627b8dfc823707444fd85b317d6145c08d88cc83a327ec2d98cef119a07440e589f483a327ec02f811b932e04544f3829b0b62046c4ed84191ca21bfc21b838b13ed072e4ed819f822a0dd429a8511033e15ea0ddc00517d900f62ed803c833b3d9c6368a6083272c344b5810122e5063e43691aa82f7077c2dd87470d4e3f7c49d817b156d061618e8fc900db0c740368d1483073f7c7b78a6082fb285c48d8cbf020228e20bdc1010562336c7e8410b84d631ba06ec0dd20e5032e00f85370506300477b810b22b6067406584071f6505e607e8b4282d714dc0da8cb080270cfc190828b0026491c53b415d8b6e45740ae41638a3e132a0aec6090b6e072c1a741598c12160c8f9410983be487a07bc8a5056103a64cf80e78a122672038c3f5244101be18d81571c6d01b618e82fd0c9a08646a7808505de069c2a4406b8bb20a7430f85811e161a9425c8fde809b12a4855401f80d61d1c00f806f0fba16942dd85010a12201425480710fb206041bb880f009a1f74035807100da01bc3b487790a7646543eb407180da007c02687dd00d61d1c2d285bb0a122014287806f0ed220a49038e2b10fe22aa036c01f0fba01ac3a385a50b76143c073801f009a1f740368071046a0dac34a406f81ee1f8403587470d66007c026806f0b4a37842dd81f50a02203c73d8509100901be0358747003e01bc07485ba80df01c4037864903be007c3ec850f108d03de0358747003e03dc7f2806f00e2013400f859f09e201ac36585591ff103de0358747003e01344198fe50ed21de4365855919f90046047801081cf3bf44464073877a0b3c295406b8d7201ac07b8073049221440ac835710f501ce07b8707003e01bc03990c10212039c2fa889881cf083435c801f0bea039a0acc5f5003d042607b83c102b103de3f980f700e601bc38390c110461ae4332806d0492435440a82e10f5d03de0368109009b007c02685a501d3168c41f404d803e01342df40e784922162026c7470d72013400f802101ee05740748d1b0782039a074c60905f601ac1248859063a193410c8d151f860614074415d8e8e03dc00f80210e8a3bfc35c806b02ba211c45585a502f2216410c816b02c60c0c04883ba82c717c430b816282f301bc03882d882d71f3c3a3866500de01b486a887a82c714ec79b880482bb03dc1e0874702b3039c035835681cf1ae4124866500de01b407340f780de1d1c38386b90cca01cc03680f7103a092486a90c1102a1ebc170882281ef14dc00f80210e8e1ae4349806d00e2092411b81df01ee05641e1845f0ffe1f8490f859b05ea058c76680c1222211ea0acc01f1132128c3ec84cf10f20dc460e40f783761d1a073c7b721aa2142026c837003e01ac037807300da01c407b8817009a14dc435836b0cce1a5435d8709046e10cc0ef907310c6435486087b901ce219a07bc837003e01ac07b886b07820dac35d832f086503de00f88370b4a01bc03981250a1e16ec3a386b90e0e10cc0218867089e1074432404d80da01c40e8401f803e03dc3f3401f803e1f5c036807102b20e14334401f80de01cc0ac86670cc63d8c382817d009a007c3e4887902021eac4214159803e1ea411287f2809b03dc037806d02f6060c026886321aa040430a404d82f60564405804d0c0a060c0ae859900de01cc0bc81b50cce3d8c6fe885121ae114c2288dac82b30134234818302f601bc03681590d5a19ac0b5415988d237f44ee404d830605ec0ac80f710de063c02688a2831f05e43338f631bfa22120c1c159030603dc437817b009a228c0bc8667110a1bdc0808f91112d01360ae815910ba0bdc026880a830711a4422817b01ee20dc41d81790202199c37b8f91107d05ee00f87a882bb007c2ec815d04921b043e085dd04921aec37b801f00de01c432487c703be3d441b884b920e61f3a0aec15d00de01b40bd8469030627720bdc15900de01b40c1888482bb05740bc86631faa09220aec01f01ee01bc036815d0f71056600f80f702f605643dc820d109a017443241839a6209220bdc80b0b32007c07b806f00da05643dc88690c16117486b884d02bb092435f866b21aa218a0acc20d003e03dc0ae87b710aa16a40bd830b02b105ee2ea806f00da214424a90d50a6a198c42c8eff16d905ae86a89dc82bb007c3d4806f00e243d4360876f0d7e19ac03690d505be20ea026c45d0ef9007e40580f702f601348d7801f0fce05ac3fb81fd00da01c40ae8183069a20c20aec06f00e6) (ReplayFast.packedGroup 6 0x383c0038059060203cc04480ca81e73c3416e8c60819701643038469000e004c66d81150a2a16ec3a386a7019603cc6d8874b123503ce8728a6a819711a408a851500b2181c00380c7802626e46d88a388113016404480c702ba29c460a834a818f175c20d80c723fa255453d837119a9031e16985bb0b7a1d1c29b86a7122d0226044921e812b045c16a40898a2a01640ef814f03be145416985bb0e8e1a9c003805910da031a035c5150229016602c80070b7247bc0358daf024a11a4516829b0326175c05d85bc80d70164092913e80b30164035800723de464c90f406b800e47bc0794059800e47bc90f81df00b21abc3a8899d0b72168407485ba80b33ea47ef82b106ae438a009c0950026181c23485b70b6616742c1806b01120164065918b02c6077c8c641859bc2365c9118f6c82c704248fe850906e227b46e886a70dea03fc0c741098f8a48a47388853065d032e0098469012a01ac003808900b216dc2ce80c70f8a03842df81df02021d1c83989590dea442a063c8ed0b7e1d4c3a687510202188c3698913124624c43d985090196249202cc0130112209403580950c0e16dc2ce80c706ae487c07981df1ede01643a940898b06004c035860708d216740848f19011204948e1826a8213160c009806b000e025430384690b3a17d40848b1f148a2a2c56f85d70536058c4b280bb2015058e8c58ac3218a1f141158f6c8213160c00984690c0e025403585f5104e04242eb91c3231625aa084c06b01761e6204ac5b3012a278a060c2f91ffd025604a80c10b6e0394084814e82bb090c8a58a2a82a329f41a18a12829f3dbc18a85371425025600980c10b6e16cc2ce8221012a001c0448205243e0b0c00a81df029e16ec3a386a72116090428f8e7f10da083a0a7d21f0a120e72060c5b30182278a07bc4651e2d03062fa89de802701ac009859d01822772072c5090a2a2bca060c14b1841004e03580c10bea16dc2ce85bf0e92004c05d8ed11652142403585b30b3a10ec7918bc2802716742db806b002616fc3a686230e8e1bd407280c101ee0dc407f8f511642045456e88270a1230044b183c11485041620486da81cb01ac06085b70b3a16fc3a386f51ada0dc407b85f5165a142407240f78b6616dc8c440e58bea2a6405d8ec3164d02262c5858f011103062c585fb23d5025e2eb9099224a3fb2044cd5d0bfa4342035c09500d616cc044899f012e27bc44e8101121e34bc16191bd2405025e2c5861d078216cc2c18fa906ae0c8c5654089812a01ac2d985b7231a077c06083c1012e022454740978b660a6c04b40c1933e21b43578c8b0bb9025e4f782af121d02562d989e280d701ac2d98a0681132a0c49980f680d716cc4cf829b0b6616dc505849b0b3a27bc4f18419228a10c4035898903be023c4d9406f841a0412019c10d00320d940a8400780de001c18684630027001c01980890516025411d8012812b01bc003830d05c6487a044c00705f601bc65a803306421824186859b011216e4251831d15ee0f4c1e4921b2111016642990e28067001c30482fb069e16e421d80070066182430182a3018201bc186859b011216e423a85e1014a06ac162814700b2358c04a8d2f07b2062c2929050812b166c2628d5103cd016601980890c1216e40378007061a178416282a308ea06ac0a380a5094e001c1458033018201bc2cd80890946477490f861d1aa208ec01782a920d100ce03785b90b6e162c0b1806f000e162c2db814f098e02541448feb051608ec17d815d044216e40798fa108763a246798ee51cf20fa464f826100b2039401985fb1d463b3c7778eeb1c4e066c04b40e5868206a204ac06f0b72427c03780070b160bec04a852b09920f3418640c1830a001a02ac82714b9001e060806f1f5234bc00380e50112182402a8a72818301bc13880c1243d0b4e2d285a1182a1d2c498427180de128c072859b011209566c581d31d0232e2072c06f0b6e162c2dc80e502c7147c26440e580de058c1be900501c9058e2db806f0b16053e2dc816281cb17ec71940958bfa48d2037c14f012a119c17e81a7031a03d4010860900de44d413885be812b09540a782fd0112182423385eb1e26160c7bd831d1f3e021c04a80e514e60b4a18ec71d08e90a8e201860284ab053c17e80890c121e7412a846d08d62aac91b82a3069d09560a7879d01120db412a831f063a0f5c043903284ab16e40a7836d04aa119417e86090c9e180a1b6c6090642406c84642558c120bf412a879d082211ac30080b7077e021c1bc42718f4e1d1a0a7c14f2476022401091c302b228b4135425584e20db20a7c159004228b400785bf0e92143412a8089004216e454a8343029d09560108f6f1c820072112cfaf1621056673e82b281130fbc0108159226a089417d847108de182422f917b0c9e2aac2df87470d4e0fec0ef824d04aa022453b8af8844b0fbc1128159004244d42df87470d4e0fec095801d1bfa277a1fdcfdf0f8a298a135c0bb2189089623082fd08e211bc2348609044a0f0c2f5854b04d62ab405b908d010e35520acc31d0c120bd40ac86030a760fbc2dc8021226a48dc13f80bb1b7e44e21f7c3ef0b72484c28f43f18b6e355a1f7c4a307de42ac2518181200a1a6a1f7c59b07dd0fa62dc8d02843f087c0148bda826700640998114877b)) (q (ReplayFast.packedGroup 6 0x9e2cd8599001a009a01bc037200e00340e790b3009e17941f1403781ce166c2cc80031ed2475c5cf40038b3200342cd8003004f2d142b1814e80071664022800d0b36000c5c785630a422e42001c0e90b32000c01b84d3001a166c7aa86831f6e18d43148e2d015e04142908bbd004e41247a38bb08007134c022800d16722dd45be80030ac6156c5bd8b8109ce2e12074c00d01ce166c2cc851b1b5e2e7c5de855b01d22f12022c00d01ce166c2f3859903ea011428d8daf04122e7c5de8109022e2e041268baf130e26142ad84de822f039c2cd85e7039a0572084c59b044207b40738b9f1702088c5ca4105801a166c2cc85211f2901160848105008a003427684f3177a156c5e24109808a003408484e91f2a0452084c59b0b0a160c2cc852109e904160738045173e13b40738b3b001a2e6c5cc80f3874a0452022c0e7008a2cec0068b9b017f0ebc08a4045801a01142ac8563177e13cc5d980b9874e0452022c00d0ac62d12006c1090019009e5c080e7173e02fc5a7400d822a011407980e70bca166c2f385df0b32045c0298521173e2e045b880c5017200346848027020a0a448cb813716ba2e940938b64820b134c1f980e7173e18a43158fb70c6a3d5405f8b91169e09e427980d107962f1405b8bb904be065485f40b981ce2e7c1ea810501722d3a0a7c5211695011608b814f1ed22e940738b9f175209742cd85e70bbe16641a78b71008a0b2419a8221026230220a7c0f30b3616642908b8081e7053c079415d9d8e07b2079c1151ed203cc2cd83f302b3194c79e414f809e039c2cd85e703da42cc1ea83ea822f3da45a540e79ed2039c2cd859923ae2d2a073c0e70d0217943d2823f2081044e2908bbc81cf3da407381150b3200340898f9507aa2f045a784d10881044e07381150b320ebc1d38bb5176611041ea8131056e2d32006c00d04b1039e2cd822103da039a079c265001b03cc0068b4081e70e7c1d38b3e81cf044c0798f69022a04245de8b4f1f2a2d2c7a380e681e7166c2cc91d70442045c7b4840504fe166c5ca8b8101e608ac000811f0b3e15aa08bc0d3228d044e7b482210212166c5c080f304620004249811e8213166c2cc91d6820b17942f385df16962dc45e08139026e2d740898b6481e7166c2cc8dea81d32ef45a581151f2a0e54073c3ab176103962d4830f1ee90336232837681971c942aa8b60818f32ec1ab40c19c06317462a408d9a7607a43b7405f9d2a3e241de405588720062007c05f0c1a27742cc80c1001e07bc02a808d14763c644ae40c1811a34bc481405f857e300c2ec8243156a030402f906b243a2af2060c9dd0486102c15f8c030bb2175c55b85790c1a04d42cc8abb0182287c0f188830e2a1202060cd670a39023608a82bf1806277420581ef13b2269c4be8ccb181a276a02ac5351845000602a808d13be01540468001104e242a046c0010249015604680010182487c0ef80c70f8a015449040c78b721f1414e80e90e35030600384a300263ea42cd808d018241a4913869b030213241b781df06e20d6451791df0b2e105c2df87470dea109c072814e8183023410c84a30b72487c28f833e811b004c76c815881170a946f9408588ce0be480a407988ce056c03b82f9073608741748225005d00060008079000e16e401f8085000e16e484f803e810b3ea4251859b05f21a6c0c08c6b200a0e6c178407985f205b400385b90442027410c920700b2252c12991550a363ab403ac2c31cfe338c00a8261038e3f1c63f405985f201d4042808b064a056c0ab822c800301642fa80c70182004c1e192131cc628b42df874f0e2e11bc06580010a5614bc2c885930b0a01e4906808d082a1e4a000c46f08e2152c05b800100ee4472065c5f5078616e4043833d0f260dc420284811b5e27740d78b22818f03042dc84a307820f0c90991d12319030606083c101820bfc06387471df216fc4c9907901ea4462063c0c10bea031c06680c31529031e35385f5128a29fa060c5b9000e00fc06085010fb23ce40ef87c501cd03062e080c10e8e1bd435384a300b227744d6816f0bb2077c267837101fe045415e8a48818317043a286b10e9a188c3a48007018e26e40a780cb1da2030429b8a130b4a32fc7b68de10082098435040cb822a300451c40c78b821d1c37a86a70946031c08a80cb099e0dc421385711ead032e0ef8182818f1d1c37a80ff06e241cc009859b09460952060ca1f18022aba044c481020a425a02cc00700b20224060860708ca3c5c8f790350b7214647a540c18c0e119400391ef206a3ab2044c05908d2001c00980c119b6045403585bb0e8e032c063808901e6292c29a904a81e7001c2348cdb0b76181c5ff8db115c5031e0038469018201ac66d85bb0c0e031a065c60708d229ac6d88a16811311a4044800719b616ec3a386a7030612cc3a886d30e8a1ac435c8cbf0206032c5108185144d032e23486071b6226f2060c0cb0bae030450890c48183032c2eb90c5018214dc07985010a2a142479c8a3481e702ec2cd80cb018211a400985bb0e8e1bd407f837120e6077c0e98a510211032e06080070b46169460291df142a297c630853705063ba2060c5d7018247a42d185a517fe2852060c059011244d413540898b36030202cc059024a44d40f9851501761c8c06540598c0e) (ReplayFast.packedGroup 6 0xdc4000804d0baa176c2b685bb0e8e41bc4f2404d822a010c02880031f52128c34d91f5000241cc1bd8a2f009a003c18c87d906e217043a387450e9e1d4437a87071dfe1c5c36982bd01fe11e45098a410132367c4ee8069137101360018ea9009a47ac10e8c1f09c1014602187d9000241cc1b880510b821d1c3a486b90dea01ac00780ff02a2169460d805b148101ae3ec85c10e8e1bd435c84a3000241cc1b88ea9009a47ac1058277043e105c5488c1b084e284c5208ded143d016e48c805b143d01460218115094641cc1b88fa90d3647d41bd800101e216e40288237041601aa028c4a300021f647d4869b23ea41cc1bd80f10b821d1c37a8371001e03fc2dc805100d6030c10589dd20d20c6c1e382c306522b6c639406b8fb217043a386f5001e03fc35c80010186277418d89b915b601ac6ac40c38b821d1c37a874f0e2e1d1477f8707018503c60018ea9009a47ac10b84e5005e307c62980f11c01038622f800e81330004509881901322902061c00f01fe00046ba87ef1326026604c80e080cf000c340906106d2138c1728532808717d4010c0210086019c89f40438002030c4dc8ae700862a8c322404382121d1c57385d5008628a437340c387f2000417f80c3154604243a387450ea21a9c35c8eff0da6084419b81df04fe0934105905d14c60b7c56740c3800204243a387451dfe010c53f82df162d010e02180c3001d02661d9872d23da391424183130622399420682d701321b1c7dd86c5089a112c20f83b68213437c81d40bb80063d72010c10f00420424003811501c225cc05d8bd8821f008489f8109821216e48eb80211336001c010810f1fca1d1c35c846705fa32fc07a818d029a1cfc4ef8fe50e8e1c1c37a85d508ce45fc5118bd305c2003a087ca9f023e3dba084c0e70042001c16d4105800634f2073c0030c1e0bec782405d803235e46bf400f81ce26f402e8d11001d03e600282c081cf072c07340e98a6a0192073c99701ce27d418585d500ba003c0328e030196077c13983c10666293462b8be081cf265c4fd833300ba003c073898118ae14dc77d91af1355039e02e89fb1992003a030c50b0229009e18480270ec9017602e89f900c2265c4de836b0ed60b7c00089fa80c327e42fa89f480bb27e4010805d13ea14dc4fc800713f649041b5899680bb27d44c083c1001d014e3bd822e801f01744fc899700c2014c007806480a7046c073400f81d2003c29a85371495003e073805301d203e421c860b001e072462b8537142e289c5268be1023503e602e8537149d03a602e80e701d2182c4fc40e981ce039400789bd01d201744fc40e981d214d44fa40e981ce014c21c81c913ee26ac483808d0235014e029801881bb0dd408a405d801e26f402e800113f6336c06e830b0fa2209c49540dd80d616ec3ec803503be21b44cb406b8baa1d1c3a287510dce3bfc369914d21b5018600789bc80a704540078053120e06c44de405393ce03a4029806101ba04c400789bd120e01ac4ed82cb233622240bc90790df60a7c15086570dfe19b409d81770232055432f82cf070637da074c131021a03745f340e781ce003c0748947155226e40808e2f15b903a607389f3120e06d408a840b090e1c4c35389ab1ba6276a073c9f3132e241c00780e71372040444e8adc81cf072c4838997036a039c3538dfd161a241c4cb8115036a039c353886d03be102c007869118ae4562073c713022a102c24240e58006296a06ec0f901fa256a035c01913ce06744ed400f801e27e406e82fb00ba001c4fd806b0b3e3ea41ab817b1fca1d1c35c86a7094641cc1ab90fd041603946f6924281cb24ac3a58a7c81bb001c4fd859f0baa045428a8c1b02f9017609289f4801f00140078439022a07442ea80dd00ba276c0728f67097623da072c4bb15290376002800f087207442ea8a87160e23cc64085370662290a02ec003000a003c21c81d100ba256c53e88eb053620f435286b101ca2adc034c46322210176001800f03a2106400284390baa183418d84632176067445b8b1311b1003e08a840100d2072c007840b01ba17540738b1f12d619c44a68d9d00ba07dc181853b1592353c52540e781ba045420080690396003c15f8eaf13ce19c41d486ad12da37f454b40dd93ce100415f89fb1806045403481cb001e183406e8d0112d6159c56440dd93f607f4200860d026a140408a80690816072c007838b0e220dc428e8401057e300c08a80690396003c06e892b0ace298206ec29b01ba241a007c2bf161a3abc587800f075227ea057c4bb022901a64b48a9313ba077458e4067824a01144a48247137101160228001245e000465f812512e6011601b91c1061631a201bc30b166100d635286a71dfe1b2c90585f080631b342ac8758804f167c19587631a9a18842a08041044619f2006c509001a1d0c6098aa70d6a15647c9400da0ba1adc36085590ede436a001c045001a039c2cd859901d2134c01b800316762e4c5c38f710e6e3edc3148027015e14845cf402781ce166c852806700d22ddc0188035026206fc0878b508007166401b80e909a6011400680e70b36179c00181ed037e088476380170382009c7b88109171e096c7a986851f6e1a7c3148287066604140578112821304542cd85990a423a0a082c06700d200d4098810f16a5)))) (q (q (q (ReplayFast.packedGroup 6 0x9c6788030815b17d44008356814701941b185550ef1011602280a1931e045402185152325011600685b905860a3c02289750a6e0a0c5cb912e808b0a3c1b58001006e262c1248537172e1cea01bc36b0ed60b7a006c5f50b7227f44cd803f053617d44e080450b4a088417f80f70c0e282401b830b1d5a00d400684a9055626bc0ef8219049a06e4129409f87be49141ed409985fa119c034408382ba003a037c281060d01ae07d8659105d018e8dc800e80bf056c10c8389215a14bc04984a91ccd015602c90e6807302140bd4033807200cc0508063109201542d9860b013247fc6d0831f060100e602f803900c60454817868100dd017e05d814f00be061c035407d82320dfa035c039087204b4160813c80bf00e421c80cd017600cc03184690b66207c1b0854b00be01f40c140338072018c424846b08da10e423485b3016e00cc04380d9019a207c1b0805f0312060c89480ad00cf128c02d405fa262358425181128067018c424846d08d602dc033805f0072172c2358063022a10e402a806b209a1a046fa83dd019e00ca035c1ed021a0d4408882c680bf00e421c810d00c60454035906300bd01ae086811b01b5019e033806b0072418c21c810d00c6045402fc11b00bd01ae01c906308720434031809f01c5019e01c8063022a1894835806e80c7123401cc0390376018c2d98119005611b40978147019a4082031c60b115a00e413685b308da018c097916901da3264261805a80c711a401c83c704da01540dd85b30c16051c81280632262130c09b4063a262130c5ef818a80731a3407c826d0072099c05185430a3900e6069803907e609b42d9806720d500e6069846d08d600e420989528073034c346909d00d608a42368411022a180414280d30d1a427403580d51d3604c4002805504f2048c01c9073130a018c6448c5f09b21d0a031c11506ea316a01cc0c502520e8401c8d5b1c8e020c03141299ab63f347214083810618a206ace9b00d616cc06a80d102d204a46ad82231c8504a609483a11ab6088c7234129988a088c63140d59d36223c67383a11f56391a069c46d096e0324830802b02fa4802033c06702c5028e839806b84da01540f684c700d60354064406b84da015400281ed051e04542638f790c16072484d8e9b1b16460423485b308da04bc0358f2f026901ae0a38c1716d1015602a806b04da028c1338fa701a6194c830875f0a39034e06980a30916015430590c9048238ca051c0d30c02028c7d484131b41028e02a81bf0ca611a42d981291e5e028a094c05500d61a34136846d037e04bc002907a81a7034c035805501aa194c830411b86ca407206ac60b039241aa069c06b01920154027806b04da131c0f884690b6605ba064ced3022901ae246806b20d611ac826862500aa01ac235815880d710e402a860b0192119417f806b1b35032602a860b0192118c03540c980aa11a42d9816f022a0324037804f1932118c51840c98872043402a811500de131c099809f887204b202ac5b30c16032408d809f01a6033c0c2843908c6045c3d28f2901aa043478680550d36128c09480e280ab10e408689d30a3a32640978c1900a9038e08a85cb01c60b1a0c2c0c90236034c30588ac82370324137811b000a0a5208dc0c9091209bc09d829481ab08f408d40c98b66032412780d502d311a4236823481ab032420980d4827b344c00c40c988c60322071d08f2039036e0718d3f01b62fe2071c2d117f9032606485b31cda04ec5f584390b9604b484780188067172c01940c98c1603dc31c84690b6611b423580e30c1604f40648114827b0bdc6cc40e3816e034473440c98c1603241ea8496819306ec31c85b308d6058c13680050e1e11a40b4813108da1404346822108fe3b4c09183cb01a2319c05b818d027a038c61d8d5b032e071c74d825701920614643827d050a0b642828c931dbe391c1f68274831b11a400780e31876356c7d68e9b038e065c2eb80c9066a321c13e828505b235141138c92830b066c0de418383123264866417d8ece418203ec46b04ce06b4719895320b60b7403e407988d2003a001c00300f103de00180f682f7000c1cd417780063c5a0b7c00303a5058e00181d88147000c051415d800648aa0aac0031acd05460018ffe8253000c094414f8006454209dc0031e8104de0018c94826b000c607412780060d12092c0032221046e001865a8233000c6b1411780063c62089c0031aa1043e001918a8213000c86b40f1800642ea061c00303ad02660018f0480d7000c8294069800617aa02dc0030b2d014667d89de809b1e941f98bf08087016c007804320e60dc402683c10fb201a4035874900a2026450985372481026602880430fb20454839837100b6003c034806b0e8a3bfc02680991fde277204cc7ad05be26e2028c0430fb241cc1b8805b001e01a402683c100a2000481f913d150901ae0008fe5246616ea034c49101fd016e021800115221f642dd8043094642ac02683c105c247ac29d820b0fb241cc1b88051022a1d1c35c805b00d21eb44ee800105de0af4205903f1b3a28da034c00115b60cac6ac405b8e8e1bd402184a300021a6c85583c3009a0f041708ed703b6016c20b910b20e5016e00191eb09c23aa2028c0010bae176c2b6800f0b760b843a3906f12ad013602187d920e6) (ReplayFast.packedGroup 6 0xec85e81868127000415f811a8117000415f811b0116240c3d586ad0df210a420c89048117249c4908e2f1251011603a8c7700ea011475c408581c21e7a03cc0010b6a145c8018624808b02fc75a4009856a0022021c0852056428a01bc90b138227f44cd86ed141100c60a58f82803f052c240400381623e32000c043015a00dc07d80450002182400180a7003e03c407080970245007e00f8003006202a2022c4190006029c05c8cdd024500de01b800103d2007c053809d00f2034c09285d71fd900de07c85d5000207a40538c250089007e00185d9014e0a7404940038002000c30480988007000c04580f9000207a4053804301f6031401b801f0159022e09e80a702dd00e62ee86af1fbe20d401c400181160004091408b8086029c040c101069a0404039c5770af2461a037c1bb0a61017e06e808a8073066c3a0868f068e08cc11c810304c602f404083170d8618ca000c0030001003e0dd800f0b2212f2000c0a7018a000401c8045026a017c03281f301b5017e08980d90b5602ec0398dda8073000409a80c50bb2029c01c811301b216ac2ee8ddb0d8214ec29e905d22f205a201cc001026a24e40624001818a029c02f89b902220c1473980e3050640045e6820b000238cc29d803880bf028406280cf0836029c02285d90bba1abc3ab8fd50dce1b2c18288351dea1eac0378e030082082c33e8f0d00bd033e05380c50bb2177435787571faa01141828197106a3bd43d58f1b1f8238d43308fc4817716ac2ec87571bb63f5429d91791bd9007e7eb801e8173175407c40b7820207d2054ce2f0189022629a91671fbe040c35286ad0e0a1be438b808901fd029e0998535000205640ce83c1018a048c011804281373d44371809a814b06ec89940a3935a008e011816701c1008e251861d1ba6059c35281bb1faa14c41058217218e0534011800f035a00ba04ec4630c0e03c204dc1c100c20452049c17b1eed022e0b0857a810f038409d4085a1460a8c70a407b8d0201341ed407580ea02e40e58c7a80eb074463f405982c20b6a02aceb118f6072475a4039995233c482a4031819e0404069400380b214dc00180bb00aa01d401c40038142016429b8045006204dc394800301f101ce29e816880db0a0c14b405fa20205a202cc031014500e60af803880ab000c70a8039800600e400dc09b014a029c054801b01762b8201cc2f900ee022c0118039035a440c017403980ee06ec007400385f2000c0af807700d2008c01c807b2206015201cc07702be0be400785f91c45008e0d781b9001d000e0098031004604cc0a7810f0bf234bc17c84a3007233ac17682eb0436087401f8073099e02dc0428087000500e61528039007f0dec1be8a3280730a941538d2f05f2128c26783e7007e0ba401c403f85f2054425180731ec21052011c5d7007e00c4011805902d2000424d8daf02b90166018802300d900fe17c8059076a04a42eb80230eae01d4176805f0bae00fa03ac5d70eba1c2c094814d089501b628f8c6a80bf17dc087405982523c3a01fc52b093205a444f8044804700c401191f7007d01562fc8372806300c404e822105f205b49038055043201646d781a10a3645d403680748063049c0828cc302ae056c02f803101ee006c68f8f270125017e6ae81271986057c0a6810503ee1c243b5805f1a9e0ed429d90c101aa26e43bc811083ef3d8c14c87f1034702448734093812623a2093c2190122119c087880d0c22049c0d141f5883210aa0f9c13d01b204d470141f197de072469a41e9817607a40f7817b82f6048a0f7c439000907a605d811a83cf079c70e8e25017230e20f3c1e701e6072c61e41e7986a02fc71041dd97ca02e465341db836632720eccd210f4210520ebc99d0a06266a0e9c061133900d63d5830b006907460798ebc839f406409d4115876204520e5c3a3022907261d08114838f0eac08a41c5875a04520e0c38b022906f62238424801f116c00741bb8786003a0dcc3c5001d06c6237800e82bf057c00741af8842003a0d6c423001d01de230800e80e301dc03841ab8a6a2c020d4c10d0ced068e7e583ba82ab05548ee419d9f520d5a0cbc5d9209d008e2a185b7004506560808f8683270c2c4ca418f9c0e172c70f418d84a204520c3ce1712fd06164d68bc70f85060e60c8c3d056e331a0aec15d0f9505f617b835c80030004503417b80022d220b7c00107c905a60008a0a82bb00045d741598002322a0a7c00114a904f60008ad0826f00048de413580022992099c001115104a60008b5e824b000456241238002243a089c00114dd04460008a8281f7000450040f980022832071c001147d036e0008a5681b3000457440d580022c6a069c001157d033e0008940818b00044d940ad800227ba051c0011311028600089c4808b00044cf40438002278a01bc0fd0ee100c6173832c804f21b47ef81a2804321b47ef8a0e801b118c0924007838a0452000c001000e010c0ef907c800f04547f7800d0042001c91c8115008614540ef82ab1ede1abc8ec89a08043008400685f501ce27f43fd8356804300342fa802700420bd47094027801a001c2fa89fd1306266450185a50baa0d2c8a5400d8142011400683c1001a009c47d836b0ed600040518910804f01140068001004e209c4f240278bea167c01b80ad131a)) (q (ReplayFast.packedGroup 6 0x10e41008fbd016202d413d826708f5014e000805904e6022404189d920e61a441b889a9085a014c48240838002016413980851d7610e404189dd13fe070404d8eb506e205fa041c0050112020c4e189e1023a0f044864089800a0a3c7478d8d0106261c14189c2810707048358eb480b3000471e80851d7610e402c8bc7174637bc7c140599c7a08840458e8f00b202246704059810631ec14886291f6e0274269805901423d5400a40a189d213b402a83cf2161016600080851d7610e479980591d79027628e89d31d79022e0458ce1000a00040428ebb087240dc137800281170884044cc7b01060ada042c019010731ec7048131027236147f38d3680d700040c685010b96063c35181c91c0900e64f289f10072040444e89a0807327c4002891100d6106401c80830bae2b340af8aef000a07b408f8249051e2de2041ca090a6a03748b14039800a1064488806b138e0f044c58249051e14dc15d80190106458c2ee8e0306e21b4c19d8c8f0071020e2eb8acd172e2e7417c815f219d01ae0358467122101ae002806b1406271c0da819513e101ae4d089e500d6000400289a10c16271c08789b51ce6262c1248537000a26844e38efb136901ae48881011bfa1ab437c8f9113e101460ce80a2801b21b435687171b69002e002800d13ba26e40da814b00163e2c62d899306060c1468a89a6801b000401989e51326003400080051372182c4ef836713c22f840468c5b01ca269a006c005137203a44c9400b82964562002c0010c1a002c00282fd1ce900160358005001a264c48183d113b1002e000800b057e020c08d800513be14d4306810f013a269c02887c281070004002800b13be14d44c982bf003200344ee860d0ee2269c8d881db021e240a006c00103d200cc002860d01ce003470782f512ae02140fd400d81ce000400581ed03d2001415f801912fa277c0f1800c800b001403980fd00d7000400582bf00310016000800b057e001407e8018800b0d3429b8089000a25d4000800b0c1a0e3404180e100d5001600085350f3e00141c680e0800b002c07091670f0a1bec35782ad05620a640ef800514c636ec6ae40058002002c00285cb0d35022607380858a6e000400582bf030e0a6c4ba400d82c20004002800b0b9634947f98c4680170284042811b00160214050810d001a2fbc0448d3503e207041c740899f42342469981c71a6d002e4ec800d13da0284042811b0032002c0d48179011225fc29b834c81131da400082fb001618344f891070c2d0216000800d001602840f7808913d227b448289f113b20404030814b116a154c29b808512fd0226006800b014e022c053800d001602840568f910c7e02244888b7f121902b605c85b1001a028437986fb0dfa1abc6fe890d038237da053c001017207bc05380ac8173265400680a11326267447d83b903823b1431f408b93c2022c4f240ad913a2772006c00b001a14d4056814b033e24f44f240ad8002003429a800b014e02b456680bb0002028405680a7001a22bc280800b017e037405e80b8817f029c00680bf01ce277205fc0010142043475781ed19f6347205ec0dd085a06ac4da40ad801a002c05080ad122227944d080dd22bd02b600080a7001a14d42ea80ad017707bc4f48fed13b902b600085d5014e003429a88af0a02028400c80ad01ba357c05cc4c111f2039c48440ad80020064050810d05ea029c3068ffd236233e2006c0011d5e277c05689fd03de27ac00c8c6d001a26ba056c00101423abc48589df0202002c50485d508fe0b6c4f58def1fd9029e0f480a11ebd02260f4814b1ebd021e0b98caa80170004043800b18063ccc28e8b6f07e1002e053800b02960222005c00100661e7c1e98cc1001502260438089014e02845d18f830a6a277c0808d370ece41848988214810f029c601814b010e02b4166800b0112300c05c8101134d002e00082fb00160c8430682031bd102e60008eaf1e6616cc0508d370316130c86c8214815b000404380a70296022460185b3014202b45d18f830a6e02e450f40ad8002021c053814b1d5e022460185b3014205c40568f83134e26c408084a3031626a40e08b5a815b021c601853712ed021e00080a702963abc2ec8f830a6e02b404380bb02e2000404485b3014228dc2518101085a062c0f840bb800202242d980a1146e02e62518101031634da043c001014e052c601860d05f60b3400583211bd2080c0448c030142021c0e78dd6815b00040538089029617647c185371d5e300c3068c0d015a02e417d82cd001637a40d88321155502e62b38a3c815b029c044814b0bb23e0c29b829d015a25f41578c9b013502b605380890296303404340899806028404480bb015a067c49f40ad800202b404480bb014e00cc05085d9033e02e429b891d02aa02644b840bb8142240a044c0a112060004053814b017617647c185371d5e028405e891f010e022464d8c4a817b029c04c80ac8177300c05088fc817300c405340ad81422412054c1b117ed029e0008033180626b405089dd121204046e986ad0df210a420c89e881433444000409d8002183408b4099829616b40e091a31bed025e7c185550721024e5f780f31a69022e0a58b7e80d70004430879f00020afc0458093135a00640d989a7135201ac4c640938126000414e85d9057e) (ReplayFast.packedGroup 6 0x24241c28998802741ac2eb8125001206d4221806b03ce0a341ea81828013241404c890c800b000c092801500a60444019801317be045c016800520d6250c0d3800903120f3c6b9400f8006175c088803313ba052c0428f83022e2842001c029010a000c1b8908900060374014890b02020332001c00301c200cc03d800f0011000e07081110006042403c811101c2000c084802900663dac15989d31bde010c5c180eb16e5000e0098111002a01bc0b1811900520384092805300663b540dd80690236018c64c807d013e01244a181650005018e78e869a805300a4031837100e1018e092801500a6018c088811700ee01e60dd8d7280ef277c29a802480e3049400a805300c6044408b8033037635cc6f7906f02ea1c4c00f40298026049400a805300c601bc0b180e10066002420a80d100523f3c1f0406f816a02cc06c813280cf00cc79240618a7a14ec4ce810309fd017629e899c80ab46a417b82191a9e0274763400182260002029c1430001013605e8000808b0504000400b8016246201fc07702ed00b6252817a8057157c373402981a20622001c0030725001e08a8006803343bc6ae8219037e0694289401581420002004c001019202f40fc400383ba021a000c0010006005408a813f0052006401580530126052c4ee80091e9100ae0018015005200ac28e8105000204544a19169025e03b4033402b824e00ac0018015022a454a015c00100520064022402980021cac081800101da03bc254805a80330e5c1cc802b016604ba00ac12d0001003e07081bb015100060078001012e01c44ee8999018a1fec00a89fd0a6a058403280dd140609a40ae8982802b1284069818d0782129400a80790302362c0ff802e801f0004081809700e2052c233805302a6003c093804d003213e42a28d0e8033040c0ea8201018600a401684ad037a01ba00ac18d1f4a01e2007c0970002000c056810f01a6003c08b8def004a033407a8144801f01c40a5805302a6250c751800f012e000c00c81b7186237ec1418015015a043c08b80d9241e478c4ba4015803201c40008d130206025c09380bb1b12063c2f181c500ba360400b803f0f01003e078800100e201d420c800f01a6015407d400f8296014c4a18127214100060388097000200264cc89ff00c2002401c816f02ba061a004c0c50a7a0d245f08725048a260a000c071012e000c000814b00a63a8c0c78d0902a6081c1fb8015001202b4087811702b638440078e8a801301c475187e5012e01844e981d30782003c3f14001812e05bc0ae8001011201c40a5805307ea10540b480cb03161f8c4ca40018196049c280808900e241ac00081c1001e042c07980531e4a05a43f1899c8003005409380711b0631dc746814b00a60fd420a800102d2002204bc08500e2025c03a89e9120a26540a58dfd23660a4a04bc08500e2106404b8999112a242204bc0710296014c4a190a1023e052c042811102b2025c05f811d1219025e08f811102b201c483581270a02052c0298ea303823a345d08096826f06d40ca411f810a04dc0808905023e242a09bc0cd0109047e20c8054819b03344cd889d13d5033606e85350da101c600181150032423c0388003022a00cc066805c81b7064c03a4071806603340714003800605cc0968148801f261c14180be800704dc00180711d82003a038c1671d46014c0cd854f033d000e001811f09ce3adc09b819b001f454c0294003826e30ac00181a101b634a409b8c2b0006385403880e1001d06860019104833f3acc0e38c7c833703cc63e4187806626b44c180c50bb20302021c0330222004c37391630e62106402189e900ea052c2b4402581e2264c4d381871df5005e0168025002e0dca0c2c029004a005c34b821d0a5905d65298184829305240ba404393d201d440d8904800b00140214037800a00da0c7c00503b100060c7800081d7001407540338066000202ec00500b903060608000819b03340004197800a0d54000410b8216000201ec03d000106361398000831700146c64187800a316a0bfc005070d05ee0f0800082f30d7c000417386b600020b8c001000a084a0b7d1af000105b6002833882d3001482d4167800a34aa0aeccc90001056e0028d7882b334040004011800a00420abc00506a505560028a6882a300143f5414f800a24da09ec005154504ee0028b56827339b400041378d1a000209ac00514cd04ce64b80008253189400041279e660002092c26d0001048e1338000823f174c000411b800a0c0208ac4390001044e2e4800082231814000410d8c160002082c5c30001040e2da800081ff00144c740fd800a248a07dc005138103e600287e881ef001441c40f1800a26e2074c00511fd039e002891481c7001419440db800a0a5206cc005064d03560028ae481a7145c00040cf800a29b2065c005051d031600289be817f00144e140bd8b96000205dc5cf000102e60028978815b171c00040a7800a2962051c0051345028600282c0813b00145aa408b8196467a044cd17000100d62d58034810b002c48140838016249a03ac00513750166002906680ab037429a8afe80a7016402983ff1d69014e0298c7b03be0e0403a81c900aa092c7b5405980b2014c041807907323ad402a84c700e9020e0298f6b0ca63cf410a40598002014c0428ebb039a))) (q (q (ReplayFast.packedGroup 6 0x4c07c80f10a6a03ec0078023011e028a009c081001d004601980c501e202e429b814b000a04040748f830bb20072006c501024614ec39c4009800e000c00080390baa002407880ff053616ac006813b0172034c29b80bf201603a433f8bdf02a1003601c80ff053603c42ea800703be000c00880fb0a6a402c006401181fe034c05f80110d220542008c53d0b5603c42f887690d4e37f41e080e8801300e400a80070006000428080091326004400980191336034c4ce85a70a7a185c397876912ea1a9c06381171f2e00ea00cc99300721754280853500c2376c2b780dd22ed004e01c85d503be14040a88335002601844cd85350e69004e01c85d50a02034c4ce853d0d2231544ba40118006001c00a80090072077c2808013133a14f43ea86cf02a200444ba40138006001c00a8009132600e42ea81df01a6266c095853501ba064447d8fc103460542004c039100e0c2c2ea81310a02380c032853506160a6c8e0872d057238fc2aa87690ed6015c0e181990d4e1c7c3d5804101ae079404a86790c963edc09080ab1ea5001e00380090072022c07c80f1001200e42ea800705360064009900a8033002401c85d5000e006c006c0030002003a004c00700060004004800d01d200643e1801d82de028a00cc5db001e006a006c00901f203c4003800d0bb6004e29a801b01f6008c0ce80a2801b020407840098066001c001804d0a020024006886d0d56188c0ae89090026005c00c85650aea14ec01e819713f9005e3fd89dd0a6a01444fe4013806600340048007002614d42b089fd033a200c4d64013806602044ee400d800e21b43568717003d002e2eb803e8013000c0008007019600240198983001a23e4005886d0d4a3f5408789770f863bd46f785610416128c29883b503762fa44bf400b9006043c4bb4009809a140400540078006013428080070196002407f8975001730bc06040098072001c00185d50a0203fc4ba800918aa034c02e40078016001a007c11701d1002e001804d0baa15d42ec8039131a00f40ce899a800f000c28080070072264c3ef800902ba067447d80231319001e0018501000e00262be899a800f0f0400180d30bda03fc4ce88fb011a031c4c64003801e175400981df002e000c00c8535000e00b44cd4007801e175400981df0006006429a8017011600b407d4003802e001c007801303be175400a80030012022c00d802d0ca646dc005401b817242f44364009800e0be4007801303be175407f800912ea14dc80b806c8013001c17c80030036005c009802d0011002e0ef85ab0116002c0784019810a17741a386af10da3e5a00bc0070026000c00c80c7094642246c58d73202e06045ac9005030a2f747cd83fd0162005c1798e93014900660038013000607b40df821900aa445c4a5817d008e473c7cd838880170bdc00e815f029a1dd48a04007801e004c0ef85d5000e17743e186af10da2632003c00b001e004c0ef8535000e084401086a51dfe1cb2003c0190782001a010c5350032002c00380cf1272298a00cc00b001e004c0ef85d503da362c8c080270a6e008435280191dfe040c250818103d6073403f853b195e17c2013c5dd0f861abc43680211c06029a005c151001d001e0078151001e175400981df004e1abc2ee85370d5a1be400c8103000e07b4014800b202e1284094810100b60dc441540078026077c0138019001e175400386af0bba037c3528eff0006038c01585f10a7615442aa8e9700b23cda015c5730b56020c01580cf01fa029c07b8022805705fc35440198d4a3bfc00786170006038c00c8aeb0be100663528eff001e185c2ea86af0bba1a9c36580df002614ec2a885551d2e0cdc02c8e3301a9001e007801303be005400181790b3a001c0178465005600bc003801502f2163c0098003018e0062017c007002a0434007801303be000c09c810902f21674015c02b004e1a9477f8f7c805705e42c585d5026a055409c8027029e1ab435786f901be02dc3aa813c800f0054009817902063de400390051b161674007872b000e077c01580f505621a9477f90f31c7500ae08a81468053039c0458912800f013c003401d9e9e007402580470311007600d802f020e4192009c01302c21a6c0188029001e007400985d503ae281430b8be100561da2018c029001e007400985d5240a380c007899b13be261401a810102ae242a014c69b01f50076007801d02c2004a00ec69b0061004e00a801d02f2040c007869b0026036c014853d006214d455c403181f60c2c4cd4029933a0c2c05f4013802a007408a810d000600a407280128053005400e869b02f216740078def0ec1007600e80290d3637ba014c029001e49040328f6310da1a6c09d4029801e175434d801d019604ac71c857d02d900760ab801d0006003c4cc890913ba04042ea8c250a6a1a6c01b401d810a000c007802900621a6c47d8065011614d416d801c8063003c0748029820200a403a889d01fd00a608081370dda2652009c0e31d9d003e0018038801300543298003237602442f490b506e602741f5400580e60d32001c033000a000c00489df13d627f404c82b3140900262eb8535015e00c44ee4005801e00cc0028075018a026401680be800b0054019800f0006175c0928053008a00140168029029600240b580128053) (ReplayFast.packedGroup 3 0x26c48240058a6e00cc00381df000637bc4be898301a641cc0a5898706e2026c4bf4001801e00240038003000200440268501000a05bc0c3814b001a05a4033800a800b00cc0ef8005121206441b89073178d0016280814b001a00141818101195a23e2008c08502de0092005cbbb1f0500060058003000e077c0198013000214040479073032e0dc429d8191002245f40a5815d1211004e1e080848017001c0ef80030002004c042899305fe002c04787fd134d002e00580848027001c0ef800300020204009808f0021004e00180810002045c02f890a8023175c2ec803f11f9003e004800703be000c00080f10022)) (q (ReplayFast.packedGroup 1 0x4c0698535100205740058011001a23ec011808f1319004600b8908801b1eac3568717029622741498904801700cc0ef8101121224340a5907306e2) (ReplayFast.packedGroup 0 0x2400080050006001c0b8851c800f000c00381df001200cc0078001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27429 : (runProg 6 (evenMask 217) (s27429,get4 s27429 0) p27429).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h44 h46 h56 h64 h68 h80 h84 h90 h91 h100 h102 h106 h107 h111 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u47 := (R u111 Z2401 111)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27429 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4168 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5176 u20 20) u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u71 Z2022 71),(R Z6748 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u111 Z3257 111),(R (R Z7440 u44 44) u80 80),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4583 u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u56 Z1191 56),(R (R Z5468 u91 91) u106 106),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R Z6848 u68 68),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3498,(R Z7663 u44 44),Z3498,Z3498⟩⟩,⟨⟨(R u26 Z459 26),(R (R (R Z4909 u20 20) u84 84) u100 100),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1547 u90 90),(R Z5691 u100 100),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2666,Z7051,Z2666,Z2666⟩,Z3719⟩,⟨⟨Z684,(R (R Z5065 u20 20) u84 84),Z684,Z684⟩,⟨Z1765,Z6394,Z1765,Z1765⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7249 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,Z3974⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4219 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,Z5227,Z1076,Z1076⟩,⟨(R u121 Z2126 121),(R Z6771 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3333,(R Z7472 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z321 71),Z4667,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5502 u91 91),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u121 Z2535 121),(R (R Z6880 u44 44) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3548,(R Z7723 u44 44),Z3548,Z3548⟩⟩,⟨⟨Z515,(R Z4952 u91 91),Z515,Z515⟩,⟨Z1589,(R Z5791 u107 107),Z1589,Z1589⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7090,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,Z3780⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5101 u20 20) u84 84) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,(R Z6543 u28 28),Z1822,Z1822⟩,⟨(R u57 Z3020 57),Z7278,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4026⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4336 u91 91) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1107,(R Z5276 u106 106),Z1107,Z1107⟩,⟨(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R Z6796 u28 28) u68 68),(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107)⟩,⟨Z3385,Z7541,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4753 u20 20) u84 84) u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5550 u106 106),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R Z2586 u58 58),(R Z6934 u80 80),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3596,(R (R Z7765 u28 28) u44 44),Z3596,Z3596⟩⟩,⟨⟨Z582,Z4977,Z582,Z582⟩,⟨Z1637,(R Z6002 u68 68),Z1637,Z1637⟩,⟨(R u56 Z2834 56),Z7150,(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z3840⟩,⟨⟨Z811,(R (R Z5121 u20 20) u84 84),Z811,Z811⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z6694 u44 44),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7328 u44 44),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4083 u106 106)⟩⟩,⟨⟨⟨Z156,(R Z4430 u106 106),Z156,Z156⟩,⟨(R u7 Z1141 7),(R Z5423 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2384 126),(R Z6824 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3446,(R Z7596 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4804 u91 91) u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1478,(R Z5624 u107 107),Z1478,Z1478⟩,⟨Z2640,(R Z6996 u28 28),Z2640,Z2640⟩,⟨Z3649,(R Z7823 u44 44),Z3649,Z3649⟩⟩,⟨⟨Z637,(R Z5020 u106 106),Z637,Z637⟩,⟨(R u65 Z1692 65),Z6206,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2894 56),Z7208,(R u56 Z2894 56),(R u56 Z2894 56)⟩,Z3878⟩,⟨⟨(R u26 Z873 26),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R Z6727 u44 44) u68 68),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u126 Z3202 126),Z7378,(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R (R Z4135 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4182 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z969 u91 91),(R (R Z5182 u20 20) u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u56 Z2038 56),(R Z6752 u68 68),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3294 126),(R (R Z7448 u28 28) u80 80),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4592 u107 107),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1210,(R (R Z5474 u91 91) u107 107),Z1210,Z1210⟩,⟨(R u111 Z2481 111),(R Z6856 u68 68),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3517,(R Z7683 u44 44),Z3517,Z3517⟩⟩,⟨⟨Z477,(R (R Z4914 u20 20) u84 84),Z477,Z477⟩,⟨Z1557,(R (R Z5755 u106 106) u107 107),Z1557,Z1557⟩,⟨(R u56 Z2671 56),Z7061,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3737⟩,⟨⟨(R Z699 u80 80),(R (R Z5071 u20 20) u84 84),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1771,(R Z6410 u28 28),Z1771,Z1771⟩,⟨(R u121 Z2953 121),(R Z7255 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z3979 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4231,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,Z5241,Z1082,Z1082⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z6775 u44 44) u68 68),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3351,(R Z7491 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z326 71),Z4688,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5513,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6896,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3566,(R Z7736 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4957 u91 91) u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1601 u91 91),Z5823,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u117 Z2764 117),Z7100,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3787⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1830,Z6594,Z1830,Z1830⟩,⟨(R u57 Z3030 57),(R Z7295 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4051 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4348 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,Z5285,Z1114,Z1114⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6806 u68 68),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3413,(R Z7568 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4758 u20 20) u84 84) u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5560,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2607 u118 118),(R Z6955 u44 44),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3614,(R Z7778 u44 44),Z3614,Z3614⟩⟩,⟨⟨(R (R Z597 u68 68) u80 80),Z4985,(R (R Z597 u68 68) u80 80),(R (R Z597 u68 68) u80 80)⟩,⟨Z1650,(R (R Z6014 u44 44) u68 68),Z1650,Z1650⟩,⟨(R u117 Z2865 117),(R Z7163 u44 44),(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3860⟩,⟨⟨(R u1 Z825 1),(R (R (R (R Z5128 u20 20) u84 84) u100 100) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1952 102),(R Z6714 u68 68),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z3115,Z7337,Z3115,Z3115⟩,Z4091⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4443,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1149 7),(R (R Z5434 u91 91) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u111 Z2430 111),(R Z6832 u68 68),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3455,Z7607,Z3455,Z3455⟩⟩,⟨⟨(R u65 Z422 65),(R Z4843 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1490,Z5652,Z1490,Z1490⟩,⟨Z2646,Z7016,Z2646,Z2646⟩,⟨Z3663,(R Z7838 u44 44),Z3663,Z3663⟩⟩,⟨⟨Z649,Z5029,Z649,Z649⟩,⟨(R u65 Z1700 65),(R Z6322 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7217 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,Z3882⟩,⟨⟨Z909,(R (R (R Z5158 u20 20) u84 84) u107 107),Z909,Z909⟩,⟨(R u7 Z1987 7),(R Z6734 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3209 126),Z7390,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4140 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4195 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1051,(R (R Z5210 u91 91) u100 100),Z1051,Z1051⟩,⟨(R u102 Z2058 102),(R Z6757 u68 68),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z3315 u120 120),(R Z7456 u80 80),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4614 u107 107),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5480 u91 91) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u111 Z2488 111),(R Z6864 u68 68),(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3524,(R (R Z7693 u28 28) u44 44),Z3524,Z3524⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4920 u20 20) u84 84),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1571,(R Z5766 u106 106),Z1571,Z1571⟩,⟨(R u56 Z2678 56),(R Z7070 u80 80),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3758⟩,⟨⟨Z703,(R (R (R (R Z5090 u20 20) u84 84) u91 91) u100 100),Z703,Z703⟩,⟨Z1791,Z6442,Z1791,Z1791⟩,⟨(R u121 Z2961 121),Z7266,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨Z35,Z4251,Z35,Z35⟩,⟨Z1095,(R Z5251 u100 100),Z1095,Z1095⟩,⟨Z2209,(R (R (R Z6783 u28 28) u68 68) u80 80),Z2209,Z2209⟩,⟨Z3357,(R Z7512 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4733 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5526 u100 100),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6912,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3572,(R Z7743 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z546,(R Z4961 u91 91),Z546,Z546⟩,⟨(R Z1605 u91 91),(R Z5958 u68 68),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7118 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3827⟩,⟨⟨Z770,(R (R Z5110 u20 20) u84 84),Z770,Z770⟩,⟨(R Z1839 u44 44),Z6622,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u57 Z3034 57),Z7308,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4056⟩⟩,⟨⟨⟨Z88,(R Z4383 u106 106),Z88,Z88⟩,⟨(R Z1126 u118 118),Z5291,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u111 Z2323 111),(R Z6810 u68 68),(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3427,(R Z7584 u44 44),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4762 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1469 u30 30),Z5586,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2612 u118 118),Z6965,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3618,Z7798,Z3618,Z3618⟩⟩,⟨⟨Z620,(R Z4994 u100 100),Z620,Z620⟩,⟨(R Z1657 u80 80),Z6126,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u56 Z2879 56),Z7181,(R u56 Z2879 56),(R u56 Z2879 56)⟩,Z3864⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1959 102),(R Z6718 u68 68),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3120,(R Z7349 u44 44),Z3120,Z3120⟩,Z4114⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4483 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5444 u91 91) u100 100) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u111 Z2443 111),(R Z6837 u68 68),(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3470,(R Z7614 u44 44),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z430 65),(R Z4867 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1498 u125 125),(R (R Z5666 u100 100) u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2656,Z7026,Z2656,Z2656⟩,Z3691⟩,⟨⟨Z654,Z5042,Z654,Z654⟩,⟨Z1712,(R Z6342 u80 80),Z1712,Z1712⟩,⟨(R u57 Z2940 57),(R Z7223 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3895⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5164 u20 20) u84 84) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),(R Z6739 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3233 u64 64),(R (R Z7413 u28 28) u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R (R (R Z4150 u20 20) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4213 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1058 117),(R Z5216 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2086 57),(R Z6762 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3321,(R Z7466 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z317 7),Z4627,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,(R Z5488 u91 91),Z1235,Z1235⟩,⟨Z2507,(R (R Z6874 u44 44) u68 68),Z2507,Z2507⟩,⟨Z3534,Z7707,Z3534,Z3534⟩⟩,⟨⟨Z500,(R Z4927 u106 106),Z500,Z500⟩,⟨Z1581,(R Z5782 u106 106),Z1581,Z1581⟩,⟨(R (R Z2713 u100 100) u120 120),(R (R Z7078 u44 44) u80 80),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3763⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6506,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7272,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4014 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4320 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1102 u30 30),(R Z5269 u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2287,(R (R Z6788 u68 68) u80 80),Z2287,Z2287⟩,⟨Z3376,Z7520,Z3376,Z3376⟩⟩,⟨⟨Z334,Z4745,Z334,Z334⟩,⟨(R Z1363 u28 28),(R Z5544 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2579,Z6921,Z2579,Z2579⟩,⟨Z3591,(R Z7752 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z557,(R Z4967 u100 100),Z557,Z557⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5974 u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2790 62),(R (R Z7133 u28 28) u44 44),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3831⟩,⟨⟨Z779,(R (R (R Z5117 u20 20) u84 84) u106 106),Z779,Z779⟩,⟨(R Z1897 u53 53),Z6666,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3071,(R Z7322 u28 28),Z3071,Z3071⟩,Z4071⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4399,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5418 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u111 Z2336 111),(R (R Z6814 u44 44) u68 68),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3439,(R Z7591 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u1 Z392 1),Z4776,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1473,(R Z5611 u106 106),Z1473,Z1473⟩,⟨Z2632,(R Z6978 u44 44),Z2632,Z2632⟩,⟨Z3633,Z7810,Z3633,Z3633⟩⟩,⟨⟨Z629,(R (R Z5012 u106 106) u107 107),Z629,Z629⟩,⟨(R u1 Z1672 1),Z6142,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2885 56),(R Z7195 u80 80),(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3874⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1968 102),(R Z6723 u68 68),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7364,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4559 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5449 u91 91) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u111 Z2451 111),(R (R Z6842 u28 28) u68 68),(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3488,(R Z7628 u44 44),Z3488,Z3488⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4904 u20 20) u84 84),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u126 Z1536 126),(R (R Z5678 u100 100) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2662,(R Z7043 u28 28),Z2662,Z2662⟩,Z3713⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5060 u20 20) u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1735 u38 38),Z6359,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2944 57),Z7241,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3919⟩,⟨⟨(R Z938 u20 20),(R (R Z5170 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2016 71),(R Z6743 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u111 Z3247 111),(R Z7427 u80 80),(R u111 Z3247 111),(R u111 Z3247 111)⟩,(R (R Z4162 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4170 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z966 u84 84),(R (R Z5177 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R (R Z6749 u68 68) u80 80),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R Z3259 u125 125),(R (R Z7444 u28 28) u80 80),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4584 u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u56 Z1197 56),(R (R Z5471 u91 91) u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R Z6849 u68 68),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3500,Z7667,Z3500,Z3500⟩⟩,⟨⟨(R u26 Z460 26),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1553,(R Z5696 u100 100),Z1553,Z1553⟩,⟨(R u56 Z2667 56),Z7055,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3722⟩,⟨⟨Z686,(R (R Z5066 u20 20) u84 84),Z686,Z686⟩,⟨Z1767,Z6395,Z1767,Z1767⟩,⟨(R u121 Z2949 121),(R Z7250 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z3975⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4223,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,Z5229,Z1077,Z1077⟩,⟨(R u121 Z2128 121),(R Z6772 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3335,(R (R Z7479 u44 44) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z322 71),Z4671,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),(R Z5508 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6889,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3550,Z7725,Z3550,Z3550⟩⟩,⟨⟨Z518,(R Z4953 u91 91),Z518,Z518⟩,⟨Z1594,(R Z5796 u107 107),Z1594,Z1594⟩,⟨(R u117 Z2757 117),(R Z7091 u44 44),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3782⟩,⟨⟨(R u71 Z742 71),(R (R Z5102 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1824,(R Z6551 u28 28),Z1824,Z1824⟩,⟨(R u57 Z3021 57),(R Z7283 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4339 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,(R Z5277 u107 107),Z1108,Z1108⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z6801 u68 68),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3386,(R Z7542 u44 44),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4754 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5553 u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2589,(R Z6939 u80 80),Z2589,Z2589⟩,⟨Z3606,(R Z7772 u44 44),Z3606,Z3606⟩⟩,⟨⟨Z588,Z4978,Z588,Z588⟩,⟨Z1639,(R Z6007 u68 68),Z1639,Z1639⟩,⟨(R u117 Z2862 117),Z7153,(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3854⟩,⟨⟨(R u1 Z814 1),(R (R Z5122 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z6695 u44 44),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z3105,Z7332,Z3105,Z3105⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4431 u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1143 7),(R Z5425 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R (R Z6825 u44 44) u68 68),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3451,Z7598,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z415 65),(R Z4806 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1481,Z5626,Z1481,Z1481⟩,⟨Z2642,(R Z6999 u28 28),Z2642,Z2642⟩,⟨Z3653,Z7825,Z3653,Z3653⟩⟩,⟨⟨Z641,(R Z5021 u107 107),Z641,Z641⟩,⟨(R u65 Z1694 65),(R Z6218 u44 44),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2897 56),Z7210,(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z3879⟩,⟨⟨(R u26 Z882 26),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z6731 u68 68),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u126 Z3203 126),(R Z7379 u44 44),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z4136 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4183 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R (R Z5185 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u56 Z2047 56),(R Z6753 u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3302 126),(R (R (R Z7449 u28 28) u44 44) u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z290,(R Z4595 u107 107),Z290,Z290⟩,⟨Z1222,(R (R Z5475 u91 91) u107 107),Z1222,Z1222⟩,⟨(R u111 Z2482 111),(R Z6858 u68 68),(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3519,(R Z7688 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4915 u20 20) u84 84),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1560,(R (R Z5759 u106 106) u107 107),Z1560,Z1560⟩,⟨(R u56 Z2672 56),Z7062,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3739⟩,⟨⟨(R Z700 u80 80),(R (R Z5072 u20 20) u84 84),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1773,(R Z6411 u28 28),Z1773,Z1773⟩,⟨(R u121 Z2955 121),Z7258,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z3983⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4246,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1083,(R (R Z5248 u100 100) u106 106),Z1083,Z1083⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6779 u68 68) u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3352,Z7494,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z327 71),Z4691,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5515,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2547 121),Z6899,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,(R Z7739 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4958 u91 91),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R Z1602 u91 91),Z5826,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7102,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3789⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z5107 u20 20) u84 84),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1831,Z6602,Z1831,Z1831⟩,⟨(R u57 Z3031 57),(R Z7300 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4052 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4362 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1119,Z5286,Z1119,Z1119⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6807 u68 68),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3422,(R Z7578 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4759 u20 20) u84 84) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1447,Z5564,Z1447,Z1447⟩,⟨(R Z2608 u118 118),Z6959,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3615,(R Z7787 u44 44),Z3615,Z3615⟩⟩,⟨⟨(R (R Z598 u68 68) u80 80),Z4990,(R (R Z598 u68 68) u80 80),(R (R Z598 u68 68) u80 80)⟩,⟨(R Z1653 u80 80),(R Z6022 u68 68),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u117 Z2866 117),Z7165,(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z3861⟩,⟨⟨(R u1 Z827 1),(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1954 102),(R Z6715 u68 68),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3117,Z7342,Z3117,Z3117⟩,Z4094⟩⟩,⟨⟨⟨Z194,Z4447,Z194,Z194⟩,⟨(R u71 Z1158 71),(R Z5435 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u111 Z2435 111),(R Z6833 u68 68),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3456,(R Z7608 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z424 65),(R Z4860 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1495 u125 125),(R (R (R Z5663 u100 100) u106 106) u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2647,Z7017,Z2647,Z2647⟩,⟨Z3665,(R Z7844 u44 44),Z3665,Z3665⟩⟩,⟨⟨Z651,Z5030,Z651,Z651⟩,⟨(R u65 Z1701 65),(R Z6323 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7219,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,Z3883⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5159 u20 20) u84 84) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R Z6735 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7404 u80 80),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,(R (R (R Z4142 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4196 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1053 117),(R (R Z5212 u91 91) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z2071 102),(R Z6758 u68 68),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3317,(R Z7461 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z294,(R Z4615 u107 107),Z294,Z294⟩,⟨(R Z1232 u120 120),(R Z5481 u91 91),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2491,(R (R Z6865 u44 44) u68 68),Z2491,Z2491⟩,⟨Z3528,(R Z7695 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4922 u91 91),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨Z1572,(R Z5767 u106 106),Z1572,Z1572⟩,⟨Z2680,(R (R Z7072 u28 28) u80 80),Z2680,Z2680⟩,Z3759⟩,⟨⟨(R Z704 u80 80),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6450,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z2962 121),Z7267,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4010 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4315 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1098 u30 30),(R Z5252 u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2210 u44 44) u47 47),(R (R Z6785 u68 68) u80 80),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3372,Z7515,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z331 71),(R Z4736 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1355,(R Z5527 u100 100),Z1355,Z1355⟩,⟨Z2560,(R Z6913 u44 44),Z2560,Z2560⟩,⟨Z3574,(R (R Z7744 u28 28) u44 44),Z3574,Z3574⟩⟩,⟨⟨Z547,(R Z4964 u91 91),Z547,Z547⟩,⟨Z1606,(R Z5959 u68 68),Z1606,Z1606⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7129 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3828⟩,⟨⟨Z771,(R (R Z5113 u20 20) u84 84),Z771,Z771⟩,⟨(R Z1843 u44 44),Z6634,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u121 Z3045 121),Z7309,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4061 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4384 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1127 u118 118),Z5292,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u111 Z2325 111),(R Z6811 u68 68),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3428,(R Z7588 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4763 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1470 u30 30),(R (R Z5588 u100 100) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2613,Z6966,Z2613,Z2613⟩,⟨Z3619,(R Z7799 u44 44),Z3619,Z3619⟩⟩,⟨⟨Z621,(R Z4996 u100 100),Z621,Z621⟩,⟨(R Z1658 u80 80),(R Z6130 u28 28),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u56 Z2881 56),Z7183,(R u56 Z2881 56),(R u56 Z2881 56)⟩,Z3866⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1961 102),(R Z6719 u68 68),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z3121,(R Z7355 u28 28),Z3121,Z3121⟩,Z4115⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4511 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5445 u91 91) u100 100) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u111 (R Z2448 u107 107) 111),(R (R Z6839 u28 28) u68 68),(R u111 (R Z2448 u107 107) 111),(R u111 (R Z2448 u107 107) 111)⟩,⟨Z3471,Z7616,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z431 65),(R Z4868 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1499 u125 125),(R (R Z5667 u100 100) u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2658,(R Z7032 u44 44),Z2658,Z2658⟩,Z3707⟩,⟨⟨Z657,Z5046,Z657,Z657⟩,⟨Z1714,(R Z6343 u80 80),Z1714,Z1714⟩,⟨(R u57 Z2941 57),Z7231,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z3903 u20 20) u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5165 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2010 71),(R Z6740 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7416 u80 80),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩,(R (R (R Z4151 u20 20) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4214 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1064 117),(R Z5217 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2089 57),(R (R Z6764 u68 68) u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3325,(R Z7468 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z318 71),Z4644,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5494 u91 91),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u57 Z2509 57),(R Z6876 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,(R Z7708 u44 44),Z3545,Z3545⟩⟩,⟨⟨Z503,Z4929,Z503,Z503⟩,⟨Z1582,(R Z5788 u106 106),Z1582,Z1582⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7080 u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3775⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1817 u107 107),Z6514,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7273,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4019⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4331 u91 91) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1103,(R Z5271 u106 106),Z1103,Z1103⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z6789 u44 44) u68 68) u80 80),(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨Z3378,(R Z7524 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z335 7),Z4746,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1364 u28 28),(R Z5545 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2581 u58 58),Z6925,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3593,(R (R Z7759 u28 28) u44 44),Z3593,Z3593⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4971,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5986 u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2825,(R Z7136 u28 28),Z2825,Z2825⟩,Z3833⟩,⟨⟨Z780,(R (R (R Z5118 u20 20) u84 84) u107 107),Z780,Z780⟩,⟨(R u102 Z1899 102),(R Z6675 u44 44),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7325,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,(R Z4075 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4415,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5419 u91 91) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2346 u125 125),(R Z6817 u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3441,(R Z7592 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z396 1),Z4778,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1474,(R Z5616 u106 106),Z1474,Z1474⟩,⟨Z2633,Z6985,Z2633,Z2633⟩,⟨Z3635,(R Z7813 u44 44),Z3635,Z3635⟩⟩,⟨⟨Z631,(R Z5013 u106 106),Z631,Z631⟩,⟨(R u1 Z1674 1),Z6143,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u56 Z2888 56),(R Z7197 u80 80),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z3875⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5149 u20 20) u84 84) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z6724 u68 68),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u62 Z3181 62),Z7370,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R (R Z4130 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4567 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5453 u91 91) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u111 (R Z2452 u107 107) 111),(R (R Z6843 u28 28) u68 68),(R u111 (R Z2452 u107 107) 111),(R u111 (R Z2452 u107 107) 111)⟩,⟨Z3489,Z7636,Z3489,Z3489⟩⟩,⟨⟨Z453,(R (R (R Z4906 u20 20) u84 84) u91 91),Z453,Z453⟩,⟨(R u126 Z1541 126),(R Z5681 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2663,Z7046,Z2663,Z2663⟩,Z3715⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5061 u20 20) u84 84) u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u102 Z1744 102),Z6374,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u57 Z2945 57),Z7243,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3923⟩,⟨⟨(R Z940 u20 20),(R (R Z5171 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R (R Z6744 u44 44) u68 68),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u111 Z3254 111),(R (R Z7434 u28 28) u80 80),(R u111 Z3254 111),(R u111 Z3254 111)⟩,(R (R Z4164 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4171 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5178 u20 20) u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2030,(R Z6750 u68 68),Z2030,Z2030⟩,⟨(R u126 Z3291 126),(R (R Z7445 u28 28) u80 80),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z287,(R Z4587 u106 106),Z287,Z287⟩,⟨(R u56 Z1198 56),(R (R Z5472 u91 91) u106 106),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6851 u68 68),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3501,Z7668,Z3501,Z3501⟩⟩,⟨⟨Z462,(R (R (R Z4912 u20 20) u84 84) u107 107),Z462,Z462⟩,⟨Z1554,(R Z5701 u100 100),Z1554,Z1554⟩,⟨Z2668,Z7056,Z2668,Z2668⟩,Z3733⟩,⟨⟨Z687,(R (R Z5067 u20 20) u84 84),Z687,Z687⟩,⟨Z1768,Z6398,Z1768,Z1768⟩,⟨(R u121 Z2951 121),(R Z7252 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4224,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1079,(R Z5235 u100 100),Z1079,Z1079⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6773 u68 68),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3337,(R Z7481 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z324 71),Z4686,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1279 121),(R Z5511 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2541 121),(R Z6891 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3563,(R Z7728 u44 44),Z3563,Z3563⟩⟩,⟨⟨Z519,(R (R Z4954 u91 91) u100 100),Z519,Z519⟩,⟨Z1595,(R Z5810 u107 107),Z1595,Z1595⟩,⟨(R u117 Z2758 117),Z7093,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3783⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5103 u20 20) u84 84) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1825,(R Z6562 u28 28),Z1825,Z1825⟩,⟨(R u57 Z3022 57),Z7285,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4343 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1110,(R Z5279 u107 107),Z1110,Z1110⟩,⟨(R (R Z2294 u100 100) u106 106),(R (R Z6802 u44 44) u68 68),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3388,Z7547,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4755 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5557 u107 107),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2596,(R (R Z6942 u44 44) u80 80),Z2596,Z2596⟩,⟨Z3611,Z7776,Z3611,Z3611⟩⟩,⟨⟨(R (R Z593 u68 68) u80 80),(R Z4979 u100 100),(R (R Z593 u68 68) u80 80),(R (R Z593 u68 68) u80 80)⟩,⟨Z1641,(R Z6010 u68 68),Z1641,Z1641⟩,⟨(R u117 Z2863 117),(R Z7154 u44 44),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3858⟩,⟨⟨(R u1 Z817 1),(R (R Z5125 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1914 117),Z6710,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3107,Z7334,Z3107,Z3107⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨Z163,(R Z4435 u107 107),Z163,Z163⟩,⟨(R u7 Z1146 7),(R Z5429 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2390 126),(R (R Z6829 u28 28) u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3452,(R Z7601 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z418 65),(R Z4808 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1484,Z5638,Z1484,Z1484⟩,⟨Z2644,Z7002,Z2644,Z2644⟩,⟨Z3656,(R Z7828 u44 44),Z3656,Z3656⟩⟩,⟨⟨Z646,(R Z5023 u107 107),Z646,Z646⟩,⟨(R u65 Z1695 65),Z6226,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7211 u44 44),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,Z3880⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5156 u20 20) u84 84) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1981 7),(R Z6732 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3205 126),(R Z7384 u44 44),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4138 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4184 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1044,(R (R Z5192 u20 20) u84 84),Z1044,Z1044⟩,⟨Z2048,(R (R Z6754 u28 28) u68 68),Z2048,Z2048⟩,⟨(R u126 Z3303 126),(R (R Z7451 u28 28) u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4599 u107 107),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1229 u84 84),(R (R Z5476 u91 91) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u111 Z2485 111),(R (R Z6859 u44 44) u68 68),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3521,(R Z7690 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R Z4916 u20 20) u84 84),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1564,(R Z5762 u106 106),Z1564,Z1564⟩,⟨Z2674,Z7063,Z2674,Z2674⟩,Z3741⟩,⟨⟨(R Z701 u80 80),(R (R (R Z5088 u20 20) u84 84) u91 91),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1779,Z6422,Z1779,Z1779⟩,⟨(R u121 Z2956 121),Z7260,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z3995⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4247,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,(R (R Z5249 u100 100) u107 107),Z1088,Z1088⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z6780 u68 68) u80 80),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3353,(R Z7497 u44 44),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z328 71),Z4702,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5519,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2548 121),Z6909,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,(R Z7740 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4959 u91 91),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1603,Z5838,Z1603,Z1603⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7111,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3823⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z5108 u20 20) u84 84),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1834,Z6610,Z1834,Z1834⟩,⟨(R u57 Z3032 57),(R Z7301 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4054⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4371,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1124 u118 118),Z5287,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z6808 u28 28) u68 68),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3424,Z7581,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4760 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1461,Z5565,Z1461,Z1461⟩,⟨Z2610,(R Z6961 u28 28),Z2610,Z2610⟩,⟨Z3616,Z7789,Z3616,Z3616⟩⟩,⟨⟨Z599,(R (R Z4992 u100 100) u106 106),Z599,Z599⟩,⟨(R Z1655 u80 80),Z6074,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2869,(R Z7168 u44 44),Z2869,Z2869⟩,Z3862⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1955 102),(R (R Z6716 u68 68) u80 80),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z3118,Z7346,Z3118,Z3118⟩,Z4095⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4462,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5437 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u111 Z2437 111),(R Z6834 u68 68),(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3458,Z7612,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z427 65),(R Z4862 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1496 u125 125),(R (R Z5664 u100 100) u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2649,(R Z7018 u44 44),Z2649,Z2649⟩,⟨Z3670,(R Z7845 u44 44),Z3670,Z3670⟩⟩,⟨⟨Z652,Z5031,Z652,Z652⟩,⟨(R u65 Z1703 65),(R Z6330 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2938 57),Z7220,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3885⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5160 u20 20) u84 84) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R Z6737 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3211,(R (R Z7407 u44 44) u80 80),Z3211,Z3211⟩,(R (R (R Z4144 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4199,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1054,(R (R Z5213 u91 91) u107 107),Z1054,Z1054⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6759 u68 68),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3318,(R Z7463 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z309 7),(R Z4618 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5482 u91 91),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2497,(R Z6867 u68 68),Z2497,Z2497⟩,⟨Z3530,Z7698,Z3530,Z3530⟩⟩,⟨⟨Z493,Z4924,Z493,Z493⟩,⟨Z1574,(R Z5774 u106 106),Z1574,Z1574⟩,⟨(R u56 Z2683 56),(R Z7075 u80 80),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3760⟩,⟨⟨Z705,(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),Z705,Z705⟩,⟨(R Z1814 u100 100),Z6486,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2963 121),(R Z7268 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4011 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4316 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1100 u30 30),(R Z5253 u100 100),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z6786 u68 68) u80 80),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3373,Z7517,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z332 71),(R Z4739 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,(R (R Z5542 u106 106) u107 107),Z1358,Z1358⟩,⟨Z2566,Z6918,Z2566,Z2566⟩,⟨Z3575,(R Z7749 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z548,(R Z4965 u91 91),Z548,Z548⟩,⟨Z1614,(R Z5962 u68 68),Z1614,Z1614⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7130 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3829⟩,⟨⟨Z774,(R (R Z5114 u20 20) u84 84),Z774,Z774⟩,⟨Z1871,(R Z6638 u44 44),Z1871,Z1871⟩,⟨(R u121 Z3046 121),Z7313,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4063 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4387 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1128 u118 118),Z5301,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u111 Z2332 111),(R Z6812 u68 68),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3430,(R Z7589 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R Z4766 u20 20) u84 84),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨(R Z1471 u30 30),(R Z5590 u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2623,(R Z6967 u44 44),Z2623,Z2623⟩,⟨Z3620,Z7801,Z3620,Z3620⟩⟩,⟨⟨Z625,(R Z4997 u100 100),Z625,Z625⟩,⟨(R u1 Z1663 1),(R Z6131 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2882 56),(R Z7184 u44 44),(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z3868⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1963 102),(R Z6720 u68 68),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7356 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R Z4122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4555 u106 106) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5446 u91 91) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u111 (R Z2449 u107 107) 111),(R (R Z6840 u28 28) u68 68),(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,⟨Z3472,(R Z7623 u44 44),Z3472,Z3472⟩⟩,⟨⟨Z440,(R Z4875 u107 107),Z440,Z440⟩,⟨(R u126 Z1530 126),(R (R Z5670 u100 100) u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2660,Z7037,Z2660,Z2660⟩,Z3708⟩,⟨⟨Z663,(R (R (R Z5058 u20 20) u84 84) u91 91),Z663,Z663⟩,⟨Z1726,Z6350,Z1726,Z1726⟩,⟨(R u57 Z2942 57),(R Z7238 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3907⟩,⟨⟨Z917,(R (R Z5166 u20 20) u84 84),Z917,Z917⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z6741 u68 68),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u111 Z3245 111),(R Z7418 u80 80),(R u111 Z3245 111),(R u111 Z3245 111)⟩,(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4215 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),(R Z5220 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2095 57),(R Z6766 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3326,(R Z7469 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z319 71),Z4647,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5497 u91 91),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u57 Z2521 57),(R Z6877 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3546,Z7713,Z3546,Z3546⟩⟩,⟨⟨Z512,Z4931,Z512,Z512⟩,⟨Z1583,(R Z5789 u107 107),Z1583,Z1583⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z7085 u28 28),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3776⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1819,(R Z6519 u44 44),Z1819,Z1819⟩,⟨Z3018,(R Z7274 u44 44),Z3018,Z3018⟩,Z4020⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4332 u91 91) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1104,(R Z5272 u106 106),Z1104,Z1104⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R Z6791 u68 68) u80 80),(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,⟨Z3382,(R Z7526 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z336 7),Z4750,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1365 u28 28),(R Z5546 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2582 u58 58),Z6926,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3594,(R Z7761 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z575,Z4972,Z575,Z575⟩,⟨Z1633,(R (R Z5990 u28 28) u68 68),Z1633,Z1633⟩,⟨(R u56 Z2830 56),Z7145,(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3835⟩,⟨⟨Z783,(R (R Z5119 u20 20) u84 84),Z783,Z783⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6682,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7326,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4076 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4419,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5421 u91 91) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u126 Z2377 126),(R (R Z6819 u28 28) u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3443,(R (R Z7593 u28 28) u44 44),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z398 1),Z4779,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1475,(R Z5617 u107 107),Z1475,Z1475⟩,⟨Z2634,Z6987,Z2634,Z2634⟩,⟨Z3642,(R Z7814 u44 44),Z3642,Z3642⟩⟩,⟨⟨Z632,(R Z5015 u106 106),Z632,Z632⟩,⟨(R u1 Z1675 1),Z6162,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u56 Z2890 56),(R (R Z7198 u44 44) u80 80),(R u56 Z2890 56),(R u56 Z2890 56)⟩,Z3876⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z6725 u68 68),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z7373 u44 44),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩,(R (R (R Z4131 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨Z247,(R Z4570 u106 106),Z247,Z247⟩,⟨(R u71 Z1175 71),(R (R Z5465 u91 91) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u111 (R Z2453 u107 107) 111),(R (R (R Z6844 u28 28) u44 44) u68 68),(R u111 (R Z2453 u107 107) 111),(R u111 (R Z2453 u107 107) 111)⟩,⟨Z3491,(R Z7639 u44 44),Z3491,Z3491⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4907 u20 20) u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u126 Z1542 126),(R Z5685 u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2664,Z7048,Z2664,Z2664⟩,Z3716⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5063 u20 20) u84 84) u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u102 Z1757 102),Z6382,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u57 Z2946 57),(R Z7244 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z3939 u107 107)⟩,⟨⟨Z943,(R (R Z5172 u20 20) u84 84),Z943,Z943⟩,⟨(R u71 Z2019 71),(R Z6746 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3255,(R Z7437 u80 80),Z3255,Z3255⟩,(R (R Z4166 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4172 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5181 u20 20) u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u56 Z2036 56),(R Z6751 u68 68),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3293 126),(R (R Z7446 u28 28) u80 80),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4591 u107 107),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1203 u20 20),(R (R Z5473 u91 91) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z6852 u44 44) u68 68),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3505,(R Z7669 u44 44),Z3505,Z3505⟩⟩,⟨⟨Z467,(R (R Z4913 u20 20) u84 84),Z467,Z467⟩,⟨Z1555,(R (R Z5753 u106 106) u107 107),Z1555,Z1555⟩,⟨Z2669,(R Z7058 u28 28),Z2669,Z2669⟩,Z3735⟩,⟨⟨Z695,(R (R Z5068 u20 20) u84 84),Z695,Z695⟩,⟨Z1770,Z6406,Z1770,Z1770⟩,⟨(R u121 Z2952 121),(R (R Z7253 u28 28) u44 44),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z3978 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4226,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1080,Z5239,Z1080,Z1080⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6774 u68 68),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3341,(R (R Z7484 u44 44) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z325 71),Z4687,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),(R Z5512 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2542 121),Z6894,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3564,(R Z7734 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4956 u91 91) u106 106),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1600 u91 91),Z5817,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u117 Z2761 117),(R Z7097 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3784⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1828,(R Z6563 u28 28),Z1828,Z1828⟩,⟨(R u57 Z3029 57),(R Z7288 u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4050 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4347 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1113,(R Z5280 u107 107),Z1113,Z1113⟩,⟨Z2295,(R Z6804 u68 68),Z2295,Z2295⟩,⟨Z3390,(R Z7548 u44 44),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4756 u20 20) u84 84) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5558 u107 107),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2602,(R Z6944 u80 80),Z2602,Z2602⟩,⟨Z3613,Z7777,Z3613,Z3613⟩⟩,⟨⟨(R (R Z594 u68 68) u80 80),Z4983,(R (R Z594 u68 68) u80 80),(R (R Z594 u68 68) u80 80)⟩,⟨Z1643,(R Z6011 u68 68),Z1643,Z1643⟩,⟨(R u117 Z2864 117),Z7156,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3859⟩,⟨⟨(R u1 Z823 1),(R (R Z5126 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1951 102),(R Z6713 u68 68),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z3114,Z7336,Z3114,Z3114⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4439,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1148 7),(R (R Z5433 u91 91) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z6831 u68 68),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3454,Z7605,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z421 65),(R Z4812 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1487,Z5642,Z1487,Z1487⟩,⟨Z2645,(R Z7012 u44 44),Z2645,Z2645⟩,⟨Z3661,(R Z7829 u44 44),Z3661,Z3661⟩⟩,⟨⟨Z647,(R Z5024 u107 107),Z647,Z647⟩,⟨(R u65 Z1698 65),Z6266,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u56 Z2900 56) u64 64),Z7213,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,Z3881⟩,⟨⟨Z897,(R (R (R Z5157 u20 20) u84 84) u107 107),Z897,Z897⟩,⟨(R u7 Z1984 7),(R (R Z6733 u68 68) u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3206 126),Z7386,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z4139 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4187 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1046 u53 53),(R Z5208 u91 91),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z2052 u38 38),(R Z6756 u68 68),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3306 126),(R Z7454 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4602 u107 107),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5479 u91 91) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u111 Z2486 111),(R Z6861 u68 68),(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3522,(R Z7692 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4919 u20 20) u84 84),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1566,(R Z5763 u106 106),Z1566,Z1566⟩,⟨(R u56 Z2677 56),Z7066,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3756⟩,⟨⟨(R Z702 u80 80),(R (R (R Z5089 u20 20) u84 84) u91 91),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1788,Z6430,Z1788,Z1788⟩,⟨(R u121 Z2957 121),Z7265,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z3999⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4248,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1092,(R Z5250 u100 100),Z1092,Z1092⟩,⟨Z2204,(R (R Z6782 u68 68) u80 80),Z2204,Z2204⟩,⟨Z3355,(R Z7508 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z329 71),Z4704,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5522 u100 100) u106 106),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6910,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3570,(R Z7741 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4960 u91 91),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1604 u91 91),Z5846,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7113,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3826⟩,⟨⟨Z761,(R (R Z5109 u20 20) u84 84),Z761,Z761⟩,⟨Z1837,(R Z6614 u44 44),Z1837,Z1837⟩,⟨(R u57 Z3033 57),(R Z7305 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4375 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1125 u118 118),Z5290,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2320 u46 46),(R Z6809 u68 68),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3425,Z7583,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4761 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1464,Z5576,Z1464,Z1464⟩,⟨(R Z2611 u118 118),Z6964,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3617,(R Z7792 u44 44),Z3617,Z3617⟩⟩,⟨⟨Z609,(R (R Z4993 u100 100) u107 107),Z609,Z609⟩,⟨(R Z1656 u80 80),Z6094,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2876 u120 120),Z7180,(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z3863⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5131 u20 20) u84 84) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1957 102),(R Z6717 u68 68),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3119,Z7347,Z3119,Z3119⟩,Z4099⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4467,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5441 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u111 Z2441 111),(R (R Z6835 u44 44) u68 68),(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3469,Z7613,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z428 65),(R Z4863 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1497 u125 125),(R (R Z5665 u100 100) u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2651,(R Z7023 u44 44),Z2651,Z2651⟩,⟨Z3690,(R Z7851 u44 44),Z3690,Z3690⟩⟩,⟨⟨Z653,Z5037,Z653,Z653⟩,⟨(R u65 Z1704 65),(R (R Z6334 u44 44) u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2939 57),Z7222,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3886⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5163 u20 20) u84 84) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1996 7),(R (R Z6738 u28 28) u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7409 u80 80),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩,(R (R (R Z4149 u20 20) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4203,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1056 117),(R Z5214 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2083,(R (R Z6760 u44 44) u68 68),Z2083,Z2083⟩,⟨Z3319,(R (R Z7464 u44 44) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z316 7),(R Z4619 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5483 u91 91),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2506 u80 80),(R Z6869 u68 68),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3531,Z7703,Z3531,Z3531⟩⟩,⟨⟨Z499,(R Z4925 u100 100),Z499,Z499⟩,⟨Z1579,(R Z5778 u106 106),Z1579,Z1579⟩,⟨Z2694,(R Z7077 u80 80),Z2694,Z2694⟩,Z3762⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6495 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7270,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4012 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4319 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1101 u30 30),(R (R Z5268 u106 106) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2213 u44 44),(R (R Z6787 u68 68) u80 80),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3375,(R Z7518 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z333 71),Z4743,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1361,(R Z5543 u106 106),Z1361,Z1361⟩,⟨Z2576,Z6920,Z2576,Z2576⟩,⟨Z3589,(R (R Z7750 u28 28) u44 44),Z3589,Z3589⟩⟩,⟨⟨Z551,Z4966,Z551,Z551⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5963 u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7132 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3830⟩,⟨⟨Z777,(R (R (R Z5115 u20 20) u84 84) u100 100),Z777,Z777⟩,⟨(R (R Z1894 u38 38) u53 53),Z6646,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z3055 121),Z7320,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4067⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4391,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,Z5312,Z1129,Z1129⟩,⟨(R u111 Z2334 111),(R Z6813 u68 68),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3433,(R Z7590 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4767 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1472 u30 30),(R Z5592 u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2629,Z6976,Z2629,Z2629⟩,⟨Z3632,(R Z7808 u44 44),Z3632,Z3632⟩⟩,⟨⟨Z628,(R Z5000 u100 100),Z628,Z628⟩,⟨(R u1 Z1666 1),Z6138,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2884 56),(R (R Z7192 u28 28) u80 80),(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z3873⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5137 u20 20) u84 84) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1965 102),(R (R Z6721 u28 28) u68 68),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7357 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4556 u106 106) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5448 u91 91) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u111 (R Z2450 u107 107) 111),(R (R Z6841 u28 28) u68 68),(R u111 (R Z2450 u107 107) 111),(R u111 (R Z2450 u107 107) 111)⟩,⟨Z3475,Z7625,Z3475,Z3475⟩⟩,⟨⟨(R u26 Z450 26),Z4877,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u126 Z1535 126),(R (R Z5674 u100 100) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2661,Z7041,Z2661,Z2661⟩,Z3710⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5059 u20 20) u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1734 u38 38),Z6358,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2943 57),Z7240,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z3915 u91 91)⟩,⟨⟨Z928,(R (R Z5167 u20 20) u84 84),Z928,Z928⟩,⟨(R u71 Z2013 71),(R Z6742 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3246,(R (R Z7419 u44 44) u80 80),Z3246,Z3246⟩,(R (R Z4159 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4216 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1070,(R Z5225 u106 106),Z1070,Z1070⟩,⟨(R u57 Z2100 57),(R (R Z6769 u28 28) u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3327,(R (R Z7470 u44 44) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z320 71),Z4666,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5498 u91 91),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u57 Z2522 57),(R (R Z6879 u44 44) u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3547,(R Z7714 u44 44),Z3547,Z3547⟩⟩,⟨⟨Z514,Z4932,Z514,Z514⟩,⟨Z1588,(R Z5790 u107 107),Z1588,Z1588⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7088,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3778⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1821,Z6526,Z1821,Z1821⟩,⟨(R u57 Z3019 57),Z7276,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4022⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4335 u91 91) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,(R Z5275 u106 106),Z1105,Z1105⟩,⟨(R (R Z2291 u106 106) u107 107),(R Z6794 u68 68),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3384,Z7534,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4751 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1439,(R Z5549 u106 106),Z1439,Z1439⟩,⟨(R Z2584 u58 58),Z6930,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3595,(R (R Z7764 u28 28) u44 44),Z3595,Z3595⟩⟩,⟨⟨Z576,Z4973,Z576,Z576⟩,⟨Z1634,(R Z5998 u68 68),Z1634,Z1634⟩,⟨(R u56 Z2832 56),Z7147,(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3837⟩,⟨⟨Z784,(R (R Z5120 u20 20) u84 84),Z784,Z784⟩,⟨(R u102 Z1902 102),Z6686,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7327,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4082 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4423 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5422 u91 91) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6821 u68 68),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3445,(R Z7595 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4803 u91 91) u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1476,(R Z5619 u107 107),Z1476,Z1476⟩,⟨Z2635,(R Z6988 u44 44),Z2635,Z2635⟩,⟨Z3645,(R Z7819 u44 44),Z3645,Z3645⟩⟩,⟨⟨Z635,(R Z5016 u106 106),Z635,Z635⟩,⟨(R u65 Z1689 65),Z6202,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2891 56),(R Z7200 u80 80),(R u56 Z2891 56),(R u56 Z2891 56)⟩,Z3877⟩,⟨⟨Z864,(R (R (R Z5151 u20 20) u84 84) u106 106),Z864,Z864⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z6726 u68 68),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u126 Z3200 126),Z7377,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R (R Z4132 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨Z268,(R Z4582 u106 106),Z268,Z268⟩,⟨Z1182,(R (R Z5467 u91 91) u106 106),Z1182,Z1182⟩,⟨Z2454,(R (R Z6846 u28 28) u68 68),Z2454,Z2454⟩,⟨Z3495,(R Z7650 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z458,(R (R Z4908 u20 20) u84 84),Z458,Z458⟩,⟨(R u126 Z1546 126),(R Z5687 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2665,(R Z7049 u44 44),Z2665,Z2665⟩,Z3718⟩,⟨⟨Z683,(R (R (R Z5064 u20 20) u84 84) u107 107),Z683,Z683⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6386 u44 44),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u57 Z2947 57),(R Z7248 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3967⟩,⟨⟨Z956,(R (R Z5173 u20 20) u84 84),Z956,Z956⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z6747 u68 68),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u111 Z3256 111),(R Z7439 u80 80),(R u111 Z3256 111),(R u111 Z3256 111)⟩,(R (R Z4167 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27429 ok27429)
