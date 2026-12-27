import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s24868 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026926274868150283) (lf 90117) (lf 90117)) (node (lf 1035927981531652258) (lf 1026922976333217836) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5436465225) (lf 6272631652368769122316) (lf 5436465225) (lf 5436465225)) (lf 141303889002688)) (node (node (lf 918820095354028164) (lf 13690830892) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12550856883) (lf 123151745466420) (lf 12550856883) (lf 12550856883)) (node (lf 1826911) (lf 8191291202118238208026) (lf 1826911) (lf 1826911)) (lf 3473717)) (node (node (lf 10604437650) (lf 1032278) (lf 10604437650) (lf 10604437650)) (node (lf 96114251522628260181950494) (lf 136347495612488) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1062975421309026468) (lf 1071984265803972646) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3408241)) (node (node (lf 14966579351) (lf 8412724189696705167388) (lf 14966579351) (lf 14966579351)) (node (lf 1884354) (lf 101165404733448) (lf 1884354) (lf 1884354)) (lf 1007667) (lf 981870486713761803))) (node (node (node (lf 1597587) (lf 112158642372619) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 981896874993221676) (lf 24741897609229) (lf 24741897609229)) (node (lf 123159329734800) (lf 7674521155976508391444) (lf 123159329734800) (lf 123159329734800)) (lf 3260685)) (node (node (lf 1695919) (lf 15435874356) (lf 1695919) (lf 1695919)) (node (lf 105015777091751) (lf 8264979114614571089974) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690051153) (lf 7674755349754201849888) (lf 53332690051153) (lf 53332690051153)) (lf 3440961)) (node (node (lf 120409073868947) (lf 85765396955164) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926223028272) (lf 1026940568519524438) (lf 175926223028272) (lf 175926223028272)) (node (lf 16577781927) (lf 127556101013566) (lf 16577781927) (lf 16577781927)) (lf 3219847)) (node (node (lf 123705863938193) (lf 119852807651368) (lf 123705863938193) (lf 123705863938193)) (node (lf 14698520779) (lf 127554354970632) (lf 14698520779) (lf 14698520779)) (lf 8523817079) (lf 123151745089547))) (node (node (node (lf 13221798021) (lf 125352782102539) (lf 13221798021) (lf 13221798021)) (node (lf 7449468971) (lf 123153758814252) (lf 7449468971) (lf 7449468971)) (node (lf 14497120404) (lf 6125012669280108625942) (lf 14497120404) (lf 14497120404)) (lf 3162395)) (node (node (lf 11879587985) (lf 125356808634426) (lf 11879587985) (lf 11879587985)) (node (lf 16644571321) (lf 8412724203990356328502) (lf 16644571321) (lf 16644571321)) (node (lf 141302345441441) (lf 7010555471708161441828) (lf 141302345441441) (lf 141302345441441)) (lf 3539277)) (node (node (lf 88521223397525) (lf 1035913683047645212) (lf 88521223397525) (lf 88521223397525)) (node (lf 7121298999747529801888) (lf 1026940570264436826) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 130857723248810) (lf 1044957172092092478) (lf 130857723248810) (lf 130857723248810)) (lf 327687)) (node (node (lf 11476983971) (lf 981896874993221672) (lf 11476983971) (lf 11476983971)) (node (lf 130306155323595) (lf 999906875724562440) (lf 130306155323595) (lf 130306155323595)) (lf 1693419988264583256) (lf 136347495268363))) (node (node (node (lf 1269899) (lf 12482723880) (lf 1269899) (lf 1269899)) (node (lf 35737416605737) (lf 918839882200645684) (lf 35737416605737) (lf 35737416605737)) (node (lf 104576584825608357357895706) (lf 6272631660065350516762) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3408169)) (node (node (lf 12013723795) (lf 15033172040) (lf 12013723795) (lf 12013723795)) (node (lf 846779546229620890) (lf 1026922978078392378) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15504007331) (lf 828759099599880230) (lf 15504007331) (lf 15504007331)) (lf 3440993)) (node (node (lf 4228128799) (lf 8043618171436002656284) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 936836691275677728) (lf 15235375299) (lf 15235375299)) (lf 8523735119) (lf 14630469639)) (node (node (lf 125355399856260) (lf 123151745187884) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449747535) (lf 7010429357724455305228) (lf 7449747535) (lf 7449747535)) (lf 1007725) (lf 981884780365135883)))) (node (node (node (node (lf 155659) (lf 5771952139) (lf 155659) (lf 155659)) (node (lf 26940786647049) (lf 105558888153132) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436448785) (lf 6494019602851450667020) (lf 5436448785) (lf 5436448785)) (lf 3482023)) (node (node (lf 647199) (lf 15435874348) (lf 647199) (lf 647199)) (node (lf 12550824083) (lf 1035947767908483124) (lf 12550824083) (lf 12550824083)) (node (lf 69825498701903) (lf 6493992592248802672672) (lf 69825498701903) (lf 69825498701903)) (lf 3522871)) (node (node (lf 1269787) (lf 136354072559706) (lf 1269787) (lf 1269787)) (node (lf 106115691372719) (lf 1008918473160179788) (lf 106115691372719) (lf 106115691372719)) (node (lf 1612353545167495206) (lf 999900283755282474) (lf 1612353545167495206) (lf 1612353545167495206)) (lf 3539313)) (node (node (lf 35736342749213) (lf 3490021416) (lf 35736342749213) (lf 35736342749213)) (node (lf 44535120437257) (lf 738678302235164680) (lf 44535120437257) (lf 44535120437257)) (lf 111830139851395718072385586) (lf 1116978477548142603))) (node (node (node (lf 872488965) (lf 8456421387) (lf 872488965) (lf 872488965)) (node (lf 11068532859376786292772) (lf 112158642372652) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1728707) (lf 6493992585651732906004) (lf 1728707) (lf 1728707)) (lf 3244303)) (node (node (lf 2214731789) (lf 12214403126) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841255) (lf 100061330079798) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332555735073) (lf 1044957170078826528) (lf 53332555735073) (lf 53332555735073)) (lf 3547567)) (node (node (lf 8043618172539877081226) (lf 1008892084880736284) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691421873) (lf 1026943867054456918) (lf 106115691421873) (lf 106115691421873)) (node (lf 136355080093924) (lf 972885284000301124) (lf 136355080093924) (lf 136355080093924)) (lf 3441021)) (node (node (lf 1008894837821505680) (lf 981884780365135912) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1679437) (lf 972868784883023880) (lf 1679437) (lf 1679437)) (lf 8523800679) (lf 3490021387))) (node (node (node (lf 319495) (lf 10469408796) (lf 319495) (lf 319495)) (node (lf 11879702699) (lf 126452293746732) (lf 11879702699) (lf 11879702699)) (node (lf 53332287348809) (lf 1044919786011836438) (lf 53332287348809) (lf 53332287348809)) (lf 3490077)) (node (node (lf 1204243) (lf 12885491776) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909018) (lf 8265006138411358617658) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1153045214564843680) (lf 1044931881579446308) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3342673)) (node (node (lf 103914386186389) (lf 864776894657495068) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602264933327044768) (lf 1026943868799320160) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1941613) (lf 1044953873959813188) (lf 1941613) (lf 1941613)) (lf 425991)) (node (node (lf 15235113123) (lf 123151745466408) (lf 15235113123) (lf 15235113123)) (node (lf 130306155323589) (lf 127557308121096) (lf 130306155323589) (lf 130306155323589)) (lf 136905775325369) (lf 102258474123275))) (node (node (node (lf 42334217707533) (lf 704552) (lf 42334217707533) (lf 42334217707533)) (node (lf 91880723694654925561987088) (lf 105561572507700) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610245066907) (lf 828753601236353050) (lf 122610245066907) (lf 122610245066907)) (lf 3309867)) (node (node (lf 7748434236364146507923) (lf 1032264) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559197) (lf 8265123235300205346880) (lf 12953559197) (lf 12953559197)) (node (lf 13134604257418382426180) (lf 882806693175001126) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3391845)) (node (node (lf 6375596059) (lf 8412580074508629049372) (lf 6375596059) (lf 6375596059)) (node (lf 55530505150469) (lf 999913474338046032) (lf 55530505150469) (lf 55530505150469)) (lf 16040911023) (lf 15435874315)) (node (node (lf 88858040197222780681601030) (lf 837769590141796396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027448523) (lf 7969660049559096819724) (lf 14027448523) (lf 14027448523)) (lf 2105581) (lf 1026920777309929483)))) (node (node (node (node (lf 1138821) (lf 112155958018059) (lf 1138821) (lf 1138821)) (node (lf 10994466657705893576714) (lf 1116998268757737516) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 101553310987325458780586000) (lf 8191120057635816423436) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3211529)) (node (node (lf 1302673) (lf 12482723892) (lf 1302673) (lf 1302673)) (node (lf 1387172460461703188) (lf 1117015860944044084) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123710025195679) (lf 828753601639006240) (lf 123710025195679) (lf 123710025195679)) (lf 3473723)) (node (node (lf 85232590831888008332066826) (lf 136354475212896) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7084410014100092207262) (lf 8486484170782192386124) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 131407277777063) (lf 972878686393663536) (lf 131407277777063) (lf 131407277777063)) (lf 3375481)) (node (node (lf 10625612834976808796176) (lf 5771722792) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1663051) (lf 999887084514967560) (lf 1663051) (lf 1663051)) (lf 1859795) (lf 9328558120))) (node (node (node (lf 1409392645) (lf 1117012562409111559) (lf 1409392645) (lf 1409392645)) (node (lf 11068532859376786243596) (lf 8456421420) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14564352197) (lf 7453250299084138692628) (lf 14564352197) (lf 14564352197)) (lf 3195157)) (node (node (lf 3288473609) (lf 125356540198966) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925142) (lf 8265060179407863906358) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12986944727638820388896) (lf 7010510435711887654948) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3195211)) (node (node (lf 51129505521691) (lf 819740897712635932) (lf 51129505521691) (lf 51129505521691)) (node (lf 141300197744817) (lf 125352782102614) (lf 141300197744817) (lf 141300197744817)) (node (lf 16644907236) (lf 999910180299456586) (lf 16644907236) (lf 16644907236)) (lf 3359103)) (node (node (lf 2617548835) (lf 105558888153128) (lf 2617548835) (lf 2617548835)) (node (lf 51132727140421) (lf 127555160375304) (lf 51132727140421) (lf 51132727140421)) (lf 7986798647) (lf 102258474057739))) (node (node (node (lf 9740205152082650513412) (lf 119857237147676) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11745452199) (lf 981884780365135924) (lf 11745452199) (lf 11745452199)) (node (lf 1549291054346977352) (lf 936849887629803542) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3244321)) (node (node (lf 1812127763) (lf 123158187999296) (lf 1812127763) (lf 1812127763)) (node (lf 103916399583387) (lf 1026922976333447226) (lf 103916399583387) (lf 103916399583387)) (node (lf 6778806339) (lf 7674728330355460833316) (lf 6778806339) (lf 6778806339)) (lf 3342681)) (node (node (lf 720662262378037388) (lf 1008892084880834588) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1614019) (lf 1117018060370149476) (lf 1614019) (lf 1614019)) (node (lf 7315693645) (lf 1044953874765119568) (lf 7315693645) (lf 7315693645)) (lf 12482723851)) (node (node (lf 29140078370853) (lf 119855223881768) (lf 29140078370853) (lf 29140078370853)) (node (lf 1062963875027697860) (lf 5534689831825006821388) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1153058410315186392) (lf 112155286732811))) (node (node (node (lf 81000834017446539126980612) (lf 15435874344) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105564995960976) (lf 126450682888244) (lf 105564995960976) (lf 105564995960976)) (node (lf 122060489179290) (lf 828755800259641370) (lf 122060489179290) (lf 122060489179290)) (lf 3457325)) (node (node (lf 1243008891726479364) (lf 125358016593996) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 69823350956087) (lf 112155958018120) (lf 69823350956087) (lf 69823350956087)) (node (lf 13134604257418382180388) (lf 999900283486847014) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3539301)) (node (node (lf 10805829787) (lf 8265060165114212745244) (lf 10805829787) (lf 10805829787)) (node (lf 15369543875) (lf 738671705165299720) (lf 15369543875) (lf 15369543875)) (lf 202317522370640) (lf 16644137080)) (node (node (lf 88859811120685952352403462) (lf 1026920777309929516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695947) (lf 6272568601973985820684) (lf 1695947) (lf 1695947)) (lf 69826438225983) (lf 981886982677020730)))) (node (node (node (node (lf 1204363) (lf 1008918476045942860) (lf 1204363) (lf 1204363)) (node (lf 12550758563) (lf 119852807815212) (lf 12550758563) (lf 12550758563)) (node (lf 1008921229322190992) (lf 909828289194442764) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3326217)) (node (node (lf 1433739) (lf 704564) (lf 1433739) (lf 1433739)) (node (lf 34638307581975) (lf 125352782102580) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008928926708908190) (lf 909828290536620064) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3309887)) (node (node (lf 102814874558611) (lf 15301853284) (lf 102814874558611) (lf 102814874558611)) (node (lf 864796144030826654) (lf 9150593979034708475980) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16040911075) (lf 8191327243009885143088) (lf 16040911075) (lf 16040911075)) (lf 3473785)) (node (node (lf 10625756967207516209168) (lf 136347495268392) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 12175202411205714526218) (lf 882795691481792520) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 991349) (lf 9328721960))) (node (node (node (lf 11074117765) (lf 1026943867054456843) (lf 11074117765) (lf 11074117765)) (node (lf 4228259887) (lf 119855223881772) (lf 4228259887) (lf 4228259887)) (node (lf 14497235140) (lf 7674755343157132083220) (lf 14497235140) (lf 14497235140)) (lf 3227927)) (node (node (lf 5436219409) (lf 112162668904506) (lf 5436219409) (lf 5436219409)) (node (lf 136902151184567) (lf 100064014549046) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025113761) (lf 7010528450110397169700) (lf 123710025113761) (lf 123710025113761)) (lf 3391821)) (node (node (lf 51129505521685) (lf 918820090991181852) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115288670369) (lf 8486511200076538052698) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040878251) (lf 999917876880851032) (lf 16040878251) (lf 16040878251)) (lf 3473791)) (node (node (lf 11208532131) (lf 1116998268757737512) (lf 11208532131) (lf 11208532131)) (node (lf 100344827939109294114947084) (lf 118759604551688) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 136356019617974) (lf 5771722763))) (node (node (node (lf 221195) (lf 10470015004) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 102260353220660) (lf 16040452263) (lf 16040452263)) (node (lf 52233044189211) (lf 1044957169407737878) (lf 52233044189211) (lf 52233044189211)) (lf 3211559)) (node (node (lf 10403094675) (lf 12885934144) (lf 10403094675) (lf 10403094675)) (node (lf 102816351084699) (lf 981886981804605498) (lf 102816351084699) (lf 102816351084699)) (node (lf 15369789635) (lf 8191327236412815376420) (lf 15369789635) (lf 15369789635)) (lf 3490139)) (node (node (lf 846764701413179532) (lf 7527091322972686172188) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1663171) (lf 936831193717538838) (lf 1663171) (lf 1663171)) (lf 1941709) (lf 589835)) (node (node (lf 11074289796) (lf 125352782102568) (lf 11074289796) (lf 11074289796)) (node (lf 1062963875027648652) (lf 6124985642184786214924) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1153058409375531192) (lf 125353654517812))) (node (node (node (lf 702640716170477700) (lf 12214255660) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3691421747) (lf 1026932871938015284) (lf 3691421747) (lf 3691421747)) (node (lf 6241869853) (lf 882806692369694746) (lf 6241869853) (lf 6241869853)) (lf 3309873)) (node (node (lf 10256632915856606773254) (lf 15033172054) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823216705591) (lf 119852807929928) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108474179749) (lf 7969876236634862157862) (lf 128108474179749) (lf 128108474179749)) (lf 3285391)) (node (node (lf 10671579287) (lf 1026906483659030556) (lf 10671579287) (lf 10671579287)) (node (lf 15369543813) (lf 693636807732150280) (lf 15369543813) (lf 15369543813)) (lf 1007735) (lf 837755296490422283)) (node (node (lf 100067236438178) (lf 918836583665713196) (lf 100067236438178) (lf 100067236438178)) (node (lf 1958095) (lf 6272586616372495335436) (lf 1958095) (lf 1958095)) (lf 14093884496544365527102) (lf 918839882200645643))))) (node (node (node (node (node (lf 155653) (lf 1116998268757737483) (lf 155653) (lf 155653)) (node (lf 26940786663461) (lf 1035930175722176556) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750395977) (lf 8191093036038052151308) (lf 53331750395977) (lf 53331750395977)) (lf 3195139)) (node (node (lf 139275) (lf 704556) (lf 139275) (lf 139275)) (node (lf 12282388643) (lf 8456421428) (lf 12282388643) (lf 12282388643)) (node (lf 53332690034775) (lf 1044949473094664218) (lf 53332690034775) (lf 53332690034775)) (lf 3522869)) (node (node (lf 12215050386) (lf 123159932829786) (lf 12215050386) (lf 12215050386)) (node (lf 106115691405495) (lf 8456421448) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892455) (lf 1044931881982099498) (lf 1892455) (lf 1892455)) (lf 3441009)) (node (node (lf 14966841503) (lf 9150593952646429409308) (lf 14966841503) (lf 14966841503)) (node (lf 1884366) (lf 855768595756695560) (lf 1884366) (lf 1884366)) (lf 811091) (lf 1008892084880637963))) (node (node (node (lf 1597603) (lf 123151745466379) (lf 1597603) (lf 1597603)) (node (lf 59926403964965) (lf 1008918473160097836) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 6125012668180596998164) (lf 1728595) (lf 1728595)) (lf 3326221)) (node (node (lf 927837191354318986) (lf 16643981364) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 105015777091735) (lf 7527136373262611120182) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690018385) (lf 8191291205416773091360) (lf 53332690018385) (lf 53332690018385)) (lf 3473729)) (node (node (lf 6862900449933387776138) (lf 864776894657396764) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926223028256) (lf 1035947767908483158) (lf 175926223028256) (lf 175926223028256)) (node (lf 9076870068535266394278) (lf 1071961177267748926) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375485)) (node (node (lf 123708011454621) (lf 123151745187880) (lf 123708011454621) (lf 123708011454621)) (node (lf 14698537163) (lf 101166210138120) (lf 14698537163) (lf 14698537163)) (lf 8121147495) (lf 125351036780555))) (node (node (node (lf 882795696851353733) (lf 136347898544139) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 4228243495) (lf 1035953265466703916) (lf 4228243495) (lf 4228243495)) (node (lf 52232775720983) (lf 6272586621870053474326) (lf 52232775720983) (lf 52232775720983)) (lf 3195163)) (node (node (lf 14027071633) (lf 126456320278586) (lf 14027071633) (lf 14027071633)) (node (lf 1531963) (lf 1008906380545622070) (lf 1531963) (lf 1531963)) (node (lf 1153045214564909264) (lf 7674638258362913259556) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3178833)) (node (node (lf 88521223397517) (lf 85770363043868) (lf 88521223397517) (lf 88521223397517)) (node (lf 9445602264933595545776) (lf 1035947769519194202) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130857723052202) (lf 1044946177378304068) (lf 130857723052202) (lf 130857723052202)) (lf 327691)) (node (node (lf 12013854883) (lf 1008918473160097832) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082829) (lf 127556502716424) (lf 114912724082829) (lf 114912724082829)) (lf 206716307144792) (lf 8456077323))) (node (node (node (lf 1400971) (lf 12885426216) (lf 1400971) (lf 1400971)) (node (lf 3288703017) (lf 105558888153140) (lf 3288703017) (lf 3288703017)) (node (lf 104576584816600607743361050) (lf 6493992588950267789338) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3457321)) (node (node (lf 14161207443) (lf 15301640264) (lf 14161207443) (lf 14161207443)) (node (lf 855786745484361882) (lf 918839882200711232) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1859779) (lf 7969786164642314584102) (lf 1859779) (lf 1859779)) (lf 3490145)) (node (node (lf 6375612447) (lf 8412553052910864777244) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 127554355683364) (lf 1613893) (lf 1613893)) (lf 8523735087) (lf 14630469643)) (node (node (lf 15302172804) (lf 125351036878892) (lf 15302172804) (lf 15302172804)) (node (lf 6375989323) (lf 7231790286609372577804) (lf 6375989323) (lf 6375989323)) (lf 958557) (lf 981884783653765174)))) (node (node (node (node (lf 286731) (lf 119852807815179) (lf 286731) (lf 286731)) (node (lf 1333091880732508196) (lf 981890277923356716) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6510223433) (lf 828755799320117260) (lf 6510223433) (lf 6510223433)) (lf 3547567)) (node (node (lf 647215) (lf 16643981356) (lf 647215) (lf 647215)) (node (lf 837769598262853778) (lf 1117012562409111604) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 69825364451415) (lf 8191093047033168429088) (lf 69825364451415) (lf 69825364451415)) (lf 3359035)) (node (node (lf 50031738724379) (lf 14630764634) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691372703) (lf 112158642454604) (lf 106115691372703) (lf 106115691372703)) (node (lf 15638257891) (lf 855785096081817648) (lf 15638257891) (lf 15638257891)) (lf 3359091)) (node (node (lf 35736342732817) (lf 100059182366760) (lf 35736342732817) (lf 35736342732817)) (node (lf 48933166948361) (lf 747685501624123400) (lf 48933166948361) (lf 48933166948361)) (lf 2023651) (lf 85770362912779))) (node (node (node (lf 1409359877) (lf 1008926169741606923) (lf 1409359877) (lf 1409359877)) (node (lf 90673421184014633310388236) (lf 119852807929900) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1728659) (lf 6494001592850987663380) (lf 1728659) (lf 1728659)) (lf 3260687)) (node (node (lf 3288473613) (lf 12214517814) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841239) (lf 1026920777310076982) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287299617) (lf 1071984265401319456) (lf 53332287299617) (lf 53332287299617)) (lf 3195205)) (node (node (lf 1286173) (lf 1026906483658653724) (lf 1286173) (lf 1286173)) (node (lf 106115691389105) (lf 1035951066443415638) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638249700) (lf 999906881764573252) (lf 15638249700) (lf 15638249700)) (lf 3473789)) (node (node (lf 1008911880453079196) (lf 100064014286888) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 44535388921925) (lf 127554489204744) (lf 44535388921925) (lf 44535388921925)) (lf 8523800663) (lf 9328558124))) (node (node (node (lf 9740061023700435124228) (lf 102265050841116) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879702695) (lf 136347898544172) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769431) (lf 6272631657866327261206) (lf 66526963769431) (lf 66526963769431)) (lf 3522845)) (node (node (lf 1543675923) (lf 112163071557696) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957843482) (lf 102260353335354) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1153045214162190496) (lf 936849888569327652) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3359063)) (node (node (lf 103914386186381) (lf 85766739230748) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445602263833815416992) (lf 1035951068054077536) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 893029) (lf 1044957172494745668) (lf 893029) (lf 893029)) (lf 425995)) (node (node (lf 8338730055520019054755) (lf 1008926169741606952) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724033677) (lf 127557845057544) (lf 114912724033677) (lf 114912724033677)) (lf 141303956185273) (lf 102263909990452))) (node (node (node (lf 42334217805837) (lf 14630469672) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995960976) (lf 112155286896692) (lf 105564995960976) (lf 105564995960976)) (node (lf 122610245001371) (lf 7969741122048971030554) (lf 122610245001371) (lf 122610245001371)) (lf 3375405)) (node (node (lf 1220629) (lf 13690912844) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 9150566950839874437184) (lf 1564735) (lf 1564735)) (node (lf 13134604257418382426148) (lf 909828290939273254) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3424613)) (node (node (lf 4228112407) (lf 918820090991411228) (lf 4228112407) (lf 4228112407)) (node (lf 11953832472922519257092) (lf 666609712007053320) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 131407076245678) (lf 15436177510)) (node (node (lf 88859811084653856798556166) (lf 918834384642424876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712335) (lf 8191020978444014092300) (lf 1712335) (lf 1712335)) (lf 2105533) (lf 1116992771199516683)))) (node (node (node (node (lf 1204357) (lf 981896874993221643) (lf 1204357) (lf 1204357)) (node (lf 10994520702000933650442) (lf 105561572507692) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 123709085573325) (lf 1044928581433901068) (lf 123709085573325) (lf 123709085573325)) (lf 3227913)) (node (node (lf 1433745) (lf 12885426228) (lf 1433745) (lf 1433745)) (node (lf 11363716796102272647188) (lf 123153758814260) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123160269373646) (lf 7674593220167616217120) (lf 123160269373646) (lf 123160269373646)) (lf 3506491)) (node (node (lf 87421711769747) (lf 15033417824) (lf 87421711769747) (lf 87421711769747)) (node (lf 864796144299327662) (lf 9150566957436944203852) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 16577798375) (lf 127555698294832) (lf 16577798375) (lf 16577798375)) (lf 3408249)) (node (node (lf 10625756950164884652048) (lf 119852807585832) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 50033081294923) (lf 792723697592205320) (lf 50033081294923) (lf 50033081294923)) (lf 1859763) (lf 100059182333963))) (node (node (node (lf 2483134469) (lf 1117012562409111563) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 1008926169741606956) (lf 1433647) (lf 1433647)) (node (lf 14564352149) (lf 7674638249566820237332) (lf 14564352149) (lf 14564352149)) (lf 3227925)) (node (node (lf 5435957257) (lf 136351656640566) (lf 5435957257) (lf 5435957257)) (node (lf 9076626847213796245654) (lf 8412634131997808754742) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025179345) (lf 7969741127546529169444) (lf 123710025179345) (lf 123710025179345)) (lf 3244363)) (node (node (lf 15944730714125) (lf 837755296490553372) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557171377) (lf 126452293746774) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040960227) (lf 972891881070067792) (lf 16040960227) (lf 16040960227)) (lf 3383707)) (node (node (lf 2885984291) (lf 981890277923356712) (lf 2885984291) (lf 2885984291)) (node (lf 44535388872717) (lf 107764488110088) (lf 44535388872717) (lf 44535388872717)) (lf 16712130791) (lf 105557411594251))) (node (node (node (lf 9740205152083120300038) (lf 125354795368476) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12819226795) (lf 1035927976698888244) (lf 12819226795) (lf 12819226795)) (node (lf 16711950553) (lf 127555698081814) (lf 16711950553) (lf 16711950553)) (lf 3277089)) (node (node (lf 3422740499) (lf 125357211287616) (lf 3422740499) (lf 3422740499)) (node (lf 105015911276715) (lf 8412697184591615311930) (lf 105015911276715) (lf 105015911276715)) (node (lf 6778806307) (lf 8191237164420267802660) (lf 6778806307) (lf 6778806307)) (lf 3359067)) (node (node (lf 846764701413228692) (lf 1026906483658752028) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13624713411) (lf 666609718516678668) (lf 13624713411) (lf 13624713411)) (node (lf 7315693613) (lf 1044957173300052048) (lf 7315693613) (lf 7315693613)) (lf 12483387450)) (node (node (lf 55528357437477) (lf 1026943867054456872) (lf 55528357437477) (lf 55528357437477)) (node (lf 936861435992506508) (lf 5682263784414951669772) (lf 936861435992506508) (lf 936861435992506508)) (lf 1153058410315186360) (lf 5771788299))) (node (node (node (lf 86321394720901) (lf 16643981352) (lf 86321394720901) (lf 86321394720901)) (node (lf 105564995960976) (lf 8456306740) (lf 105564995960976) (lf 105564995960976)) (node (lf 120410617757850) (lf 7453250302382673575962) (lf 120410617757850) (lf 120410617757850)) (lf 3506477)) (node (node (lf 10537312403) (lf 136353133035596) (lf 10537312403) (lf 10537312403)) (node (lf 69823350956079) (lf 981896874993221704) (lf 69823350956079) (lf 69823350956079)) (node (lf 125909316706469) (lf 127555698212902) (lf 125909316706469) (lf 125909316706469)) (lf 3359079)) (node (node (lf 10805829783) (lf 8412634117704157593628) (lf 10805829783) (lf 10805829783)) (node (lf 15369609413) (lf 747678904554258440) (lf 15369609413) (lf 15369609413)) (lf 202317522370608) (lf 85764859985931)) (node (node (lf 100617059360931) (lf 1035927976698888236) (lf 100617059360931) (lf 100617059360931)) (node (lf 14966972619) (lf 7674521151578461880332) (lf 14966972619) (lf 14966972619)) (lf 14093884496544902529118) (lf 1026922976333217803)))) (node (node (node (node (lf 1335435) (lf 1026932871938015243) (lf 1335435) (lf 1335435)) (node (lf 837765199679471754) (lf 125351037042732) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912791199888) (lf 936849886958714892) (lf 114912791199888) (lf 114912791199888)) (lf 3178765)) (node (node (lf 1695883) (lf 14630469684) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578662) (lf 1117019159478976564) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123160269275294) (lf 936849888300892192) (lf 123160269275294) (lf 123160269275294)) (lf 3350935)) (node (node (lf 120407060603027) (lf 136354877866086) (lf 120407060603027) (lf 120407060603027)) (node (lf 860289795624386718) (lf 1008918475173527628) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504007335) (lf 1044957171152568368) (lf 15504007335) (lf 15504007335)) (lf 3506553)) (node (node (lf 106113677910173) (lf 8456077352) (lf 106113677910173) (lf 106113677910173)) (node (lf 12175256455500821782538) (lf 936838887815544840) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 958565) (lf 112155286634507))) (node (node (node (lf 13221601413) (lf 1117015860944044043) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 1026943867054456876) (lf 7449485359) (lf 7449485359)) (node (lf 14497235092) (lf 7969930269934786052116) (lf 14497235092) (lf 14497235092)) (lf 3277079)) (node (node (lf 10805715085) (lf 12482953274) (lf 10805715085) (lf 10805715085)) (node (lf 12886417590) (lf 8265123229802647207990) (lf 12886417590) (lf 12886417590)) (node (lf 141302345490593) (lf 7453250307880231714852) (lf 141302345490593) (lf 141302345490593)) (lf 3440973)) (node (node (lf 51129505521677) (lf 981870486713892892) (lf 51129505521677) (lf 51129505521677)) (node (lf 141300197695665) (lf 9150593986731289870426) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040681643) (lf 127557845844056) (lf 16040681643) (lf 16040681643)) (lf 3506559)) (node (node (lf 11476967587) (lf 105561572507688) (lf 11476967587) (lf 11476967587)) (node (lf 100344827939107644646129676) (lf 122058139484168) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2039929) (lf 119852807585803))) (node (node (node (lf 352267) (lf 360488) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 981886979388424244) (lf 16040583343) (lf 16040583343)) (node (lf 52232909840411) (lf 6125039693076896153626) (lf 52232909840411) (lf 52232909840411)) (lf 3227943)) (node (node (lf 12013707411) (lf 13690830920) (lf 12013707411) (lf 12013707411)) (node (lf 855787295844221098) (lf 8412724206189379584058) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15369789603) (lf 1044957170347261988) (lf 15369789603) (lf 15369789603)) (lf 3539291)) (node (node (lf 1302559) (lf 8043600157037493141532) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 765696607303057434) (lf 1728707) (lf 1728707)) (lf 15906676941) (lf 13690830859)) (node (node (lf 15302172834) (lf 105557411659820) (lf 15302172834) (lf 15302172834)) (node (lf 1695823) (lf 6272559594774731063308) (lf 1695823) (lf 1695823)) (lf 1040507) (lf 136347495333899))) (node (node (node (lf 7526974222789667537028) (lf 12482723884) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3959857203) (lf 1035940071326974004) (lf 3959857203) (lf 3959857203)) (node (lf 6510321741) (lf 909828290133966874) (lf 6510321741) (lf 6510321741)) (lf 3375413)) (node (node (lf 10256777031044682629126) (lf 15301640278) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 69823216705567) (lf 123151745466440) (lf 69823216705567) (lf 69823216705567)) (node (lf 130307497435301) (lf 7969930279830390702118) (lf 130307497435301) (lf 130307497435301)) (lf 3309935)) (node (node (lf 12819095707) (lf 8265123215508996046876) (lf 12819095707) (lf 12819095707)) (node (lf 1026932878448541828) (lf 720660604922314760) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 974947) (lf 864776894657298443)) (node (node (lf 126455515504802) (lf 102260353220652) (lf 126455515504802) (lf 126455515504802)) (node (lf 16040845519) (lf 828747003226963980) (lf 16040845519) (lf 16040845519)) (lf 17249018081) (lf 105558888153099))))) (node (node (node (node (node (lf 286725) (lf 105561572507659) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 102263037575212) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436448841) (lf 1044925282898968588) (lf 5436448841) (lf 5436448841)) (lf 3318163)) (node (node (lf 647185) (lf 14630469676) (lf 647185) (lf 647185)) (node (lf 12282388627) (lf 1008926169741606964) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701915) (lf 1044957169676173338) (lf 69825498701915) (lf 69825498701915)) (lf 3359031)) (node (node (lf 12215107735) (lf 125358956118106) (lf 12215107735) (lf 12215107735)) (node (lf 106115691405487) (lf 1117015860944044104) (lf 106115691405487) (lf 106115691405487)) (node (lf 1612353545167495266) (lf 909828291207708714) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3457393)) (node (node (lf 8191210140627843104918) (lf 8486529180390187106332) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15436726466) (lf 909811792090447880) (lf 15436726466) (lf 15436726466)) (lf 811059) (lf 1026906483658555399))) (node (node (node (lf 873787397950750852) (lf 125351037157387) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 26941055082509) (lf 1026932871938015276) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 7453178241490100633620) (lf 6107619411) (lf 6107619411)) (lf 3162383)) (node (node (lf 1187857) (lf 1032244) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 8043645207327418089526) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690018337) (lf 1044949473497317408) (lf 53332690018337) (lf 53332690018337)) (lf 3506497)) (node (node (lf 8043492070650799079562) (lf 918820090991149084) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926222913568) (lf 1117012562409111638) (lf 175926222913568) (lf 175926222913568)) (node (lf 136904835916005) (lf 909834889216999492) (lf 136904835916005) (lf 136904835916005)) (lf 3391869)) (node (node (lf 123708011454609) (lf 136347495333928) (lf 123708011454609) (lf 123708011454609)) (node (lf 14698504387) (lf 882796790993436680) (lf 14698504387) (lf 14698504387)) (lf 8121147479) (lf 136347495235595))) (node (node (node (lf 73735) (lf 10469310492) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 1117018059967332396) (lf 7449468967) (lf 7449468967)) (node (lf 12618104422856315822162) (lf 7453178242589612261398) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3244315)) (node (node (lf 14027202705) (lf 136351925076026) (lf 14027202705) (lf 14027202705)) (node (lf 34638576050203) (lf 8486529194683838267446) (lf 34638576050203) (lf 34638576050203)) (node (lf 1013431976446263456) (lf 7969786163542802956324) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3211601)) (node (node (lf 103914654638235) (lf 819740897712701468) (lf 103914654638235) (lf 103914654638235)) (node (lf 9445602264933595545760) (lf 1117012562812010586) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 129757540335786) (lf 8191291225207982391364) (lf 129757540335786) (lf 129757540335786)) (lf 1138728)) (node (node (lf 15235080355) (lf 1026932871938015272) (lf 15235080355) (lf 15235080355)) (node (lf 130305886871749) (lf 127556905418760) (lf 130305886871749) (lf 130305886871749)) (lf 141303956299961) (lf 100059182432267))) (node (node (node (lf 1663115) (lf 589864) (lf 1663115) (lf 1663115)) (node (lf 4362477613) (lf 981890277923356724) (lf 4362477613) (lf 4362477613)) (node (lf 104576584825607806998102042) (lf 7453223280784909303834) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3162411)) (node (node (lf 12013756563) (lf 15435874376) (lf 12013756563) (lf 12013756563)) (node (lf 12953559227) (lf 105558888218688) (lf 12953559227) (lf 12953559227)) (node (lf 1859747) (lf 1044931881713664038) (lf 1859747) (lf 1859747)) (lf 3514795)) (node (node (lf 2080595991) (lf 8043645193033766928412) (lf 2080595991) (lf 2080595991)) (node (lf 55530236715075) (lf 909820591472197674) (lf 55530236715075) (lf 55530236715075)) (lf 13503584176538181550126) (lf 14630871130)) (node (node (lf 1368103) (lf 136347495333932) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 7453151215494289850380) (lf 7449731147) (lf 7449731147)) (lf 893021) (lf 1008906378532012043)))) (node (node (node (node (lf 286739) (lf 125351037042699) (lf 286739) (lf 286739)) (node (lf 1333091880732491784) (lf 1008911876090232876) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5436416017) (lf 7453250294686092181516) (lf 5436416017) (lf 5436416017)) (lf 3383707)) (node (node (lf 81605370723245044590002182) (lf 1032236) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 29140480991253) (lf 119855223881780) (lf 29140480991253) (lf 29140480991253)) (node (lf 69825364418639) (lf 1044925284241145888) (lf 69825364418639) (lf 69825364418639)) (lf 3391803)) (node (node (lf 50031738740763) (lf 125359358771296) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911309487) (lf 8265123241897275113548) (lf 105015911309487) (lf 105015911309487)) (node (lf 128108608643239) (lf 909828291610361904) (lf 128108608643239) (lf 128108608643239)) (lf 3391859)) (node (node (lf 53328528777233) (lf 105557411594280) (lf 53328528777233) (lf 53328528777233)) (node (lf 48933703852041) (lf 792721498568917000) (lf 48933703852041) (lf 48933703852041)) (lf 2023635) (lf 2953117707))) (node (node (node (lf 2483101701) (lf 1008926172627337306) (lf 2483101701) (lf 2483101701)) (node (lf 11068532859376786292748) (lf 123151745466412) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698569923) (lf 828753600833699860) (lf 14698569923) (lf 14698569923)) (lf 3293455)) (node (node (lf 5435957261) (lf 119858981978166) (lf 5435957261) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 100064014434358) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12986944728738600517712) (lf 6272640672762163413028) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490121)) (node (node (lf 18143888236565) (lf 1035913683047612444) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389089) (lf 1117015860944044118) (lf 106115691389089) (lf 106115691389089)) (node (lf 136355080093924) (lf 127556503666756) (lf 136355080093924) (lf 136355080093924)) (lf 3506557)) (node (node (lf 1008911880453079184) (lf 864793387331960872) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535388921869) (lf 101166881308680) (lf 44535388921869) (lf 44535388921869)) (lf 8523800631) (lf 100059182366731))) (node (node (node (lf 9740205138888510980100) (lf 10469572636) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819243183) (lf 918834384642424884) (lf 12819243183) (lf 12819243183)) (node (lf 66526426882121) (lf 1044925283570057238) (lf 66526426882121) (lf 66526426882121)) (lf 3178785)) (node (node (lf 1812111379) (lf 12885606464) (lf 1812111379) (lf 1812111379)) (node (lf 11585104749883086422042) (lf 8043699252721969889338) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1859683) (lf 999900283352629284) (lf 1859683) (lf 1859683)) (lf 3408215)) (node (node (lf 88521223348365) (lf 918820090991247388) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 1117015861346893920) (lf 1597507) (lf 1597507)) (node (lf 893005) (lf 1044949476315889738) (lf 893005) (lf 893005)) (lf 1138740)) (node (node (lf 1351717) (lf 1026940568519524392) (lf 1351717) (lf 1351717)) (node (lf 130306155323533) (lf 127558247759880) (lf 130306155323533) (lf 130306155323533)) (lf 141303956054201) (lf 105557411659787))) (node (node (node (lf 80999653353768227677749252) (lf 15033172008) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12886352046) (lf 5771952180) (lf 12886352046) (lf 12886352046)) (node (lf 122060489244874) (lf 8191102050933888303130) (lf 122060489244874) (lf 122060489244874)) (lf 3391789)) (node (node (lf 29139004465171) (lf 119860458373196) (lf 29139004465171) (lf 29139004465171)) (node (lf 35738356244535) (lf 1008911878103760960) (lf 35738356244535) (lf 35738356244535)) (node (lf 13134604253569890156580) (lf 936849888703545382) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3457381)) (node (node (lf 6375596055) (lf 85767678918684) (lf 6375596055) (lf 6375596055)) (node (lf 97926681079912863791333380) (lf 693631310173929480) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449976913) (lf 16643981319)) (node (node (lf 88859811120682653817520134) (lf 981884780365135916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14966989007) (lf 1044916486805815308) (lf 14966989007) (lf 14966989007)) (lf 1941693) (lf 100064014286859)))) (node (node (node (node (lf 1335429) (lf 981896878281670732) (lf 1335429) (lf 1335429)) (node (lf 11745452195) (lf 112155286896684) (lf 11745452195) (lf 11745452195)) (node (lf 123709085556881) (lf 1044931879968833548) (lf 123709085556881) (lf 123709085556881)) (lf 3260681)) (node (node (lf 1695889) (lf 589876) (lf 1695889) (lf 1695889)) (node (lf 1387172460461588500) (lf 1035953265466703924) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1008928926708908190) (lf 828755800662294560) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522875)) (node (node (lf 102815008792731) (lf 126459138850916) (lf 102815008792731) (lf 102815008792731)) (node (lf 864796144299327646) (lf 8412724216084984234060) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 135805324288167) (lf 1044939578966261808) (lf 135805324288167) (lf 135805324288167)) (lf 3424633)) (node (node (lf 87046201075363972919820304) (lf 123151745122344) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 50032947060803) (lf 101166075904008) (lf 50032947060803) (lf 50032947060803)) (lf 1728691) (lf 102258474024971))) (node (node (node (lf 4630618117) (lf 1117012563684425818) (lf 4630618117) (lf 4630618117)) (node (lf 3288719403) (lf 1026940568519524396) (lf 3288719403) (lf 3288719403)) (node (lf 14161584277) (lf 936849887495585812) (lf 14161584277) (lf 14161584277)) (lf 3162391)) (node (node (lf 3288604689) (lf 105565599039546) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651826838) (lf 8486421108292781178934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025179297) (lf 1044926384021225508) (lf 123710025179297) (lf 123710025179297)) (lf 3293515)) (node (node (lf 51129237069845) (lf 864776894657429532) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115557171361) (lf 136347898544214) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040960171) (lf 999913478834339920) (lf 16040960171) (lf 16040960171)) (lf 3408255)) (node (node (lf 3422855203) (lf 1008911876090232872) (lf 3422855203) (lf 3422855203)) (node (lf 51132727140365) (lf 111063023042568) (lf 51132727140365) (lf 51132727140365)) (lf 16712130743) (lf 4832198667))) (node (node (node (lf 1138699) (lf 126454307012636) (lf 1138699) (lf 1138699)) (node (lf 16040452267) (lf 100064014286900) (lf 16040452267) (lf 16040452267)) (node (lf 16644833497) (lf 8191291199919214952470) (lf 16644833497) (lf 16644833497)) (lf 3326241)) (node (node (lf 3422773267) (lf 126456722931776) (lf 3422773267) (lf 3422773267)) (node (lf 105015911276699) (lf 8486484160886587736122) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504023779) (lf 7969930278730879074340) (lf 15504023779) (lf 15504023779)) (lf 3391835)) (node (node (lf 846764701413228684) (lf 1035913683047710748) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14161584323) (lf 666609718919331852) (lf 14161584323) (lf 14161584323)) (node (lf 7315497005) (lf 1044957173836922968) (lf 7315497005) (lf 7315497005)) (lf 12885426187)) (node (node (lf 55528894308389) (lf 1035953265466703912) (lf 55528894308389) (lf 55528894308389)) (node (lf 1062963875027697804) (lf 5903624713299868942348) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1153058410315055288) (lf 119852807651339))) (node (node (node (lf 112710479126669) (lf 1032232) (lf 112710479126669) (lf 112710479126669)) (node (lf 12886352016) (lf 981896874993221684) (lf 12886352016) (lf 12886352016)) (node (lf 6510321755) (lf 828759098794573850) (lf 6510321755) (lf 6510321755)) (lf 3522861)) (node (node (lf 10537312389) (lf 13691240524) (lf 10537312389) (lf 10537312389)) (node (lf 69823350956063) (lf 1035940071326974024) (lf 69823350956063) (lf 69823350956063)) (node (lf 130307766132933) (lf 1071957877524906022) (lf 130307766132933) (lf 130307766132933)) (lf 3424615)) (node (node (lf 12819112095) (lf 8486421093999130017820) (lf 12819112095) (lf 12819112095)) (node (lf 13758931077) (lf 792714901499052040) (lf 13758931077) (lf 13758931077)) (lf 1657385143260282928) (lf 85765396856843)) (node (node (lf 127005875298467) (lf 100064014286892) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714443) (lf 6051225687487578062860) (lf 16040714443) (lf 16040714443)) (lf 14093884496544902529086) (lf 1116994970222805003)))) (node (node (node (node (lf 1597579) (lf 1035940073810214988) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 8456306732) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229322190992) (lf 1044946173620207628) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3195149)) (node (node (lf 1433759) (lf 15033172020) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578646) (lf 136347898544180) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610177917086) (lf 127555698163744) (lf 122610177917086) (lf 122610177917086)) (lf 3375425)) (node (node (lf 120409073885339) (lf 16644030584) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581121) (lf 8486529206778466173004) (lf 1581121) (lf 1581121)) (node (lf 16577847527) (lf 909831590682116158) (lf 16577847527) (lf 16577847527)) (lf 3539321)) (node (node (lf 123705863954589) (lf 105557411659816) (lf 123705863954589) (lf 123705863954589)) (node (lf 13893214411) (lf 972867685371379720) (lf 13893214411) (lf 13893214411)) (lf 958517) (lf 5771689995))) (node (node (node (lf 11074183301) (lf 123153758814219) (lf 11074183301) (lf 11074183301)) (node (lf 3154468903) (lf 1035951066443415596) (lf 3154468903) (lf 3154468903)) (node (lf 118761350267028) (lf 1044949472692011028) (lf 118761350267028) (lf 118761350267028)) (lf 3293463)) (node (node (lf 11879456909) (lf 119859250413626) (lf 11879456909) (lf 11879456909)) (node (lf 16644513974) (lf 8412697182392592056374) (lf 16644513974) (lf 16644513974)) (node (lf 141302345441489) (lf 1044928583044513828) (lf 141302345441489) (lf 141302345441489)) (lf 3457357)) (node (node (lf 51129237020685) (lf 1008892084880769052) (lf 51129237020685) (lf 51129237020685)) (node (lf 141300197695649) (lf 8486529214475047567450) (lf 141300197695649) (lf 141300197695649)) (node (lf 15235375275) (lf 1071975470918910040) (lf 15235375275) (lf 15235375275)) (lf 3539327)) (node (node (lf 12013838499) (lf 5771952168) (lf 12013838499) (lf 12013838499)) (node (lf 100344827939109294114897932) (lf 15570763784) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1693419988264583256) (lf 123151745122315))) (node (node (node (lf 614411) (lf 426024) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 1035930175722176564) (lf 1450033) (lf 1450033)) (node (lf 104576584825608357357961290) (lf 6272613645666841002010) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3260711)) (node (node (lf 14161191059) (lf 704584) (lf 14161191059) (lf 14161191059)) (node (lf 855787295844221082) (lf 1008908579568877626) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1892579) (lf 1071984265669754916) (lf 1892579) (lf 1892579)) (lf 3318163)) (node (node (lf 2214846491) (lf 8264961085922410414108) (lf 2214846491) (lf 2214846491)) (node (lf 1859779) (lf 909811795379175450) (lf 1859779) (lf 1859779)) (lf 1957999) (lf 704523)) (node (node (lf 125355399856260) (lf 112155286732844) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465227) (lf 6493920523659648335884) (lf 5436465227) (lf 5436465227)) (lf 1007707) (lf 8456142859))) (node (node (node (lf 918813498284261508) (lf 12885426220) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3557187603) (lf 112158642372660) (lf 3557187603) (lf 3557187603)) (node (lf 6510321693) (lf 936849887898239002) (lf 6510321693) (lf 6510321693)) (lf 3391797)) (node (node (lf 100615985488019) (lf 15435874390) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823216672815) (lf 125351037157448) (lf 69823216672815) (lf 69823216672815)) (node (lf 1062977070778040516) (lf 8191291208715307974694) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3342703)) (node (node (lf 14966579355) (lf 8412697168098940895260) (lf 14966579355) (lf 14966579355)) (node (lf 1687746) (lf 747682203089190920) (lf 1687746) (lf 1687746)) (lf 974899) (lf 85766739034123)) (node (node (lf 126456052375714) (lf 981886979388424236) (lf 126456052375714) (lf 126456052375714)) (node (lf 1712209) (lf 7453178237092054122508) (lf 1712209) (lf 1712209)) (lf 17249018049) (lf 981890277923356683))))) (node (node (node (node (node (lf 548869) (lf 5771952135) (lf 548869) (lf 548869)) (node (lf 26940786663433) (lf 918839882200645676) (lf 26940786663433) (lf 26940786663433)) (node (lf 6510223437) (lf 828753600296828940) (lf 6510223437) (lf 6510223437)) (lf 3449251)) (node (node (lf 253963) (lf 15301640236) (lf 253963) (lf 253963)) (node (lf 12550824099) (lf 1026940568519524404) (lf 12550824099) (lf 12550824099)) (node (lf 69825498701911) (lf 6125057710773940551712) (lf 69825498701911) (lf 69825498701911)) (lf 3424567)) (node (node (lf 100066162565266) (lf 126458467762266) (lf 100066162565266) (lf 100066162565266)) (node (lf 106115691405471) (lf 125352782102600) (lf 106115691405471) (lf 106115691405471)) (node (lf 13208400242012121219110) (lf 936849888971980842) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3482023)) (node (node (lf 1318945) (lf 1026906485403975708) (lf 1318945) (lf 1318945)) (node (lf 48933703852101) (lf 127553683800072) (lf 48933703852101) (lf 48933703852101)) (lf 679987) (lf 1026906483658555403))) (node (node (node (lf 1089541) (lf 136347495612427) (lf 1089541) (lf 1089541)) (node (lf 11068262641749675245580) (lf 1117004865827602476) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1794259) (lf 6125057704176870785044) (lf 1794259) (lf 1794259)) (lf 3211535)) (node (node (lf 1140957193) (lf 102266795671606) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669479) (lf 8265006136212335362102) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332689952801) (lf 8191327234213792120864) (lf 53332689952801) (lf 53332689952801)) (lf 3522881)) (node (node (lf 8043618172539944263818) (lf 981870486713860124) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691421881) (lf 119855223881814) (lf 106115691421881) (lf 106115691421881)) (node (lf 136355080093924) (lf 936856486981271620) (lf 136355080093924) (lf 136355080093924)) (lf 3416479)) (node (node (lf 864779649745649808) (lf 8456142888) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8043708269824413548682) (lf 936839987327189000) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8121147447) (lf 8456044555))) (node (node (node (lf 188423) (lf 10469343260) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 125352782102572) (lf 7449600047) (lf 7449600047)) (node (lf 1777753) (lf 7674539171474529533974) (lf 1777753) (lf 1777753)) (lf 3277083)) (node (node (lf 936845490254913676) (lf 12483280954) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11585104751532957909034) (lf 1026920779055136822) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1153045214564909216) (lf 8191147092427720228900) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3244369)) (node (node (lf 86322065875085) (lf 837755296490618908) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933595480224) (lf 9150612004428334268512) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 130857051963562) (lf 1044949475913236548) (lf 130857051963562) (lf 130857051963562)) (lf 360459)) (node (node (lf 12013887651) (lf 1035940071326973992) (lf 12013887651) (lf 12013887651)) (node (lf 112713566560397) (lf 999913472794427400) (lf 112713566560397) (lf 112713566560397)) (lf 136905775456441) (lf 100064886702132))) (node (node (node (lf 1155085) (lf 13690830888) (lf 1155085) (lf 1155085)) (node (lf 4362477609) (lf 1035933474257109044) (lf 4362477609) (lf 4362477609)) (node (lf 122610245066955) (lf 6272640667264605274138) (lf 122610245066955) (lf 122610245066955)) (lf 3195179)) (node (node (lf 14161240211) (lf 16643981384) (lf 14161240211) (lf 14161240211)) (node (lf 12685107357) (lf 8412634137495366893632) (lf 12685107357) (lf 12685107357)) (node (lf 1876069) (lf 855785095410728998) (lf 1876069) (lf 1876069)) (lf 3375461)) (node (node (lf 4228112411) (lf 8265006121918684200988) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 936853183950094398) (lf 55530505183301) (lf 55530505183301)) (lf 16040911055) (lf 15033171979)) (node (node (lf 56628540153895) (lf 8456142892) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449862223) (lf 7674512144379207122956) (lf 7449862223) (lf 7449862223)) (lf 1711434936395595868) (lf 1008906381418037302)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495497739) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1026926274868150316) (lf 1400875) (lf 1400875)) (node (lf 6510223377) (lf 7969759128750899150860) (lf 6510223377) (lf 6510223377)) (lf 3178761)) (node (node (lf 1187979) (lf 12214255668) (lf 1187979) (lf 1187979)) (node (lf 1387172460461703204) (lf 1026943867054456884) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123710025195727) (lf 6494001599448057430048) (lf 123710025195727) (lf 123710025195727)) (lf 3440955)) (node (node (lf 85231410240267290920763402) (lf 126458870415456) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911309471) (lf 8412697194487219961932) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040927463) (lf 936849889374634032) (lf 16040927463) (lf 16040927463)) (lf 3252619)) (node (node (lf 53330676293661) (lf 112155286667304) (lf 53330676293661) (lf 53330676293661)) (node (lf 1477229061658452036) (lf 972865486348091400) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 2023603) (lf 3489988619))) (node (node (node (lf 4630585349) (lf 1026940568519524363) (lf 4630585349) (lf 4630585349)) (node (lf 11068532857727317475340) (lf 125351037157420) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698569875) (lf 7674593213570546450452) (lf 14698569875) (lf 14698569875)) (lf 3326223)) (node (node (lf 2214731785) (lf 123157516910646) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651925158) (lf 8043699250522946633782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12986944728738600452128) (lf 828753601907441700) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162443)) (node (node (lf 18143888236557) (lf 85765396987932) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197744825) (lf 1117018059967332438) (lf 141300197744825) (lf 141300197744825)) (node (lf 16644907238) (lf 936859785516154954) (lf 16644907238) (lf 16644907238)) (lf 3539325)) (node (node (lf 1008911880453062800) (lf 981886979388424232) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 42336231399437) (lf 972874282441244680) (lf 42336231399437) (lf 42336231399437)) (lf 7986798679) (lf 102258474057735))) (node (node (node (lf 79791760605864921497911300) (lf 10469687324) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040468655) (lf 100061329932340) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769417) (lf 828753600967917590) (lf 66526963769417) (lf 66526963769417)) (lf 3211553)) (node (node (lf 3422724115) (lf 119859653066816) (lf 3422724115) (lf 3422724115)) (node (lf 103916399648939) (lf 8412634134196832010298) (lf 103916399648939) (lf 103916399648939)) (node (lf 6913040483) (lf 127555698196516) (lf 6913040483) (lf 6913040483)) (lf 3277145)) (node (node (lf 103914386137229) (lf 981870486713958428) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033730115) (lf 9150621013826612281444) (lf 5033730115) (lf 5033730115)) (node (lf 892973) (lf 8191327260602071187536) (lf 892973) (lf 892973)) (lf 12214951990)) (node (node (lf 29140078338083) (lf 1117012562409111592) (lf 29140078338083) (lf 29140078338083)) (node (lf 130305886822541) (lf 130857453862920) (lf 130305886822541) (lf 130305886822541)) (lf 136904835801273) (lf 4832264203))) (node (node (node (lf 81000833945388945089052676) (lf 15301640232) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879694480) (lf 125351037042740) (lf 11879694480) (lf 11879694480)) (node (lf 122060489244826) (lf 6494019610548032061466) (lf 122060489244826) (lf 122060489244826)) (lf 3440941)) (node (node (lf 29139004465157) (lf 123158993305676) (lf 29139004465157) (lf 29139004465157)) (node (lf 69823350956091) (lf 1026926276613275712) (lf 69823350956091) (lf 69823350956091)) (node (lf 107598678076771388835266596) (lf 972878685722574886) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506533)) (node (node (lf 6375858207) (lf 8043699236229295472668) (lf 6375858207) (lf 6375858207)) (node (lf 13758931139) (lf 765688905285599240) (lf 13758931139) (lf 13758931139)) (lf 7449747505) (lf 16643981323)) (node (node (lf 88859811120685952419553286) (lf 1008906378532012076) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16040730831) (lf 8781316788803793485836) (lf 16040730831) (lf 16040730831)) (lf 17181802684) (lf 864793387331960843)))) (node (node (node (node (lf 1597573) (lf 1008918473160097803) (lf 1597573) (lf 1597573)) (node (lf 12550791339) (lf 5771952172) (lf 12550791339) (lf 12550791339)) (node (lf 123159329751244) (lf 882806691430170636) (lf 123159329751244) (lf 123159329751244)) (lf 3293449)) (node (node (lf 1302667) (lf 13690830900) (lf 1302667) (lf 1302667)) (node (lf 1499191) (lf 1117018059967332404) (lf 1499191) (lf 1499191)) (node (lf 123160269373598) (lf 1044931881311010848) (lf 123160269373598) (lf 123160269373598)) (lf 3244351)) (node (node (lf 120407194837147) (lf 136354743648356) (lf 120407194837147) (lf 120407194837147)) (node (lf 864796144299262110) (lf 8486511192379956658252) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15638257831) (lf 7969930285327948841008) (lf 15638257831) (lf 15638257831)) (lf 3449251)) (node (node (lf 10625756967207516225552) (lf 125351036813352) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 99739700883462732043010058) (lf 855774093314916360) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 135255098540210) (lf 105557411561483))) (node (node (node (lf 10000375941) (lf 119855223881739) (lf 10000375941) (lf 10000375941)) (node (lf 3288719399) (lf 1117012562409111596) (lf 3288719399) (lf 3288719399)) (node (lf 14564237461) (lf 7674728321559367811092) (lf 14564237461) (lf 14564237461)) (lf 3211543)) (node (node (lf 5436088337) (lf 12482838586) (lf 5436088337) (lf 5436088337)) (node (lf 9076653868811560468630) (lf 981884780365398070) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345490641) (lf 828755800930730020) (lf 141302345490641) (lf 141302345490641)) (lf 3342667)) (node (node (lf 18143888187405) (lf 85766739165212) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557105825) (lf 8412724223781565628506) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906463915) (lf 127557308973136) (lf 15906463915) (lf 15906463915)) (lf 3441023)) (node (node (lf 2886000675) (lf 1026926274868150312) (lf 2886000675) (lf 2886000675)) (node (lf 100344827939109294114947140) (lf 114361557975048) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16577781943) (lf 112155286667275))) (node (node (node (lf 106507) (lf 136349911810076) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 864793387331960884) (lf 12819226791) (lf 12819226791)) (node (lf 1794139) (lf 1044949472826228758) (lf 1794139) (lf 1794139)) (lf 3162407)) (node (node (lf 10134659219) (lf 136352327729216) (lf 10134659219) (lf 10134659219)) (node (lf 105015911211163) (lf 9150566947541339553850) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876195) (lf 8191291207615796346916) (lf 1876195) (lf 1876195)) (lf 3440987)) (node (node (lf 846763051944411276) (lf 85770363109404) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235326147) (lf 909804098797781004) (lf 15235326147) (lf 15235326147)) (node (lf 1941733) (lf 1071984269159415896) (lf 1941733) (lf 1941733)) (lf 589831)) (node (node (lf 55528894341157) (lf 1117018059967332392) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062962225558880396) (lf 6051198665889813790732) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1121531562716496056) (lf 125351036878859))) (node (node (node (lf 112710479093893) (lf 426028) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 1008918473160097844) (lf 1466419) (lf 1466419)) (node (lf 6241869901) (lf 7453277323980437848090) (lf 6241869901) (lf 6241869901)) (lf 3178801)) (node (node (lf 85771907383428) (lf 14630469718) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638576148527) (lf 1117004865827602504) (lf 34638576148527) (lf 34638576148527)) (node (lf 130307766132901) (lf 7674728331454972461094) (lf 130307766132901) (lf 130307766132901)) (lf 3457383)) (node (node (lf 14966595743) (lf 9150503880653881835548) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311429) (lf 936830091722391560) (lf 125907840311429) (lf 125907840311429)) (lf 202317387923504) (lf 819740897712504843)) (node (node (lf 127005875364007) (lf 102259413696556) (lf 127005875364007) (lf 127005875364007)) (node (lf 1827023) (lf 6125012663782550487052) (lf 1827023) (lf 1827023)) (lf 14093884496544902398014) (lf 102263037575179)))) (node (node (node (node (lf 1335443) (lf 1117004865827602443) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 112155958018092) (lf 26941055131661) (lf 26941055131661)) (node (lf 123159329751184) (lf 5682272796012252938260) (lf 123159329751184) (lf 123159329751184)) (lf 3244301)) (node (node (lf 1695903) (lf 15301640244) (lf 1695903) (lf 1695903)) (node (lf 101717107957927) (lf 8043618185729653817398) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843297) (lf 8191237162221244547104) (lf 1843297) (lf 1843297)) (lf 3408193)) (node (node (lf 120409073901723) (lf 85764860084252) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356162593) (lf 1026932873683042380) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040911015) (lf 936853188446388286) (lf 16040911015) (lf 16040911015)) (lf 3187075)) (node (node (lf 106113677893777) (lf 112155286732840) (lf 106113677893777) (lf 106113677893777)) (node (lf 13758980291) (lf 999889283538255880) (lf 13758980291) (lf 13758980291)) (lf 2023543) (lf 119852807553035))) (node (node (node (lf 13221666949) (lf 1117018059967332363) (lf 13221666949) (lf 13221666949)) (node (lf 4228243499) (lf 1117015860944044076) (lf 4228243499) (lf 4228243499)) (node (lf 14094467220) (lf 6051225692985136201750) (lf 14094467220) (lf 14094467220)) (lf 3326231)) (node (node (lf 14026940557) (lf 123157785346106) (lf 14026940557) (lf 14026940557)) (node (lf 136352328261814) (lf 9150566945342316298294) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709622460577) (lf 828759099465662500) (lf 123709622460577) (lf 123709622460577)) (lf 3490125)) (node (node (lf 10478164980977407000588) (lf 1026906483658686492) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 141300197630113) (lf 9150612001129799385178) (lf 141300197630113) (lf 141300197630113)) (node (lf 130857723248842) (lf 1044953873557159998) (lf 130857723248842) (lf 130857723248842)) (lf 10470121500)) (node (node (lf 15235063971) (lf 125351037042728) (lf 15235063971) (lf 15235063971)) (node (lf 114912724082885) (lf 130854232637448) (lf 114912724082885) (lf 114912724082885)) (lf 206716307161204) (lf 125351036813323))) (node (node (node (lf 1155211) (lf 12214255656) (lf 1155211) (lf 1155211)) (node (lf 26941189365801) (lf 102263037575220) (lf 26941189365801) (lf 26941189365801)) (node (lf 104576584825608357357961242) (lf 7674566195271317061658) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3309863)) (node (node (lf 10403111059) (lf 14630469704) (lf 10403111059) (lf 10403111059)) (node (lf 855787295844155546) (lf 8486529196882861523002) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15504007363) (lf 828755801064947750) (lf 15504007363) (lf 15504007363)) (lf 3408225)) (node (node (lf 2214846487) (lf 8412535038512355262492) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 936833392740794394) (lf 14161633475) (lf 14161633475)) (lf 8523735143) (lf 1138774)) (node (node (lf 125355399856260) (lf 119852807651372) (lf 125355399856260) (lf 125355399856260)) (node (lf 6376005711) (lf 828743704692031500) (lf 6376005711) (lf 6376005711)) (lf 1007675) (lf 837769595577647158))) (node (node (node (lf 918820095555379338) (lf 589868) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3959873587) (lf 119852807929908) (lf 3959873587) (lf 3959873587)) (node (lf 6241755165) (lf 1044942876024799258) (lf 6241755165) (lf 6241755165)) (lf 3424565)) (node (node (lf 100066162565266) (lf 16643981398) (lf 100066162565266) (lf 100066162565266)) (node (lf 96111964126363120197550110) (lf 126450683002952) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1062977070778040484) (lf 1044957170481479718) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3375473)) (node (node (lf 12819095703) (lf 9150566931048665137180) (lf 12819095703) (lf 12819095703)) (node (lf 15436726466) (lf 765696601867108360) (lf 15436726466) (lf 15436726466)) (lf 1007715) (lf 85767678558219)) (node (node (lf 126456052433063) (lf 1008908577555300396) (lf 126456052433063) (lf 126456052433063)) (node (lf 5436465229) (lf 6272613637970259607564) (lf 5436465229) (lf 5436465229)) (lf 17248821441) (lf 1008911876090232843))))))
set_option maxRecDepth 524288 in
private def p24868 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5747534e8d87d63a32718c59d1c6139862ee8e608bef176c2fb4db780c636da6d4c0631b51364e0618d92874f01941d3408180be020203ec05f00f9086e031821a9af3018c6bc407b80be01ea03cc05f00f101fe02f807e9acb01846b2412580c20492091c06102453aae1ac8d968c631844390863101e13aa62ad85ee9d4f0164066812d021d3a9627180249d471a04338c7070ce103fe0b980fe9d43024c2b54e9f806e03da74ec177093912d625a869982ee126a34bcda50935196e36e86988693196c387869686830d242f583409d37121c51546b78d361ada320c71f0c813a661f783d49d2f015c0558225006601b274ac1d51aed18ae048809509390236315808c9d2703141f580a29d2303141f680a29d1f093c1394e8d8a2e0e0a313c627011937d611e8df48d631c843584e8b80c609240514e89818206a2743c24b01453a161c484109d070254740c0a104dd39fe1f6849c9cfb0fb425984989cf70a640014e7987f6127273bc02900e139d604a82728c5302343148613009d18be317808c9ce7024404e826e9c1f184c36346258c4a02320f1c1e303d51c36393870d0b11380e25f841e9bff0114102802d0095197e0578207046e000e02280030dba197c0f4800d000a37fa001c0450c2e18f400146279c1e07ba301c08d1c06065a007c00f011a189c30146698dba19a2738c0a1083d39be0c081009cdb035c735c173020139a601c8e6783760762361c08d08221b0c3124e65808a029c036804d1cc7184c30f4e6188ea1094241845e9cbf120c5a4426b813a09aa72ece3d1cb7082c33187189c7b166471e4e5984c20c9272bc2ef06411a36393868c9cab0114057815f032203e4729c6390ca13946364869b0c45393e1f58e4d86a20df270fc05f017a387a725c7150d41392612581f89c8f16fc722c5e70e261c9c3924e4386e61402720c6810cc71c1c3314e3f81ae040a71ec5a10b7d38ee39a86d58e4e1b5271cc52509fd38de2ae85229c6b099c19047158e2e1c52316c62d011938ce2ce827b052117de2d584870bed38c613d828e9c5f05ec18d4e2d84fe0be41644e0d81763832398c7330e62374a715c3ef014537c604880971be138962ce827b1c49199e108808d0c4e199a332c71f0cc938a6387865a9c4f1944309c70f0c2538961478d9b05911a2e399868a9c47027c18d4e218b3a0a3c6e885be8c3b1c8430e4d7b8b12179c6bd870a8c1b18342fb4e1f807201e270ec7210ccd383e707865a9c37068c1a54e158092385270cc15d025e023403786250e3e186a70bc629011938560db81ea9c27034433c40038096000c07c4e1180ca0fa405146798cf2023231cc70f0c71383e38786288cf318ac31d80f88c0b181433c4e0d80be05346f846358e3e18d26fdc04b1be702346f9860e8c8f1be432346579bf6195a705c16501f1382638f86568c871c8432146278e42189a703c64d0325381605a8191011a380e6f9864c824f01840934e01863609341a5426b812209aa6ffc0f9009637f631a8dfb8e3e183a6fcc6050cbd37de05e826e83c7197c04686050c59076e0ed801503c504a603081289beb06dc0f4412981be04a233bc269011a19dc6f9c71f0c4937c601b80789bdf0244049831a9bdb06e40fc4deb84ae37a60dc81fa8e0b15cc304c6090e09379e2d28a309bcb16842fa8de39ad216f26f0c3510701377e00b802303b11836398860d0e471c8c2f34ddd80c204a26edc3f7093935ae2d08d6a862b0fdc2614313862a02741894dd9813e0c5a344c44f08161b82305c60b0d11366e6cd868a838b070c0e285969b730ba46dc4dd780ea0f626eac5a30b79374e2d08dc29ba31c4c33ec7270cf9181e38a86070d420c826e7c427087537162f384af1b8a1c926e6c5b50bfa0ae42ea4dcb9b3200926e4c5ad0bed1a1639986849b8f028424d4dc58e4e1b7a6e1c5db0bed37063988d9b8e6619ea33fc5e71b3619fa369c7330da536fe0d184ca8d971ccc3654dbd8e2e19fa6ddc075034205526dcc19f00ea05526dbc253043536d62ad837307a136ce22985fb0ba136c62ac83a107a136be2ed85f30ae21cc439986fe8dc316f4210c4ad0e2a1c5c3704417882e02542104dad8b5a0bc414d4dab837a06ec1704da98376086a2ebc3f70bad362e1ac8d8a8bb317ec2ec4da781ee007c0ef44958122025424a4da5812a027c0d4463b8df218ea1bfc37f1b47142c28985969b43026c0124d9f8b3613c46cec5e70dd6366e38b87289b3306f40df85969b2f0fc41be4d9587f6028a2ebc177092906be2d985d6835706bc04881aa9b2712e46c8c3ed083d363e06082708d871c7c3614d8d849e15aa6c5c06507e20e9a25bc4b70bdd36262ff85ee9b0b01941a98d84892f0d441bf4493892e027c2494d8787d6107a6c2c3bf07d20e9a6c1c3eb06f936062f383210e4a1c9c34f4d7f85d217ba6bec45d0bce1b4c6bdc7330e4535e60e0821a9aef16642df84eb1aeb1c4c374c7270dd135ce2ee84770aaa35c61148d6f8bce19c4383872a9adb01dc2f585e9082a06841ec803f02b135ae2df85f51ad31c446b3c7330e61359607381248b8316642d385c09ac710a421580249ac3153c13285768403070412882009abf11d42ee8483084a11721c7c44908060e3a6aec54d08f60eda6adc2650a9e08a22dec5990b793566202840b1631) (q (ReplayFast.packedGroup 6 0x12a5fbc05f00c2316c611813717ed3f3e39486090ae11c1638287289f9b1ca437684e89f971ca430485749f93177c35c4fc78a9a1caa7e2c6831f753f0e20f83d49f8300a40268e630e2d3efe30487289f7b16642de87130dd21ae42bf84ea9f771c742df4fb984a207040fd4fb79bfa03e27dac1c70392165a20ec49b012210727d9c05d07c618927d8c03704e93ebe0bd82d702453eb62d485f49f5703047d4c17701453e9e1fc83829f4b09241374fa387d6106a7d0c54b1eed1cc639887109aeb13c46ba85be9f3f09946c04f9d8ae63e6e30487189f3338ec22f4f978a8e15641d34f95818602ec5f34f9380520eb40374f9188b60e5a087c16501a2043a7c7c6e30e553e36031825301453e2e2ac85408c630e2c3184f89819603445e94f87808200927c2c4df0b6e165a0d9c235036608741084f8382f2037c0834f6387e23d8a7c0c17b05ae094c1884f7f85ae36da7bec2eb041e0b6a13ac0bd00f909b613a809304d91a866de86a09ef70c0c14082da9ad30be42e08d691b853de6126831a9db70d2c76d84ca9eef133c275473b8dc61cea7bac5fd0bdd3dce06c81229ee3152c3914f6f8b2213f27b6c25306313dae21384389ed3114c6e74f6787f615aa7b2c0bf08393d8e1ac83849ec3192c09f43bf877e105a7afc7290c1215da7aec0bf00f93d6e24584649eb3109c21f42cb85de0b2a7abc05700b63cba7aac54d0e153d462d084d7074211b47a8853e9ea717fc2614f518aba12042f9429d84f20bc414e4f4f8d1e36f47194f4d8b4216642ed8e469e971c542df4f4989ae14fa7a3c1a306893d1617582dc9e870e842364f418dbe12b279fc11d08dd3cf624284609e7716842de4f39880e15341dc4f3781ea10fa26dc4db09b2009279ac42708d93cce08e8f31884e11ba725ce4b064506860d0819d01453cbe132822c9e5b1b0433a822e9e570bac1914f298bce15e42de4f2785ca17ba792c27b05993c8602e80571e413c8e72285bc9e43101c1dc4f1f9cc21b5c38a85bc9c5f094c16b8e2e9e3b017c05d80a29e37004c0ec4f199b720ba4051805f02a93c5e01d807a9e2b08e418f82fe9e27137429f4f1184720c7c316865b05fd3c3e05583af006a01c2786c17901be048a234c4691ac93c2e126826e9e1305ac14c80f89e0f03640b8814102453c160568035076601c2766c5571d99049e091812701ce11b2781c09104dd3c060bf81009dff03141374ea589ca3a9277ec3ed0935146601080db01ba0e1428c851d0b2d3bee22b849c9df3109c2394ef786ba0d6c2cb46578cae07aa19fc24d06563bc219bc275067e0cdc2f74ef587d60e12779c49f083d37fe0d88dff0cae07a2778c0c504e53bbe27c85308dfb1bf4776c01f01ed0cce19985ee9dd700a41c483b31dd30134731806e9dcf15642a24ee58ab235fa771c4d709f93b86062841a9dbf0cac12682729dbb0c1c0514edb849a060c7484d958306365276cc56b09ba151276bc02106f93b5630e864e9da70fec75b4ed187ee0e126cac25b1b293b3e1fb83829d9b135c2a24ecb9c1e1042764c17f05693b1e71381929d8b0d44761c3f706f93b061d9806e9d7f0a3c33e869f06413af628783849d7711cc24e4eb98126024418b432f865e17ba729c02306f5129625284430326394c07d4e078c4a381a75bc25b0ad53ad60db8e090cca07a4109829705860c42759c2c3021d3ac6048831a9d5f36640f04ead879a01f2742c54b0d7139de12d83169ccb15642f746318c620132716c17f0209389627c81da9c3302fc1e5807c86af187c31980f086ab0d5c1aa85969bcb00e41e7807c9b9305a43124d6b84b60c626aec29b0d0a19ea399c72b0dc612b220cc0c308311cbe35f872a856b035c08042ad855a163c15a41e38092078a313c0490c4d18362ed860c8e5b02a470c472781663a12392c0571cc91c862ed8d6a8e3f00f46d3465f82be197a38bc0571ced1c3e2ef8e248e0f177c71646fd807a076237dc5db1bc91be62ed8dc8809f0114027404b808a012a028c04500a10136022804c80a7011402944658bba1192230c5dd08c111762ee845c89db166c27644ef8b3613ba087c059021d07a602481e880e3015c038421180b60842088c059022101b602b806c873301741cc41ed809207b20f8c04903e107ae02481ea83df01240f740fb808e03ea07cc04701f10e5e02e8396873701741cd406f80ae01ba37ac4071ab90a4e2ce82928523167414842958b3a0a52147c59d051d084e02d82128b7f16642df45f38bb617ca163c5df058d118e2ee846288bf177422f42cd8bbe0b32165c5df05950b262ef82c88b8716642e145f58bb617d22fcc5db0bf113c62cd84f089d3166c27444eb8b3613aa375c7170de91a1e38b86868dcb1c5c37546b98e4e1c92357c7270d7119b6393866c8c671c3c31946258e3e1892354c71f0d5d1a9e35486a68d2b1aa434a46838d521a0a33ac6a90ce9192e354864a8dc71b9437146d98dca1b6235fc6e50d7d1ab637286ac8c931b9432446f78e0e1bda35ec7070d791bb638386ec8b131ccc2c446f38e661bca34dc69b0df91b4634d86d08d931a6c36446dd8dba1bea367c6f90d9d194e37c86528d571c8435545e78e5e179a395c72d0bcd1c9639285e68e531cac2f3470b8e52179a2c4c70b0b1137d60248df49c1703440238e0a9d4f) (ReplayFast.packedGroup 6 0x1aec7b5480d8aae15242ee85df16b61eec08e880c96bb12042ce854900b2017433586750ce21b4c2f38fbd08c2176c5ad88370fef04743fb4b5b80b2017402d8b5d0a6e2d6a400c59d0a92155c4008671100a21062ed8728904b20943e846c18d821af433a8840904b416c2f4854900ba015c832882520cd200602b805b0f661ed4400502f8d821af433a902ea0d3176c2ee8836a0cf0ee41fe86bb09854196830854920b63c84412c6bd0d8219d4412502f8b3a1ca4407c5db101d3ef62ce85df0e5121062ce85490e52177c2ab880c904b16742a487290bb6155c407c05700b61f0c3da8840901b015c02d87f30f621ed60eb822e8d77111c82d854900ba015c2298557101a1ed4202836707721aec38a86e510491ed640788090f6a16940eb8fbc904b40bc278857b03ae16f43e0480d80ba015c406883f104a10142d283b90b7a1c5435d5061a0b6152402e805700b6155c3de883903ae08bc337866b0ce636f436986bf07760d8c830843f20c703ac14a506180b20174211842708c620aa82fc1a30991416e2ab905aa0bb35bc116505ba0b6156440d505ba0b6152402d805703ae08bc3378dbd0cea167414785810bcd416e2ac87b6a0b30a04157505783aa13aa82ac18704ba0d2a3e8c7d10f52098c3c747d18a921e3c2ab855920aa1ea43eb87d10cde074c37284f106ce1f3a82ac54900ae016c2ab87a90fae074c115505383a6154c7bb5051849607fa827c29f03f941362a584e8a097135c2ab84fe9f2f3e5c2a050498aee3e6c2e150479bfa0132636c1b718d9411640c8572a08706c412181e8a08313e40eec1bb03b93dce0be8f72a07f165c1aa903d89c200926f1c5a11bc540ee1a783ab072d3f462878fd0a07301040ee50378282359281ac3f308d61262819c55909c60e7c29f46878d0e40cc49781d5127d40ce0e881d312a51a1e48f892b03ae248214dc55f0bea1cdc34386eb053616142835031807601e2817c55109d131062d184cf188216fa816c5511aed407e09b901e9bc7378c2f94fdb83623f6a815c6070b853e3e7c784b0a05311ac0925027897a17ba812c2971f01408e0758440a04316342ca82b6a03f0894036501d84ca0c92319c137015201ba078c0f10c66191280dc58d08753fc601880a91fe1406627e90178b2210fa80ac2990cbd3b1e763804aa0270894038433b89aa13f2199c33b066540462af8504a01f157c1788faca01b16fc6e8829083c706dc0f1500b8aa6075c14a90098ed613c270ac23d1c2937fe1028dfea00f1cc471e4fdb84063f6a802c439084e1272801c11d05020b72800c57d05212ec6389867d0ebd2eae5d88baa8e5b01643964fff899e13a273dc2431cf53ff633e82949fe304dc7f84ffb8b4217ca7fcc3a10a7d3fde1778dd29feb19f41474ff383ae154c2784ff186ae01ba7f0c2e71fc10db6017804d06da1aac30847df8aa61f7a3f8c5b505721fc275fc2791d7d3fbe1338324975f080c1028bae9fdb3e847f5c76b051d3fa630886ab06d53f9e2af85f29fcb0c847f1c6a70e792ec61018bb09fc304740a94fdf85ca0d1a7eec207040a32fa78ac1611e293f6e11b81e29fb305e40804fd7802e00740118d6308793f566d083849fa30fe41c24f7b813e02540d64f6186a60e9a76cc23b0156385a723c1c503f135ee17385ee99830cb419a82da997302ec0a1807886c30d842cb4cb1811e0d4c01f8024995b11ac6c54c6d847a07c2635c379007a1402631c101056d312e1728f7a989307ec00d80a298831c4c37484e8983f154460f4c3f8b6a14ac2e84c238b0a0a4a60fc36709d12fde2be85be97eb1c042bb4b9787420f5a5c1c7290d7a0ef25bec5e9073a0f525bdc0f302b12de623a848508b91bd623d872f0de92db62a981d304c208c2416c2f106451c3e2ce870e90331b9438148158b661fc62fe85d28fcf36f414746578cae013a3f1c4530ba91f7e0e984f08fb310142b847cb899e166c6bd47c780ca018423847ab9ace17d23c8c56b0a8d1dae37686808ebf09e4148439580be01840ab41a985d2017c03081a887270e4c1ca800e8e9f166417c87208e7f3d842f3470f8cfe38c219cced90a850b16389867d1c61006600c82bc83bf166472341a98346055200ccfd1013201940088063003617f40fc801905d2318419c832d034606a40ef87cb0f2207643d582c503a63b343ec42c580c60b120efc2e918c2068c2fe805f00c23f4c2f7815701d6152413c859d05221a0c6de81df0bba1c3c2f342c597ea1cfc1628cb1172e081c660473f9972312c14c8cac8e1f11dc23a85591031077e2a4859d0fe220b42ef870b08f6156440a41a98fbe1f1c3f3859d04f606a414886830bbe3f4c2f787e30a92318a0d4c05f00c203ac0ab40198132006c0fc8fd1183e1cfc3a78fd30032004407b808f012e1d343a987450eca042c3af81df16da2dec387845303522fda0efc7450022006c0308c4116f2079c102876b187e312429281de96f7026c04b806116da1c3c6358443093a31b2387c299040a1c3a5b6c05f00c22df45b68299026e2e0c1968b7a983f1cfc7e98019002203dc04c801b03f23f443a7875304fe01843a687650522042c33d8c1f18461a2c14c82c89fa701940308ef898c711d42f34c6180be01840aa4bf580be018c0308bf518c2087c6314fd1812e00640834c5b8052))) (q (ReplayFast.packedGroup 6 0x416c117516583ae3fcc11786750de14176132905ca2c7074c42e516184ca35848afd1590641457640c85769df3047477c49bfa14207444df515b9dee0e121dbc405076d456630486a29e3f169478f515781c6040a8a0c54f0abe450280fc599203d4556132826313653d0623a8f4108b9454e13185728e0b09943824fcb84ca3f2a8a8c6d308bd453e1338992a29b3ca48a5c03b02ad452615082da9edb0b847b682dca28f16a457f4a0d84ca15ca4dac9b5141a099c4ca49b584ca098c4da51458d721cd42f94dd5a2163e6c6ea4f2982a6055c05d807c9e473ca4341828f0b0215f4791514384ca181a86cc54f21b14506131910c8693098c11442ff86920bfa14dc5ad053544fe13083209f87017c032808f01363f0a89ec28905b544ee0618dd6a2730404156513788aa10e289ac3f3093544ce44a8449113129fe53f8a8d09062a0a53fc487090a29fa898c89d08962262897c2e722420b74896c17502a539162cc8e44a2570b7416f8063051144a6030806305bd2376225844f11b931860478097035a3182893c8e1089a23e25c1c40517050a26143828900490ee623d83b8a24b099c439512388163582890c15302ae02ec0d64f298e3a3ca288fc0bf083d4476203847b0e65357e2418f411abd384e0238e12a237098c4e75119833e0d1a88bc55f1b5d41e6211858720f144562c684310ba1444e7f285f4a2230744147510f89163fea886cf9d1c79442e2af8570a21307d4883c523220b0fe41be4de3890e112c6f15079a0f210fa881c55b06e60cea82dd05b0cdd44060e890a0a1ff0094143903ea1fb075c6cf50fb83ae168487d4ebf84ca075c75f50fb9c7a43e66bb87130b0a3fd27f5c57d1fd543de01b8078a0af03ac22390570b8543d6212845c9643121459050f388f611d458750f183ae07544ca4b19a1e211dc23a8b18a1e32cec23d8b12a1df36f461150ed957e2bac1788b44a1d716dc2708596a1d3075c0ea8998a1cf00dc05e8078965b122c2428b2c9307439c59d84791305439e23a847d12fd439603b90e386ea0f624a8d0e312a211e454250e388ea11f44a750e1880612b258acb1508ee2cda593c5a1164d437e0eb8992964f169459350dd88ea249a86dc5a30b4a2cca4b3c96508ea259a86cc5991e45435e21384391b9e0d4c86ac03f06f5434e0e889d2a1a3074c4d150cf85020c3416d50cda19a25dc23d8982a19b11fc23e8b18a19702d47ed50c988fe24a253bd0c914ee11fc4a850c988f611f44a650c794f211fc4a950c5884e430e0208f45807a10fa6e9cdd302123d126c0c2611b01430614085b50b2d181e30385be8843108479d50bf85e23afa85ec5530d7126360eb81d5131942ee34190b6a17309dc7be4b2989162ca285bc57d051d42d60ea899aa167121c2f950b18de61c42795c1871e5542be13c85b10b1142b614090ab8b6e0aca854c1d10529429e17582daa14b168c2df408180720202851c1d7214309e4147436186be0d8284fc2e51ee90eee03583baa13b0b94140830305b9426e6b7822ea1330fa4261509785d60c8284ac1cd051d424e217812108dd42462a88c40a11f0a047c2508d85020c3c16d4d9d9b3a13aa845c44d0b7942261f4841ea10f063c486508580ca358c21c843b06a603cc01250838e7612b2840c90d089e238a590c48716413cde1ba8f36a0ff036407b507d8b32166c54b50118b4a40427a0c6d51e8141ee00f8ddca0f303ac14850778bf617ba83ac5ad05e217d2839c11502a941c67198dd11c7941be7f3903ba0761cda836cdc10be91bee2af86faa0d705e406f8124a0cf030c20f50378bb640da800c6b90e161c4c6de90010b7d4196267854b1f990cee292833a9fcf16a47f350619f4215cc1018506a0b736f414a50579ffa1c4a595c48b1655413e0b88346a08302740d64d9b9e4a366c71847318e6216f25d8c04107b117065d885c0a0771c5471e4fad8abe3eb281bc6b90e2638f281ac54b0bcd40be2af874ea03f176c2d08f229c8b39142e150138b42169c52a501188963c8a763c0af1d8d35a62d68d689ea315647a844a582c612927ecc0b5203d3ef62d490109db3015c76c441d87da107228cc3f90a313d6e2a59056806700cc8094ec1815a3b027abc0c51f453d262128f5a9e7b11d479e4f218a9a3c82775c0ad1dd51c9601487248e4316643904f2d8386413a756c041208135e61ee903a96cb05f481a4b5d82fa40a25adc0bd206118ce018863296af037c7ec482585e21be2407c1831ad5203605f8eac8e2f029c38b48018aae3d22234c17d08d11fde1288d788e5f11d423d88128d83047423846bb80b2016c792467387f6095405143b9880e12b203fc8250fa21cbc2ee83b90fa220943978b5b0bbe176c339905b075217b42f4805d00ae016c23587f716ca2d5c35d807f0d8202ec05e82d7068d0ee62ab854900ae016c3dd882f03ae3cb41dc472f8fa216742a4872f0d771f4441283b980ba015c2a4905b07720ff41dd83631e4241842f4805900b61aec2658441087205dc7068427206e2ff429b8bf88ce716742a488010ce6179c33a8f570e8d19ce2a4905b101a155c02c805d00ae176c5ad817d08d240bc1dd8363101e19cc324878b027e03ac21f480d9002120482d859d0a92016402e805716ba3d5c40687290e461af43698f210776118483083630f76) (q (ReplayFast.packedGroup 6 0xbfe8b391a1122507be121829905fe07ba92fc5b7056d46b626e85409c8307548ca42b39c8246da157c2af056605fc8d68100a4bb11cc7b9846ca4b7075c7f54e53802a394a92cc1d51fd5495e26a92558ab60dcc27e4e3783ca38da929c4050aed47861b98438a3970fec8f0515da2ba13c2360c3a10d8133961fd83f31e2532d60be91ca975732d45d58ba0996b32d41038205199132d665a820919c906562538194a4a3011405882350119493e011801b002a0b9c89e524d884e48527fdc4851ff5492e2d284830dc1346e2948d1a858f00fc21c427f85f209fc16352498b4e16fa237c0d901ba11ba923c55f0b5236ba8f1c06304aa478a027c0a7009d49161f583829f37130c06184c6934b275c4d281d713312a5e0e881d3152d3b567cd85768c67153c7af4199815204dc3198ed50331489e0169226a48700b40265241840e19720e2c1ff03f60a9c0e24293a0120a4a91fc02900d948f606880faa477466c07b523981a2044291bc569042a150291ac2e902a948ce7da821aa4630fcc2358f60a45f05ec16b81269ba311342d285bd1ba24442916c457024936de7da8db6a45716ec29846038472180a914c37b004203da913c20900953b8626383ed1dc14896014804ca44701ac445521d80264872164c27f059148860be8122a43f0104012837120712fe602d805917f113ce2799038a43b00841bd521b913a226424388a4a43317ec2654e3989aa38e2128c1c104a207e2890d12102e6054a7f2cfad04ce3f92427c8cd031e213a42cc8d91226063c42c4d8d849e39d46c6521787ce0f8425651ff8aae47fa90ac3a108e512262b084890be543e612c81fea133123c84c846c9fd743e42bd8feaa1f343e42df52138bd20cea908c3f3074d43ee2a790faa41f15647ba520d9ac610e239cc6f70e71482e1d2846c817305bc17e80b8a41311e435c50378b3211fc81b40b981720f7c33b520780822d927b2c3c31ec948162ac8d7aa407051c0924629808a18a28adcf2d070a456c01182a703f94806031825101453ba61c583af1dd1072610d81c90a7d18c606f8b5c805700ac31851ff89ae15028e0c0eb1eb11bd62a686f49fc73f8c8e051fd88f61ae28fdc11d23f30b9c16e51f7872214fa8fac455087547ce0858e60a3e309ec1644e27815e0644713804c9f373e6c2df45898cfa177c13d90790b114186267854b0e6a1cdc39c86e90dd6182483051efa02e14028f6c2630a9e443282fc51f23613f660188fd89c8717fc82f40ab8ab6390a019c0ab00652e5e2ac8b969e4311ec7904ad98bb62b6283ec59d20f90e4e02e83928cf3011c33c4f1182c23c4219bc0bf066d3ad611e8eb4a3d70e24017804c8cbb197430a804b000a07aa85ec59b217947a6256873b1b85479e23b870aa3cb377403a8b7aa3c7030c7154e4b9c9616fa8f0c24f1f55477e24286f882a300ec01f8150a3bb017c03283d6a3b73d8c77a83d0a32f018402f808f012e465a26cc4d906e213f28ecc2e9034605628ddc2892375475e213842b1bb946ee8dd8024a083024c82051d5804a04648954733890e1cca836c2ef20da38c28e4c27b239146fe0e891be9abf11d46af4ad98bba177c56c51d3885210fa75cc1751d7206b28e8c06100c60b828e7c2ef237d47362f58158a3870bbc89f507ba0f6086a5b2c0652385126624c8b652397060c16e51c985de0b228e3c249049e150270cc4d709fe38648e2c04109f93b0601a8ec09e37007c78d51c386a600921afc35f074d3c061598f01055d2cb65968b25090e2cea089c25703f503a6089815302e603a214ec5ad053947061778322a37f44fc3508e30a37b045c23751bb81e6046489751278b6e355c2cb4fdd8056013269fc1d11b352e5669f8b951fba32ba46ec8dd224d46e61308226a36f074410551b583a238c28d6c2b3233b038c2cb4e1989ae151473384fe9aaf0a0c8da4d558076386269fd1ad233917c66ab8d3f0be235528dac285004946ce5e68c591952346c32f8cfea36309640fd51af823611ca8d6c20904062e8a8d5cbbd1a26081c67951a99ac60094079843aa34f120481d51a59136122c44c51a385de0b1a8b3d1671206122c47c51a19216467e2418900a33b33847ee8baca33316d48cc519b81b603742cb5199850a0aba8cbc1ad02a146561628e3c9b83370483a45f99ace17e27fecffd0e01436e2df8e3d21b540ee81d8ffa9dbb0c1476e519385e21c828c8c883089a21fa8c7d009051d13be0eb84ef0cde08a28c6c5311a75462e08e84729a673444699856f1a794626214918786de10e28c2c90908ee23ca8c1c5b70a4546061788320a2ff0ff42bb5151a2a21c8a7ccc5ab091610947cc85f2a2fb0d9c3ef517b882a104c05150118b32404281ec06702b13fae7f584ea89bf137c81e445f8916117a6e9c36f087d117e38987110daa359c6e9845e8e631684398517984ca3584254832489df1b946de8295051e03ac2c284ef087d45de1b184409e3f112c78f5175889623da8b9c0411d5d45c624289089ca3394420850d18d52186a3d5c7ab0dfd2c6e0eb90d096132c242458b1aa2df270c23b89caa2db01dc0ac50b583ae42d286fc1d521bd1bbe08481528d5b1ab437750b5a16a279a7c7c4071f1d45ae35c91698d3e4072277c36309dd3a6e2428e9a9b8337048505167890a121c47b505b83ae) (ReplayFast.packedGroup 6 0x19a436e8c6d04260be42b24df5852e0a649524be986662f7a124c50317da09bc124852b1ec63b32407cfa517b90cfe19f81228f332fb41edcef325a10cfe1618f14854f41440628be7054b2f7c14b82a505420a9c14f8bd11d962f8218ccbed0a1e2fba0b9c4d70a0103fe5f6850f01fe0fbc75040ff97da2f7c07f8be90b9e143c29740ff97da2f7c0b98bdd06322dac07f8bd525a60fbc1ed80530c2a194c96983ef0092107c3cc849f0146096c5f0816125750c661f7804906324a6c5ec40ff87de01240618b6b01fe081c5ec831984b2144462440ff9bea2fa406192d307de0cfc4078bdb0c1e199407f8bd904b20c626fac0c307de380a407cb6b07de014c1edc38b17c6143c24b40ff836201247048df5052e03fc5e8829917c2096c1968eb4867f01248f14319809214449008de917b606cc5eb4173849e3bfa042c1b1067d00766ee8bd2803703140b9401180220124042824f1d2100460d8801b002200745f6850f1fa902165ea8b6b17ba0c641ed808517b2147c2b54085810a022404580490cbe405414b8be1101e0c747c4849f032e3b4c329850324813e261ed849a8633096412d8bd9202a2f82129c32b04d9091607280e70a4106c67c48bd1004206c40b68ec317d506c67c48bd103624adc5ec8bdf05322f845b592b51fa2140c14b82450092094c9598bdd06560c62959c021220a2fbc010856f2565094e126825317ba2f6c969820703c54ade9648fd0a56b00841ed837ca5532f847c68bda9daf15bc95c41b180420e0476b83f717d63e245e883db02da0fac5f38ef1048a0fc45f2805d008e18b46fc850316d62fb428b8bd918da06c42158bdb17ae3ab421f505f800a07c2823cbe50a063d8a7c4cf891fa300841c04f8980923e242db81049f13038c0708f0989ba165a290c51b0a42165a122cf0917de091495a82450466007c0fd4f09848a08cc00f81f9048e2f8494f824597b209145f7802122093bce01183809d270f841f28be717ca01947494ecb82d6011c7788c390c1e184c31a80f900121b4482f8bee98733bc48f58be306aa2fb428b83808da30f841238e1682cf2f840b58bd102ce4aa219fc049020105ce1278e2a82b702bc026404996d6012419f8be7013e0e2496a4049867e2f9c9568b6b067e2f9c77892c717b2012402c800100122f4c0bc817b17a22f848238f0880932fb40b98bd5067e2f9c77892c717b2027c3688bef0a1e125c5f18049048608f45f08bdb030614ec5f591eb1872129c7654049813e1b445f7850f092e2f8c19f8be71de24b1c5ec804902b6385c30991ea8da30cfc5f38ef1258e2f64024815b013e091470b861302eb47ac96a4173867e2f9c77892c717b2056c0b9817102ea1b445e84ef181662daa368cbe117a63e2412182992589197631f86d108a10cfe5b592c717b201240ad8bed0cba2f840ba817b03062f545e98beb015e01647788bdf067e393c5ee8be3046e081c0178dfa9de30f9c1f18bef1fa22f9232ecbed258e2f640ad809f0122027412192d717a205e40c0817317a62fac5ea8059015e19745ee8ef1256e193477952b7a58e2f64024815b1f6618945f283e717de3f461ac8fd09de30c74778465da5ae2f440b98bd5015e4b1c5ec815b013e0244103831f0cba3bce77981968cbb4b5c5e8817317aa02bc0bc8bd300b206045f592c717b2090c024815b0c9a194c312865d0a064ada96bd2c717b2027496c820725ad4b669638bd902b6027473d80b125af3bfc5ee52d59c9a2f8a95bc3e3256d4b4e0588b6aa5a3145c0fd52cf87ca4b367558be4a59707fc964c51717d94b1e5f6809f17be145c8ad52c580b219e2961c25100b62f6a960c0b30c51041e0bf81069d0f08e41238bdd17de03141f78e86a57f0f7495ec34f07314aee18f8196a33b03848ce52b99da62fba95bcf6317c94ad62888beca567360c5f352b1858604ac09152af82c208e4312423f80b608fc70b52ad87ba0f845f28bef25323d8a955cef71b053e1e1aa8f86a5532d5c5e952a7812602542b552a5820e2f42951c56f17dd4a862b78be6a53f0a845ef41e380b6078a94ec2971f032f6c7c08bd2a537081c5b546578002002c32b52998a1e2fb294bcf4f23e14a5689f86a12221322e25584a3191532562538c949593154c2a88a28954f2a9c17c8ac8a52702bc0c84c39a52630e41d78be6a5270ecc1d58be4a0bf0fe482f851f070b008c1c25291819619e27e0c0a71f814a3e6678cf3040a2ef2550c2ef05e22a82946c86d10c6063c422528b81ca048a4c6c99d131a26da944c555045d451e2d59146a50f1a9c72b4f8f88f63e3a258c40709614a16032806300c20b8c2ca8472a3bb156c8ee528380be018491a51dd86e647728e8c2e523a13e7e2a78f9ea5030a048e8527f85f218323c8c09b013201940318790a4fb04bc0c9527b80c6018417282dea4f3008c010828aa02f0dcc80b80aaa44311cc910846ca4ef179492c496792ce11f423c8ae8a4eb0094090912aa4e7018c0328ecca4e311f435c526f873a0f42936c4811e8507b63748ff50b0a13b20d8c1b1040a07b2935c5a71f8a4282878c9a3151e074c4f050d3a1e2434c51d4d758a9635d2934c585051d499e08e909ca4cb152c7f5525b8aa6496a78bc1a3098d0f2e1e58f16a4c702cc8f54e4b8b4e392a930c8a303ae245a8d0c0bd02b1)))) (q (q (ReplayFast.packedGroup 6 0x12448de46578ab23fe231ec0230436095481946398c7218f45c68205191d18f61048203171518e66448b89040e321a313c54f0abe41148294565880e15c228ac6e90cfa308c275445f9a0233741028bce87b70dd421f439b8afe35da19fc47f1ea90cb613191b68657152c92c4319a2be15ca153c021002e03da152c06507e63ea2024c049182a301410e8c1284b317a42f6834284a72c8c2438b38849f16342ca82b0849746c42a042498bfe0ba47a342418b6a08f65ab82b0846f152c2678571103213a2113c3f7036d08862aa806b08fe426a0fcc2271d460a3a0f8c55d23fd07ae212845e83d319fc88041c185ce07020f1c54f0bcd070e2ac858d242a3d0c08b81c283833cfc0e0918a8387339424d41c1996a44d20dcc55d072220020dbc183093506c65cb836f02eb0094272821902cf0e84773410d80f202fc6d840ffa276030c90383d4818f02fc03c408b80ee0dd41eb408581b2480a025c2e9068d01260248d0304423322024c225043e32f200ec56b07ea1512005c05f05ce002a008c0bd1f49002e03b91d4800b0e74001c5591e250006000800317b208dc1218bdd17c2094c5ef40038002022c00e808f16d601240018be104723a1c5ee8be7054a06c2000c01d000200149568f94800b0004005801d018e4b340428bd107ca0f8c002400b8002007404a8093009203147498be717de0f745f283591d7a2fb2002cbef00222faa000c00b00022f64001d29f003a024c965400181fe002c0428bd1003a02945b5804516a62d540868bdd00060c74000860f0c2a185c0ba86530c0a2f54134815f2526065c2a7862508fa016439f400181fe00740528b6b0096059c000800482eb0cb45ef4003821a2f7407f800b0006001400e808517a2057c5ea8f9502da2fac005856f06323b5a0b3c01d010a2f440af8bd51f2a05b45f580a516d647ac7628be2800b03fc00e80a5012a2dac0228e171bf638a400281eb0a060e0a001c08517a200740528b6b00b601640438bdb17a64094001410d81fe002c0428bd1003a02945b580c117aa057c0018bdf052e0cac086805b00b23e02086c08517a200740608bd502be029404a8b6b008a37ec01792d481ff002c0428bd1003a02945b58045040e08145ee8bed17ae2f7c06280c106562f9c5ea815f01fe1894307810c81ff02145e8801d01822f540af805b00b24a7407f410d803a029404a817516d5002e0428bd1003a029404a8b6b008a2f840b5800b17ba03145f3816717b20a646ff8bed021a2f5a0b3c00b17ba059c5f081b196d60074153808517a203145f3816b014a0114724825117da070c5ed8515047e184c61c400b82ce2dac0058209040e07045eb81b917b1002e00e80a516d602145e88be102d6002c73d8bd88017059c5b5800b005a2f5c0dc801d012607e2005c08517a22f840b58b6b008a00740528dfb02ce2f840428bd1003a024c02d800100162f6c0d88bd7037607040db860f1c12078c6f68bd883c70a640f441c1803a024c5b5820703f22f620dbc01d014a012c5b541b182ce02145e88be116d608240d88bd905321e4a0d8d2c302cf02145e88be102d600740528b6b03620a5c0b38bd903c6016c02e800917b62f940e081f117c6481c5eb81b717ce03145ee80f981f237f491341f183c600240008297010a2f440b5801d014a2dac0f88bdd018a2f9c1c48fb7009907c60f1805917a6016c5ed8009052e02145e8816b003a2dac0d8804903e23e545ea831f01f2395431e812b0cb60cfa0f8cbed047a3ee20f1c297010a2f440b5801d014a2dac02286251c2e193431c81b7010a2f440b5801d014a2dac02281b100922f9c7ca80c517aa2f74705831f1e222f4c9589292836f0a945b54167852e02145e88be102d60074052809516d6011473d8dff040e2f5c5f68bdd018a2f9c086c0ff0c4a385c33c860f1c5200348f581f117c6140c24b40ff803a03145f3808517a202945b5805b00122f6c07c8ead0c762f8c30a91ea803b043400e8be701fe02145e8816b02ca05b45f08bd317d601846ca92a2821b00745f3824101fe059c5ec823716d6081c969810d17c600bc1c486290cae0174823410d86a20df400e8be701fe0fe4951401d849e3aac5f283eb0092078c1248f8d17b6059c5ec81b7048203fc11b8b6b040e06c470a86591c3a1ac410982c308360ea41cd8457021a00720f1ceab17ca01741f5824101fe059c5ec823716d6081c9698049049e078c12592a8849f140c922424b848203fc0b38bd9046e2dac10392d3036201246fa862684932f840b7816117d6364c5ea4241a59e2fbc94c8fa682cf03fc0b3825917de4a847468bec82cf059c5f6423d8a224a8a0b3c51707b503fe5ee8bed01fe2f6412585170f3103fe07f8be717ba0124120816707c20f745f78be5049e0194051416782ce09044078bdb047a016c5b58bdf01fe2f9c7788bdd049201140248e171c5231b414b856517de093c74780a300320cac93d456597ba09244078bdb047a03fc5f38ef116d601140b3805b1c2e38a4636862d0cd218bc34d81b704de09342b2821305f22f820b3cbdf17ba3b7c0b342419d022f7207fcbdd00922fb41f5824117b203fc13642418496145c62440ff87d603fc5f780491d162f6c1208f57075209240db826f049a2fa45f083c107922f945f183e5069e0e6435986b51c52) (q (ReplayFast.packedGroup 6 0x2aac91387130cfa29bc4df8a1a8df3287458342c985f2359c34586f909020b2250eca7324b62872917c5ff0346012a65ec54b1e9906a60d181a9197a3b8a913c5bf1c7a169c5564b238ace15a4051402d805a2c8a1f8c56707e23c4a912ceab1e25162626785a30b321622785c20f02cd11be2378e869a4f133482641a7812a027c0d34c199e160d125dfc56f177d305e6938c19075a0eac60b4c199a4a0ecc60c4d27983634bc1d78d26a417115422050d79bba48d277cd0d71df1480e2418dc4a4030e8477c51eb88ea492a8f4d0d71e69479e01d837aa2432d5c89051e3a4f22d328eac595169946f68eb8152a25b05ec89651b7a4ee2f528d9c2e9241d46c633886ed0a96356c275820f099a15028cec3fd0902390a8c7c54b03bd350e05f841a98ff352c6a1845b18fd05d61b7837502e912ee1bc8c6b087d06c60d88375172d0b7e21382e7023a3be425d853705bd12ee173811d231635ec1d284bb0f2644aa8c3c3fb0935460e2ed88e8859f155c6bd927309ae3994167810ca02b0e840b3922f08e10b3e0b3837704320b3c80a51759a7a482c012417586f648540908174a2cb3a942cb5159a03a4564791515f8ab23c9a0f8c20f03e135f62ee8d7ca2a3017c0128d63230d03e605880f8a29707d48c1513ba33a040270dc55121e131662ff82e91c3511761d5845c853335048d98cff0532316289ac2bd068130ae0f3829a98533d3448c4b7598562dd41028c28a03736cc229901aa0070b9c8014c4580ba016462251198dd219f49348f5aa1e317748f34f5584f23d52875c483077143860b18192a1a716cc2ea50c98cae16447a150b384122ea284dc5951a7a41ee10c82e0a0cb00fc8a550618b3641926b2c4271ac9416e2cb82d92465411e29f854504aa48ca822ccbf0b9e331280cc55b06e64062542ceab10011f662a687d88e2f0eb438b4a81a1a643c253fca7f15022a125fec05700ba2ff2709c0591c25119e23383f306bd2ae62d28ab8981b016c02b805d181940966b1843ea02b165c69ec42f085a00924dccd3d0ade34424ccc99904ca26e2800c4cb02ee130a7fcc4d718ce2f9a7f6cd650b2d3f5623d90c89adf02546b7467380c619ca6e4c0591b913f462218e809f9705ec16a928a9693024404f841e95032a4c2458a8096532ca45a442c5858a16f27dbc2e505b53ea60e981d513cd3e961d18fa486270c4c1448f6c9f4b123c2384d0f84da343a70bc05b046a385a7cec0c5083d3e6e46e88e69f2b163c2c985229f230f5481883d0983f133c60f4f8d8742000a7c4d1e10b2202aa7c0c55d1e2d3d96297904a8f97152c3e54f558b4e40327a3c4070aed348e2cc90008a0b1614282470d899a1c32685c3f5074d0c562f583eb062931be2a58bd498cf15a47894c5d83aa2d5254dcf771535316e0538c5a815302a40384c439a3e342c2b78d2296ff152c4e2465f98de31746338c430cbe2dfa083c0e1020d1116212848b08893cfe17c86f89573169c2d08ab89e732cb45a24f29881610145864e8b82ba3a2a791c54f14193c5e2d590b29e2b0ba488c4f118a96491a77fc15f25253bce02d92509de30eac95f4ee38bfe3c5a279c4e1246d06fe0df84f29dbf029c912404f8052013a76dc3e91ec91ad60a086b49daf155c7714bf980ae2fe2094c17902510f2e05f83ca89330fcc24c4ed385ce4752765c59d1e453b1e2a78fca9d7b154c8b247b58aa61ed275ac55320b53ab68ba89089d4711ec79c4ea1850643aa749c35123a510661f584189d233aac72783d49d1f0b948954e8d8b3216745454dcb807a372a745c0a924f93a1e07b803f1ed53a060b2923c9cf7087c91f4e1d808e05ac3164e15807a00940f083712419382601d8353078e0dea198c2d70122024c83d432986520cc42f74dff88a617ec26146ad8b16164c34d44df81ea03cc26f425784ae07fa333c667059912c623d84b0871f1ab41c74dfd890e47a20a5c14b07a90b2616481091e6137d62af8fce9b2b121c93f4be58abe2f926bbcd9107da35be048849a993732942e78c9a8d2f05dc34b45658a9a1592681c1f50395339615c824899bb157c8308fe6997b17fc1748edb0491323e23c810b22a132267ce85be8ddf03ac3774c8789aa02aa636c55f0e4130e62d085bf18721c72624c54f1e9930e635391809847153c3854c1588a6435a609c427218a3aba602c5250fe10d262a7834897df3e6c20d84c28b1331041b190a50e2616243884bed83ae3fb25f5c06b08fe35bc118462784c6189a5f4c2e7023a3ca239cc4cf1fce1ce47de4be78a8a14fc12a856a97cb1eac2b84be38abe08da333c05b0ccd106625f8418835b03040d64be1a4f23bda5efc21903952f762298f6a97b713d42954bd989023cc22ecc4530bb12f5e2d381de82e7155c0b94bd583aa2e2a5e9c4811fcd2f462bb86090d012e2e2ce87290bce1bb43418b8a979f154c0eb8514971b154c0eb86e90cfa2e2e93484ea8bef0bbc2fb4b8988f643825b5c15f03252d5613d918e96a7109c1d0925d087d04362ad8173172e00e40864b4d9dee0df2591c15f1d8d20662ff8f26901f0fa41d3402b819a00aa3ccc3e31f211e4e0aa803702a51cfe01e803902ad15fe385857f09d11b7606c81248d6b03640b8812480f700dc03d469b9dee0e02277c55309dd19fe5898555146d19665968b4c8923) (ReplayFast.packedGroup 6 0x257a508c5a10bb638f40ef8713142242f42a8898e9423265c2aa89c4933328444cc41cb8b2e072c6b15217a42e21ca8b7c40710cd28461338a10a28b0e74051422b84c608aa869c54f21a543ae01c8274a07b45148b749fb93fe27e487589fa96ff40f41184a1184c628424bfc54d16fd25de954897f08ee25da954c47f08f22c4a925c8bf089622ea67dc2bf19f5485e436844b10d1451623a847b1381434e1318c88944f153c2a68a2693034adc4c047058a9e1c1267dc45519f53e6e47790d29e733e6c16e4ac995923ce2844c57b1b393e76266825487f70fec5f34aa78abe3c8a550c54b0a9e2802423c88508f2211a176c2ed15422a9a79ccb1f0aaa291a5a2c5db0bba2d1272fc85708fa24425d3c60103420552356c6ad174d3566591853e98cf153c2a58a44969700dc063453389ca14ca18ac31507052bb62a7854b110d2b7626e8c671b5215123c8c791087d18f684483d68a673a942998063196510b648d855f12390e9608e842d074a11ca25acf7b096914e6271863d16850bb656e8aed05da2b0a299cea50a7214cc04c8b4a965b176c8a2425384a62cb212ac5591dce095429f4b059ab22c123c8c5910f22358a586c47d161936762cd8d9c91ab008479c485590aa23525a0ce5f16813ce61d2922097cb16a45f24b4b89c632cc6d0856a96870e7c7734b3589c6151a599c54f0a9a152c512425384a62d0c2418b32965b094c5a54659965a196479c848316692c2e2418b0a9dc33a9400e4d498ab200725e5c5591f863a925d4ce831f392e965d28ba8978b3b842654b7388b62f125b8cb7104062dca5e1cbcb17860e2c1c38bc897872f0c1c68d469387102c20289c2883f01d420f4bcb9a9235441c48bca960b2bdc2038b04a1a7236c20388e0a16711fc85e4f9b96ae0ab27bcc55907ad388e24988ef05fe353a477c40b080a23ba5d3ceab174d34ee7558fa7100133ee60d8d3a99f323fc484848b1239306e60d8f9a99ef492c4394ce38bfa434a60dc8dd1c4518a69608629014e306a5d3cfa70a8d2e965d28ba7071633da5d2c38d070e2e9200ec01d0a813316755850f1001095612a821a996715042a180651d492ebe6598baf173a081c6624cb399c642cc6594ba9975233e41c48cfa8a27144c5a64d37815e065a263c3ed098d34b669b8bbd071234b2711c911089223fa18dc0a11c45060e0c181b701420c6a781cda520cd09361a583451ef2093478150b1a16216fa702c47b08ee11fc4bd4acf912e11dc44d4a75889a23ea4a6c94d08fe29d249cc93908fe11dc49d4939927211e45104a15959e11fc4b149cb92ae11e454649718bca396413081d11429257623c847712e124a64948479139525660e6822e8aff4aa44ac847712b515964ae8479157512c62df87130e2a1ba42bf43b9880e15342b284b1077215dc90b823b02c6381295fc47b03bd47be2f691ee93032cdc23c8980a56b16ec29752af816e381a4a6c94d08ee253a0f7c42503dd287650e83d2a50b22542268898a4eb07548504a0984c62822254c4a91fdd421e2948d3a89b703d407984da820b074c4ed410388f62f5a074c103020a0384074496fa56a25ba469c853210e234a8f5c35b08713ba60538ee8888b16ac2224cdd8b52337273dc0a71cf50e6e2bc839aa297112c8f54195816e06526dfc5ff1b7d44f6270914a9fff152c7ff4bfd80b22ff2083c2ab020d374e2148dd284830ae4120457f8b3615fa6fdc0451bf503fe03a80fe9dd300d4774439b8bc20e6a894c0b5255d06c67e981b0a15f4a1493a41ef8b3a42ba0cac163032905ae0b581ee8e1f177c3874e198aae3862268d12922790d961b284d109d129d623c8a74a57716348ea50f39d560f4258ad0f316294ae603b8042a56f11d423e897ca56724c423e89eea563068c8ec80d924694a9617c8a589d9711ec7654987963e11fc4c34f6d823a3db2647c4250916323a587d2a508fe2c3a7b7c55b1edd249695892b312494ad623a8970a56711dc49352b188fe11e44e0492b925611fc4e2495f956611fc4af4e8781b23a1a6d5c85308fe23c26b5cdab02f635aa594c5950b1e391c7ca4b2196422ca2595c1190049047e08f8b2b08e2165465a4b2b823e11ca129c253090a2caa956ca2908f629027eacfd5138611f44924a1d802e01e24e3c2e5143924b6496847f138d49760e889bc8c5749746e744c98c561322954c47f08f22aba952c97d08ee25ca587c479161d2b6e56d847b159d4a8e2d085f4a54300e401e8158a53f13541a89106921f0dc4487529d8bfe35fa197c4091c0d0c9e193832e921f13541bc925084973ee4125485590aa063c4874e7782f639da7b7c3731ede4782795cf2b20054a6e2a891fca533004c03e5293a36a2732594cb29166d49fe3c9807d246949f60cd8344839307242a1525d884e497293dd0df134149e601d8158a4e7109c2cb5269858e0092928cd63224d0c3e186830f0145492e2268868a48f0d448825241893605f423942c7858e10ea370c5a108ea1214370523f9202112c4894fe189163fda795cf2b1fc148f62ef90bc97d715545f5523789ba466a350ce310d42395a919c54d21e1489e24783a308d93e3e5ab82b6960f137489349bf8a9a3e3a37cc6f9137e21fc87d889485bf0b7c7994a15827608c249bc93708fe2852555c2bd1a75287676e913c937f))) (q (q (ReplayFast.packedGroup 6 0x247a4cfd25b1e9a379c0ef498f926640dc5024923820a154419589a7124315442d08f4d05de450c8ce432b928e40dc52f4105802204142a892591292295c23f85df03be16945314105802226b42ef89230aa212c47228363088e26748118994820724840819277131e041452685a70b7e1c743538a7d05e244fc4ee4103820a248419585a70b7e1c4c33e927513ba268c081432b865629324c7c1051242004455185a714c23f1493a4105931e11fc2a88921020a49644a289571c7a0bc438e86a7227e24ba4c7c5511242012c7a68fa8820b2484008810524ee11fc4a441058aa2248492c89210aa20044082804a924324844cf925b131d24862a892c512423fac4d5847f0d0d26ae2a88f4d09620d9c4d5918317ad24864fd847f124127ee2a884b106ce3d34539429da4d609e48c9829d23020bc44128dad0ac205b48658e4a89631664258857b0af23f324fbce3d0e321bdc4e941ef899e07ba4f0c28124e527662ed870a93ab496c52049d3899e3ef24e2ca7b08fe25524d1c5530aa227724cacd230af2160480642c788760b1c9148438931713945ef48d5884e23524b7ce0512dd0e6e2ab839a89c31384681495d88ea25724bfc4e31685257e2a6911c8f8f16ac6ca457d806e454228ac7c722e911be0b28e12873702847fc43958a9631721a3c5ab1bf907ae2378dce8207074c02540cf84c62faa021c0931d620d1a008d2c5019e00440218ac924b649644cd404b873642240ef4043914a00460678103258a15f487d801112be010c4c78a231c8227e484e9267021207aa021d2c5002243ec02192d51329010e962895f1666004487d8e3d0e361b8c38986e90b4249dc72081d51d2a145427884cd0b0603ac1b18f590882111c02189fb13f9010e21f858d05d20e547ac8e3d0e261b5435783031896427408a848f021208640f28fb9204a397412e804300ce050c039804b164617a429f839108c63a8c519495f8022274c5998a7683d7288478f8a1e802343ec71e871312be2ccc0f5898f1c8207544fc85150606312c075922f002247620f5c2e921f6216c87d8e3d0e261ba493b8e4103aa145427880eb06c60d9c7ac843f1432285c4fb859503d5257e87d895f131e2ccc969495fa1f615444af9037123d257e2a890fb25a515f606792c50206225c42e88771c7a1c4c37485a103a6414c8be902d099a16ec53885310b6e098c8f68e371cb9033e96280cf123112462be87010cfa4442067c103258a176c2d08e3d0e2619b433e8491110e257c599889f03be033c4e281d1236a25fa067ce3d0e2619f496285bb10de0a5c29880ce92bf221c2db8e3d0e2619f42d085db1666077c49590c7161e444413b852d89ba49ca248c103258a257c4c592c5166638f4389867d0cda16842ed82970a5a271424881d1236a077c4bfc97f15b5124653c8491151d14b62dd92c50a5a2ccc71e87190c121c4c33e89a313aa033e0d182e902560c740e89111052a323406780eb02a62d5c5d08e551899268e71e87190c122a5453781a914f1262e962810312be38f4389867d0cda16842ed8b3303be24ac86381d1236a28544bfcc4b041e0d224afce3d0e3218245218a25143606a62af87d8820706a4962859912be27844bf89d90bb638f438989a30bb626544c781031315278696281a912be27845648fa914762acc398925b0e3229f430482489567496c5494a3b87364ab45c589e693c34b140d4895f13c243ec44b85a112be38f4389867d255243ec2ed92bf1139278696281a912be38f4389867d2552176c4f091b713b9278696281a912be38f4389867d255216842ed92bf15023fac4f0495f92be27144ec495f92be38f4389867d14762acc5124a3b9c7a1c4c33e85a10bb628ec2aa92bf15022a3c8508ac0947728ec23d8a108493098c7a341a984924b144ec85bb057a06a46d5424984924b142dd8ac71f520af42988cce958f0924962895f95322b1c9608a468e6316fc92d9012849316ec4af82bd035306a41248c59088e1cc24afcf57258a16ec4af81d3057a48ac6674f578b76426c8c882bd04923164398c2eb0e6212047ab8e42a13738f4389867d258a221c95492d29fab098c1184a1196663d324d1d0fb2136268a4ecc99b13b2496c4d349d39faa28424e2c9d3138a4b5623d8a1094ef3d3492c8a76956729e48808ab29b5725fc71e87130bb636ac42d8b8d133e42cc49052d3a4b24b467a6919d925e11fc4ee495f92be36ac2a488189b5736ac7a649d593aa41bc8ce910aa553154c954855124ea2772967cfd3084e449a966c54d1451123e1408f8f05b90e8e24783a31e69131e26384ca876f1f641db91f78aba47da965c901089a23a2958c5dd14714a668a482b6a4ff44ec1584dd9814237628ded1bd087d136e2c884db087d41fe21d82c720fd47f694c90d6a257068c174927e9a070a0c68150d783464ac486b41f383e6007284dd1fd133d09360d185ff05d20932561c47b1ebd2ab6561844f1559124623d8f4c86274a74173811d074a4194895909b09220c4a370c40b0dc14b262a6854f13b94b1e25f8c9ca58b16ec8258cc50a5d4b0e0be80a2a583074493552a78742195c5f392a707de3e4295ad2b520950eee23f83baa56f362c40051499f724522491c47f12454aa62a8855313d5257e71e87110b42176c4af8b3303bd257e5878a150592) (ReplayFast.packedGroup 6 0x3d407980250ab205d42798ea51c7e045c0c18427092608540c2814716920f6210ac2e90ab24a0c8eb81551b723c6410a926e830716ec89b4175896214e4025928301ea03cc0128ea501d6045c55c85bb09ce060c2138433092605d41ff8435060a027404f856b064d0ffe925907122610c9e29485f0860b12c402582e901d603cc07a92831d4a14e401281830ab2045c2dd91d702aa36e410a83d1073a028c8e39134830716ec2dc86770e221c4c2ac8ab9208e3ed41d08cb302ea157481d8a7f171a159208bc04b250612c427382eb060a045c082830709ba14b433b80951b720cc4389897f1f2e157439088a5171a223208bc30505d62ae4025928309620ba42dd831b1bde060c19380eb09be045c33b87130cfa1a340ba900714fe2e342448e9b13fd05d656c817507fe463c7aa847515190c9e0a9912d23ae47d2182c04b250612c417485bb0b720c9c2ac83050df645b40a98e2f02323b8237dc0f301ea3a946a4821905a61a166b19164864f16ec2dc82eb009612c417484e70636060c2ac8539064e3adc33b90c90d0a1bec7178db702a610cc8438c6d247d1bee2ac85431f2e16442728f3708aa4212377c3d3029a10fa342c71311421a3433e8b8d0912280a33bce3d0b8616fc2d38aac8c5740cc7c585e184320092296cb230a5916261d0918a8acb176c74d81ee8a5b15647c5853f042e4512207c3a10cae1b0408f918684ab27fc3d789e915421ec4502840f1405045e2ac83a10cae045c5918be6822f0e8408b8470842b156476d8ee704aa14fc10a8e2a8963139c09a44899c661bbc8f8440f9c7a1c446b385a1091241bc2af8dd50df605bc644840f05fa19da1dcc71b0dc61c6430487130d5e3c841dc43ff93aa2a4a14ec5e11da506c689591fd1bb905d62b28a54826b076c0084121874218aa082c4271fa60b942ac8f43242a36240ba81211b2202fc0d8404b820a012c09a83ff24b622340258105026a0ffc2ed85a7020a16fc92d871d0d4e3d5414e854b17ae04e4416887c853b496c2d385bf0e3a1a9c38886851ace0a7449a43ff8b4e16fc38e86a707fe14b453489e70b7e1c6430487130dd2156479184b11ac215741d083fd0cae1c1c1e8452d8b4e16fc38e86a70e22359c2a58f4d08f214b4412918120ea1204132855d2192277a296ca650742109c79a8409090213747f38a6687ff25244ab918104ca24ba09ac3ff24b627d41ff925b0a5a012c65e847913da16241d0842708da137424081348a5b496c49843ff8096166c8098a55128a16fc2ed854b0e221c543858d6708f214b426e83fe8e0f0d8c693429d92861dcc807829c8bc3086426844b18b7e496c38989cb096105d621381751b6112c692d90bd0bba2a32195c5e10bca463a082c7070962041492d8a411286152c23e832a89631c1c082804b0b362a4c4ab89e70e62153c23e871324e212c42ee8363151a2e5c6d88b4b1eb11c1e383804b020a156440c804b2026297c2ef85bf231e1c4c4e586e9084e0e845a9922106c6007c7ce904c83df28f44f78a2d03de28ca383c1050aca42d49354565a4b627d2271c55d000513367fd91f716f1073e2b2847d09c504160828e3d0e2619f40e784cd197a254493a8687925211f486e44e989d211d423c893c89d328cc23e893a899b073c08284cc89c711d44ad44cd997a4acc87d8950839f012c0e784dd0591073e02583a10ab238f43888d670e261ba42d092a70b22133427184e51e8612046e182eb197a1794274836316a63de421f82e5006e42ba09ace3d0e22359c1ff925b1fce27ca082c5db1c7a1c4c2cd854b0d72012c08284dd0426073c23c8589026a1a1c92d887a8d0f0b2452d4589809614b492d82c913d914b652882c9884e10220e7c04b039e04d416444098cae3d0c2ae91a6859324cc87d8946826b38f4389868d0e9e09fc2ae820f1f1504162ed8e3d0e26166c2a586b900961a3433e8213020a11e420482c90ebe496c09a870710f50b2671e871113ee2a241648a5c881338f43888d6700960ffc92d89f30b1227a21ffca5114a63f9c213926c8427156440c4105839e139c109925b0209084e4aa902f128d073e49890fb12890416498892f0d0e49aa025c4e70096040c0e692648097152c0828a4d0b4e040c0e68d7506c6040c0e6804b129a43146d38f58820b040c0e685511fd6154408181cd009611fc4ab8103039a154471e87130dd213c41b38feb1295040e08192c5039e261c0e792c5020600440828ae714f225cc71e871d0d4e1c4c3368a2512e224aa0e7c105258a040c58f92c51421041608192c51242261c29692c502062484863847f12f216942df871d0d4e1c6430487130cda1e143c3854d020a0b0c49f82651ac23c8c80e8607076a10241ff856302c208c4797862d039e19a41094921a58a040c2a68c28923f0a1c4c5452d80224b1408189690a9a40dc57741058e22359c389868d12a625e44b191c91fc23fdc0848bd912f9040e081889724b62202081c103020a0a042a8891f08fe11dc490925b12463104140893b128216dc2964923a4b60d9c49b492188fe15444ab894d1c7a1c4c3748921188213a44e284cd0b6e49ca490c3671295247e4fd8551065712c41b1899501d63d6492d8f4d2562267a082c105123e154492c832b1242255c7d4847f0095247e491855124b6263c2ef899f08fe)) (q (ReplayFast.packedGroup 6 0x157c17e8aff043a0bac7f289bc843b1cf46e08aa9043a2b2c140859d2306285c132854f1e46456438287010cda356c118820f02760b6c173896c900f0a048a4848e8e7b497450b421d85fa451c13d82ef100e41b42fa87350e7a1a3435391a31cae087450b480785fa157c57f46c396060bf457f89bd0c4e285a2d6c1d5096d12462a9915285fb26f450b8a6d05fa2bf42a98a150aba2e34380915285fb28542ae8a6d05fa14944de8b01142e0ed62a790d30922454a17eca17160626f417e854f14da16742db8a150aba460c13181d123da2c046028ae50d422b2c140925715e2033c4b682e7076a15d67cf8f7d1ae10ed623d8db315f50bf650a855d1012201c8c18aa9142e153c4de826314da16740e891010d0219ec34186710c12359c1188b030b5a17d42f985e70aea0bf40b783df076a128405686c2942b28545808a6d142e286c92d8afc9437155c9124a15942e26f45368a8515fa28641078a14943307541a4866f1b7a1b9488885851eb528564de8a6d150a2bf426e91831f16151c5788c6f08ee11ec57c8c1515f526de13390be931f263c4db4a118856164422083750c55283e21485950b1a4aac1be83f71bfe3dea4dbc9b704c6283a504c2bb0b6a0b02162c87310c20b1442e4a058b2e3664072920680a702bc0294a038bd20f624ffc4df087d017e02f806507a927ee79b8b0693632ed45dd845b17011b064d88b2116610ffe77a8bc283930e842ac84d706e6043428081c907fe0e6a2c4c559254d127665a849c896f099c35043ff85ce15641d085890d82047c2c884b707fd0e6e766839b1b5127de943870893e717fc75449efa3c60df2125c50f1f4d07ce7dc81f3049507260868255039127a60e692c493bb0f741d5872693ab1aa46bc49cb805e013493180af192526c65908b4090fb098c133887c909f213c47c493584ce24d24c8c9cb132209944d849cb84ce28224e2c0a11ce926ae66d8bcd040a33fa0b8c15902e2055a1d3c361074d269e7bd90669347252c1c0470781ea1c1a4cfd2611115248e2c68922932f169484549958a4a174a4c7c26704ca265a4c6cca5195615bc64b498b90b609944314785968e2d3c5a88b2f18ce1e122b6c56723fd044e7dc811305b50d0e1a1834488970a9c7eb44218bb640446f1844b0ada10820b8c1710359261e2ee920292f33d8c9228de107a11f8e2da87e292e7155c94e4971839a05ca4b7d10b09423f9a00ec4d7003925a626b865692af153c2af895692c7153c4abcfbf22a52356243873b895a1cec7f342dd884e155c26b927311aa12ec6ab423d850208f416e41e183c240e47a249558b364a6a1a1ce8906851f8e2fd87e286130c246fb4953a4f6437c0e989de929b3c046f58de905620274080463d8c7a105a1c7c86d10d221c4432838f10cd19de33b885b03aa21da4a5c2a71d25252615a9120928f48547a18f0d02fa4a2c158494587423d0c238858d0b2216545ab9015056109061408303048242724a0c2a71ba524fe2f485ed069524de1828f34926303cc8b2492f81ea419421f492b8926196420b8b05183611546a749298ab202541ce84131f210c2e174830b24f9248e2c88595055d24862cd854b0f090e3e1b3838f183d23768c491a906ea03d4220482d880a45723d5c7ab1e451cce2ed8732883f176c6fa41c9972e072420f8db08e73121c39c47858b5e157c3c240c78072031a3d7c3911abd1e467558e9107ad1e162438b2c8ce73d0c32b8167242a35bc0be867289e73814279474f8bb62d8c54e81d714951cc66458cd68e0f0dd495c46fb8ab23d0c1d083048df3211423c886a8cef075c8b145f18bb6224444c8849191e226a2dcd01f1149159614083031896427408a811922723ee42db84dd24fd09360eb824c89e725bc4ae8b0c849b166c12644cd8aa643f2258c55d236112261388d8f2341119604d837c857b0c0c82c41c380ee2ec2016c4e7005a1be422692cb232243ec44c402d857a045c02585bb09ce0afc23285bb03b60afc136849f02561be42988ccf1a26070c5de8209131a4b1c104802d063e314c7168d20838734b4755836f03863782232c5bb09ce4632207cb2300090ffe2ac83d50a7e3b9c03a867287f70464170432b874a14e2193c5911d4a046c90a430587f614fa15ec1170b76139c2988cfa84ab0b9c2c48591081d093638590ef1b3907262ac80a1073a072410ac559073a0fbc1e841ef9c020d1208bc04b022e068c25882e909ce399419e85bb08aa23748c6418587924a720bac37d1b060fdc72141178b76045c2ff804b0962481415e824c822f012c17484b103064a0c2dd811702ea0a74214836f226d060e07a916c82eb012c25882e909ce14e40ba81590306061470481c3a20a000a0c2c1750b76482a0c1c04b05d212c40ba815302b219dc38986e90ab216ec27385b903060d8c7048d27208e2f9c04f91d68307012c17484b102ea054c084916d0cee1c446b387130daa1a342ac831d0f2246f421f84411eb2139404e809f0846111c56c801d17ce083c1c88183030a2e340f78f25099a27f20c2ca7f20de119454441838d1a2ae427388a506563fac5c681d51e4a09520bac4b10a721564025928309ce03cc07a8ea502ea060c21a81850742070c82341859d4a061404f837c830b15641748ddd02aa36e47048d58830712c429c804b2506) (ReplayFast.packedGroup 6 0x23c7d58ce1174609a44958fc092a3115c4a8492b8a26164c2c785950126087c49549519af233aa495d05b19bd23d65d182691dbe014c60380bd2355202630c86c913ba0f923ccc2691f82089410f8caf19be01040ee84f919e51e161ee8cea818b0314616472d8dba31a237dcc69246233aa289c09519e6144c1c146319cda313a30bc537174514ee29d8cea8c0b10dc674453784d2184c76f446b93ba1b143588ef088cf37245ab8c6887cb3aac6754269812a09a47268ce884d300ac676819187122e8a094c56f19c100ae0158cf5049633ca062c12b025e31a406c9028817f3f0410f853b19bd00ce7278ce8805700ac677803319e2393c67480c519c208ec5d18045017e301c01480c319220254048837d1cfa3aac1a6845719d60f941d7872d072e31a435b81290c46316c1318f0e8067030c6488163017e301c1f380a5018a338411d86fb1bbe360a015ce4f19d20314670823b1746011405f8c070052015c0618c91014a0e2c0ad860f005633c41f381630c4900ae05280c5017e301c0618c911c9e33a45d180290716056c01986150ca6184430e8ce1012a024c0948c69025e05747748e7b00de06440158ceb19be0ea418f8c2d08ce36a4673803d05a614f429b81dd06b20dfc27e41298c2218743078e4f19d20314670823b1746011405f8c070052015c0618c91014a09a4894862519ce057c62780df0c0a0ebc675846b0c6204a40958e7b05ae337a302c07100de087c0958faf19bd09a60488093011e0f946758cad08d645ec24a40338c2e1814308861d0c26338411d8ba3008a2e546578fd900663a5c1128c2d075e04ac097826919d631a40c480d91db22d741f38cf08e9f31a45ab8c4e8df7015c5d18029172a37ea331c59b1ee10fbe2ae8a8482970e842ac8657060a2f9c23883ef029639921cdc39b209519660e891ce8a5b09840e885e50e2614b438e439b87420e6a28acd3d235e009208dc11b085e48521bbd093021a135c0b3821906ee14522cfc265217d15967f88e588a6b074413085e50e021c24296c66d0cfa1a9c1189111052a396413e8ff08a5316cc2e844c9873a3a6440044bb8816357a247c54f2202074434086711fa90cf62ce870a866707441a4432d8b3a3f22021c04308350c0e24390831e2d0bf647a840712250af6235921084df0d3c1d7879921a201ba129c0151dd9080e22b8492822716fc38a859903be308c96640e78ab23e42039c19f0145006e039801b04823d946258219003601cc26b855701ce163419640e785ca0a04089830305fa0af2039c07305ca006c18182410a52076c008855901ce333c40c88070b1a162c2cf86fb0b7e124c3898cdb0dd2094c7d086c081cf01cc0ed80110ab2090400d852905ca312c10c828102260c0c07382ad06662eac33b886e81cf2d5c84e407385ca312c10c82810036044c181824100e60bf42c6858b01ce17bc40c8333067a09bc93384930cb2080c7b2845fa5420762101c52903b6346c67f8cdb04062692137c45f0a52076c13792a7092619644cf8cda88bf3d94196c4bb03b109be8668a270a52076c83e87850e9e1c2c372887312da2f5454d40e780360b9462582190502044c12085570a6a076c294845e80e70c0c17282811e71006e2db84dd00360cb44de8c4b04320a048e8909d06060b942cb80e700e6076c00885591cca206411e833d04de04940488b491f2109be2ac8d6322da01dc21a83d680e716dc18182e510023864288848e803709044de832d09ba16dc62582190502474484e801b0bd217fc2cb807304de0d7e07a8d6284df10d407381251be20f5c4954073a13a0a042db801b065a17a478985ff048226f45a28c4b041e0c0c039906b13060adc2888e1920fa319c2f3867510e625b41a4888a80e7427414084dd0b6e165c19685e91e26312c10c91d105ca0454591819f02b201cc6b1401b85ca0c0c84e896f137a13742db82811fda0c0c4de8c4b042e006c91781a304de0314264401b85ca0c0c84e896f065a137414091d106be1564001852d1e2a01d400d83d486bf09044de892a865b312c17285370bde312c29d8537072226f426e85b7213a042410c828123a20c0c12085ff0b2e0d8421180e7004a159483581252042027c0f2835f1012275c38987190daa198c196846313c227446248a32865b2544343832d09d1278623189d11d5a407c2a7888493a328e44e8832d1519275e71e923f0b85202632c898310122a4451f8b3b0b3a153c6be48099212202401c8c8720fa319c6be480988c2275c075880906ea111c1ec83fd1e81275e36b8dbd1116228c85488728acb427414084dd0b6e165c0738c4b043247441b080250bfe09042b280f5067a473401d920a92db25b454b90e913c926f626e85b713c126568b8891c88bf10b422f887292df39cc827496d93ae2a5c52247218b321c82404ca1108751cf62a791528e43179c85d81de8e0b16cc4ca46c384c2074485f45f79fc617da10ec21d14d90bf617288068567098c0f382b32201087610e8ae50d862bf438282fd0bfa155c6bf42fd8e0a2c0c5808a1705fa2bfc71e87111ace1c64304855f0e420bac8a3821d15ca153c6448f4d12de09749178afa8e0b25b417e8aff1606157c8a386c315fa16748c189bd142e434c0e88963019e2c0423e847915e22bec57c837317b9087658182fd15fe))))) (q (q (q (ReplayFast.packedGroup 6 0x48e422b845b1b0a33aa027cba3014e011402b8ced00de013c044c3dd07c901be6768ba3014e186c7c983e4809f059431a86410c4a382c087823305ee0a5c161831119cd00d601a80a7174500d6046808919de013c62780350256127c0158ba31dd633b425f8c9116d6193c30e806f07523e8a027c08919de0234095849f01ae39bc6788ba31dd633b425f8c9102c6064c3288613009e3b7a044c0d1189e02245d18c69011a127c1c58edf0c2a194c7458e6d192102260a08c9101a2313c01a812b011a127c04483a900de1884329819302c23b2467340898282324401a812b011a127c088806f0c3618843548653032602240b18cf1195a4af467541118766057c67640d1806a04ac046849f0246110c67880d1028232445b5864f0c3a01bc1d483af195a33aa068cc6901a205941fb808d006a04ac24f816d00de186c31086410ca604445b584571d3a32420b6c3af07c9048e01a812b02461884760806f02d333b41d4815f87d600ac20d41238256023424f863b0ca63a045b58c6902823242028cba300a23b7c8d5928f1c3e301a083c0b700523b7c30886150c3a194c0378f931d160ea437d40c580560ea41d9807b180d02360468ced018a33bc091810711c104ce2218132820f041c1a8808d19da031467784a302673b0c6784125807e01840a080d921fe3dca083cba3011a33b40628cef19d23dac083880924c5048e1c68ba2820f12ac2518c910bae33c2062c10707520312083c08d19da10dc6748191174600bc93186110d560dac1a783e481c30e24017926307560d3c7f440c5811a3e6c67640c18b1a02ee2ca92aa814b0fac833408d8056361a038c0f701ba10e2036c3e107be33d48e58cf0809f10dc674802907123aac6768d8316ae33ac1538c69025609ba015c06d180e2e8c05e8ce1018a33c40278c91005633b413480a5011a01c466f408d808a058c25383df1de6385c3298613032e099c029407180da301c5d18045017a33840628cf1009e32440b1802b19da129c1ef85130b26163c2ca80a50126071c10d905b05a631a46738059063e180a036c0c519e2013c648802b19da129c1ef8269014a01c420886c50c3a01b40378029174501b60468c2d009e32440368091025604bc3964071805633b41d9807119d102360158ced018a33c40278c91094e0f7c13480a5006204dc0928ce900e23944037407180da00ac676809507520eb47b08cea809f03146788513012a02440498f1d0182301c670804f185a02343228071043e24ac66f8c6902d2071c10d8133019a3aca038c08d0c3e024404980951e3a301c5d1802900da00ac67680a51e0a1c5c0388ce919d60ea47b0408d8122024c04a8f1d0c2e301a027c06d018a33c428986b518d205a4046804f037a0762027c0910126025478e8c0700ae2e8c01480c119c200ac67680c519e20f7c1348b95195e013c31482250c2208ec11a861d19ea337c38b853a811b030467080910126025478e8c07174609a40158ced007a00fc5ca8caf19d2013c1128e631e0901b606284571e6201b4095802b19da031467883df0a2602440728fcb0246339c16c816f19be023460380bd01762e8c6708c911de6129c18f86531a6d0236289806d02563f2c67380e50122048c16c8cdf018a33c40b7802b19da0f7c0528ba3008a14dc11f406d805633b40628cf107be144c13480a5020e301c0af8c9101822e8c670816d01c2313c0369239032a31a2036c029008a015c32286470c261884046804f04be01b20cac0c119c22e8c134892b0e4903860708e6a82db0314678851302d205b40b78c69189e339c1558f8282bf041c603802b19da031467883df04d20294253812519d202547264125876639447604107805633b40628cf107be144c05280bd01762e8c6708c91008a04940838ce7063e08e40ca84670c9904960158ced018a33c405d8c91094e02f46708ba304d2029404a8c4f16d6194430989cb11ea15bc67484970a1e33d2062c51304d200ac67680a5036632440af8ec519d22e8c4e5802f0c1e184430a86410c3a194c0928c69018a3b047138193180e127c05e849519c2115c18f811119ce034415e40c5818a301c0d98c91024a31a40968c2d006e144c06d834d01ed04967628ce904d200ac0d98ba31396183c354834d0a2633b404880e5024a2d744a840c59d8a33a4134802b03662e8c4e5860f0d520d34648851319da024409780c518d233ac072812508ae35e21a6c34d18d204ac7628ce90a2606cc648815f04d200ac67680a51746272c0178eeb0c1e18547138c070c82194c05e819319c2127c18f849519ce115c083811101a2313a1a6c12b1d8a33a428981b31922057c2c9858f0b2a09a40158ced014a024c5d1804513963bac3098c07017a01d4670905b195a337c67583dd1c2d057e0b0815f19ce0af60838c4e818b04dc06241b3869a33a4047809501263eac67080911e3a301c5d185130b1e1654134802b19da3b7c30786650f320ea41d68ceb06a60af4634836d0e4a04cc61680db007e00946e581c7195e06cc66f436d8a26024c0478225043e32bc66f81bd00820a2410d434d811e02540498fab19c2024478e8c071746144c2c7859504d200ac67680a5076625b46348eeb1f8204cc1128c2d195e036c01e8dcb1d5e0d34273836c92db024404980951e3a301c0158ced0766) (q (ReplayFast.packedGroup 6 0x265c44c4147912e10142a68577015a224c0958749063a25cc898889d0b8611ec1dc413390ee098c2a7855b20920ff41b990f2825316342ca842b1299048e01e86fc8223471427f410788fe155438540fb91e6488c42b40f1860e3f7a029c67700a503a676e8fb681c7462493440d19c7e455c07440cda4aa0dcc8ee84da819705543c9880c8193109c08d82c91e6e3a92062c4151bad02fe01b80d9028e03da05bc4791af62122059c4d51c9a13f2058c55905d602cc05b888f05e2224c05882e50b22362432b88991f02227205bc8990b5602dc4518427017d02de44c85ab05020e842ac85b5018a164426e8f43242a12045ab80b6818b16ac1d0855902ce195c2ae8f170be62274240907705a211c2059c2eb11220bbc17c8893111e031445191b30b6a0ae40598945049e10bc73740c5913216ac1d08559017e16440b386570aba3c5c81d889d09024a7423887f71e1a408205fc3a10ab23d0c90a840909022d5c2c9858b09ba02de2f982b70aba3ee42a140b3a3660ae44a340b18ab2006c84f88a3022e3d4444f40afa0a62172056c26710b902a62d190b10a0d029e2ed8c6e811b16740f440898a9e16740e8896303e235c2028c2b50202038c21e402f84da076c01a80510112023492d802f04ca098c4ce408d806a01442a58089011a076c13682c1197e099c7f589da811b3fac4c440898cee0142037c559097a43ca029c887113e07444374051931e09b416085311a250116330869f0e0208341058fef064215cc2bb80af048605842b086d100a638a482f403584da076c4cc899f005f0b0465f402b8bda17a460c893e8053216c7cf8862800f00a4648806f19da00ac003802e805701bc6768051008a33a45d18029192200ac1c58e0319dd001e0378ced00a20df400b8007185a2e8c0148c9101123f7476f80b1180e00d46704089843a3aac67583e301120114674834f0c1e1aa41cb848b11d102260b4806f9d5633ac0228ce901c22e8a028c04519d22e8c7558ceb07d60fdc6768cf10712498c235821d0c1e120c4ea404586a20df48828e4f19da33d47418128806b203419b4029805201145d14029806a01bc67684a7016e3aac67583e302c601740448e07025601bc0148c0700a233a4015903081130144674924719ea08ec670823300de00a4603805119d200ec015824719ce09d41e7832904e10146037803519da129c755805119d501be727800723a6360a036d205082d014e0228df302b5013e022838b015e37cc0274035806a33c2014c007185a04dc014405188d62e8a026d241092500d61fb837d06b6001c762843e8067037c7354031819a04b40788ea6805f364c6784029800e30b40148ced015a001c616803117463aac67583571f2500a606580cd0e9d001e0468029000e00bc62780331ed639b426281811bb500ce1f5837d000e00a48f5402f800e33a40148cef0066013401080db01ba0364634806d174600bc01a8ced00a60144307863502663a0201acba3009a001c674803507c2146467a406d81ba036c010800719d200a4677838700dd01360038ce9005233bc026838b174501360368c69009a2e8c648800719d200cc046849f009e18543298e8b1d3e301a026c00719d200cc046802b011233c425c8ced018a2e8c02690f7180d02260368c69005233bc046849f088619747e8406d800e00a40368f6b0d6901b60368cf1005233bc221800719d2023424f8c911746013c30a86cf08a101b60038029006611a421c404f805e056a003cba3000e393c6764007800e301c0448351009a0eb46cb8cea809b00a4677838d1dbe186436486150ca6029c019808d093e10441ef83e107ba33c467a8ceb16ba019405f8c6919c23a2c0368c90800f00a46778033005601ec1e583c7075233b467583dd174602cc1c6804f0d8e1b1430986b1009a001c1cc408986a200a467780c901ae03646278c6902ca0224603813301f618fc3648ba3009f00cc1e58ced005601ec0148cef011a127c059838d009d02261a880d7189e0364634816501ba036c064802919de04cc07d863b0c2a2e8c76f838d00df33b4679805387d60dfa014c605005602345d18053180e00a40538057008a127c0378ced097e12cc1f58c9119e2058c7558ceb07c60d3c1d7808918d201840688d37020e1acc35b86130c4602a43174107863a33ac019839708ae1b740bd8ce7063e09ac67040d1814e00a40448c6900c20ebc0b1804500561944327864d0c2618747d980a998b602a4119825f014639cc6704089825e09ba037cba3011200d2029c02b006643da01ac033011a127c06292631c1e1c9a019c08d093e04ac0198c07029a051c6488c6902ba00d4674805319da02dc0c986510c26498c5d14053806a33a40198c07029a32440a38c6902ba053c046812b093e00ac5d1802f015e064c3288613009a0e2c67783eb08360f3481340358066301c6aa8ba30066301c0a68c91028e31a40ae808d093e04ac67680b70326195436486510c26053c015803500a6490c6578de520ee013c8758eef2355013e1d483c70f0a104201ac06f19d900ce046812b093e00d46748ba3009e32440198ced01a201be1c6806e81a3029c76f81070c2a33c432990e0806700d4019406f886e33ba027c03519d204ac0468141033a068c634863102ca013c25c84bf19e233bc7e886370c86) (ReplayFast.packedGroup 6 0x1d04229918910ca14ac61f901b07fe217c1b180eb201602e2134c23b026221a41348871055621b429585d8855704c439c886e84d308ec01485b309ba1754229886d08f611d4433886b0487109c339423b90e600a42f28011026221bc0298fea846f004414a876b026221bc2a884f106ce21920dac553171500a60da8863002204c443788750bb600a4422813710b500a6098886f0a9621d42ed81b5026221bc2cd870b0e5236f4338823710c20b9c4318011026221bc2cd885b00a600a46ad90b9051d08de00880530e1d06d643a85db046e21cc008813110de166c42d80530aa6179c34181b52146217a0dac011048206d211bc13110de32f443a41b58e1e2182098c131024a17fc0da887310ca33dc43485a50aae3c9c11b413190ea34ec43481b510e621944cb871d0d4e08ec42f85b7026108ee4318195230104c60da82c110c6176c439886519ee08ec09882eb032a40aa11dc1b510e6219467b88690b4a08da098c86310d2265c38e86a7047a0a0417382b110b60654136884516ae4074121813118e906d643a8125036a219c2ad845306e6462419d91da836b21a4092854d075216ac2fd845310ca10140da911710e216cc2928db2836b0494240848b09862fbc43583e91e690496434886d10ea121c2ed81b5024a2194008859d02d221c426a852524aa08ea0b4c40b0b56121c0b4423b92be219a0dac86510da11244344125a42e21cc008886d258a07340da812510cd06d643980110b861c4c33e81b4846f21cc4f482c4836b418c1b9920a82bb135c92a40d590d20ea428180d508a60e3a06ac4cf01aa17ec43a855f02ba21ac7b58363209a08dc37383fd1ace2f4c261415d88ee10942458f111fce1cd437486d508ba3ffa06ac3a9099e16bc2a8859b0e8221b423d916f055621ac2ee8425090641844c3821f04d23f3c6ce87cb1afa0da405a823b0db206d473080d502ba0e4a155cf6b06c62f8c43a40e9a3a203a2149c557099109c62aa83ba800b159c002426f8bba323a124c54d049109ae2a78f2e84d311ec7e3425f89ba14ca127c5b70479090e2a78e44847f155c6bd414f884e053c90a4235a3fe083c6ad423390fe232432c8864846327a47184225831e17da10fc4071585086e1748f74841b060c14e420b864e19ca0f4c4531dc636fc0d182e91032032c08e81151cfd077e2d8855f03bd02ce2e7855707e202ca0efc2f10f55071e2df87130e3219b430481bd9ab607c4791413d8bd6122209dc59d0a9e1caa09bc1bd0aa6075c13282310b3a04ec14a8137027a45aa09dc6830cfa179c34f813b203906f60eb85530b3a19bc33a86711b7a1a8c14a828f203a160409c85e683673dac82b8f58833b098c13289ba832f12fc4d3419590fa262a0c9c21909c106462a581d5052505b661a85cf187505961b3855103aa402493a40b99ffe1ba438086e71ace152c2af8fad17c63f9c80780b90ae5056e2af910c8087109c21c85ff1afe36fc0d182e9244e0f245e28042829f3da42298e86828f167400841339ad22302092c54d1d9502de7188010816311046358070802302b44518011113e051c05688a30022227c9428132815b02b4058889d08162252058c85d0162227c05683fd114a114c2fd8dff200248642408cdd114216cc44a8405112e462405b814f1d3a3da421381252429053e452889f10ba120466e88a10e9a025420740b79ed6376a058c0ad07fa059444a840b080a227444b84531bfe462476840ad914a22642d580ad113e056c0b2889d243605b445040ad90ba229405688a119ba2f8c8d2921b06c62f72056c14f0a96229444c85ab015a227490d91331b5e15747c680030f5e226a056c14f032221742a588a50bf6064c44980ad04ce15dc37f87091ace1a9c72b8e35112202c405b889a8327114c2a5859b114a46cc40c81210be1053e273814e8323139c2ac814e82db44cc0b4c8d50bca445a099c13310b9052e0a58588829f053c44b41658b6614946d988952206225c44e8403226611ec44c88a502c30fbc181415b8bf6114c0ad88a102bf1494294415b913216ac0ad91e1084e469443b854f222d056e44c85ab112e153488b8481234a2fbc2139098815b004445184531126057c056815a82bf176c452415b8022228c2a5859b0bce3d7c35383fd064a061c90c40118b76004445240af972e109c7ac80bf24290046451815b112638f438986e910ee004405788a08293052490a401190ee139c08b8e3d0e26006c448923d09ba16dc0af8acf182600420afc5590592226c23c847510924a7444e415b90ee228c2d085530bb61d2c3a48e3d0e261c6438e86090d4e056c44b90b312aa099479185610ac6450c76a901d05ea0cba0adc8771146168418e815f1142137471e87111ace1c6430487130d1a154c2ed81df0ab200b4791855d02b615047c68891041e226c7fb84590595057e4518e3d0e32182443b8aa71125056e71e871d0d4e1c446b387130b42176c3a5874910ee154c85e815b112e057c44d847908ea469480382651daa40742b0856305ea4aba0afc5a10162450a0adc877217a0a043a683a921662b3c42482e7023a0e947958427125e0b8407985e0829f225442e889f00a610141b3855122ba098c43b414d8036045a0a3c14d028e22520a6c895112e153444c884908fe11342dc4147829a1c643048146829b))) (q (q (ReplayFast.packedGroup 6 0xef40278bc6808f0ea420e8d6f008e0fdc24d4047875205f40c0807b188e011c9488679027e0034069806b0ccd01ee095812d025e11bc610807b17e5039e02283a90a9a101c05985630ac2127c073841d049a06341fb81b709362d9c0be818105f22d7c2378b58849b127c073804507521074203812b0d2e2d82073c0450752101c24f8487082e2da2059c4870b5636ba022c04508fa121c2d580e7049a0014059859b0a9609bc59640b381ce09340228005016611f4471840b08920c0c137c55d20660df2126c24d016624542cd854b04de241a073c0450256127c1d082430b1216447a18d6f1b22039a121c4dd04850936059847d124205a447140b388fa02cc0e342258816071a022c24d044a0112126c47d0bb60934535886518de238a126c47d090e176c2058449095a1b7c0908a7916660cb20b0c4490e650116126847d0256011457180b3881611240b04045808a16cc29285fd102a02cc2e8424d91e6042e23e848708410116243810b15ea41bc0228af6821709f423e810b0586121c2d585db0d12102c0b48449068e207448d84ad05f21b7c55a81210b6a0b7458e410b84fa127c279810b049909f64ba816912d5042e243810b23e63e6436a855f0dbe2bd42058449095909365888af302d311240b4420b84f235743af40d5802202e40a588c1118e176c63780d5117e1d4c23a847b08fa22f445c884b084e3cdc105414b81aa22fc12688b908f6101c2a680110b3a052c22388c70e6622ea126c24d22060af2126c8c301aa22fc46382c5118e052c22380d5117e071c2d4840b222e179439d414b857a00440a588b50bfa3734453827d118209342e880b90a4a230c159887a849b035445f82bd038e102c164824d118e16cc46188bb08921cea164c0d5117e231c162c487117509f61268011118e176c63780b8849b0af40a588b501aa22fc23d847d117246cc425414b91760c7406a88bf118e121c05c8267038e102c224826d1a2e35dc68c41498892071a090c59b1d09035616280d51182048415e85fb1cca051c45e84791096033422985250629051e26b839b0a4a052a090c0d511820b141b980d511820b1415e8559028e231c2ed833b1186157c05c896310f5035600888c70bb60af406a81d70242154c1268d9f01d60d8c22984408243004416280d503ae156415e88c702920d8c2298121088222f445d80eb08f216ac2458bcf10961cd48d982950be622d4258868081ab035415e414980223fcc37886830cea1a9c0eb82c507520af409088bd08f2212c8d988b520160a3c05c827d0aca2db2090c4530bf639947b4842702920482162c011038e0af445c82c511820d9c1648477117a3da443d80eb20150b2645c81c7058a23041b38011118e176c266887a858b071c45c8147118e176c15e84d70aae153420282c50e52107c35e860911860edc1b1833a858b22e40e384050a9a0af42fd88c708ee22f422983a317de22ec24085ab07de36ba15ec8c5057a2304119c54b04650af60e382bd0e32182416288b907de1f62162c1c7118a0af43888d67118e0b1445e84271ea10b161d48557058a22fc46288bb057a1c446b387130daa231c245910f0aba20041c890f508f2212c94e80b910f622d42968010858b231445d844d057a1c6c37188c7090e378c5c4840b0aba22e48a5896911790af64638e3d118908ce11980108557169c7a5407180e21102134c54b06ce20b206ac269111219dc0e384e715da220c06a84f106ce2204229800523120df206ac269111202e433b81c709ce2bb42fd86e70de21ba43728d670d061c04718887b111a176c2d580d50aba0aac4409253032a09040b28878855716747c69205108e1c2a06ac57101aa17ca134c67709ce2bb47bb86e70de6274c44641c7802209a402288e7038e238c119d2590171071e02288e713d20114473926b115223a42d09195116e006c46481c710fd033e6de871517ee0a3a022d183008a00442ce82331152090445b827b04d221fc06784d70aae02e47ba81d12222098c174870f0d0221343388beb08f20d2446d8f0b11bd033e022887f046622a412088b704d2004413d918311c6075c5f68b8d051e2e2c47287010d021374376867101720d2410780ce84d3153c43f42338022460c05c887f0a9e0acc04681d12202098c472868109ba1bb433886090452083c06788e30aae0cec2b68e4c819f098c2a784910fbe15dc2ae83b11f16236a022c8c90022011413c88e905e202e494a887e808b09a42f588c910fe099445485b5002216743ac8757230623a411988b705ce02e442681d1008a033c47188db059e237c23c808884d3232443f826500221d643ab918311d202e402288e30aae09a4472855f01121cf429a907708f62382134c5251d563862022c1d104ca153c3138b8d008908ce11988e8846f154423d8bd4829f2e5405c40d587fa12046ff40b990ea08ec0148745017217a42fd886d08fa11ec23a884510ce21ac21380af02360e8479b836f179624dc77385150b663ed205cc23b005204c405c886708f611dc436886b1ed2014c0758236817302e4134823b0052156406a886d0556053c37c42ab802204c494e920500a6218c0ca86a110c1035611d80290e8a11f423a884510d646cc195842713f60aea05cc871017221b41558868817308ec098886f10e2035443380110e86) (ReplayFast.packedGroup 6 0x1ed4902866b1df21b4c126881110263d24410424d80ae016c3da866f0dca11dc405917d0f3d07ae2ab92050f6e3be423b87ba82d3114c0e0816920ee15240f587ef048619d433887090d4617ec132901d030e45fc265424380ae016c13541c185ce07020b4c05900ba1ee43d886bb02d21a4c07586d91ed21eec7a487c283d7016402b805b0d76366c34881d10ce209ac3cb41c180ae016c3aa87470ea21aec34881478ce209aa09fc13f028e06962298018828f1f6c0a387890f82015c02d81eb03820b943fa86bb0d2219c435e87b5107e06940b9854f12b107ae03f855908fe207a0e0cd89027d051e3d287c1027e25cc41f805b14321f6a09fc13f028e0704421813f028e07043ed883300b2017479e86d70db636f434a86bb0fea006c3f587c103d344043d241c180b21d8c23a807f03821d7473086db0d2a1aec84f875083830064223805d0fa612ec3e741699e9e1aea0a3c13f107620ac411805900ba00440a38241117e1aec34986d91e9220f20a3c7e50f42004402b848f0f7904fe09f8767028e0b942fe85ef00fe11ec2ac875a828f1d4402c805b028e00446cd81990f79051e2fe81470fba1f443e98d7f001a1dd20a3c5fd00b2016c35d827b1b361a3c3488dbd0dca1af47198f2101d63d641b181c10f1a21943cd879d1fe646cc0a382430f4e05a40068984838344440ea87b7028e1efa09fc13f0f121f6c3e087a500b2015c02d81d1091e1fac9338d9b0fe904fe3ed883b08fa210c2ed805900ae16743e081c10bce1cac32586750d7e04fc0d291c08383153c3e041a586c6017402b805b0f6a20fc1388373103d06660e887a0832316ec017418585ce109c1d2811d038224bc144412fa4b60042091d055043d02ce05980108133018c032809901360ce207bc35121a9032e2a08d0b0a8901ee0128c6101ed010e2d185bf0e261c6433e86f70a0a0a3a00cc07b1ed6010c00c84170926071c71182ff049901ee0918043003217f403d815f082e0d4476191e901963e6c0298cd680f704bc03d85fd17b635fa097c019008617f42e885b3038e105c13e412380f60ba42fe81db024610e427d85ee8247076c03d85fd0b1a174427b8d7e8197010c17f407b80f6032c712807b019617f488a81230875032e225807b0bfa061438f844080f7032c0f580430bfa01ec17f8441054e04bc029818582be0e02097ccd919a62e7c069c38b038d01ee6e685fd003201ec06980cb03d6010c05c841705fe3e6c66b8bc7040a33f2069d0511c92057c729407b825e17f46e680d300f616cc28b85d081a7032c0f5804301722ebc0698e4f05fe071c5cf838d19ad034e05c8baf0086034c2fe8149002207546f0815f121905f61b18b548197010c06584270925032e0608439019611cc1f98e4c8197010c24940c188d241fa021c043003217f40658f5302fa0304163417d82be4912065c12f01960cd47ba85570032010c16384291d85032e2fe84c7025a010e00c85fd034636fc26380431a8648d2021cee302fa36fc6e681e9008639fa03dc1ff0142456a00cc01100f600642fe8eab01963d4c26583f71d8606947268a1c819701ec00c8413025901ee2fe801903463b8c6df82e9030a131c065929c803346cc03d812f04a637348c481910032066421584350afa08767558d8307a506662fe843901c6036c0cc4201812639c20cccde10b66368c2e841918bfa457a03dd1b323120ea405c85fd063a373c21d8441222a0dcc0ed8191213e014c29583cf04220df476185171d06369417f807b175e18e4398819918050646220837306c6034c6e791b301aa014c71886810cf61bb4369819110a624348f9890483232bb427840b1a3c20dcc2ad85910161034e06980b882cb094466040d39b9a0044069816503aa22ac13c854b051e1a04376917709e1059610085fd0b66174429288fa81a708040698165007e03dc2d9923681a7059410085fd0b661744292871f054e03ac008821d1b9a034c13788ab11f609e40c8838b0712360c66a40d3840217f42d985d100221494069426f973a2e641c38d831735082e27b852a840304bc6e6821d11fa004445585b103ce0b1410582011bc209ba100c2eb1156080479689011f6e0aca162c0eb070237847eb42b385f2035210dc1db082e071c4778053173633441c58cd482cb086c2fe81650ba216cc47e4165a3660592069c1d501a5032e065817d2009059610e821b1b9a23f42928011115623ac0b288fa84fb37845e1421b8436373413e429b8bb6255a13ec8ab0566220a10dc21b150617f42e8858f1b9a293c0f385030abe30ac17582f914b23edc8fc91fb040204546808e791dc629fc67f421b825e373452781e70a06086c1008f2d04ae2a0c7db92a50535086e6e68a4f03ce140c295821d043613d4137d24517490936126838b070e2f1a126cd45071a2f02108c3c9082d06de7fe873c825f17f42ea858d025e10e20c6c54f011904be6718de0825b252c1be40e7941236ca069c1d1145d02ce71988be80df01bc732407b96ea2dc41048207184d01ae946898c809f2eac05c404783ce2ac2022ce31117d003623e84870b56176c24f80450752153420380b30ac2158c073895f0c1a1c8c39587c71b8a0bec34586490d7e06347908047082e04ac161804f00d604bc6408f0d18aa387433c8669001a034c10882cc809f)) (q (ReplayFast.packedGroup 6 0x602a867d010a06b433686e900ae016c06f8585003e08640049017204a0d8c0168001051a13b40a3402d80aa007c10c90251ac6016402e807f078e30941468c64801301540d6801f0432009413c8009010e016402e80eb01e6036406b829500f2439c0168c45170a03e463b402d80ea14f4962919b005a16dc7b1407980aa086401280d9010a0c7403a85bb00b2015c5fe8bfb0a7a0afc9288f62803f09e42c2807500aa02a40e0807917f2036401292c5003e00b20e0c05500b2017402d8c731dce0364752407980aa0e741e38173005a007c01280f301b201e46f882e301260932016c02d00e902a613c858500ea015480b80a903820f1c812801f005b00b43f441c180ba016c65d828d186102a602b805b18020a34000401f80ea015400f891f09ca138431581e50ed2157405440df810a01d433e831d0b760a440759017005d01fe02a8219004a0f1c03f82170ab20b4416b811901be40c40e08b070396162c94c41cb812a15ac29f407f810a016402e8c7b19720b5c08c8b5b00fd0706042831d00ea16ec15f41ad8b2a09dc14880eb1ba60f6c144419980b2017440d813d105d06162f2846282d319b4042805700b6051e13587be827f015c02d9288827b11dc231408580ea021408fc5bf00ea16842d28828810b04f40428075022e047c3df87ad258a1c4c33e81cd21421ea208fc13f0a9e01d408b87130d1a19b402b805b0d7608b41178263039a051c0b481850ab20e843d18795256a0b94900811f000a206424d8376830b19b42a7805b00ae08bc0e6868d0d7601d408b86af0cfa040c96282e90fd21fcc40d875f023a3c840758153034620e20b4c075258a20ba0a3c0750e261c542cc85dd24661ae423a8147258a206a0a3c1470fe6084c41c4147a58a01d209fc075022e1c4c3eb878f0a9e19b403a89e9027d021609e87130cda015c02d81470f1e02143d441478e26006c34686bb0cda1e543d8854f03a204fe02b805b045504f63e687b30a9e015c02d813d0e2619b4163822e827b01d42df85a50ff501d609f80750ea902162a78263045901d63a380750e8604f40428010827b074400840858b3a099402b805b04d619c435183250cde36f40fc82950b0204e4042407580ea1dd403a878b00ea051c3c08057027e1dec3b9805b04d619ac369813c828f01d402b813f0ef61dcc02d826b0cd61a2c35d87790cde36f40a3876f084e3da4075875f0eee430475a84d70f0d051e03a813f0ef61e0c3b9805700b61df413586750e12448a09ec05900ba3d243bf40838b3640d203ac07500ba01640a3866b0da6020c09e88328107051c33886a30cd61a2c09f807510061f04041805900b6210c16587f504ca425c16f414780ea1f0409f8243100504f64138f491085020e03a87c100ea1f6c03a883b010620cc23a85dd027e200c2ce808580ae016c0cc408380ea016402d87db01061fd46cd81d10f49020e03a87db0b3a04fc40180830fd620ec12a9003103e210c175855508f6176c6c087a4810701d43ed80750f8201d409f880300ae016c0f481470d0101d609f816900ea07ac041883d0f7a1f9400882f104f24a543d0408383d6061403a808320d20212041c7bb0fc21f540418279252a1e7a042c05700b611d409e80850f861f742ce81998a9e417209ec47500b201743f687ad05921f12042c2f100b2017479e8e3b23bd020e3f082f1106d01fe68e8c99063e343203ac2b300ea086414085b500aa01fc8dd80210d0901fe04180750b6a0acc173807f02ae021416b90c1047a1374403407f8566020c03a82810b6a06140f582e700b601dc01d8039088205cc8978b5705ae0ac42e685ef00fe178c81e872f0f7a20ac540881704ce35ca042c2b301060b9c507815881070acc03a8219050216d402a835f01ea24c203ac2b305020614173812b0106002402b805b05c2423416d8199054601d404286b5181a2fc45ff84991822129460785cd240a362a03ac2b305ce0a0416d8185219e015402b805b035a377c0ed855709ae47fc76680cb07ea4814187813d00ea09c460441ad85660b9c14082db030a066415082e1023216d402a81ad1d4a072a0d6c2b305ce0a0416d818503320a8c84685b5052e0024043805700b607045f88c01043606b460480f916dd086e606916d074e0fd48ff8052838301dc01d81730ece1cbc03f85ef0b9a086a0ccc28105ce0b842da805d00ae016c6828c0b06c212640a18d09038232dc0cc80770076203c0b982c510722c6c3de419980b632dc02e8d0500ae302c13782c50f7a066400841c180b601746828057181600e413782c5107a07044154185856601540c241eb85661ecc3ff82cd0ffa48043fc855508f61f342ce880503d63c82166c7ff0f661f3423a85dd00b2017440282c982761b6479e42b38592016402d80d505660b2c177868d0d3e0c843a182610e8d0ace02c805b05661f0a164c7b30fde016402d87cd1b360b1e0e88796858b325468342b38fba34fc3d342718e8e09943aa426f87863d72126c05501460a5c02c805b17f231c478e80bd05460a8432f41eb8d7a21020e0c48b104505a609f805900ae016c0b487cd0fa21ea483b82e70f9209ac335868b05961f720b4c453038241dc03f816920ee17ec0f58557049a09bc1d484771df220ba137c5fb1cca206a126c5fb00b2017402b805b09ce) (ReplayFast.packedGroup 6 0x35e94e808d05ce17bc0ac84c1088100b66ef8557039a022c06b8e67007a010486284410d0e40f401682e905ce023206bc1cd019e1c0c8ff855d0ae23b3406b83a101bf270c43240d7a3fe135c2ab80af819602bc2879254815f135c2ab80cb0b7602ae26b80a98a5e4952046c9bb232a26b202cc3b5019e1574337805881171c842bc85811c4100060008fda8113000431640858b6e13540424087833a284c133899a810b0a04157405980b247fa041c3751ac50206726809f0201015623d84070a9e3b1c39480550aba19c40e6823480ff46b448d40799d5214aa03ac59d081601be131863280bb1c142f48e3880b7233c0c7890280b3083c1994057a2aa453c505403985ce41da01ac54f031e00e2014c3ed25850096174811501e2054c0aa92051f61003e02c81cd002200a406a827b0fce003c48b8557004a23cc02b854d002200a406a85df06790096012800f122e0dcc0868909006a1a0c01288570052035423c80110bbe16740f1888a806b01640e68011005200d202cc02510ae003c48b84d700b611fc02c405b80b6003c48b817306c60094008802901aa177c2ce8373038e23cc07d8b8280b7153c4454059815623ca012c011005203542ef802511e6222c48e805d0a9e04ec19686d90e6a016a012c02511ae003c48b89731222004401480d504f6177c2ab859d0a9a015c3858dbd212a0156203854d02e60d8c37a81b91f9d00a648e800f122e155c01488f300ae1534008802511ae006c459859d13b236f411d9101111500a601288d705ca003c48b89f30052017472f4029804a235c00d88b3123a176c445854f00520042007c91d0002176c2a580110b3a1db403a885700f2015402c80830242276434187010e6a1b9414a806f01de03b459685f502de071c1b28fcf1b3a15cc206840109a608e4007405980aa01d442b805911e6152c01288d7002211e472f89090bfe457c057817d01a901e603a885700b223cc2ac854b09ce00442ce855d085a3e347898909072211e44ec86e5133e215c48484790a9600442ce84eb0b0633e46be407580b223cc2ed854b00ba048433187350da6016a037d0b70021016e02e8559004a235c008859d253a244402d8909132a3f9c48d806f084635f447f839109c63c5a037c02511ae156494e89110ee2016c4ca8fe712361374484805d1e6e01bc2ae90330a7e27ec1c888b308c23cfc8ef8109057a0bac747406f9e2e23fa02dc55900b501762ac802511ae4a7448884751212016e1d0811b084e022c5e5867280b3139c445899f0476098c13488e680af009446b847f08f6215c94e891080ab43a400840359c620352012c035004a00442ce918512121774479854d0d721c0411d826724a6239a014c08d10e5009601480d5004a2472014c02905ce00d448485dd002216743b88055122e135c1b980ab111607342a7826500ae083c10c8d7111ba11d4037891080af09942a782e712fe47fc2ae91590632061c175820c80ab00a42ac8d7b063a1804445826509ce267c01482e70ab200443b8891d0b3e22cc02a820f043213bc46e902721ca358a02ac28100521564173891d006a1dc484690cf05b60b848bd82eb02324394190825f0c5633e434e855d0bf100a601a890910ae11e42ee8011063a015448b888b005226640444055806a242442b84790bba00446378872806b247402a831d0069015601282bd063a015402b8601047d015e8928055004a0af400887710aae015c459831312e242fa02bc055004a0af447f85ab074a04747d284d705ce1dc480182eb061a444c0d0842d0f264b3a02ac8570bb600442ce888b04ca07244798beb03a221ca01cd27122d1009643982ef0022009447984b71fca16b40e6891b190e245a012c54d05de099c71a86a30c12494c0e3401f83a6154c13086a70cea470c19082291efa0352000c07500021c4c08f40018002047c03a4001800219b4042805700b609ac3d440018d1a19b4042805700b61aec000826b0f61000636a867d0cda016402e805700b6000400f8025039a0a5414780eb0b0e3d6401c813f045e0614409403980b201743db813d0f75009600f800100ea1c5436a867d0cda166402b805b258a040c83c802503321ed43db8e1b0f75009617380551eb204741d280f501e60a2483d8024803f000404280750e2a19b418e859900aa015c02d8363003e4b1408182e702d21ed43db8551212243c43b487bb09ba04741d28f3320ca0a249678cb51ed9007e1b1867d0cda01540e681bf00820a5407581ed003e155c1b8803900fa02041738be9229a0a7419880ca807313e402e80571d56307200fc7bf027e206a000c001003e0dcc0ed401f8cfa021400081cd052a03ac14785870cda015c02d8f59003e00e43dd91b90f3d00e636a866d00b2017402b805b08c6179423c822f0ee5007e21f842b0b2211046e98559010a0c7402a82e71af600b4812862b053a007c6b5402d8072070c0c180c3204e18f200fc00905ce1564042831d00ea16ec02a829d061e031430040098ab20e7410a853e800319f4000837502e641e400f83a10e0e1b54336805900ba015c02d8008803f19f41ba90790ab21b54336805900ba015c02d808b1ef200dc7ac8009803e1ed43dd80090ee5007e02c805d105e1e1c004c47908c5000602a867d035a15640008023004240cc342851d12f1)))) (q (q (ReplayFast.packedGroup 6 0x4a7458c400380062cfc26b800d146e156c4858835002a140400481cd00162b5c01e804115d618040628049157e167c545404985ce0a0418782db23f2085c08a80a2808300340058ad705ce000c59f81c7146e153c4f9801b16762afc545840b139e098c5e891008017000c59f80150ab6135c28081cd038e003451b800b05d227cc59d840b1516153c4e7826317a238c2005c003167e156c26b80150a02073451b800b121500560018373167d002e0058a8a8007012c001400b95d60994350400380062b5c39a87010a96242c2ed800d146e2a2c0eb800b1c62035c34085590dda010427585711e4615ec57585f309424a7459d400b946e083c5458a19139d000e3808835001a0b9c01e85e9002a002c001806700ee0f1c51b804912fe3b9c14483fb04bd01261b1820f1d7a2a2a001c00b000600f42f4800d05ce20d41ea805516fa012410b80a3022a01fc5d34049921600f42f4800d0016000c5be83d500aa28dc2a584e7106a0104791857315d6097403f80e90092028c2c985270ad2150202aca37073e00f42f4890b106a003402d82190082015202dc2e700b618046b68b2b1b75016e1738db9033e0464658815880070d8c2a5890b07fa36142b88be30aba000c48d400b8a96242c51b805b043201d42ae855f2066246c002800b07fa446c2bb407f85ce066c839400b807a17a441a800d1406375c005830f05d63b7455f8aeb1d7e2a2a03ac03d0bd220d400685711e460ff45758a031bae0f4403b839f073a3b74076405b807a17a44858835001a25fc02085711e460ff45758a031bae0f4403b839d138d01062ae855f00fd005601e85e9001a0b9c380854b1216016c00a801303864a8403b873f00820ff407f811507ae15c4708855d0abe085c03f405b807a17a400682e70e02139c41a8a3703ba25fc14482e1023232cc2ae80558922273a025ca8b0306273a01ed205001900d620281c6801b2214025803d006a003c0068905002216742fd854f00aa23b4229815f038e241c202841f1215015601e8035001e0034482876508a60dcc8f08f89088210ac1298e14809700344828035007a003c428847f08a602c4476400d801a233c48585db09ce214400880b902ce04dc423403d807a012c02187130b7600440c1823a807b00444288905007a242c71e87130cfa08c406a403d964e003416188cf0ec222142a782650b7e03bc76a8c890c0e1c7445683e1048e1a9c0428325120e062c0c4815b007900d609f890b0bb600d44bd893b124e253c2ce800d12ca0744091897d00aa071c02bc0750a6a448a01ac00d015e00d450580af006a28cc05780351216063c23e8057064a1a9437181c708163a6c2574057801a015a01ac90b0022153c2ed800d0b3a00d402d89671c0a13cc23e8137166e156c1b9833b1672047c29a868680b7176c02d403595d600d459d405b8a9e167435c869f001a016c80e88ce815f010c38a8713001a166448585db015e03ec0be810712ce13a409b8980820f04846118a3481f7253c4be925b127502be48580af146624ec0858a2a815f242c021871d0d4e1c64304800d01f625944bd9179015d03ee07d85db00861c4c2cc854f24e103ee27380430e321824574854f023e0612006c011001a058c48585db028e010c38a8e8d01f6040c0e6919500362b344b0810713f9063672089fc81f700340b18147031a135c07d9254831b051c00d8011028e00340b180430e2619f40c68a3525262b4a0c6c011001a058c4a99264830b2ce40428b368307075488c417d93be04bc5434173810a3d920b3cc6f120900360a381a50482242c48180d511ee003442841639216058c0b38977028e05a600d89290a720df20b1c9cf146e153c74689d91b7a2a2c0b1814682cf28dc2a78a8b1d1a051c4c189d91b7a273c0b1d1b500362b5a0a3c147001e058c4858167038e16842ed801101de073c55d89ed089e43620b3c163038e059c4a780ef12b5059e0b1890b028e3a340b48a5113da059c2ad8819156e2a7c13d8dd11351059e2a785db020615fc0b38aae82d3058c077801082cf0734202822103e23f3a0b1c04b1209051e00c8453027f242c00889030bb62144456847d01720634442413d870e071a09dc431160d048e2a58267223231bc34f8701095215da044cdf90111047e2af8a0c81971cf40f8834880b3074402c40658aae135c2dd92b50a5e032a031c06300ca3b9a08dc5dd24110436174819f23ca36e2022ca81008903ee042852e81f3153404540e78b762aaa022c045002102d607385d8800341d441283e705e209e435386830c160c8419190a11b5a02d40b1800081e3048c4df40ef93d249aa076c2e70539035e0eb81b48197044473340af8a9e02ba042c0ed0b6e035c00d84d5258a16ec1408597085249cc2ab80cb1cce021408840ed81ae135492a801b0b76021616085170109035e96285571d562b72067c54f259902be02187130b321ae47a685dd121502362458990808738f42df85a5150628c471e85bf0b4a496c598802d258900f6180865b011100b60e680cf0cde1c0c0de8ddf039a01642ab80cf0e6e153c045802d007a47fc2ae8043253a26ec04692a305020b9c8534043a3fe135c2ab80af23fe157426b81cd02ce43149678043125900f62a781cd00b200b42ab808b1cce39a401e804101ae06cc49282930259) (q (ReplayFast.packedGroup 6 0x11ec49e8819126502164fc801b13d5015603180b9000a436c38c86090e2619f4336807f0206023406781cd0196250c4f38055145101fe00280b9046616ec016852f003605740568a9904f62b82031c0b9000a436c38e86a70e321824389867d0cda16ec01792b5039a032c04280871286284c4f38a49064a018c14782950b4627d42c0813900fe044a042c0b9000a436c389866d0b7600bc38c8609256a073406580850a9a220400285bb015600ba042c0b9000a436c389866d0b7600bc38c8609256a073406584d71e9a02a449c84272186399c8ff855d0ae624d4133847f140d018e0f38e5b21490016002808500110016042808d0b7602140028559005e4a740b44005814613740318005050a0a0c2ca85bb08aa038a056c233148e444454c40a3810a0232002c085000a02362dd8135005d001600285b716990216042802c8117377c96240898b7602dc15e407f8ab602144bc407d9eb2000203bc9ff0b2d01d6236800080df3cc400040699d060c6c12c40679a56349422d8c7880b70fe44f740599c9a4aec21c4057856e0ad4080842b087d015623f808a8097071c696804987d604b2020c5bb06e63b5c2978373198a3b5a01ec79107d6447a016c009005a00f41b884f9008206ec70c91ff07ea0df2020c37903b100f676b8cc51a7500b69628008802f0234043400da1863aba004c191022e071c53a81171232003400b8001022e004479d87130cfa1a3401690a1007a152440c8009091604ca004ca2f00122b4201ec017022e3cec38980010b32046c4298011002e003408b8f3b0e2a00b42e080eb0002166487888f11ba605d2016c1171161005e2dd8117002e0af401688b105f22462016c135002e00f438980110b7600b4084924c807b045c0e38a75157216f2016c68d23e20af200bc1050269003608b85bb210214c422a80e6800716d42e940018006233c01e800d000200642238017038e22b4008890304f202e4016890503aa0bfc7fa86df171100b60008019001a00f4481847b0752111c016890a807b0694000400d91da00048d9800c802f0004006803d05d217f43f8824105720c2c024850300823aa402584171afe13d427b83811ec60e0c01180170142025474181fb00fa2e5460b89c080970ba42fe8ea9009501260068001007a1fc415c85fd06160064223824105d20104754852516222a2456a854d0b3a177c0788b3918b2339418490d6808324140ed8953008200f400082b9001a17f418582410092012e62c90d7017a06c2024c001007a0ae40e384171e52332a020c953000200f415c8241121600342fe830b05d204347ba802b0346124c8b38ccc807b000c4674039870237848f5402d920623dc47684070606157495b4003800602b4000401f8306099c5fa40039216221400f8003120a22b43618130803f221401688ed001a075c05c82610d4242fc06a88ad05ce0a0400f86f122fa071a016c885000200342ac802d007200f2016c885120600b40018905115a09e41789295024900f606a82ef237e02e2016c88503ae176c09180b8802b101c005c161038d000e442890b0016005459b8003167a27342af859d05361cf423d85348007002c00a854f04ca242c2ed831d001a09b44e681db03a212dc56982e70502000c58a8005093a1b046634015838e00b4485803d05d6458400a92571e5100f6016890b04ca176c00085b5063a00341368d1505de00f41739281050247e416d8ed72096046410c8f86805b242c2ed80010a4a071c00a82eb005a0bbc01ec54f04ca167445f89af043e015a016c0010a4a16d400682810aae135c0f98f8f23f100562a7826522c20c64205855f1671002e000890b120a002c292854f04ca0034098890703a2157c08f84b722b206dc380814b030e03ac33682e716fd002e000831d0169000e0e882610b3a15d2000c00b0006005401689a91366169c4d082ab0e6e242c80780011f7500b60018015001600b455292490e2619f40058a652202282a016c90b000600b400a8e3d0e261c643368609007a27b40de81d114a100f61338c39000500b6005802e802b2214001800b002a002c017800314ca01644d94015805e010c38c86090e2619b40de81cd02e5002e001800b121600544c990fb13410056001800b09ce242c0a6812f031a05f2005c0150016000c008802d13fa006c07789ec805b002c0018011121638f438987190cda182496280ef039a00b406589a8802b00440058003121627a48ca400b80162b4c00d8abd146a2734001890b0b4216fc389867d22022a1a005ca87139a000c4858a3503a24652004c22304fd000e51b800b157e000c5458009167e2c4c85186810dda071c1b38ff28017002c00d8009005d002e56b8a8b00062c4c0048b3f0aa2071c1b38c5d139d00260018b13006a28dc006800b12e62bac132890b00122b5c4fb8d608017242c51b80030cfe2c4c59d8b191d1a21043048249139d0026485800d05ce28dc001867f162620c42ab81c7080a3a3454580091236157c2d481a9222e107c5f287010e0605bc58c82eb0cda1bac94e8aeb21da077c179828105b62c94107848d0a12356c199826b208601a40444009946e3a340018b13038e10142ab8b45001a0b9c00482eb139e01bc58c929d0582093c8764009946e071c2ab8e8d00062c4c2028b45001a273c8b0806f15d6) (ReplayFast.packedGroup 6 0x12092cdff0009048e00c928c824300646c6411f9b66001208ec01910b1046e90c8004822f00647bd4115a3320012089c01918c1044688a8004821f4304002410d86760012085c1af0009041e2e88004820b172c00241038bf6001207fc5c9000903ee2e3800481f3171400240f18b6a0012077c5b3000903b600c831681d3006413940e78032232a072c01911a1038e00c88d881b3006413640d78b9e0012068c5d30009033e2ea80048197173400240c980320aea063c0c71bc2006461e80c716ee145c6178e4d138a30cc10380b8818f001461e816d186e034c5bb40c5803212d205bc019119902d62f683d88113006404440ad8032065468740939d8a01a2047c453000901e648081491225009600c81a702ee3bea011c2891e11006600280250032008c2e785c90572069405c805b88623aac7268ec500c6026c050807500b6391c4d5405b9e36366490f402b8a56076c0298cce80470014012802b00463782015c00501260096002805b00fa00ac01180190b9e00940d2820300f23aac1c18381013e008491680b480f300140d280251e06001400c802b0b9e016c0118079011e04a421f408f800a00ac0d2805b004617f40474079800a00ac011805b034a17f403c808f8a56105c8f78ea880f3001401580230032082c2e78025034a17f40ed80c7082e3aa45d482e5068237bc31e405b800a00ac011802500770a9c1c0402b800a0064012802b0b92012a015c005004a1fc401582e5009227bc04f8eab07ee018c093808a8057009401d8eab025a0fdc031809f0056022c04c843e807700149078005034a105a016c08b00c500ae00281a5004a027c00d8d6504063aac0454025800a00642fe80790fe200ac2e4802d013e00944f7402d800a02b401d928300320ba401585c900f21fc4068808f0256069418e805b058602dc64d8c5717923bfc3278643021e320c0168203017b01d46a940b7800a06942fe8019011e01e43f8802b0b9200ec94180ad00b648147cd405b9d56016c5f089ef1d860e04050806301162ca48eb8076815b00140d285fd00da00142fe8d7f034a105c00281a51dfa00ec17483c1079a018c91a8b7b008500ee00280ad034a00ec101802b0032172403c87f1011e17f475580b70116360c20c920517c102de00280190056172403c87f1011e050421f8e930b2216548eb8165220d02b600281a50076080c03c808f1d5649141c08e930282022e0458c7f00c202b201dc005011e069401d807c8057001403c87f1011e0ba42fe85d3102a163405b802b240a02f40f78f630ddd02f60028079102a027c1c1402b800a023c03c85fd0ba6163421f80f505d220543f8802b068a0d2c13a92351c5e1ab2015c005016e023c03c85fd0ba6163421f8019034a00ec101802a816f001403c8815248901e600282e9034a17f401180b700f2105a05bc00500320ba42fe85cf0046023c75583831d9e0e040318e9300563a0c1a5402b9d560504033802a811f00141748f750aae00142fe8ee5000a378400c80b70b92023c3f8843708620ba490e8e5309ba45342cb828b1d560d4488282d90a8d02de002808f012720546f0408f800a008c5ed408d800a16cc2928705253e484a03ac075233e244a03ac48b00e902260a081aa80eb121447c401784da332400b8cda80d33aac031403b803605040cf806f00820a94017c09d1b8d00060178559000201042c88304804700642e781a500462ea4052893f0079008e29280190b9e008c01d402b886605040448074804706947cd80190b9e00ac7558517004606942fe83d107a6383421f92bb1246369490280688057008c0d2802b00e73694096402b803210c421b80230a4a173c0d285fd063a140c1748d7f033600ac0ab8b571d8a145c7558da300ea001c072804305860a1c90282d503c23e6c5db8c511996347c102816a8077076c05b402b879e00ec1a8837a8047008c00c85cf049600ac91240238032173c0d285fd011e024c04a824b1d560df4096802305d201cc05e808d02aa3dfc59a40bd812a0244049808f068601cc1a240b780a6332a05ac08900cf019c03089b081633aac1e8803d807a105a035c1ab00d502be2c9858f07f2148a056cc831aa6116c6a640ab80aa2e4a054cca31942116c62f40a386de355c81f4073833601ca044c0891a5d026606c922c811b0d2c2f780bd0055022e5e68b73170d022669a845b18f90216026807480ff05241814065834a02d2031c01b00e90006017800080c30e240e34055871a071a021c4571bb900062388000808311cc000402f87420002016c11d000100960cd802480530184014401d84fa071a007c011252e22fa002c005001d006e2138000800b00b42dd801b005e010c389867d000a010409a855900fe026494e81c70192011422780548037010c389867d000a4b140e68088801309440fe8257249d0016002800900360642002c04105ce00142dd855709ae022c032852f003a47fc088825b09a1015637080008083001405c823300aa018c02089e322822a52031c05500c6010402980b9000a08cc8ca926b010a45044f8801b14010216562801b15bd01060208103039a023402a80b9000a436c38c86090e2619b404292c901964b42042c103039a015405c9195011a155c2ed8063000a436c38c86090e2619b438a8599019649ac04280f9067e))) (q (q (ReplayFast.packedGroup 6 0x3424f804104060064015812f1d260e041be809f02be011c04581510275011e5ab8043048a0a1492f404180d2006c24f803d87ee3aac026403b80c60efc03e400d893e00340a4913300f2035405c80b704f60bbc94a8882801b000c00480f1020e01640508095013e057c05c8039029a03a428b850b175e44ec810800c8067024c21c402b893e001c00fc1170705007600c8073000e055c078801b00de018c01e8033028205140a182b700fa05542c98a05009d005e0038038802b002404784ca8013000c00a803b00123dbc081801d0872006c10181db00a6005a00ec01d020600542f48fc3001246241ba8435160e3782002cbab0009007608180150bd23f0c0049189088210ec04185911bc200ec0159108802f00ec00b4015802a152c08180110172007417e801f01c5007600a80b90022040c2ed801d01ca08dc073401d802a02e4008854b02063e6c00f4015803a005447d401d807617a426c910500390056081891900222ccc478890d0b3a11ec00a401d8076040c2f4800909b2105c00e913d021a1194487402980522c22000c10f000100f60e2800080770414000403581fe0002017c0fb000100ae07c80008033035c000400981960002003c009198a006401580f70002002406b80068057000400480d7027e10e2012c0d9028e014c03580ab024d006600080190012035c8c48003000e38340158025028203cc07a821d000204142f780d7231203bc1e284351d4201040518da100f6025c77d8124804b00040048105005617bc06b801901de01cc092802502ca030400d83c5008100ae000800901ae001c00c80031c1a46242f680b500be438c21a8b068033000400480d7003246246c1401981863e8a004c009029600ac03281170d3239341ad8359087e0064031402b80ca045c1be4029890a2c2a00cc0890115002600180f1020e040c08b8699014a001c0448008800f04fc21d4003819200060038135005200640018073000e00a40788001005632740258129086219dc0068cce8057495c04240038056001c0148035007a2d24017803b0a1a000c2f58130807b001c056803d01fa05e40c0806f1d560204033403d805e146c01dc00701e244ea017c02f000d00d601580290032001c15681f7000617a4755803d010a0f546da8df7010d00ae01a8029000e00ec5d481f5005617ac000814b08be0174043403b805200d401585eb04022d24076800700a242b201ac007005200ec00185eb044e00d40238051215642b47ca80af02ba0022028c17f0261011e1548520806b001c01d80030bd200a401a851f244900ee00c8028806b248c0034019998a0062015c41704022d2490280ec805300a4273802a805334ec47d8919121a121c7678bbb1d5637849228d311a56038405640099d5639340164007817200a40048011000e006402e81cd122603944db88ae803303640434009800e00a405c8225015a2ea41008009198a021a004cbbd2356344c1048ded199d001e01d8029008e105c0568019000e095c82890f9001200d2023c0b9008e07fc0fe80a10709011e06c91ab172a14ac0b18ddf09f2476a01ac0ad044a04ac6214019806a00641128047162d00ee0288029007602146e9838080a3016c04681db00a1016e05c82510052021402d85110a1a3e2a043c1db00a6051c65f405b81de03442f48029010a02c4077802900b60002042c4171f3602b2014c08f000300a4000924480530004014402f822a0402000c0d901de033c0818001248a00a606980ac800303bc06785e902160004287803d015a021402a8bbe8033037c20b80ac8003000407780cf0bd2006406c89b9007a02b200cc0010a1e042a000c0191a7235bc01780db01d234cc6b7802f040610740148000803303740908d11010e056c243801881bb0e0c74183eb1a65036e0178f6681a73784069813d00aa2eca069cd2900c22ee2053c09f2459021605680551759014606c814e807f120c2458912804302b40638021019204e408d80d3010a041c02884351d4200fc0a680f72312142c726809b24a101460568139029a10e40b28eab01ba006c95d809f022e0144038922d006e02a41e9812302520474008895d014d01460568139020e145c21c92bb0142027c0648051204203b404d814d01ea48340ed8192810b02b40648021023604e406380d7086e10cc0878eab02ce02bc04280ad0192031c09c802101ae10dc21981670502046c2c980db021e441c0578ddf1d5601340458043013a024407480ad0192043c02741679d563e145a685971d86026c04f806309be0264045410f853e1482010c039015a035c76783811ec600841ae835106b603241c1810f00c6027c021808a8237023c05680c7007203240818139024a046c8008165086a3a84784803f01b60a041fb8b651e0e3aea0b2c43907ee47520b1c55b0a55034e056810501962f246a880d31a8e3b1405e809280d7051c0298cc2803300644da40178032005a002c01900d5000e001800480cb019400241618032215202ec05d0009057e00c8dd882bb006473b415b803226420abc019208101ee00c807a82ab00640b8414d82be00120a5c019032d021e00c8086828f00640ca413f800a006450741398032282209bc0191d7104d63f1800482670064427413180322522097c019232d04ae00c82ec825300644694127a08a) (ReplayFast.packedGroup 5 0x25041ed843f04223f0c0114009801200441538eab06fa3b0c031809f0131002600882a71b0600240078011001603bc08382a7086e047c7558ec30116004a008c00700020b9c00a815301e60044000401580020464008c0110502000a008c009001e002c077810700020b9c08f8113000e003403b843724f240fa007c00b0002003c01c80350d3649147558de107023e9c767808b05b22cd2007cecf1ec6018a003c007002e023c00f400d801a0124006801b0016163408f8203001210ac08885951d562d34053802c801b006c005858d023e080c0048001240a01b47cd80bc801700040018281003200bc00480392556053400584411c4a0092005c00b0002006401c80030502368c01780072556005477b850b01d610d491d8021006e08747cd400b8006006401c8001050200bc00392ab002a0024005920501d63e6c010400b80020b9c0048d7b00060a0400c802f088205641aa84f5079e479a000c0030016000400780110cf61b2c00480f1020e111c08f8913001a111447c401181e2047c059804501d6406420b400f8032003c21c8e4f0001003e00180f101760002006c01b0022000c000800b01e2047c489800d01ca01bc08480f1023e22fc177800f01d600ea006c00301e2047c6bb80018002003400a801380363aac01e806280230064019400d8002003400180f10012047c0838137018a0072000c00301e200040038011023e007a008c001001b001c00c80388003005403a80150022004c1018ca30002003464f8019027a01845c74001802a00440098203194600045c8801900aa329a008c0150406002c4898003002222fc0788029007e00ac00680190872165401c8b4d0a2e027c0af80568057000c0788001003200e42858e4d06a2145c04d809f02be011c89d902102a2449a014c0b713920bbc8df8a2c8003000c005801501e20024083811100ea00442ce88bf04f6080c4898e4d0002057c05b82ef1a81004e001800b0022167445f827b0406244c07880090266048c01f80130052041c0888001888e10942d585dd01e239346f08001088a0fe4291870d0d9900a61b180090032268c0a683950251004e00180f1001a00640388439134604b400985950a2e027c0af8c62801b354c6a580611799002e24f802b001a0064020820300523aac0218ca9044a002a021c49f00e9002e23a849f0266004408e859d00fe002c2ae855f0a923c4c0b040298082003400c849f0052105c06681db00a6080c03a8cda8053000c006849f0082080c00c802b1d56012c0758437086603cc010802d080e2d5c02180bf013a024404f817b07a60e0c074802900020a62025ceab0006)) (q (ReplayFast.packedGroup 2 0x26c74182890a420012003c009001e03bc006800b000210fc72683510136001c94f837905121482003c00b001e03bc0068009087e00441a880931d8a3aac009811f000e0004161921d06f648b401380150152031c018807519090056005800f01de047c7cd40138016002400780ef023e00440068001082e) (ReplayFast.packedGroup 1 0x5001e027c1be8001001a423c0014005801a0024003843f001e03bc0059257000245cc1ed80111282004c08f8e4d220a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24868 : (runProg 6 (evenMask 217) (s24868,get4 s24868 0) p24868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h56 h64 h68 h76 h84 h86 h90 h99 h100 h106 h107 h110 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s24868 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4447,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z969 u67 67),(R Z5229 u86 86),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u56 Z2036 56),Z6947,(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R Z298 u86 86),(R (R (R Z4773 u12 12) u76 76) u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u121 Z1274 121),(R (R Z5383 u90 90) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2401,Z7389,Z2401,Z2401⟩,Z3568⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R (R Z4875 u12 12) u76 76) u107 107) u127 127),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1579,(R (R Z5678 u100 100) u107 107),Z1579,Z1579⟩,⟨(R Z2611 u122 122),(R Z7632 u52 52),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3827⟩,⟨⟨(R u71 Z749 71),Z5036,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107),(R (R Z6769 u28 28) u68 68),(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107)⟩,(R u57 Z2944 57),Z4091⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4551 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,(R Z5260 u86 86),Z1082,Z1082⟩,⟨(R (R Z2082 u100 100) u120 120),Z7048,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3376⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4794 u12 12) u76 76) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1372,Z5424,Z1372,Z1372⟩,⟨Z2456,Z7474,Z2456,Z2456⟩,Z3616⟩,⟨⟨Z644,(R (R Z4905 u84 84) u90 90),Z644,Z644⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5790 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u99 Z2659 99),(R (R Z7739 u28 28) u52 52),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3868⟩,⟨⟨Z799,(R (R Z5080 u84 84) u90 90),Z799,Z799⟩,⟨(R u117 Z1905 117),(R (R Z6804 u52 52) u68 68),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z3019 57),(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4691 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1145 7),(R (R Z5297 u86 86) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z7175,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3441⟩,⟨⟨(R u71 Z368 71),(R (R Z4820 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5488,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2499,Z7513,Z2499,Z2499⟩,Z3679⟩,⟨⟨Z679,(R Z4932 u86 86),Z679,Z679⟩,⟨Z1653,(R Z5827 u127 127),Z1653,Z1653⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7794 u52 52),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,(R (R (R Z3977 u12 12) u76 76) u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z5140 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1953,(R Z6860 u68 68),Z1953,Z1953⟩,(R (R Z3094 u28 28) u64 64),(R Z4247 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1193,(R Z5341 u90 90),Z1193,Z1193⟩,⟨Z2319,Z7308,Z2319,Z2319⟩,Z3509⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1498 u125 125),(R Z5576 u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2548 121),(R Z7578 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3760⟩,⟨⟨(R u7 Z713 7),Z4971,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),Z6329,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u56 Z2833 56),(R (R Z4017 u12 12) u76 76)⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z5201 u86 86) u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u7 Z1987 7),Z6892,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 Z3181 62),Z4339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4479 u100 100) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z982,(R (R Z5238 u86 86) u107 107),Z982,Z982⟩,⟨(R u56 Z2046 56),Z6971,(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z3335⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4779 u12 12) u76 76) u86 86),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1280 121),(R Z5392 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2409,Z7400,Z2409,Z2409⟩,Z3579⟩,⟨⟨Z599,(R (R Z4881 u12 12) u76 76),Z599,Z599⟩,⟨Z1584,(R Z5718 u107 107),Z1584,Z1584⟩,⟨(R (R Z2638 u35 35) u52 52),(R Z7649 u28 28),(R (R Z2638 u35 35) u52 52),(R (R Z2638 u35 35) u52 52)⟩,Z3832⟩,⟨⟨Z761,(R (R (R Z5057 u84 84) u86 86) u90 90),Z761,Z761⟩,⟨Z1831,(R Z6779 u68 68),Z1831,Z1831⟩,(R u57 Z2948 57),Z4115⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4619 u107 107) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1098 u30 30),(R (R Z5267 u86 86) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7084,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3385⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4801 u12 12) u76 76) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1378,(R (R Z5445 u100 100) u107 107),Z1378,Z1378⟩,⟨Z2469,(R Z7486 u52 52),Z2469,Z2469⟩,Z3620⟩,⟨⟨Z651,(R Z4914 u84 84),Z651,Z651⟩,⟨Z1634,(R Z5796 u107 107),Z1634,Z1634⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7744 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3876⟩,⟨⟨(R Z806 u76 76),(R Z5094 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1924,(R Z6814 u68 68),Z1924,Z1924⟩,(R u57 Z3029 57),(R (R Z4191 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4735 u12 12) u76 76) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5306 u86 86) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2247,(R Z7186 u52 52),Z2247,Z2247⟩,Z3456⟩,⟨⟨Z387,(R (R (R Z4826 u12 12) u76 76) u100 100),Z387,Z387⟩,⟨(R Z1470 u30 30),Z5514,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2504 u110 110),(R Z7520 u52 52),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3696⟩,⟨⟨Z684,(R Z4939 u90 90),Z684,Z684⟩,⟨Z1657,(R Z5842 u127 127),Z1657,Z1657⟩,⟨Z2772,(R Z7813 u52 52),Z2772,Z2772⟩,(R (R (R Z3985 u12 12) u76 76) u90 90)⟩,⟨⟨(R u65 Z856 65),(R (R Z5158 u84 84) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1962,(R (R Z6876 u52 52) u68 68),Z1962,Z1962⟩,Z3107,(R Z4259 u90 90)⟩⟩,⟨⟨⟨Z263,(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),Z263,Z263⟩,⟨Z1203,(R (R Z5351 u90 90) u127 127),Z1203,Z1203⟩,⟨Z2334,(R Z7322 u28 28),Z2334,Z2334⟩,Z3524⟩,⟨⟨Z436,(R (R (R (R Z4848 u12 12) u76 76) u100 100) u127 127),Z436,Z436⟩,⟨(R u126 Z1542 126),Z5625,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2581 u52 52),(R Z7589 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3776⟩,⟨⟨(R u7 Z720 7),Z4985,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1731,Z6677,Z1731,Z1731⟩,(R u117 Z2864 117),(R (R Z4031 u12 12) u76 76)⟩,⟨⟨Z938,(R Z5208 u86 86),Z938,Z938⟩,⟨(R u71 Z2007 71),Z6897,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3201 126),Z4347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4519 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1046 u53 53),(R Z5245 u86 86),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2052,Z6979,Z2052,Z2052⟩,Z3352⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4785 u12 12) u76 76) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5401 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2431,(R Z7413 u28 28),Z2431,Z2431⟩,Z3594⟩,⟨⟨Z621,(R (R Z4887 u12 12) u76 76),Z621,Z621⟩,⟨Z1600,Z5727,Z1600,Z1600⟩,⟨Z2646,(R Z7693 u28 28),Z2646,Z2646⟩,Z3858⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5064 u84 84) u86 86) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1871,(R Z6790 u68 68),Z1871,Z1871⟩,(R u121 Z2961 121),(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4641,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1102 u30 30),(R (R (R Z5284 u86 86) u107 107) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u106 Z2164 106),Z7112,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3413⟩,⟨⟨(R u7 Z340 7),(R (R Z4807 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1390,Z5457,Z1390,Z1390⟩,⟨(R Z2480 u64 64),Z7492,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3663⟩,⟨⟨Z656,(R Z4922 u86 86),Z656,Z656⟩,⟨Z1641,(R (R Z5806 u107 107) u127 127),Z1641,Z1641⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z7756 u28 28),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,Z3880⟩,⟨⟨(R u1 Z814 1),(R (R Z5118 u84 84) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1935,(R (R Z6837 u52 52) u68 68),Z1935,Z1935⟩,(R u57 Z3033 57),(R Z4199 u86 86)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4743 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u71 Z1167 71),(R Z5319 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z7252 u28 28),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,Z3471⟩,⟨⟨(R u1 Z398 1),(R (R Z4831 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1481,(R Z5553 u107 107),Z1481,Z1481⟩,⟨(R u57 Z2515 57),Z7541,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3732⟩,⟨⟨(R Z700 u110 110),(R Z4945 u90 90),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5862 u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u62 Z2789 62),(R Z7844 u52 52),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z3995 u12 12) u76 76)⟩,⟨⟨Z875,(R (R Z5171 u84 84) u127 127),Z875,Z875⟩,⟨(R Z1971 u110 110),Z6884,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R Z3118 u122 122),(R Z4271 u90 90)⟩⟩,⟨⟨⟨Z270,(R (R (R Z4763 u12 12) u76 76) u84 84),Z270,Z270⟩,⟨(R (R Z1232 u86 86) u120 120),(R (R Z5358 u90 90) u100 100),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7333 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3531⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z4853 u12 12) u76 76),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1560,(R (R Z5654 u100 100) u107 107),Z1560,Z1560⟩,⟨(R Z2586 u52 52),(R Z7594 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3783⟩,⟨⟨(R u71 Z733 71),Z5005,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u106 Z1746 106),(R Z6734 u68 68),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R Z4044 u12 12) u76 76)⟩,⟨⟨Z943,(R Z5216 u86 86),Z943,Z943⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6905,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3231,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4528,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),(R (R Z5250 u86 86) u100 100),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2078 u100 100),(R Z6995 u28 28),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3359⟩,⟨⟨(R u71 Z325 71),(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1358,(R (R Z5407 u90 90) u127 127),Z1358,Z1358⟩,⟨(R Z2451 u127 127),(R Z7447 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3611⟩,⟨⟨Z631,(R (R (R Z4893 u12 12) u76 76) u127 127),Z631,Z631⟩,⟨(R Z1604 u127 127),Z5736,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u99 Z2651 99),Z7727,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3862⟩,⟨⟨(R Z784 u12 12),(R (R Z5071 u84 84) u86 86),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1894 u53 53),(R Z6798 u68 68),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4144 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4651,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1137 7),(R (R Z5291 u86 86) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z7158,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3425⟩,⟨⟨(R u7 Z344 7),(R (R Z4815 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1427,(R (R Z5480 u107 107) u127 127),Z1427,Z1427⟩,⟨Z2489,Z7503,Z2489,Z2489⟩,Z3672⟩,⟨⟨Z665,(R Z4926 u86 86),Z665,Z665⟩,⟨Z1649,Z5818,Z1649,Z1649⟩,⟨(R u117 Z2758 117),(R Z7763 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3884⟩,⟨⟨(R u65 Z840 65),(R Z5125 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1948,(R (R Z6844 u28 28) u68 68),Z1948,Z1948⟩,(R (R Z3069 u107 107) u127 127),(R (R Z4219 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5331 u90 90) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2299,(R Z7290 u52 52),Z2299,Z2299⟩,Z3500⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4837 u12 12) u76 76) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1490,(R Z5565 u127 127),Z1490,Z1490⟩,⟨(R u121 Z2541 121),Z7561,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3739⟩,⟨⟨(R Z704 u110 110),Z4955,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6213,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u126 (R u117 Z2806 117) 126),(R (R (R Z4003 u12 12) u76 76) u100 100)⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z5182 u84 84) u127 127),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R Z1976 u110 110),Z6888,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R Z3123 u122 122),(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R Z294 u86 86),(R (R (R Z4769 u12 12) u76 76) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u57 Z1239 57),(R Z5367 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 Z2358 62),(R Z7354 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3550⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4869 u12 12) u76 76) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1566,(R (R Z5672 u100 100) u107 107),Z1566,Z1566⟩,⟨Z2602,Z7608,Z2602,Z2602⟩,Z3823⟩,⟨⟨(R u71 Z742 71),(R Z5023 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 Z1758 106),(R Z6748 u68 68),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u57 Z2938 57),Z4067⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5224 u86 86),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6920,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R Z3235 u64 64),Z4427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4463,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z971,(R Z5230 u86 86),Z971,Z971⟩,⟨Z2041,Z6956,Z2041,Z2041⟩,Z3319⟩,⟨⟨(R u7 Z302 7),(R (R (R (R Z4775 u12 12) u76 76) u86 86) u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2402,(R Z7390 u52 52),Z2402,Z2402⟩,Z3570⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R Z4876 u12 12) u76 76),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1580,(R (R (R Z5679 u100 100) u107 107) u127 127),Z1580,Z1580⟩,⟨Z2613,(R Z7641 u52 52),Z2613,Z2613⟩,Z3828⟩,⟨⟨(R u71 Z751 71),Z5040,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107),(R Z6770 u68 68),(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107)⟩,(R u57 Z2945 57),Z4095⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4595 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1083,(R Z5261 u86 86),Z1083,Z1083⟩,⟨Z2083,Z7055,Z2083,Z2083⟩,Z3380⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z4797 u12 12) u76 76) u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1373,Z5432,Z1373,Z1373⟩,⟨Z2459,Z7480,Z2459,Z2459⟩,Z3617⟩,⟨⟨Z646,(R Z4908 u84 84),Z646,Z646⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5791 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2661,(R Z7740 u28 28),Z2661,Z2661⟩,Z3873⟩,⟨⟨Z800,(R (R Z5081 u84 84) u90 90),Z800,Z800⟩,⟨(R u117 Z1911 117),(R (R Z6808 u28 28) u68 68),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z3020 57),(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4731 u127 127),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u7 Z1146 7),(R Z5298 u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2196,Z7176,Z2196,Z2196⟩,Z3443⟩,⟨⟨(R u71 Z369 71),(R (R Z4821 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1447,(R Z5493 u127 127),Z1447,Z1447⟩,⟨(R Z2501 u110 110),Z7517,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3689⟩,⟨⟨Z680,(R (R Z4936 u86 86) u127 127),Z680,Z680⟩,⟨Z1654,(R Z5831 u127 127),Z1654,Z1654⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7806 u52 52),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z5141 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1954,(R (R Z6861 u52 52) u68 68),Z1954,Z1954⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z4251 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u56 Z1195 56),(R (R Z5343 u90 90) u107 107),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2320,Z7309,Z2320,Z2320⟩,Z3512⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4843 u12 12) u76 76) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1499 u125 125),(R Z5587 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7584,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3762⟩,⟨⟨(R u7 Z714 7),Z4973,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,(R Z6395 u52 52),Z1712,Z1712⟩,(R u56 Z2834 56),(R (R Z4019 u12 12) u76 76)⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R Z5202 u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R u7 Z1992 7),Z6893,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 Z3189 62),Z4340⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4483 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5239 u86 86),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u56 Z2047 56),(R Z6972 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3339⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4782 u12 12) u76 76) u86 86),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1282 u90 90),(R Z5395 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2413,Z7408,Z2413,Z2413⟩,Z3589⟩,⟨⟨Z609,(R (R (R Z4882 u12 12) u76 76) u127 127),Z609,Z609⟩,⟨Z1585,(R (R Z5724 u107 107) u127 127),Z1585,Z1585⟩,⟨(R u99 Z2642 99),(R Z7688 u28 28),(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3833⟩,⟨⟨Z772,(R (R Z5058 u84 84) u86 86),Z772,Z772⟩,⟨Z1833,(R Z6780 u68 68),Z1833,Z1833⟩,(R u121 Z2955 121),(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4623,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1099,(R (R Z5277 u86 86) u107 107),Z1099,Z1099⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7096,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3386⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4804 u12 12) u76 76) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1379,(R Z5448 u100 100),Z1379,Z1379⟩,⟨Z2472,(R Z7488 u52 52),Z2472,Z2472⟩,Z3633⟩,⟨⟨Z652,(R Z4915 u84 84),Z652,Z652⟩,⟨Z1637,(R Z5797 u107 107),Z1637,Z1637⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z7745 u28 28),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3877⟩,⟨⟨(R Z807 u76 76),(R (R Z5101 u84 84) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1925,(R (R Z6816 u52 52) u68 68),Z1925,Z1925⟩,(R u57 Z3030 57),(R (R Z4192 u86 86) u90 90)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4737 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1161 71),(R (R Z5312 u86 86) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2248,Z7203,Z2248,Z2248⟩,Z3458⟩,⟨⟨(R u1 Z389 1),(R (R Z4827 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1471 u30 30),(R (R Z5523 u100 100) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2506 u110 110),(R Z7526 u28 28),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3716⟩,⟨⟨Z686,(R (R Z4940 u90 90) u100 100),Z686,Z686⟩,⟨Z1658,(R Z5846 u127 127),Z1658,Z1658⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7815 u52 52),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,(R (R (R Z3987 u12 12) u76 76) u90 90)⟩,⟨⟨Z859,(R Z5165 u84 84),Z859,Z859⟩,⟨Z1963,(R (R Z6879 u52 52) u68 68),Z1963,Z1963⟩,Z3115,(R Z4260 u90 90)⟩⟩,⟨⟨⟨Z267,(R (R (R Z4760 u12 12) u76 76) u84 84),Z267,Z267⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R Z5352 u90 90) u100 100),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2336,Z7328,Z2336,Z2336⟩,Z3527⟩,⟨⟨Z440,(R (R (R Z4850 u12 12) u76 76) u107 107),Z440,Z440⟩,⟨Z1553,Z5630,Z1553,Z1553⟩,⟨(R Z2582 u52 52),(R Z7591 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3778⟩,⟨⟨(R u7 Z722 7),(R Z4991 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1734 u42 42),(R Z6713 u68 68),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4032 u12 12) u76 76)⟩,⟨⟨Z940,(R Z5211 u86 86),Z940,Z940⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6898,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u126 Z3203 126),Z4363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4523,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1049 u53 53),(R (R Z5246 u86 86) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2058,(R Z6980 u52 52),Z2058,Z2058⟩,Z3353⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4786 u12 12) u76 76) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1312 u28 28),(R (R Z5402 u90 90) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2448 u107 107) u127 127),Z7418,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3595⟩,⟨⟨Z626,(R (R (R Z4888 u12 12) u76 76) u127 127),Z626,Z626⟩,⟨(R Z1601 u127 127),Z5730,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u99 Z2647 99),(R (R Z7695 u28 28) u52 52),(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3859⟩,⟨⟨(R Z780 u12 12),(R (R Z5065 u84 84) u86 86),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1873,(R Z6795 u68 68),Z1873,Z1873⟩,(R u121 Z2962 121),(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4643,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,(R Z5285 u86 86),Z1129,Z1129⟩,⟨(R u106 Z2166 106),Z7123,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3415⟩,⟨⟨(R u7 Z341 7),(R (R Z4811 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1391,Z5458,Z1391,Z1391⟩,⟨Z2485,Z7497,Z2485,Z2485⟩,Z3665⟩,⟨⟨Z657,(R Z4923 u86 86),Z657,Z657⟩,⟨Z1643,(R (R Z5810 u107 107) u127 127),Z1643,Z1643⟩,⟨(R u117 Z2746 117),(R Z7759 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3881⟩,⟨⟨(R u1 Z817 1),(R Z5119 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1937,(R (R Z6840 u28 28) u68 68),Z1937,Z1937⟩,(R u121 Z3046 121),(R Z4203 u86 86)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4745 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1169 71),(R Z5322 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u106 Z2280 106),(R (R Z7255 u28 28) u52 52),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3472⟩,⟨⟨(R u1 Z401 1),(R (R Z4832 u12 12) u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1484,Z5560,Z1484,Z1484⟩,⟨(R u57 Z2516 57),Z7543,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3733⟩,⟨⟨(R Z701 u110 110),(R Z4946 u90 90),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1692 65),Z6029,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2790 62),(R Z7846 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨Z877,(R Z5172 u84 84),Z877,Z877⟩,⟨(R Z1972 u110 110),Z6885,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R Z3119 u122 122),(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨Z284,(R (R (R Z4766 u12 12) u76 76) u84 84),Z284,Z284⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5362 u90 90) u100 100) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7337,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3533⟩,⟨⟨(R u106 Z473 106),(R (R Z4857 u12 12) u76 76),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1562,(R Z5655 u100 100),Z1562,Z1562⟩,⟨Z2596,(R (R Z7595 u28 28) u52 52),Z2596,Z2596⟩,Z3784⟩,⟨⟨(R u71 Z736 71),Z5006,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u106 Z1755 106),(R Z6735 u68 68),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z4055 u86 86)⟩,⟨⟨Z954,(R Z5217 u86 86),Z954,Z954⟩,⟨(R u71 Z2018 71),Z6912,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3232 u64 64),Z4399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4531,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1070 u86 86),(R (R Z5252 u86 86) u100 100),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6996 u28 28),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3372⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4791 u12 12) u76 76) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1363 u28 28),(R Z5410 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7448 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3613⟩,⟨⟨Z632,(R (R Z4896 u12 12) u76 76),Z632,Z632⟩,⟨(R Z1605 u127 127),(R Z5737 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u99 Z2655 99),(R Z7730 u52 52),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3863⟩,⟨⟨Z787,(R (R (R Z5072 u84 84) u86 86) u127 127),Z787,Z787⟩,⟨(R Z1895 u53 53),(R Z6801 u68 68),(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4667,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),(R Z5292 u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z7163,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3427⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5481,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2490,Z7506,Z2490,Z2490⟩,Z3674⟩,⟨⟨Z667,(R Z4929 u86 86),Z667,Z667⟩,⟨Z1650,Z5821,Z1650,Z1650⟩,⟨(R u117 Z2761 117),(R (R Z7764 u28 28) u52 52),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3885⟩,⟨⟨(R u65 Z843 65),(R (R Z5126 u84 84) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1949,(R (R Z6845 u28 28) u68 68),Z1949,Z1949⟩,Z3071,(R Z4223 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z4751 u12 12) u76 76) u84 84) u86 86),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5332 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2310,Z7294,Z2310,Z2310⟩,Z3501⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4838 u12 12) u76 76) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1495 u125 125),Z5566,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 Z2542 121),(R Z7564 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3741⟩,⟨⟨Z705,Z4958,Z705,Z705⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6247,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u126 Z2815 126),(R (R Z4007 u12 12) u76 76)⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z5195 u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1977,Z6889,Z1977,Z1977⟩,(R u62 (R u57 Z3125 57) 62),(R Z4307 u90 90)⟩⟩,⟨⟨⟨Z295,(R (R (R Z4770 u12 12) u76 76) u86 86),Z295,Z295⟩,⟨(R u57 Z1242 57),(R Z5368 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2362 62),(R Z7356 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3563⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4870 u12 12) u76 76) u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1569,(R (R Z5673 u100 100) u107 107),Z1569,Z1569⟩,⟨Z2605,Z7623,Z2605,Z2605⟩,Z3824⟩,⟨⟨(R u71 Z745 71),Z5029,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1761 u100 100),(R Z6764 u68 68),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u57 Z2939 57),Z4071⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5226 u86 86) u107 107),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u71 Z2023 71),(R Z6922 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3302 126),(R Z4435 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4467 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z973,(R (R Z5234 u86 86) u127 127),Z973,Z973⟩,⟨(R u56 Z2042 56),(R Z6957 u52 52),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3326⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4776 u12 12) u76 76) u86 86),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),(R Z5390 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2404,(R Z7395 u52 52),Z2404,Z2404⟩,Z3572⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R (R Z4877 u12 12) u76 76),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨Z1581,(R Z5691 u100 100),Z1581,Z1581⟩,⟨(R (R Z2634 u35 35) u52 52),(R Z7646 u28 28),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3829⟩,⟨⟨Z754,Z5042,Z754,Z754⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),(R Z6773 u68 68),(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,(R u57 Z2946 57),Z4097⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4599 u107 107),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1088,(R Z5262 u86 86),Z1088,Z1088⟩,⟨(R u57 Z2095 57),Z7062,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3382⟩,⟨⟨Z334,(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),Z334,Z334⟩,⟨Z1375,Z5435,Z1375,Z1375⟩,⟨Z2461,(R Z7481 u52 52),Z2461,Z2461⟩,Z3618⟩,⟨⟨Z647,(R Z4910 u84 84),Z647,Z647⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5794 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2694,(R Z7742 u28 28),Z2694,Z2694⟩,Z3874⟩,⟨⟨Z804,(R (R Z5086 u84 84) u90 90),Z804,Z804⟩,⟨(R u117 Z1914 117),(R Z6810 u68 68),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z3021 57),(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5301 u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2210 u35 35),Z7182,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3445⟩,⟨⟨(R u71 Z370 71),(R (R Z4824 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1461,Z5494,Z1461,Z1461⟩,⟨(R Z2502 u110 110),Z7518,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3690⟩,⟨⟨Z681,(R Z4937 u90 90),Z681,Z681⟩,⟨Z1655,(R Z5837 u127 127),Z1655,Z1655⟩,⟨(R (R u117 Z2770 117) u125 125),Z7809,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5142 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1956,(R (R Z6872 u52 52) u68 68),Z1956,Z1956⟩,Z3104,(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u56 Z1197 56),(R Z5344 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2321,Z7314,Z2321,Z2321⟩,Z3517⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4844 u12 12) u76 76) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1530 126),(R (R Z5589 u100 100) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7586 u52 52),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3763⟩,⟨⟨(R u7 Z716 7),Z4983,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1715,Z6471,Z1715,Z1715⟩,(R Z2851 u53 53),(R (R Z4020 u12 12) u76 76)⟩,⟨⟨Z917,(R (R Z5206 u86 86) u90 90),Z917,Z917⟩,⟨(R u7 Z1993 7),Z6895,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 Z3191 62),Z4343⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4491 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5240 u86 86),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u56 Z2049 56),Z6976,(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3341⟩,⟨⟨(R u7 Z317 7),(R (R (R (R Z4783 u12 12) u76 76) u86 86) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1296,(R (R Z5396 u90 90) u127 127),Z1296,Z1296⟩,⟨Z2418,(R Z7409 u52 52),Z2418,Z2418⟩,Z3591⟩,⟨⟨Z615,(R (R Z4883 u12 12) u76 76),Z615,Z615⟩,⟨Z1590,Z5725,Z1590,Z1590⟩,⟨Z2643,(R Z7691 u28 28),Z2643,Z2643⟩,Z3835⟩,⟨⟨Z773,(R (R Z5060 u84 84) u86 86),Z773,Z773⟩,⟨Z1836,(R Z6782 u68 68),Z1836,Z1836⟩,(R u121 Z2956 121),(R (R Z4123 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4624,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1100 u30 30),(R (R Z5278 u86 86) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2126 121),(R Z7097 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3388⟩,⟨⟨(R u7 Z338 7),(R (R Z4805 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1388,(R (R Z5453 u100 100) u127 127),Z1388,Z1388⟩,⟨(R Z2475 u64 64),Z7489,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3658⟩,⟨⟨Z653,(R Z4916 u84 84),Z653,Z653⟩,⟨Z1638,(R Z5800 u107 107),Z1638,Z1638⟩,⟨(R (R Z2716 u84 84) u100 100),(R (R Z7746 u28 28) u52 52),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3878⟩,⟨⟨(R Z809 u76 76),(R Z5102 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1928,(R (R Z6829 u28 28) u68 68),Z1928,Z1928⟩,(R u57 Z3031 57),(R Z4195 u86 86)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4739 u12 12) u76 76) u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1163 71),(R Z5316 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2250,(R Z7213 u52 52),Z2250,Z2250⟩,Z3469⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1472 u30 30),Z5534,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2507,(R Z7528 u28 28),Z2507,Z2507⟩,Z3718⟩,⟨⟨Z689,(R Z4941 u90 90),Z689,Z689⟩,⟨Z1659,(R Z5852 u127 127),Z1659,Z1659⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7835 u52 52),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R (R (R Z3988 u12 12) u76 76) u90 90)⟩,⟨⟨Z864,(R Z5166 u84 84),Z864,Z864⟩,⟨Z1966,(R (R Z6881 u52 52) u68 68),Z1966,Z1966⟩,Z3116,(R Z4263 u90 90)⟩⟩,⟨⟨⟨Z268,(R (R (R Z4761 u12 12) u76 76) u84 84),Z268,Z268⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z5354 u90 90) u100 100) u107 107),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7329,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3528⟩,⟨⟨Z446,(R (R Z4851 u12 12) u76 76),Z446,Z446⟩,⟨Z1554,(R Z5637 u127 127),Z1554,Z1554⟩,⟨(R Z2584 u52 52),(R Z7592 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3780⟩,⟨⟨(R u7 Z723 7),(R (R Z4993 u100 100) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1735,(R Z6715 u68 68),Z1735,Z1735⟩,(R u56 Z2881 56),(R (R Z4041 u12 12) u76 76)⟩,⟨⟨Z941,(R Z5214 u86 86),Z941,Z941⟩,⟨(R u71 Z2012 71),(R Z6899 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3208 126),(R Z4367 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4524,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1062 117),(R (R Z5247 u86 86) u100 100),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2071,(R Z6990 u52 52),Z2071,Z2071⟩,Z3355⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z4787 u12 12) u76 76) u90 90) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5403 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2449 u107 107),(R Z7424 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3596⟩,⟨⟨Z628,(R (R Z4889 u12 12) u76 76),Z628,Z628⟩,⟨(R Z1602 u127 127),Z5732,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2648,(R Z7703 u52 52),Z2648,Z2648⟩,Z3860⟩,⟨⟨Z782,(R (R Z5066 u84 84) u86 86),Z782,Z782⟩,⟨Z1876,(R (R Z6796 u28 28) u68 68),Z1876,Z1876⟩,(R u121 Z2963 121),(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),(R Z5286 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u106 Z2171 106),(R Z7132 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3422⟩,⟨⟨(R u7 Z342 7),(R (R Z4813 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1392,Z5459,Z1392,Z1392⟩,⟨Z2487,(R Z7499 u52 52),Z2487,Z2487⟩,Z3668⟩,⟨⟨Z659,(R Z4924 u86 86),Z659,Z659⟩,⟨Z1644,(R (R Z5816 u107 107) u127 127),Z1644,Z1644⟩,⟨(R u117 Z2749 117),(R Z7760 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3882⟩,⟨⟨(R u1 Z819 1),(R Z5120 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1939,(R (R Z6842 u28 28) u68 68),Z1939,Z1939⟩,(R u121 Z3048 121),(R (R Z4207 u86 86) u100 100)⟩⟩,⟨⟨⟨Z194,(R (R Z4746 u12 12) u76 76),Z194,Z194⟩,⟨(R u71 Z1171 71),(R (R Z5326 u90 90) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z7284,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,Z3475⟩,⟨⟨(R u1 Z404 1),(R (R Z4833 u12 12) u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1485,Z5561,Z1485,Z1485⟩,⟨(R u121 Z2535 121),Z7557,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3735⟩,⟨⟨(R Z702 u110 110),(R Z4947 u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1694 65),Z6031,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2792 62),(R Z7849 u52 52),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z3999 u12 12) u76 76)⟩,⟨⟨Z879,(R Z5178 u84 84),Z879,Z879⟩,⟨(R Z1974 u110 110),Z6886,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R Z3120 u122 122),(R Z4283 u90 90)⟩⟩,⟨⟨⟨Z288,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),Z288,Z288⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R Z5365 u90 90),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨(R u62 Z2351 62),(R Z7343 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3534⟩,⟨⟨(R u106 Z484 106),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1563,(R Z5658 u100 100),Z1563,Z1563⟩,⟨Z2598,(R Z7596 u28 28),Z2598,Z2598⟩,Z3787⟩,⟨⟨(R u71 Z739 71),Z5007,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u106 Z1756 106),(R Z6737 u68 68),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R (R u56 Z2902 56) u64 64),(R Z4059 u90 90)⟩,⟨⟨Z958,(R (R Z5221 u86 86) u127 127),Z958,Z958⟩,⟨(R u71 Z2019 71),Z6918,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z3233 u64 64),Z4415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4536,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,(R (R (R Z5257 u86 86) u100 100) u127 127),Z1077,Z1077⟩,⟨(R Z2080 u120 120),(R Z7025 u52 52),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3373⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1364 u28 28),(R (R Z5417 u90 90) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z7451 u28 28) u52 52),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3614⟩,⟨⟨Z635,(R (R (R Z4903 u12 12) u76 76) u127 127),Z635,Z635⟩,⟨Z1606,Z5738,Z1606,Z1606⟩,⟨(R u99 Z2656 99),(R Z7735 u28 28),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3864⟩,⟨⟨Z788,(R (R Z5075 u84 84) u90 90),Z788,Z788⟩,⟨(R u117 Z1900 117),(R Z6802 u68 68),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4155 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4671 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1141 7),(R Z5293 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z7165 u52 52),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3428⟩,⟨⟨(R u71 Z363 71),(R (R Z4818 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5482,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2497,(R Z7510 u52 52),Z2497,Z2497⟩,Z3675⟩,⟨⟨Z670,(R Z4930 u86 86),Z670,Z670⟩,⟨Z1651,Z5823,Z1651,Z1651⟩,⟨(R u117 Z2764 117),(R Z7765 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3886⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1950,(R (R (R Z6846 u28 28) u52 52) u68 68),Z1950,Z1950⟩,(R (R Z3092 u52 52) u64 64),(R Z4227 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R Z5335 u90 90),Z1182,Z1182⟩,⟨Z2316,Z7295,Z2316,Z2316⟩,Z3503⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4840 u12 12) u76 76) u100 100) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1496 u125 125),(R Z5571 u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7566 u52 52),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3756⟩,⟨⟨(R u7 Z707 7),Z4959,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6271,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,Z2825,(R (R (R Z4015 u12 12) u76 76) u107 107)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z5197 u86 86) u90 90),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u7 Z1981 7),Z6890,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨(R Z296 u86 86),(R (R (R Z4771 u12 12) u76 76) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u57 Z1245 57),(R (R Z5372 u90 90) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2364 62),(R Z7357 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3564⟩,⟨⟨Z531,(R (R (R Z4871 u12 12) u76 76) u107 107),Z531,Z531⟩,⟨Z1571,(R (R Z5674 u100 100) u107 107),Z1571,Z1571⟩,⟨(R Z2607 u122 122),Z7624,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3825⟩,⟨⟨(R u71 Z746 71),Z5030,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107),(R Z6766 u68 68),(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107)⟩,(R u57 Z2941 57),(R Z4075 u100 100)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5227 u86 86),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2030,Z6926,Z2030,Z2030⟩,(R u126 Z3303 126),Z4439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4477 u100 100) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z976,(R Z5236 u86 86),Z976,Z976⟩,⟨(R u56 Z2044 56),(R Z6961 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3333⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4778 u12 12) u76 76) u86 86),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1279 121),(R Z5391 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2407,Z7398,Z2407,Z2407⟩,Z3575⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z4878 u12 12) u76 76),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1582,(R (R Z5697 u100 100) u127 127),Z1582,Z1582⟩,⟨(R Z2635 u52 52),(R Z7647 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3830⟩,⟨⟨Z758,(R Z5046 u127 127),Z758,Z758⟩,⟨Z1829,(R (R Z6777 u52 52) u68 68),Z1829,Z1829⟩,(R u57 Z2947 57),Z4099⟩⟩,⟨⟨⟨Z35,(R Z4615 u107 107),Z35,Z35⟩,⟨(R Z1097 u30 30),(R Z5266 u86 86),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7082,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3384⟩,⟨⟨(R u7 Z335 7),(R (R Z4799 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1376,Z5436,Z1376,Z1376⟩,⟨Z2463,Z7483,Z2463,Z2463⟩,Z3619⟩,⟨⟨Z649,(R Z4913 u84 84),Z649,Z649⟩,⟨Z1633,(R (R Z5795 u107 107) u127 127),Z1633,Z1633⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z7743 u28 28),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3875⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5087 u84 84) u90 90) u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1919,(R Z6813 u68 68),Z1919,Z1919⟩,(R u57 Z3022 57),(R (R Z4187 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4734 u12 12) u76 76) u86 86),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5302 u86 86) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2242,Z7183,Z2242,Z2242⟩,Z3446⟩,⟨⟨(R Z386 u68 68),(R (R (R Z4825 u12 12) u76 76) u127 127),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1469 u30 30),(R Z5498 u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2503 u110 110),Z7519,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3691⟩,⟨⟨Z683,(R Z4938 u90 90),Z683,Z683⟩,⟨Z1656,Z5841,Z1656,Z1656⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7810 u52 52),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R (R (R Z3983 u12 12) u76 76) u86 86)⟩,⟨⟨(R u65 Z854 65),(R Z5143 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1957,(R Z6875 u68 68),Z1957,Z1957⟩,Z3106,(R Z4256 u90 90)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4757 u12 12) u76 76) u84 84),Z247,Z247⟩,⟨(R u56 Z1200 56),(R Z5347 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2332,Z7320,Z2332,Z2332⟩,Z3519⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1536 126),Z5602,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2560,(R Z7588 u28 28),Z2560,Z2560⟩,Z3775⟩,⟨⟨(R u7 Z719 7),Z4984,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,Z6581,Z1724,Z1724⟩,(R u117 Z2863 117),(R (R Z4023 u12 12) u76 76)⟩,⟨⟨Z926,(R (R (R Z5207 u86 86) u90 90) u127 127),Z926,Z926⟩,⟨(R u7 Z1997 7),Z6896,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),Z4344⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4507 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R Z5241 u86 86),Z1023,Z1023⟩,⟨(R u56 Z2050 56),Z6978,(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z3351⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4784 u12 12) u76 76) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5397 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2429,Z7412,Z2429,Z2429⟩,Z3593⟩,⟨⟨Z620,(R (R Z4884 u12 12) u76 76),Z620,Z620⟩,⟨Z1591,Z5726,Z1591,Z1591⟩,⟨(R u99 Z2645 99),(R Z7692 u28 28),(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3854⟩,⟨⟨Z774,(R (R Z5062 u84 84) u86 86),Z774,Z774⟩,⟨(R (R Z1839 u35 35) u52 52),(R Z6789 u68 68),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,(R u121 Z2957 121),(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4627,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1101 u30 30),(R (R Z5279 u86 86) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2128 121),Z7102,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3390⟩,⟨⟨(R u7 Z339 7),(R (R Z4806 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1389,Z5456,Z1389,Z1389⟩,⟨(R Z2478 u64 64),(R Z7491 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3661⟩,⟨⟨Z654,(R (R Z4921 u86 86) u90 90),Z654,Z654⟩,⟨Z1639,(R Z5805 u107 107),Z1639,Z1639⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z7754 u28 28),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3879⟩,⟨⟨(R Z810 u76 76),(R Z5107 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1931,(R Z6835 u68 68),Z1931,Z1931⟩,(R u57 Z3032 57),(R Z4197 u86 86)⟩⟩,⟨⟨⟨Z164,(R (R (R Z4742 u12 12) u76 76) u107 107),Z164,Z164⟩,⟨(R u71 Z1165 71),(R (R Z5318 u90 90) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2259,(R Z7217 u28 28),Z2259,Z2259⟩,Z3470⟩,⟨⟨(R u1 Z395 1),(R (R Z4830 u12 12) u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1478,Z5536,Z1478,Z1478⟩,⟨(R u57 Z2509 57),(R (R Z7529 u28 28) u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3729⟩,⟨⟨Z695,(R Z4944 u90 90),Z695,Z695⟩,⟨(R u1 Z1666 1),Z5855,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7843,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R (R Z3992 u12 12) u76 76)⟩,⟨⟨Z869,(R Z5170 u84 84),Z869,Z869⟩,⟨Z1969,(R (R Z6883 u52 52) u68 68),Z1969,Z1969⟩,Z3117,(R (R Z4267 u90 90) u100 100)⟩⟩,⟨⟨⟨Z269,(R (R (R Z4762 u12 12) u76 76) u84 84),Z269,Z269⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R Z5357 u90 90) u100 100),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7332,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3530⟩,⟨⟨Z457,(R (R Z4852 u12 12) u76 76),Z457,Z457⟩,⟨Z1557,(R Z5642 u127 127),Z1557,Z1557⟩,⟨Z2585,(R Z7593 u28 28),Z2585,Z2585⟩,Z3782⟩,⟨⟨(R u7 Z725 7),Z5004,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u106 Z1743 106),(R Z6719 u68 68),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u56 Z2888 56),(R (R Z4043 u12 12) u76 76)⟩,⟨⟨Z942,(R Z5215 u86 86),Z942,Z942⟩,⟨(R u71 Z2013 71),Z6900,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z4371⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4527,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z5249 u86 86) u100 100) u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z6993 u28 28),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,Z3357⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4788 u12 12) u76 76) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1341,(R Z5406 u90 90),Z1341,Z1341⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7442 u52 52),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3609⟩,⟨⟨Z629,(R (R Z4892 u12 12) u76 76),Z629,Z629⟩,⟨(R Z1603 u127 127),Z5733,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u99 Z2649 99),Z7723,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3861⟩,⟨⟨(R Z783 u12 12),(R (R Z5067 u84 84) u86 86),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1893,(R Z6797 u68 68),Z1893,Z1893⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4647 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),(R Z5290 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u106 Z2177 106),Z7147,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3424⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4814 u12 12) u76 76) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1393,(R Z5473 u107 107),Z1393,Z1393⟩,⟨Z2488,(R Z7502 u28 28),Z2488,Z2488⟩,Z3670⟩,⟨⟨Z663,(R (R Z4925 u86 86) u100 100),Z663,Z663⟩,⟨Z1646,Z5817,Z1646,Z1646⟩,⟨(R u117 Z2755 117),(R (R Z7761 u28 28) u52 52),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3883⟩,⟨⟨(R u1 Z823 1),(R Z5121 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1945,(R (R Z6843 u28 28) u68 68),Z1945,Z1945⟩,(R u121 Z3059 121),(R Z4211 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4749 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5327 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2295,(R Z7285 u52 52),Z2295,Z2295⟩,Z3498⟩,⟨⟨(R u65 Z415 65),(R (R Z4836 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1487,Z5564,Z1487,Z1487⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7558,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3737⟩,⟨⟨(R Z703 u110 110),(R (R Z4951 u90 90) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1695 65),Z6079,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7851 u52 52),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,(R (R (R Z4001 u12 12) u76 76) u100 100)⟩,⟨⟨Z882,(R Z5181 u84 84),Z882,Z882⟩,⟨(R Z1975 u110 110),Z6887,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R Z3121 u122 122),(R Z4291 u90 90)⟩⟩,⟨⟨⟨Z291,(R (R (R (R Z4768 u12 12) u76 76) u86 86) u90 90),Z291,Z291⟩,⟨Z1235,(R Z5366 u90 90),Z1235,Z1235⟩,⟨(R u62 Z2356 62),Z7347,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3545⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4868 u12 12) u76 76) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1564,(R Z5661 u100 100),Z1564,Z1564⟩,⟨Z2599,Z7607,Z2599,Z2599⟩,Z3789⟩,⟨⟨(R u71 Z740 71),Z5010,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1757,(R Z6743 u68 68),Z1757,Z1757⟩,(R (R u56 (R Z2904 u52 52) 56) u64 64),Z4063⟩,⟨⟨Z961,(R (R Z5223 u86 86) u100 100),Z961,Z961⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6919,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R Z3234 u64 64),(R Z4419 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4547,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,(R (R Z5259 u86 86) u107 107),Z1079,Z1079⟩,⟨(R (R Z2081 u100 100) u120 120),Z7037,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3375⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4793 u12 12) u76 76) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1369,Z5423,Z1369,Z1369⟩,⟨Z2454,Z7465,Z2454,Z2454⟩,Z3615⟩,⟨⟨Z641,(R (R Z4904 u84 84) u86 86),Z641,Z641⟩,⟨Z1614,(R Z5742 u127 127),Z1614,Z1614⟩,⟨(R u99 Z2658 99),(R Z7736 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3866⟩,⟨⟨Z798,(R (R Z5077 u84 84) u90 90),Z798,Z798⟩,⟨(R u117 Z1903 117),(R Z6803 u68 68),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3018,(R Z4159 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4687,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),(R Z5296 u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7174,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3430⟩,⟨⟨(R u71 Z364 71),(R (R Z4819 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5486,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2498,(R Z7512 u28 28),Z2498,Z2498⟩,Z3677⟩,⟨⟨(R Z677 u30 30),(R Z4931 u86 86),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1652,Z5826,Z1652,Z1652⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7792 u52 52),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),(R (R Z5132 u84 84) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1951,(R (R Z6847 u28 28) u68 68),Z1951,Z1951⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4231 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1183,(R (R Z5339 u90 90) u127 127),Z1183,Z1183⟩,⟨Z2318,Z7302,Z2318,Z2318⟩,Z3505⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4841 u12 12) u76 76) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1497 u125 125),Z5572,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 Z2547 121),(R Z7568 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3759⟩,⟨⟨(R u7 Z710 7),Z4960,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),Z6273,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u56 Z2830 56),(R (R (R Z4016 u12 12) u76 76) u107 107)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5200 u86 86) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R Z6891 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z3131 57) 62),Z4316⟩⟩,⟨⟨⟨(R Z297 u86 86),(R (R (R (R Z4772 u12 12) u76 76) u86 86) u100 100),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u57 Z1248 57),(R (R Z5382 u90 90) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2368 62),(R Z7375 u52 52),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3566⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R (R Z4874 u12 12) u76 76) u107 107),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1574,(R (R Z5675 u100 100) u107 107),Z1574,Z1574⟩,⟨(R Z2608 u122 122),(R Z7630 u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3826⟩,⟨⟨(R u71 Z748 71),Z5034,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),(R Z6767 u68 68),(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,(R u57 Z2942 57),(R Z4087 u107 107)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5228 u86 86),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u56 Z2033 56),Z6934,(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u126 Z3306 126),Z4443⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24868 ok24868)
