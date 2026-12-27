import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s34106 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359079) (lf 6051225691885624573972) (lf 57349)) (node (lf 3691307043) (lf 119859653066816) (lf 3691307043) (lf 3691307043)) (node (lf 48933166964745) (lf 1035953265466703930) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114718439) (lf 1130512369127571492) (lf 17114718439) (lf 17114718439))) (node (node (lf 900799099506311300) (lf 14630469643) (lf 972858890352525332) (lf 900799099506311300)) (node (lf 3288719403) (lf 819740899189112860) (lf 3288719403) (lf 3288719403)) (node (lf 1513254010252525584) (lf 9150566955237920948296) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 206716307046488) (lf 1130534361910591562) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1204243) (lf 7114014731) (lf 7010555471708161441828) (lf 1204243)) (node (lf 135801968320663) (lf 9372062967922403770396) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066955) (lf 8486529214475047567450) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 7305649318299359805448) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 126453166194790) (lf 891817192172601406) (lf 15944730714125)) (node (lf 106115624304816) (lf 7822320307239519846454) (lf 106115624304816) (lf 106115624304816)) (node (lf 130307497435301) (lf 134702523645972) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277119) (lf 828743704692031500) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335429) (lf 3506547) (lf 882786895388737556) (lf 1335429)) (node (lf 7046832167) (lf 704588) (lf 7046832167) (lf 7046832167)) (node (lf 119310502125705) (lf 105558888251456) (lf 119310502125705) (lf 119310502125705)) (node (lf 974899) (lf 134701315325990) (lf 974899) (lf 974899))) (node (node (lf 42334217805837) (lf 819740903416971292) (lf 101165136936982) (lf 42334217805837)) (node (lf 16040452267) (lf 1144000075715264540) (lf 16040452267) (lf 16040452267)) (node (lf 48933972369429) (lf 1117009263874179148) (lf 48933972369429) (lf 48933972369429)) (node (lf 208915397443676) (lf 8190984947447971807240) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1220629) (lf 1035933476740448320) (lf 6494019617145101828134) (lf 1220629)) (node (lf 11585104751532957909034) (lf 8043681230626878980140) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832853205) (lf 1130488177992351752) (lf 14832853205) (lf 14832853205)) (node (lf 3277083) (lf 8781397851398063046664) (lf 3277083) (lf 3277083))) (node (node (lf 6375612447) (lf 116558702215196) (lf 12348883024) (lf 6375612447)) (node (lf 14161600707) (lf 1035927976699150390) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526599) (lf 1130494776001740822) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260743) (lf 7010456379322219577356) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 3506557) (lf 7231871355800711905300) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 15435874390) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113263322349706) (lf 9150566950839874437184) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056419) (lf 1130534360165761072) (lf 2056419) (lf 2056419))) (node (node (lf 647215) (lf 94561892663303) (lf 6493992588950267789338) (lf 647215)) (node (lf 864788446912544912) (lf 900805694495195164) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9002984002601856041108) (lf 1144040757645852748) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140204310388959) (lf 5682272789415183171592) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10256777031044682629126) (lf 119852807847947) (lf 7305766428382346068006) (lf 10256777031044682629126)) (node (lf 34638576148527) (lf 954857686116761644) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202699612319) (lf 137997836746760) (lf 140202699612319) (lf 140202699612319)) (node (lf 3457321) (lf 101164197216264) (lf 3457321) (lf 3457321))) (node (node (lf 10625612834976808796176) (lf 125355869110316) (lf 972886377069412422) (lf 10625612834976808796176)) (node (lf 125907571875973) (lf 1116998268757737530) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121032807) (lf 1130496975293464602) (lf 8121032807) (lf 8121032807)) (node (lf 3260753) (lf 7231862344203410636812) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13221666949) (lf 12214951990) (lf 999900282278887444) (lf 13221666949)) (node (lf 97318390292645) (lf 16643981418) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 1117002666804346952) (lf 6376005711) (lf 6376005711)) (node (lf 8523800663) (lf 138001460625470) (lf 8523800663) (lf 8523800663))) (node (node (lf 7600842271574581133446) (lf 1026920777309929483) (lf 891803990382395424) (lf 7600842271574581133446)) (node (lf 65425170161687) (lf 9371900838335818137628) (lf 65425170161687) (lf 65425170161687)) (node (lf 1549287205854937160) (lf 1035944469642133588) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3514795) (lf 7231817306008113594376) (lf 3514795) (lf 3514795))) (node (node (lf 85232590831888008332066826) (lf 126453166162006) (lf 7453277332776530870314) (lf 85232590831888008332066826)) (node (lf 1144019871287656622) (lf 100060658876470) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15504007331) (lf 138001058463756) (lf 15504007331) (lf 15504007331)) (node (lf 3391797) (lf 7969885227341442498568) (lf 3391797) (lf 3391797))) (node (node (lf 1351717) (lf 139650191573046) (lf 1351717) (lf 1351717)) (node (lf 127007083520195) (lf 136347495530554) (lf 127007083520195) (lf 127007083520195)) (node (lf 1941613) (lf 16845832224) (lf 1941613) (lf 1941613)) (node (lf 3440987) (lf 909828289194442764) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548869) (lf 3391851) (lf 828747003763834900) (lf 548869)) (node (lf 88859811120685952352403462) (lf 136352327729216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 1144040757645852730) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718383) (lf 134701181108260) (lf 17114718383) (lf 17114718383))) (node (node (lf 1138699) (lf 15436144742) (lf 7010456384819777716246) (lf 1138699)) (node (lf 3154468903) (lf 8486322014807327686684) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 9150611991234194735176) (lf 5839167571) (lf 5839167571)) (node (lf 1121531563521802424) (lf 138003608305758) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5570207763) (lf 139646432919563) (lf 855785095276511268) (lf 5570207763)) (node (lf 9076626847213796245654) (lf 819749695953223724) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029675162) (lf 1035947768177016922) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178773) (lf 738665112659066888) (lf 3178773) (lf 3178773))) (node (node (lf 86322065875085) (lf 136347495776267) (lf 1071961177267748926) (lf 86322065875085)) (node (lf 4765294659) (lf 9371846809433940754486) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 891794098334777364) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408193) (lf 7453151215494289850380) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335431) (lf 3424633) (lf 999880487445200916) (lf 1335431)) (node (lf 7046733833) (lf 868428) (lf 7046733833) (lf 7046733833)) (node (lf 118760746303624) (lf 1116998268757835840) (lf 118760746303624) (lf 118760746303624)) (node (lf 811091) (lf 138001058709546) (lf 811091) (lf 811091))) (node (node (lf 81000834017453136398098442) (lf 85771235721244) (lf 909809595080851478) (lf 81000834017453136398098442)) (node (lf 1450033) (lf 864776896133988380) (lf 1450033) (lf 1450033)) (node (lf 12544200349672429731908) (lf 126450683002956) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2007277) (lf 6051198663690790535176) (lf 2007277) (lf 2007277))) (node (node (lf 5704425477) (lf 1116998268757737483) (lf 7305703377987562766374) (lf 5704425477)) (node (lf 12953559213) (lf 9150485875051465343020) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 1130494775062216712) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 7305676339897124077576) (lf 3440925) (lf 3440925))) (node (node (lf 4228112407) (lf 126454307012636) (lf 7453367415764194721854) (lf 4228112407)) (node (lf 1613893) (lf 9371927874227233570870) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 138001058545686) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162443) (lf 693631313797922828) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630618117) (lf 3408255) (lf 7969741118750436147220) (lf 4630618117)) (node (lf 95669055742090) (lf 125358956118106) (lf 95669055742090) (lf 95669055742090)) (node (lf 44535388921925) (lf 9371972915721065496640) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859763) (lf 138001998348358) (lf 1859763) (lf 1859763))) (node (node (lf 1302673) (lf 954857684640038923) (lf 7305658335394219212826) (lf 1302673)) (node (lf 417811) (lf 85767678951452) (lf 417811) (lf 417811)) (node (lf 52232775720983) (lf 981901273039814740) (lf 52232775720983) (lf 52232775720983)) (node (lf 1148555360443547838) (lf 7010438362724686807048) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 86871553228934) (lf 9329000524) (lf 7969876236634862157862) (lf 86871553228934)) (node (lf 96111964126363120197550110) (lf 1116987273641639980) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14899970264) (lf 1130534357481406472) (lf 14899970264) (lf 14899970264)) (node (lf 3309867) (lf 7231979435594699227144) (lf 3309867) (lf 3309867))) (node (node (lf 2617548835) (lf 139649520484396) (lf 1071965570348154950) (lf 2617548835)) (node (lf 1026930679425286276) (lf 981894675969933370) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258185) (lf 1130512368456482842) (lf 7047258185) (lf 7047258185)) (node (lf 3375445) (lf 6494001588452941152268) (lf 3375445) (lf 3375445)))) (node (node (node (lf 73735) (lf 12886007872) (lf 855765300040679444) (lf 73735)) (node (lf 97318390243469) (lf 7379472334386467536924) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 8412670170690432434248) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 1130514570298343492) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473613) (lf 105562176487482) (lf 108858631045152) (lf 3288473613)) (node (lf 105015777091763) (lf 85769021210652) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711885001) (lf 1035947767908483158) (lf 16711885001) (lf 16711885001)) (node (lf 3211529) (lf 8191047997842755108872) (lf 3211529) (lf 3211529))) (node (node (lf 120407194837147) (lf 1026940568519524363) (lf 909820590197129258) (lf 120407194837147)) (node (lf 1144019320927797406) (lf 1035927976698921014) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 57731139264581) (lf 1103492968776024076) (lf 57731139264581) (lf 57731139264581)) (node (lf 3522869) (lf 909801898499457032) (lf 3522869) (lf 3522869))) (node (node (lf 6778363941) (lf 14227767354) (lf 6778363941) (lf 6778363941)) (node (lf 1035937878814244998) (lf 1035944469373550650) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693645) (lf 138002265882656) (lf 7315693645) (lf 7315693645)) (node (lf 3211615) (lf 7305793435686459179020) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 548875) (lf 3539307) (lf 7453178241490100633620) (lf 548875)) (node (lf 1035923583015338118) (lf 13422477384) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333810761) (lf 900825483691229248) (lf 57730333810761) (lf 57730333810761)) (node (lf 1949932) (lf 134702523793446) (lf 1949932) (lf 1949932))) (node (node (lf 614411) (lf 868363) (lf 82470351667222) (lf 614411)) (node (lf 7449468967) (lf 85767007715356) (lf 7449468967) (lf 7449468967)) (node (lf 102157552558725185994768402) (lf 9371981927318366765128) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1007723) (lf 5682227753418909384712) (lf 1007723) (lf 1007723))) (node (node (lf 12013707411) (lf 105562176585792) (lf 7305793448880598712356) (lf 12013707411)) (node (lf 12886417590) (lf 94563100737580) (lf 12886417590) (lf 12886417590)) (node (lf 1810525) (lf 1144039658134257764) (lf 1810525) (lf 1810525)) (node (lf 3162391) (lf 7010510420318724866056) (lf 3162391) (lf 3162391))) (node (node (lf 990895282651873428) (lf 1144050653250650123) (lf 107764488405060) (lf 990895282651873428)) (node (lf 6644359235) (lf 100062672289846) (lf 6644359235) (lf 6644359235)) (node (lf 61029942616135) (lf 81372115501076) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178821) (lf 666609717644263436) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597579) (lf 3539321) (lf 7231862348601457147924) (lf 1597579)) (node (lf 1333122667527847944) (lf 119860995244116) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 58829174317131) (lf 8486457142587358347328) (lf 58829174317131) (lf 58829174317131)) (node (lf 2023669) (lf 138000118448170) (lf 2023669) (lf 2023669))) (node (node (lf 6346382602072256233604) (lf 981870490002604060) (lf 765696601867157530) (lf 6346382602072256233604)) (node (lf 11215908654132681342992) (lf 9150449837458353291292) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307530437) (lf 1026940568519524428) (lf 119311307530437) (lf 119311307530437)) (node (lf 1941693) (lf 828743704423596040) (lf 1941693) (lf 1941693))) (node (node (lf 85771907383428) (lf 109960491532360) (lf 882806693175001126) (lf 85771907383428)) (node (lf 1564735) (lf 1026915279751970860) (lf 1564735) (lf 1564735)) (node (lf 12913288357382309134366) (lf 101164197568520) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3211553) (lf 7010555456314998652936) (lf 3211553) (lf 3211553))) (node (node (lf 12819095707) (lf 100067101294636) (lf 891820483728162884) (lf 12819095707)) (node (lf 55531042086981) (lf 9371981917422762115126) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071983720075411622) (lf 137998776270870) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3293515) (lf 101164465258508) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9463472261) (lf 9328607239) (lf 765693307493105684) (lf 9463472261)) (node (lf 26941055131685) (lf 139652607492186) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132458688525) (lf 1144019866924957760) (lf 51132458688525) (lf 51132458688525)) (node (lf 2007269) (lf 134704671424600) (lf 2007269) (lf 2007269))) (node (node (lf 1433739) (lf 94565113888779) (lf 6494019610548032061466) (lf 1433739)) (node (lf 100067571941522) (lf 85769021128732) (lf 100067571941522) (lf 100067571941522)) (node (lf 65426780905495) (lf 1117009263874195540) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 675614716265152520) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 981901273039798283) (lf 891803992664358950) (lf 1269787)) (node (lf 106115691372719) (lf 9150566939844758159404) (lf 106115691372719) (lf 106115691372719)) (node (lf 1859683) (lf 1103466580496564236) (lf 1859683) (lf 1859683)) (node (lf 3440941) (lf 7305793433487435923464) (lf 3440941) (lf 3440941))) (node (node (lf 11476967587) (lf 12214435894) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 1117002666804314170) (lf 1630279) (lf 1630279)) (node (lf 59930564976683) (lf 137999044902938) (lf 59930564976683) (lf 59930564976683)) (node (lf 3490133) (lf 7453232280287582666764) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122439) (lf 622603) (lf 891794095449096212) (lf 1122439)) (node (lf 130303739076749) (lf 8043555121041219354652) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 9371900862525073948744) (lf 13893198023) (lf 13893198023)) (node (lf 17114783975) (lf 1130514570432561222) (lf 17114783975) (lf 17114783975))) (node (node (lf 5435957257) (lf 116553870163979) (lf 828753601907441700) (lf 5435957257)) (node (lf 105015777091735) (lf 8486484144393913319452) (lf 105015777091735) (lf 105015777091735)) (node (lf 52233044189211) (lf 1035953265466703958) (lf 52233044189211) (lf 52233044189211)) (node (lf 3178765) (lf 891787497707929608) (lf 3178765) (lf 3178765))) (node (node (lf 8043492070650799079562) (lf 1117012563684425818) (lf 101166881767472) (lf 8043492070650799079562)) (node (lf 175926223028256) (lf 7379562420672666271798) (lf 175926223028256) (lf 175926223028256)) (node (lf 57731139018789) (lf 1103503963892465676) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359035) (lf 999873891047030792) (lf 3359035) (lf 3359035))) (node (node (lf 125905692565637) (lf 15435874362) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 7114244154) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941677) (lf 16845176864) (lf 1941677) (lf 1941677)) (node (lf 3342687) (lf 891789699013197836) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 747678904554356756) (lf 77978150488493595035746308)) (node (lf 3288653861) (lf 13422641224) (lf 3288653861) (lf 3288653861)) (node (lf 99135754527527676485877828) (lf 8412616123096857378880) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1933488) (lf 1130512369261789222) (lf 1933488) (lf 1933488))) (node (node (lf 1663115) (lf 16644137080) (lf 7010510428015306260502) (lf 1663115)) (node (lf 12819243183) (lf 1026906483658801180) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 981901273039798348) (lf 14698569923) (lf 14698569923)) (node (lf 2056411) (lf 6493884492663606050824) (lf 2056411) (lf 2056411))) (node (node (lf 14161207443) (lf 981890277923356683) (lf 891802893152731172) (lf 14161207443)) (node (lf 136352328261814) (lf 1144008871808286764) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241820749) (lf 1130480481410842632) (lf 6241820749) (lf 6241820749)) (node (lf 3326231) (lf 747672310303211528) (lf 3326231) (lf 3326231))) (node (node (lf 1302559) (lf 10469457948) (lf 1071965575314260038) (lf 1302559)) (node (lf 13624713411) (lf 954863183674900534) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 1130534358286712852) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342661) (lf 6051225687487578062860) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 8191093040436098662420) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 136353669906516) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979607107) (lf 1116998268757917760) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056439) (lf 1130507971886301232) (lf 2056439) (lf 2056439))) (node (node (lf 774704907278172292) (lf 85769020735499) (lf 891797393312579610) (lf 774704907278172292)) (node (lf 106114751766673) (lf 900805693153017884) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307415701) (lf 1144034160575987788) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826438225983) (lf 7453151213295266594824) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954848892909928580) (lf 1117002666804314123) (lf 972878685722574886) (lf 954848892909928580)) (node (lf 69823350956091) (lf 1144008871808434220) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967070879) (lf 1130511267736879112) (lf 14967070879) (lf 14967070879)) (node (lf 3227943) (lf 855785093397463048) (lf 3227943) (lf 3227943))) (node (node (lf 14966841503) (lf 11543347244) (lf 107759119499332) (lf 14966841503)) (node (lf 125907571876035) (lf 954868679756480570) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500755045) (lf 1130534358420930582) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490125) (lf 909804095509102604) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000375941) (lf 10470121500) (lf 891813891221798932) (lf 10000375941)) (node (lf 26941055082509) (lf 139653278580836) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 981894675969966152) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121147495) (lf 16845832296) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695879) (lf 864791193073483830) (lf 8191210137324945391642) (lf 1695879)) (node (lf 20669825044) (lf 8043735265026314502172) (lf 20669825044) (lf 20669825044)) (node (lf 48934106603593) (lf 9150566961834990714964) (lf 48934106603593) (lf 48934106603593)) (node (lf 3318163) (lf 693629111553441800) (lf 3318163) (lf 3318163))) (node (node (lf 50031738724379) (lf 1117009263874179083) (lf 999890383721447462) (lf 50031738724379)) (node (lf 140200686117023) (lf 1116987273641803820) (lf 140200686117023) (lf 140200686117023)) (node (lf 15504023779) (lf 1130494775330652172) (lf 15504023779) (lf 15504023779)) (node (lf 3211569) (lf 8191237149027105013768) (lf 3211569) (lf 3211569))) (node (node (lf 12013854883) (lf 125356540198966) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 119852807847994) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288176133265261609034) (lf 137999849668640) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3490135) (lf 828759097855049740) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122313) (lf 14228217940) (lf 909808495569223700) (lf 1122313)) (node (lf 8707709976289488486540) (lf 9371720694350722990108) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714439) (lf 1144024264971305032) (lf 16040714439) (lf 16040714439)) (node (lf 66528440295513) (lf 1130534361642156102) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 9731940489) (lf 125351036928011) (lf 6494019616045590200356) (lf 9731940489)) (node (lf 105015642841239) (lf 9371972895929856196636) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825608357357895706) (lf 1117019159478976598) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293453) (lf 6493992579054663139336) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 1117018059967332363) (lf 891809488611885104) (lf 1286173)) (node (lf 106115691389105) (lf 8486367065097252634678) (lf 106115691389105) (lf 106115691389105)) (node (lf 13134550210374361710628) (lf 1130485979774369812) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3506491) (lf 6051198665889813790732) (lf 3506491) (lf 3506491))) (node (node (lf 125355399856260) (lf 109964048269376) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933703852103) (lf 1035947767908483130) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076833871) (lf 1130500274499485732) (lf 61030076833871) (lf 61030076833871)) (node (lf 3424613) (lf 972854492306014220) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 90117) (lf 3424615) (lf 6125012668180596998164) (lf 90117)) (node (lf 3691372583) (lf 125357211287616) (lf 3691372583) (lf 3691372583)) (node (lf 57729259986953) (lf 125351439925306) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911055) (lf 1130514568150859812) (lf 16040911055) (lf 16040911055))) (node (node (lf 109960357789828) (lf 14630871130) (lf 999880488116797460) (lf 109960357789828)) (node (lf 3288719399) (lf 7822239228152575868956) (lf 3288719399) (lf 3288719399)) (node (lf 1513254010252492816) (lf 9371927884122838220872) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 136905775325369) (lf 138003608223824) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1543675923) (lf 9329000506) (lf 7305703376888051138596) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 7379517379178834346028) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066907) (lf 1026940568922259546) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 7453223270889304653832) (lf 3260687) (lf 3260687))) (node (node (lf 18143888187405) (lf 1117019160754192486) (lf 909831590682116158) (lf 18143888187405)) (node (lf 106115624272048) (lf 900819986804178998) (lf 106115624272048) (lf 106115624272048)) (node (lf 1099008066820260036) (lf 138001058529300) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3309887) (lf 7010429357724455305228) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597573) (lf 3252619) (lf 891794094777696276) (lf 1597573)) (node (lf 7046750217) (lf 14630469708) (lf 7046750217) (lf 7046750217)) (node (lf 119310502109321) (lf 1026926274868248640) (lf 119310502109321) (lf 119310502109321)) (node (lf 1007715) (lf 137999850209318) (lf 1007715) (lf 1007715))) (node (node (lf 80999653353768227677749252) (lf 85765799510027) (lf 8191210135125922136086) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 7379562406379015110684) (lf 12819226791) (lf 12819226791)) (node (lf 51132995624981) (lf 1144030862041055308) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056429) (lf 5534689829625983565832) (lf 2056429) (lf 2056429))) (node (node (lf 1946329107) (lf 105562176831552) (lf 828755801064947750) (lf 1946329107)) (node (lf 11585104751532957909018) (lf 8412616112101741101100) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832853149) (lf 137997836353544) (lf 14832853149) (lf 14832853149)) (node (lf 3293467) (lf 828755799051681800) (lf 3293467) (lf 3293467))) (node (node (lf 2080595991) (lf 10469687324) (lf 118759604682840) (lf 2080595991)) (node (lf 15235342531) (lf 1144014369366655030) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526567) (lf 1130496975025029142) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342663) (lf 7231817308207136849932) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 3539325) (lf 7305658332095684329492) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 868438) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119860593516682) (lf 9371927879724791709760) (lf 119860593516682) (lf 119860593516682)) (node (lf 2056403) (lf 138001461477438) (lf 2056403) (lf 2056403))) (node (node (lf 81605370723245044590002182) (lf 864785690750451723) (lf 6272640667264605274138) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 9150485866255372320796) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 136347495776332) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140203773386943) (lf 6124994647185017716744) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84023517546408279781031942) (lf 119856096297036) (lf 7453340380972290916390) (lf 84023517546408279781031942)) (node (lf 69823216705591) (lf 981879282807259180) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144036915530023070) (lf 1130525561388253192) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3195179) (lf 972878683709308936) (lf 3195179) (lf 3195179))) (node (node (lf 1297071879269629968) (lf 126455380754476) (lf 108858631127110) (lf 1297071879269629968)) (node (lf 125908377182341) (lf 109956263641146) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274569) (lf 1130500273828397082) (lf 7047274569) (lf 7047274569)) (node (lf 3293521) (lf 7453223273088327909388) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13221798021) (lf 1105978) (lf 101165002719252) (lf 13221798021)) (node (lf 97318390292621) (lf 17046683754) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 1144024264971223112) (lf 7449747535) (lf 7449747535)) (node (lf 8523800631) (lf 1130525565012131902) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187857) (lf 1035927979182309430) (lf 91264834125856) (lf 1187857)) (node (lf 11437512784544503578662) (lf 981870486714236956) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564368585) (lf 9371981933915436531796) (lf 14564368585) (lf 14564368585)) (node (lf 3547567) (lf 7305604282303086018568) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957989897477251082) (lf 7114244107) (lf 855785095679164458) (lf 85232590957989897477251082)) (node (lf 1144019871287656606) (lf 954863182198292534) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1035953273856082082) (lf 1130507969470382092) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424565) (lf 891787499989942280) (lf 3424565) (lf 3424565))) (node (node (lf 303139) (lf 12885426234) (lf 303139) (lf 303139)) (node (lf 127007486189767) (lf 139646433067066) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742821) (lf 138001460477984) (lf 7315742821) (lf 7315742821)) (node (lf 3473755) (lf 101164465651724) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 155655) (lf 3441003) (lf 7010456383720266088468) (lf 155655)) (node (lf 127005875298467) (lf 139650862661696) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333745221) (lf 136347495776314) (lf 57730333745221) (lf 57730333745221)) (node (lf 140203773452495) (lf 137999715991588) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 106507) (lf 15435874315) (lf 8191048005539336503318) (lf 106507)) (node (lf 4228243499) (lf 819740901202378780) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 9371972920119112007752) (lf 6107603027) (lf 6107603027)) (node (lf 136905573990584) (lf 1130534363252768862) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1812127763) (lf 139647305891898) (lf 891813892295540772) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 8412535047308448284716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 1117012562409242714) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195157) (lf 6272640657369000624136) (lf 3195157) (lf 3195157))) (node (node (lf 103914386186381) (lf 136348770959466) (lf 891820490707484740) (lf 103914386186381)) (node (lf 5033730115) (lf 954863182198439990) (lf 5033730115) (lf 5033730115)) (node (lf 1099008066820014244) (lf 1130512368053829652) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3440961) (lf 666609716033650700) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597575) (lf 3449251) (lf 81370840039444) (lf 1597575)) (node (lf 7046832137) (lf 16643981388) (lf 7046832137) (lf 7046832137)) (node (lf 118760746287240) (lf 1144019866924712000) (lf 118760746287240) (lf 118760746287240)) (node (lf 811059) (lf 1130507971483648042) (lf 811059) (lf 811059))) (node (node (lf 86321394720901) (lf 954848888546885643) (lf 82470352060438) (lf 86321394720901)) (node (lf 35737416622125) (lf 8043645193033766928412) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544200349672429731860) (lf 7114244172) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2007261) (lf 6124985639985762959368) (lf 2007261) (lf 2007261))) (node (node (lf 10182981046450943836164) (lf 1116998270033264704) (lf 7453277330577507614758) (lf 10182981046450943836164)) (node (lf 12953559197) (lf 9371846803936382615596) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 1130496974085505032) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 7453250292487068925960) (lf 3490077) (lf 3490077))) (node (node (lf 6375596055) (lf 10469851164) (lf 891817186803892286) (lf 6375596055)) (node (lf 46734412161093) (lf 8486529194683838267446) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143297191) (lf 1130507970141470742) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195211) (lf 738667307118886924) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483200005) (lf 3441023) (lf 8781397857995132813332) (lf 2483200005)) (node (lf 94569476931722) (lf 126458467762266) (lf 94569476931722) (lf 94569476931722)) (node (lf 59928820162635) (lf 1035933474525855808) (lf 59928820162635) (lf 59928820162635)) (node (lf 1728691) (lf 111063023444042) (lf 1728691) (lf 1728691))) (node (node (lf 1433745) (lf 1026915282100977708) (lf 7453232287984164061210) (lf 1433745)) (node (lf 3959873587) (lf 981870486714155036) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 1026937269984608340) (lf 48934106488855) (lf 48934106488855)) (node (lf 1148555359906676926) (lf 7231799291609604079624) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 100065692762246) (lf 136347495530507) (lf 7453376409769309945894) (lf 100065692762246)) (node (lf 96114251527134608856825886) (lf 8412697176895033917484) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1818844) (lf 1103463281961631756) (lf 1818844) (lf 1818844)) (node (lf 3326251) (lf 7305766411889671651336) (lf 3326251) (lf 3326251))) (node (node (lf 2885984291) (lf 12214288438) (lf 999910174930747466) (lf 2885984291)) (node (lf 8412670170696942895236) (lf 1026930672914726970) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121032777) (lf 1130514567479771162) (lf 8121032777) (lf 8121032777)) (node (lf 3391829) (lf 828753600296828940) (lf 3391829) (lf 3391829)))) (node (node (node (lf 188423) (lf 13422878792) (lf 7453367392674450538516) (lf 188423)) (node (lf 103915728511117) (lf 774704902915325980) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 8486457146985404858440) (lf 6375989319) (lf 6375989319)) (node (lf 17114800375) (lf 134703328395332) (lf 17114800375) (lf 17114800375))) (node (node (lf 5435957261) (lf 105557411708939) (lf 111057654333472) (lf 5435957261)) (node (lf 101717107957927) (lf 1116978477548617756) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354006204616) (lf 119853881704534) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227913) (lf 747672307484590088) (lf 3227913) (lf 3227913))) (node (node (lf 120407060603027) (lf 119853881704459) (lf 972870984980430890) (lf 120407060603027)) (node (lf 1581121) (lf 100062672142390) (lf 1581121) (lf 1581121)) (node (lf 57731139264549) (lf 1130514566540247052) (lf 57731139264549) (lf 57731139264549)) (node (lf 3359031) (lf 972852292208951304) (lf 3359031) (lf 3359031))) (node (node (lf 827429) (lf 704570) (lf 827429) (lf 827429)) (node (lf 1035941177416278150) (lf 116555346772026) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315693613) (lf 16844980256) (lf 7315693613) (lf 7315693613)) (node (lf 3244383) (lf 882782498147827724) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 286739) (lf 3285391) (lf 693635711844433940) (lf 286739)) (node (lf 1035927981061849222) (lf 119860189937736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852041) (lf 7822320312737077985344) (lf 48933703852041) (lf 48933703852041)) (node (lf 15973843120) (lf 101166210834470) (lf 15973843120) (lf 15973843120))) (node (node (lf 1155211) (lf 1138794) (lf 6493992586751244533782) (lf 1155211)) (node (lf 7449600047) (lf 954848888547131420) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 1117002666804592712) (lf 14698586323) (lf 14698586323)) (node (lf 1007707) (lf 630578716770140168) (lf 1007707) (lf 1007707))) (node (node (lf 14161191059) (lf 954868683179196480) (lf 882795692287361060) (lf 14161191059)) (node (lf 136352328261814) (lf 981879282807029804) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869909) (lf 1144040757645885542) (lf 6241869909) (lf 6241869909)) (node (lf 3227927) (lf 7231871349203642138632) (lf 3227927) (lf 3227927))) (node (node (lf 990895282651873420) (lf 1144050654123114616) (lf 909835988728627270) (lf 990895282651873420)) (node (lf 5570650179) (lf 1144014369366573110) (lf 5570650179) (lf 5570650179)) (node (lf 61029942616103) (lf 1130525562193559572) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195205) (lf 8781316788803793485836) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 3187075) (lf 7305649324896429572116) (lf 1335443)) (node (lf 1400875) (lf 125358553464916) (lf 1400875) (lf 1400875)) (node (lf 50032947060803) (lf 954868681233039424) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056437) (lf 1130525563669954602) (lf 2056437) (lf 2056437))) (node (node (lf 702640716170477700) (lf 1026906483658555403) (lf 101165404782618) (lf 702640716170477700)) (node (lf 106114751783085) (lf 9371810766343270563868) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311307530389) (lf 1035947767908483148) (lf 119311307530389) (lf 119311307530389)) (node (lf 1810621) (lf 7010429355525432049672) (lf 1810621) (lf 1810621))) (node (node (lf 954848892909928580) (lf 981894679258415176) (lf 891813892429758502) (lf 954848892909928580)) (node (lf 35738356244535) (lf 1035922479140929580) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658223678075989245982) (lf 138001058430984) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244321) (lf 7305703361494888349704) (lf 3244321) (lf 3244321))) (node (node (lf 14966579355) (lf 11543199788) (lf 7969885260326791331908) (lf 14966579355)) (node (lf 97926090784102505085681668) (lf 1144014369366818870) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108012517094375590) (lf 1130525562327777302) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391821) (lf 855760899175350284) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000343173) (lf 136348770959367) (lf 7453277320681902964756) (lf 10000343173)) (node (lf 26941055131661) (lf 126459138850916) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551710733) (lf 9372062987713613070400) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007253) (lf 138003206307928) (lf 2007253) (lf 2007253))) (node (node (lf 1695883) (lf 94567328989228) (lf 855785094605422618) (lf 1695883)) (node (lf 20669939748) (lf 1116978477548535836) (lf 20669939748) (lf 20669939748)) (node (lf 103367511432038939215151174) (lf 1144030862041071700) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195139) (lf 7969669054559328321544) (lf 3195139) (lf 3195139))) (node (node (lf 32437673631771) (lf 981901276328181844) (lf 909818391173873702) (lf 32437673631771)) (node (lf 106115691372703) (lf 1026915280154820652) (lf 106115691372703) (lf 106115691372703)) (node (lf 6913040483) (lf 134699569905676) (lf 6913040483) (lf 6913040483)) (node (lf 3457325) (lf 7453367386077380771848) (lf 3457325) (lf 3457325))) (node (node (lf 12013838499) (lf 116560447045686) (lf 12013838499) (lf 12013838499)) (node (lf 47834058006599) (lf 1144024264971190330) (lf 47834058006599) (lf 47834058006599)) (node (lf 61030076801067) (lf 1130534358689366042) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539285) (lf 6494019602851450667020) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1237127) (lf 1138764) (lf 891794097059708948) (lf 1237127)) (node (lf 6936768500368374268044) (lf 8412490002516081475612) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972619) (lf 981894675970048072) (lf 14966972619) (lf 14966972619)) (node (lf 17114783927) (lf 138001997496390) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288604689) (lf 116557561364538) (lf 7305658340891777351716) (lf 3288604689)) (node (lf 101717107859607) (lf 981870487788011548) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 125351439925334) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 909801896485847048) (lf 3195149) (lf 3195149))) (node (node (lf 981871590655615114) (lf 1144034160575987723) (lf 7305793455477668479024) (lf 981871590655615114)) (node (lf 175926222913568) (lf 7822284278442500816950) (lf 175926222913568) (lf 175926222913568)) (node (lf 59930162274341) (lf 1130525561656688652) (lf 59930162274341) (lf 59930162274341)) (node (lf 3391803) (lf 5534689831825006821388) (lf 3391803) (lf 3391803))) (node (node (lf 94569074278532) (lf 868410) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166964805) (lf 136347495612474) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676909) (lf 138004682096672) (lf 15906676909) (lf 15906676909)) (node (lf 3514795) (lf 909804097522712588) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 765693303332274196) (lf 1106053)) (node (lf 2617548809) (lf 136352864600136) (lf 2617548809) (lf 2617548809)) (node (lf 99135754527523827993837576) (lf 900825485704495168) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1007735) (lf 1130514568285077542) (lf 1007735) (lf 1007735))) (node (node (lf 1155085) (lf 17046757502) (lf 747680008495218710) (lf 1155085)) (node (lf 16040468655) (lf 1035913683047759900) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 1026937269984591948) (lf 14698569875) (lf 14698569875)) (node (lf 1007725) (lf 7010393326728413020168) (lf 1007725) (lf 1007725))) (node (node (lf 12013756563) (lf 1026926274868150283) (lf 90166933454884) (lf 12013756563)) (node (lf 16644571321) (lf 8412580083304722071596) (lf 16644571321) (lf 16644571321)) (node (lf 6241820701) (lf 666607519896076296) (lf 6241820701) (lf 6241820701)) (node (lf 3162395) (lf 7969741112153366380552) (lf 3162395) (lf 3162395))) (node (node (lf 2214846491) (lf 105563585773596) (lf 111063023091786) (lf 2214846491)) (node (lf 14161584323) (lf 9371900852629469298742) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 1130488178931875862) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162439) (lf 6125012663782550487052) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 3416479) (lf 738671709728833556) (lf 1089541)) (node (lf 58827831894059) (lf 139652204838996) (lf 58827831894059) (lf 58827831894059)) (node (lf 99739700883462732043010058) (lf 8412697187890150195264) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023651) (lf 1130512369932877872) (lf 2023651) (lf 2023651))) (node (node (lf 385041) (lf 1116978478823964700) (lf 909811792090497050) (lf 385041)) (node (lf 12953460909) (lf 8043681221830785957916) (lf 12953460909) (lf 12953460909)) (node (lf 121510330671253) (lf 125351439925324) (lf 121510330671253) (lf 121510330671253)) (node (lf 14093884496544902529118) (lf 666607517010395144) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 116558702747780) (lf 1117002668079775816) (lf 999900283486847014) (lf 116558702747780)) (node (lf 35738356211759) (lf 8043735273822407524396) (lf 35738356211759) (lf 35738356211759)) (node (lf 17114587343) (lf 1103490769484300296) (lf 17114587343) (lf 17114587343)) (node (lf 3260711) (lf 882806691161735176) (lf 3260711) (lf 3260711))) (node (node (lf 999903581552459926) (lf 116559775957036) (lf 972885278631592004) (lf 999903581552459926)) (node (lf 125908377182403) (lf 981890277923356730) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273498697) (lf 137999044313114) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178833) (lf 76971182915596) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074117765) (lf 11543085067) (lf 909828289731313684) (lf 11074117765)) (node (lf 11068532859376786292772) (lf 15435907174) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1695823) (lf 1026930672914759752) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 1130511271360757822) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433759) (lf 900819990092513334) (lf 891797393983979546) (lf 1433759)) (node (lf 1499191) (lf 8412670146501176623132) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 9371927890719907987540) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326211) (lf 6051225685288554807304) (lf 3326211) (lf 3326211))) (node (node (lf 50031738740763) (lf 1117009265149542484) (lf 828759099868315690) (lf 50031738740763)) (node (lf 140200551833775) (lf 1144008871808679980) (lf 140200551833775) (lf 140200551833775)) (node (lf 15369789635) (lf 1130496974353940492) (lf 15369789635) (lf 15369789635)) (node (lf 3309873) (lf 882780300735184904) (lf 3309873) (lf 3309873))) (node (node (lf 15235080355) (lf 126456051843126) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 125351037075514) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261609002) (lf 138000118136864) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3178841) (lf 7453277316283856453644) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9740205138888510980100) (lf 1106006) (lf 8781559987581718446100) (lf 9740205138888510980100)) (node (lf 8707709974640019669132) (lf 819740897981153308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845519) (lf 8412697192288196706376) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264484952) (lf 138002265931850) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 11879456909) (lf 125353654517818) (lf 828755800930730020) (lf 11879456909)) (node (lf 100617327796375) (lf 1035913683316555804) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584816600607743361050) (lf 1144040757645852758) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326221) (lf 828752500516749320) (lf 3326221) (lf 3326221))) (node (node (lf 18143888236565) (lf 1117018061242564708) (lf 891809490222497840) (lf 18143888236565)) (node (lf 106115557171377) (lf 864791191127326774) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134568224772871192612) (lf 1130488178797658132) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3522875) (lf 6124985642184786214924) (lf 3522875) (lf 3522875))) (node (node (lf 1026915284114751620) (lf 12885524544) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874311) (lf 119853881704506) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826438324303) (lf 134702523777060) (lf 69826438324303) (lf 69826438324303)) (node (lf 3457381) (lf 5682272796012252938260) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 6272586620770541846548) (lf 155653)) (node (lf 6912663591) (lf 126456722931776) (lf 6912663591) (lf 6912663591)) (node (lf 48933703852101) (lf 1144039658134208570) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911023) (lf 137999715794980) (lf 16040911023) (lf 16040911023))) (node (node (lf 109960827576454) (lf 15301640203) (lf 693636808134836246) (lf 109960827576454)) (node (lf 4228259887) (lf 819740899860201500) (lf 4228259887) (lf 4228259887)) (node (lf 1513254010118275088) (lf 8486529204579442917448) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 136905708437720) (lf 16845176912) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1812111379) (lf 136347495383051) (lf 7453277329477995986980) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 819749695282135084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245001371) (lf 9150612001129799385178) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 738665111048454152) (lf 3293455) (lf 3293455))) (node (node (lf 51129505521677) (lf 1144040758518464614) (lf 104465953325118) (lf 51129505521677)) (node (lf 106115490054320) (lf 8412616117599299239990) (lf 106115490054320) (lf 106115490054320)) (node (lf 1099008066820260004) (lf 1130507970007253012) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3350935) (lf 7231790286609372577804) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138823) (lf 3375481) (lf 909808493555613716) (lf 1138823)) (node (lf 3288637449) (lf 15301640268) (lf 3288637449) (lf 3288637449)) (node (lf 118760746303684) (lf 1035933474257207360) (lf 118760746303684) (lf 118760746303684)) (node (lf 1007699) (lf 1130534359494672422) (lf 1007699) (lf 1007699))) (node (node (lf 81000833945388945089052676) (lf 864776894657298443) (lf 7305793441184017317910) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 864776895462899740) (lf 16040452263) (lf 16040452263)) (node (lf 51133264076821) (lf 119852807929932) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056413) (lf 5682263782215928414216) (lf 2056413) (lf 2056413))) (node (node (lf 5704425491) (lf 105560230330379) (lf 7010528451209908797478) (lf 5704425491)) (node (lf 11585104751532957843482) (lf 8486403088396713525292) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810645) (lf 1103472077786349576) (lf 1810645) (lf 1810645)) (node (lf 3326235) (lf 7010528434717234380808) (lf 3326235) (lf 3326235))) (node (node (lf 4228112411) (lf 119857237147676) (lf 122058139566174) (lf 4228112411)) (node (lf 14161633475) (lf 8412697182392592056374) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 1130500273559961622) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457353) (lf 7305604284502109274124) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409392645) (lf 3359103) (lf 7453232284685629177876) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 16643981398) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119860392116362) (lf 8486529200181396406336) (lf 119860392116362) (lf 119860392116362)) (node (lf 2056371) (lf 134703329247300) (lf 2056371) (lf 2056371))) (node (node (lf 1187979) (lf 94563100622859) (lf 828753601236353050) (lf 1187979)) (node (lf 450611) (lf 9371846795140289593372) (lf 450611) (lf 450611)) (node (lf 9003002018649834291348) (lf 139646433312844) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1148555360443678942) (lf 6272568599774962565128) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 100615985488019) (lf 125351037075467) (lf 7305793449980110340134) (lf 100615985488019)) (node (lf 69823216705583) (lf 1026915279752052780) (lf 69823216705583) (lf 69823216705583)) (node (lf 14967087321) (lf 134699302060040) (lf 14967087321) (lf 14967087321)) (node (lf 3244331) (lf 101164197412872) (lf 3244331) (lf 3244331))) (node (node (lf 1297071879269613584) (lf 11543593004) (lf 972886378143219782) (lf 1297071879269613584)) (node (lf 1026937276696404162) (lf 954873077803057210) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66527500738633) (lf 138001058578458) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342673) (lf 738667311682322444) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7231862348606289805445) (lf 475147) (lf 7305766418486741418004) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 139654620758136) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 954873077937373256) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 138001460822078) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140957193) (lf 100064887128118) (lf 104465953177632) (lf 1140957193)) (node (lf 11437512784544503578646) (lf 1026906483659030556) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711885013) (lf 1144030862041235540) (lf 16711885013) (lf 16711885013)) (node (lf 3383707) (lf 7453178234893030866952) (lf 3383707) (lf 3383707))) (node (node (lf 85232590957989897410068490) (lf 136347495612427) (lf 101166479114282) (lf 85232590957989897410068490)) (node (lf 1144019871287591070) (lf 981884780365168694) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1876069) (lf 1103489670241091596) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 8781541966586139164680) (lf 3473717) (lf 3473717))) (node (node (lf 6778298403) (lf 13422362682) (lf 6778298403) (lf 6778298403)) (node (lf 927851487757353094) (lf 981901273039798330) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315742797) (lf 134703328296992) (lf 7315742797) (lf 7315742797)) (node (lf 3490139) (lf 999900281742016524) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 155659) (lf 3457387) (lf 7231817312605183361044) (lf 155659)) (node (lf 127005875364007) (lf 13422395464) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 139646433312826) (lf 48933166948361) (lf 48933166948361)) (node (lf 1144045712428351662) (lf 1130496976098770982) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 221195) (lf 15436177510) (lf 693636812966674454) (lf 221195)) (node (lf 7449468971) (lf 9371765730346996776988) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 1035937872572366920) (lf 6107619411) (lf 6107619411)) (node (lf 2056315) (lf 5460866824533992112136) (lf 2056315) (lf 2056315))) (node (node (lf 10134659219) (lf 900825487650652224) (lf 101166076461092) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 9371765739143089799212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224362949183415074970) (lf 1144034160576118874) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227925) (lf 6494001586253917896712) (lf 3227925) (lf 3227925))) (node (node (lf 846763051944411276) (lf 139646433312779) (lf 909834889216999492) (lf 846763051944411276)) (node (lf 5570601027) (lf 1026920777310109750) (lf 5570601027) (lf 5570601027)) (node (lf 1892455) (lf 1130514567077117972) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 7969660049559096819724) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1204363) (lf 3473785) (lf 6125057704176870785044) (lf 1204363)) (node (lf 1333091880531165192) (lf 17046683724) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 1663051) (lf 954868679890862144) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 1130512369530224682) (lf 679987) (lf 679987))) (node (node (lf 95118293082253) (lf 954848892238331932) (lf 738675003700281370) (lf 95118293082253)) (node (lf 4362477615) (lf 8486367050803601473564) (lf 4362477615) (lf 4362477615)) (node (lf 12544200348022960848916) (lf 136347495612492) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007229) (lf 6272559592575707807752) (lf 2007229) (lf 2007229))) (node (node (lf 117108525670547) (lf 1144019867529101376) (lf 792724800862027814) (lf 117108525670547)) (node (lf 12684992669) (lf 954857684640301100) (lf 12684992669) (lf 12684992669)) (node (lf 69825364451415) (lf 1130500272620437512) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522845) (lf 8191120055436793167880) (lf 3522845) (lf 3522845))) (node (node (lf 6375858207) (lf 136349911810076) (lf 972881980096708670) (lf 6375858207)) (node (lf 55530505183301) (lf 1026920777712959542) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108016365720846534) (lf 1130512368188047382) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3244363) (lf 747674506507845644) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 7305676346494193844244) (lf 4630683653)) (node (lf 95668988559498) (lf 14630600794) (lf 95668988559498) (lf 95668988559498)) (node (lf 44535388921869) (lf 9371981922920320254016) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224480056518695862450) (lf 138002266783818) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695889) (lf 1026915279751708683) (lf 747682205907861530) (lf 1695889)) (node (lf 12282388643) (lf 1026906483658948636) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470487) (lf 1035944469373567060) (lf 52232641470487) (lf 52232641470487)) (node (lf 9408965512754617893054) (lf 7305586267904576503816) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 100066162565254) (lf 136348770959436) (lf 891803991053746214) (lf 100066162565254)) (node (lf 96114251527134608588390430) (lf 8486484153190006341676) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1818840) (lf 1130484879725854732) (lf 1818840) (lf 1818840)) (node (lf 3375405) (lf 7453340364479616499720) (lf 3375405) (lf 3375405))) (node (node (lf 2886000675) (lf 105565330604086) (lf 1071967769371410506) (lf 2886000675)) (node (lf 1026937276495052932) (lf 1035937872303685690) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61030211084331) (lf 137999044706330) (lf 61030211084331) (lf 61030211084331)) (node (lf 3424597) (lf 7010510422517748121612) (lf 3424597) (lf 3424597)))) (node (node (node (lf 319495) (lf 13422911560) (lf 882786896194338836) (lf 319495)) (node (lf 130304007577741) (lf 7822194192156302082076) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 954873079279550536) (lf 7449731143) (lf 7449731143)) (node (lf 16712130791) (lf 1103500669115629636) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731785) (lf 109960491499578) (lf 6272640672762163413028) (lf 2214731785)) (node (lf 101717107957911) (lf 1144000075715493916) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 1117012562409111638) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 792708304429383688) (lf 3260681) (lf 3260681))) (node (node (lf 120407194820755) (lf 119856096428122) (lf 855785096081817648) (lf 120407194820755)) (node (lf 35738356162593) (lf 1116992771199549494) (lf 35738356162593) (lf 35738356162593)) (node (lf 59930162520133) (lf 134699570298892) (lf 59930162520133) (lf 59930162520133)) (node (lf 3408183) (lf 74773770665992) (lf 3408183) (lf 3408183))) (node (node (lf 6778363941) (lf 14630469690) (lf 6778363941) (lf 6778363941)) (node (lf 1035941177349128326) (lf 1144030862041055290) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315497005) (lf 138003608223776) (lf 7315497005) (lf 7315497005)) (node (lf 3277151) (lf 882782499758440460) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 3309935) (lf 693635713455046676) (lf 548883)) (node (lf 1035927981531652230) (lf 125357748158536) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874249) (lf 900825484362317888) (lf 57729796874249) (lf 57729796874249)) (node (lf 15973843120) (lf 138001058676774) (lf 15973843120) (lf 15973843120))) (node (node (lf 1269899) (lf 16643981319) (lf 738672809240461334) (lf 1269899)) (node (lf 11879702699) (lf 85767678803996) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 1144024264971468872) (lf 14295916739) (lf 14295916739)) (node (lf 1007675) (lf 6124949611188743929864) (lf 1007675) (lf 1007675))) (node (node (lf 10403111059) (lf 954868679756480523) (lf 882795693897973796) (lf 10403111059)) (node (lf 136352328261814) (lf 1026915279751823404) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869901) (lf 9372063008604333998182) (lf 6241869901) (lf 6241869901)) (node (lf 3277079) (lf 7305658325498614562824) (lf 3277079) (lf 3277079))) (node (node (lf 8117414155484147122316) (lf 94568469331996) (lf 108863999836230) (lf 8117414155484147122316)) (node (lf 6644392003) (lf 8412670160794827784246) (lf 6644392003) (lf 6644392003)) (node (lf 57731273252903) (lf 134700107366420) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227973) (lf 5682272791614206427148) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 3219847) (lf 7453223277486374420500) (lf 1597587)) (node (lf 32438747504683) (lf 126458065109076) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979623499) (lf 9371900858127027437632) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007267) (lf 138000118644778) (lf 2007267) (lf 2007267))) (node (node (lf 774698310208405636) (lf 1026906486276390940) (lf 855768595756744730) (lf 774698310208405636)) (node (lf 11879702701) (lf 900805692481929244) (lf 11879702701) (lf 11879702701)) (node (lf 117112149942421) (lf 119853881704524) (lf 117112149942421) (lf 117112149942421)) (node (lf 1126034063100707004) (lf 7231790284410349322248) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 116558702747794) (lf 1035937874518523976) (lf 909828290939273254) (lf 116558702747794)) (node (lf 35738356244527) (lf 94565114150956) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967070927) (lf 1130507969201946632) (lf 14967070927) (lf 14967070927)) (node (lf 3277089) (lf 7453277314084833198088) (lf 3277089) (lf 3277089))) (node (node (lf 12819095703) (lf 105564659515436) (lf 891820485338775620) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 9372062982216054931510) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720617126) (lf 134700241584150) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440973) (lf 882782497342226444) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11074084997) (lf 10470088732) (lf 855785094202769428) (lf 11074084997)) (node (lf 24741897609229) (lf 15301689444) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 954873077803089992) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023543) (lf 138003608961118) (lf 2023543) (lf 2023543))) (node (node (lf 1302663) (lf 1116987273641295883) (lf 891813891624452122) (lf 1302663)) (node (lf 20669939732) (lf 1144000075715411996) (lf 20669939732) (lf 20669939732)) (node (lf 103367511432038939215151126) (lf 8412697198885266473044) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227907) (lf 8191029983444245594120) (lf 3227907) (lf 3227907))) (node (node (lf 32437539397651) (lf 1026937269984591883) (lf 8781559997477323096102) (lf 32437539397651)) (node (lf 140200686117047) (lf 9371972904725949218860) (lf 140200686117047) (lf 140200686117047)) (node (lf 7181475939) (lf 137998104789004) (lf 7181475939) (lf 7181475939)) (node (lf 3506477) (lf 882780299124572168) (lf 3506477) (lf 3506477))) (node (node (lf 15235063971) (lf 12214517814) (lf 15235063971) (lf 15235063971)) (node (lf 56630151028807) (lf 116553870311482) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030076604459) (lf 134701180551200) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359063) (lf 828755799320117260) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1368199) (lf 14228185172) (lf 909808493958610964) (lf 1368199)) (node (lf 8707709976289488486564) (lf 8486276978811053899804) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714443) (lf 1026930672914841672) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 1130525565549002822) (lf 16577781943) (lf 16577781943))) (node (node (lf 5436088337) (lf 119852807700491) (lf 7453232293481722200100) (lf 5436088337)) (node (lf 135802102669479) (lf 9150566931048665137180) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961290) (lf 1144039658134208598) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244301) (lf 6125057697579801018376) (lf 3244301) (lf 3244301))) (node (node (lf 981870491076804746) (lf 1035953267949748324) (lf 882802289357127728) (lf 981870491076804746)) (node (lf 106115691421881) (lf 8043645207327418089526) (lf 106115691421881) (lf 106115691421881)) (node (lf 13134568226422340206660) (lf 1103512759985618956) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3440955) (lf 5682263784414951669772) (lf 3440955) (lf 3440955))) (node (node (lf 125355869642914) (lf 16643981370) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729259987013) (lf 139646433148986) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 1130494776941264932) (lf 1957999) (lf 1957999)) (node (lf 3375461) (lf 8781559983183671934988) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 101165002129428) (lf 1138821)) (node (lf 7046750245) (lf 139651399532616) (lf 7046750245) (lf 7046750245)) (node (lf 119310502125765) (lf 9371846814931498893376) (lf 119310502125765) (lf 119310502125765)) (node (lf 974947) (lf 137999850012710) (lf 974947) (lf 974947))) (node (node (lf 24740957888517) (lf 17046683659) (lf 891813891356016662) (lf 24740957888517)) (node (lf 11745452199) (lf 85769020981276) (lf 11745452199) (lf 11745452199)) (node (lf 981901281160872082) (lf 1035944469373550668) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007709) (lf 7305541231908302716936) (lf 1007709) (lf 1007709))) (node (node (lf 14161240211) (lf 1026926277485690944) (lf 972867686445547556) (lf 14161240211)) (node (lf 34638576050203) (lf 900814488574951468) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241755165) (lf 1130484879457419272) (lf 6241755165) (lf 6241755165)) (node (lf 3195163) (lf 8191102041038283653128) (lf 3195163) (lf 3195163))) (node (node (lf 2214846487) (lf 109961632350236) (lf 111063023288394) (lf 2214846487)) (node (lf 15235326147) (lf 981884780365398070) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798886) (lf 137998775877654) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211591) (lf 6272586616372495335436) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 3441021) (lf 6272640663966070390804) (lf 872488965)) (node (lf 58827831861283) (lf 14630469718) (lf 58827831861283) (lf 58827831861283)) (node (lf 99740291179273090748661770) (lf 8486484164185122619456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023635) (lf 1130514568956166192) (lf 2023635) (lf 2023635))) (node (node (lf 385035) (lf 1144000075715018763) (lf 84667764310042) (lf 385035)) (node (lf 11879686289) (lf 8412616103305648078876) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 1144039658134208588) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 14093884496544902529086) (lf 8191020976244990836744) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1237015) (lf 1144024265575612488) (lf 101166210678822) (lf 1237015)) (node (lf 69823350956087) (lf 8412670155297269645356) (lf 69823350956087) (lf 69823350956087)) (node (lf 17114587295) (lf 1130512367248523272) (lf 17114587295) (lf 17114587295)) (node (lf 3309863) (lf 891813890416492552) (lf 3309863) (lf 3309863))) (node (node (lf 10625612834976808796176) (lf 11543429164) (lf 909835983359918150) (lf 10625612834976808796176)) (node (lf 125908377215173) (lf 1026926274868150330) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274597) (lf 1130493676758532122) (lf 7047274597) (lf 7047274597)) (node (lf 3211601) (lf 6493992581253686394892) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221601413) (lf 11543863340) (lf 101165002522644) (lf 13221601413)) (node (lf 11068532857727317475340) (lf 136354877866086) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436465227) (lf 1035937872303718472) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 1130512370872401982) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695903) (lf 100064886882358) (lf 972862188887408666) (lf 1695903)) (node (lf 34638307680279) (lf 8486457122796149047324) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426882121) (lf 1026937270387376212) (lf 66526426882121) (lf 66526426882121)) (node (lf 3350935) (lf 6125012661583527231496) (lf 3350935) (lf 3350935))) (node (node (lf 50031738707987) (lf 1144030862041055243) (lf 7010555475006696325162) (lf 50031738707987)) (node (lf 140200551833759) (lf 9372062976718496792620) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369789603) (lf 134702523580428) (lf 15369789603) (lf 15369789603)) (node (lf 3326257) (lf 7453376393276635529224) (lf 3326257) (lf 3326257))) (node (node (lf 12013887651) (lf 12214681654) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 126450682921018) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288167125515646877738) (lf 138000520839200) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359067) (lf 855785093665898508) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79174032212100) (lf 704523) (lf 999880487445594132) (lf 79174032212100)) (node (lf 8707709976289488437388) (lf 7084369465202851627036) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396576851988690042896) (lf 8486484168583169130568) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 206716307161192) (lf 1130525565817438282) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 11879456905) (lf 126453166161978) (lf 7453250307880231714852) (lf 11879456905)) (node (lf 105015642742935) (lf 9371981903129110954012) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825607806998102042) (lf 136347495776342) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162383) (lf 7010501413119470108680) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236557) (lf 1144039658134208523) (lf 96764003221552) (lf 18143888236557)) (node (lf 869299194305118384) (lf 9150449851752004452406) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13134568226422339960868) (lf 137998641659924) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3211583) (lf 6272559594774731063308) (lf 3211583) (lf 3211583))) (node (node (lf 125355869642884) (lf 116561118134336) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535120453641) (lf 1117012562409111610) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503516619794991923246) (lf 138001058660388) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3506533) (lf 6051207677487115059220) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 286725) (lf 3359083) (lf 6493947549655459119124) (lf 286725)) (node (lf 56628003266595) (lf 12885770304) (lf 56628003266595) (lf 56628003266595)) (node (lf 57729796874309) (lf 126450951569466) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718415) (lf 1130525563267301412) (lf 17114718415) (lf 17114718415))) (node (node (lf 109960827576452) (lf 15301959780) (lf 6125012669280108625942) (lf 109960827576452)) (node (lf 7449485359) (lf 8412535038512355262492) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 1026930673317609544) (lf 1728595) (lf 1728595)) (node (lf 136905708437688) (lf 134704670769240) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3422724115) (lf 136348770959418) (lf 792723701350400036) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 7822239236948668891180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 9371972930014716657754) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326223) (lf 8191093033839028895752) (lf 3326223) (lf 3326223))) (node (node (lf 10478164980977407000588) (lf 136347495776263) (lf 104465953521726) (lf 10478164980977407000588)) (node (lf 1597507) (lf 900819988146356278) (lf 1597507) (lf 1597507)) (node (lf 1099004218327990436) (lf 1103489670777962516) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375425) (lf 7305577262904345001996) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1204359) (lf 3408249) (lf 81369229426708) (lf 1204359)) (node (lf 7046832165) (lf 15435874380) (lf 7046832165) (lf 7046832165)) (node (lf 110514207752328) (lf 105560230428736) (lf 110514207752328) (lf 110514207752328)) (node (lf 1007667) (lf 1130500274902138922) (lf 1007667) (lf 1007667))) (node (node (lf 81000834017446539126980612) (lf 900805696709787676) (lf 891795196571336726) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 7822284264148849655836) (lf 16040583343) (lf 16040583343)) (node (lf 48933972254741) (lf 125351037157452) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056381) (lf 666607513789169672) (lf 2056381) (lf 2056381))) (node (node (lf 5704491029) (lf 1116998269764829248) (lf 828759099599880230) (lf 5704491029)) (node (lf 11585104749883086422042) (lf 900814490588217388) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810589) (lf 1130493675550572552) (lf 1810589) (lf 1810589)) (node (lf 3375389) (lf 7231889363602151653384) (lf 3375389) (lf 3375389))) (node (node (lf 6375596059) (lf 125354795368476) (lf 130854232637544) (lf 6375596059)) (node (lf 15235375299) (lf 9150566945342316298294) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 134702523662358) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490121) (lf 7453178237092054122508) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 747678907372978196) (lf 2483134469)) (node (lf 783720904639398026) (lf 17046683734) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981897982089117834) (lf 1026926275271098432) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859795) (lf 134703463465030) (lf 1859795) (lf 1859795))) (node (node (lf 1187975) (lf 94567328743468) (lf 7010510430214329516058) (lf 1187975)) (node (lf 483379) (lf 954848888547278876) (lf 483379) (lf 483379)) (node (lf 52232775721031) (lf 1144050653250650188) (lf 52232775721031) (lf 52232775721031)) (node (lf 1148555360443678910) (lf 828744803935240200) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 819742003734659206) (lf 7114162187) (lf 882796791798988838) (lf 819742003734659206)) (node (lf 69823216705567) (lf 94565114232876) (lf 69823216705567) (lf 69823216705567)) (node (lf 14899970264) (lf 137997836943368) (lf 14899970264) (lf 14899970264)) (node (lf 3260715) (lf 1071957875511640072) (lf 3260715) (lf 3260715))) (node (node (lf 1335331) (lf 136350985551916) (lf 999907975907491910) (lf 1335331)) (node (lf 954873085387358340) (lf 109956934729786) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8121032805) (lf 1130507970409906202) (lf 8121032805) (lf 8121032805)) (node (lf 3277139) (lf 6272640659568023879692) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1105927) (lf 1138746) (lf 7453340371076686266388) (lf 1105927)) (node (lf 103915728511141) (lf 6715389547731715719196) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989323) (lf 8043735289215570313288) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 1130534361105285182) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731789) (lf 1116992772475125814) (lf 12348882976) (lf 2214731789)) (node (lf 11437512780695877238806) (lf 1035913683047989276) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136903762026697) (lf 1026940568519524438) (lf 136903762026697) (lf 136903762026697)) (node (lf 3178761) (lf 693629114774667272) (lf 3178761) (lf 3178761))) (node (node (lf 87421711769747) (lf 136348770959446) (lf 891806191687614506) (lf 87421711769747)) (node (lf 9371810785588483047582) (lf 1026920777309962294) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 59930430972003) (lf 1130512367516958732) (lf 59930430972003) (lf 59930430972003)) (node (lf 3506485) (lf 8191264170624869285896) (lf 3506485) (lf 3506485))) (node (node (lf 368677) (lf 622650) (lf 368677) (lf 368677)) (node (lf 8486430125394151096454) (lf 1026937269984591930) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742765) (lf 138001997414432) (lf 7315742765) (lf 7315742765)) (node (lf 3539291) (lf 101164465848332) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286731) (lf 3506539) (lf 7305604288900155785236) (lf 286731)) (node (lf 819750800901554310) (lf 116561655005256) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259970569) (lf 1144050653250650170) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960177) (lf 1130500274633703462) (lf 16040960177) (lf 16040960177))) (node (node (lf 352267) (lf 868359) (lf 747680004065984534) (lf 352267)) (node (lf 4228243495) (lf 900805692213379100) (lf 4228243495) (lf 4228243495)) (node (lf 5839151123) (lf 9150620998433449492552) (lf 5839151123) (lf 5839151123)) (node (lf 1040507) (lf 5534653800828964536328) (lf 1040507) (lf 1040507))) (node (node (lf 10403094675) (lf 900825483422728203) (lf 7305766427282834440228) (lf 10403094675)) (node (lf 136902151184567) (lf 900814488306401324) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956382669815962) (lf 9371981942711529554020) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277077) (lf 828753600028393480) (lf 3277077) (lf 3277077))) (node (node (lf 990878240020267148) (lf 139647305891946) (lf 107764488208452) (lf 990878240020267148)) (node (lf 5033746499) (lf 1035927976699068470) (lf 5033746499) (lf 5033746499)) (node (lf 65428391796839) (lf 134700107169812) (lf 65428391796839) (lf 65428391796839)) (node (lf 3547567) (lf 8191020978444014092300) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3506553) (lf 6493992585651732906004) (lf 1335435)) (node (lf 1333122666856742920) (lf 14227783764) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 50033081294923) (lf 8412670166292385923136) (lf 50033081294923) (lf 50033081294923)) (node (lf 13651140118577370775602) (lf 1130514568553513002) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 95118293049477) (lf 981870486713761803) (lf 747682203089240090) (lf 95118293049477)) (node (lf 4362477613) (lf 864776897476165660) (lf 4362477613) (lf 4362477613)) (node (lf 12544200349672429617172) (lf 139646433149004) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1941725) (lf 6493920521460625080328) (lf 1941725) (lf 1941725))) (node (node (lf 117108525670533) (lf 1144019866924613643) (lf 855785095410728998) (lf 117108525670533)) (node (lf 105565801250972) (lf 981879282807177260) (lf 105565801250972) (lf 105565801250972)) (node (lf 12913148743045081579550) (lf 134702523547656) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178785) (lf 828759097586614280) (lf 3178785) (lf 3178785))) (node (node (lf 10671579287) (lf 139648446742556) (lf 7453376426261984362564) (lf 10671579287)) (node (lf 55531042054213) (lf 9371972910223507357750) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846502) (lf 1130514567211335702) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3260747) (lf 765688905285763084) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630814725) (lf 1105931) (lf 7453250299084138692628) (lf 4630814725)) (node (lf 1417261) (lf 136354072559706) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 1116998268758081600) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040053) (lf 16845832272) (lf 2040053) (lf 2040053))) (node (node (lf 1302667) (lf 1026915282369413164) (lf 7969741122048971030554) (lf 1302667)) (node (lf 12282388627) (lf 1035913683047907356) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 116555346788436) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 7453160220494521352200) (lf 3162371) (lf 3162371))) (node (node (lf 819742003734659206) (lf 116554004594699) (lf 7969885243834116915238) (lf 819742003734659206)) (node (lf 96114251522628260181950494) (lf 981879283881033772) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1802456) (lf 1130485979237498892) (lf 1802456) (lf 1802456)) (node (lf 3391789) (lf 8781505937789120135176) (lf 3391789) (lf 3391789))) (node (node (lf 11208532131) (lf 109963377180726) (lf 118754235842640) (lf 11208532131)) (node (lf 1026937276696404100) (lf 109958276907066) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 59930565173291) (lf 1130525562596212762) (lf 59930565173291) (lf 59930565173291)) (node (lf 3473749) (lf 7305658327697637818380) (lf 3473749) (lf 3473749)))) (node (node (node (lf 581639) (lf 1105996) (lf 882786897804951572) (lf 581639)) (node (lf 103915460010125) (lf 774704903586414620) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 9150539933640156676168) (lf 7449862223) (lf 7449862223)) (node (lf 16712130743) (lf 134703328591940) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473609) (lf 5100748811) (lf 6494001601647080685604) (lf 3288473609)) (node (lf 105015777091751) (lf 8412697168098940895260) (lf 105015777091751) (lf 105015777091751)) (node (lf 52233044189259) (lf 1144034160575987798) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326217) (lf 855758700152094728) (lf 3326217) (lf 3326217))) (node (node (lf 711654513434574986) (lf 1117012562409111563) (lf 972878686393663536) (lf 711654513434574986)) (node (lf 175926223028272) (lf 1144014369366425654) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930430971973) (lf 137998105182220) (lf 59930430971973) (lf 59930430971973)) (node (lf 3522871) (lf 972852293282758664) (lf 3522871) (lf 3522871))) (node (node (lf 125905692565667) (lf 15301640250) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 125351037157434) (lf 1646665) (lf 1646665)) (node (lf 1941733) (lf 16442523680) (lf 1941733) (lf 1941733)) (node (lf 3318163) (lf 891789697402585100) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3342703) (lf 738671705165398036) (lf 548899)) (node (lf 8486322024707295297670) (lf 126457259802696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 8043681241621995257920) (lf 57730333745161) (lf 57730333745161)) (node (lf 1949872) (lf 1130507971215212582) (lf 1949872) (lf 1949872))) (node (node (lf 1400971) (lf 16644104312) (lf 828753600967917590) (lf 1400971)) (node (lf 11879702695) (lf 981870486714007580) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 116554004594764) (lf 14295916691) (lf 14295916691)) (node (lf 2089211) (lf 6272523563778688778248) (lf 2089211) (lf 2089211))) (node (node (lf 12013723795) (lf 105562176667712) (lf 891802891542118436) (lf 12013723795)) (node (lf 16644513974) (lf 94565114003500) (lf 16644513974) (lf 16644513974)) (node (lf 6241869853) (lf 1144050653250650218) (lf 6241869853) (lf 6241869853)) (node (lf 3293463) (lf 7453232278088559411208) (lf 3293463) (lf 3293463))) (node (node (lf 990895282651824268) (lf 100066027552796) (lf 108864000032838) (lf 990895282651824268)) (node (lf 13356277955) (lf 8486457137089800208438) (lf 13356277955) (lf 13356277955)) (node (lf 61029808365639) (lf 137998642249748) (lf 61029808365639) (lf 61029808365639)) (node (lf 3260741) (lf 828744804203675660) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597603) (lf 3375485) (lf 738671708118220820) (lf 1597603)) (node (lf 32438613270563) (lf 14227947604) (lf 32438613270563) (lf 32438613270563)) (node (lf 58829979639883) (lf 105560230510656) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007219) (lf 1130534359763107882) (lf 2007219) (lf 2007219))) (node (node (lf 774704907479523466) (lf 1035913685531148316) (lf 882790193923620890) (lf 774704907479523466)) (node (lf 12953460911) (lf 7822320292945868685340) (lf 12953460911) (lf 12953460911)) (node (lf 121510599237829) (lf 1117012562409111628) (lf 121510599237829) (lf 121510599237829)) (node (lf 2089087) (lf 7305577260705321746440) (lf 2089087) (lf 2089087))) (node (node (lf 116558232961156) (lf 109958276907019) (lf 101166210482214) (lf 116558232961156)) (node (lf 35738356244511) (lf 1116987273641558060) (lf 35738356244511) (lf 35738356244511)) (node (lf 17114587355) (lf 1103489669972656136) (lf 17114587355) (lf 17114587355)) (node (lf 3326241) (lf 792708308187611144) (lf 3326241) (lf 3326241))) (node (node (lf 14966579351) (lf 109962706092076) (lf 972885277557784644) (lf 14966579351)) (node (lf 117111478853827) (lf 900825483422728250) (lf 117111478853827) (lf 117111478853827)) (node (lf 9076870067985174806694) (lf 137998776467478) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457357) (lf 891789696731185164) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221568645) (lf 10469212171) (lf 882806691967041556) (lf 13221568645)) (node (lf 59926403964965) (lf 136354743648356) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947140) (lf 109956934762568) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523817079) (lf 16443179112) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433735) (lf 1116987274916986924) (lf 101165405372442) (lf 1433735)) (node (lf 169328146415636) (lf 954848888681562140) (lf 169328146415636) (lf 169328146415636)) (node (lf 1777753) (lf 981901274113589332) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 675614717875765256) (lf 3260675) (lf 3260675))) (node (node (lf 50029725442067) (lf 116555346771979) (lf 972868784883367974) (lf 50029725442067)) (node (lf 140200686117039) (lf 1035922479409578028) (lf 140200686117039) (lf 140200686117039)) (node (lf 7181492323) (lf 1103472078054785036) (lf 7181492323) (lf 7181492323)) (node (lf 3522861) (lf 7969876220142187741192) (lf 3522861) (lf 3522861))) (node (node (lf 11476983971) (lf 119858981978166) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 5771984954) (lf 56630687899719) (lf 56630687899719)) (node (lf 58830516477995) (lf 137999715434528) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424599) (lf 7453250294686092181516) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1630343) (lf 14227767307) (lf 8191264177221939052564) (lf 1630343)) (node (lf 8707655931444491223180) (lf 774704904928591900) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972615) (lf 109958277021768) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 138001997692998) (lf 2039929) (lf 2039929))) (node (node (lf 5436219409) (lf 125351036928007) (lf 747687705076613156) (lf 5436219409)) (node (lf 105015642841255) (lf 9371927859933582409756) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608357357961242) (lf 126450951569494) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260685) (lf 6272631650169745866760) (lf 3260685) (lf 3260685))) (node (node (lf 981871590588432522) (lf 125351439925259) (lf 882802290967740464) (lf 981871590588432522)) (node (lf 106115691421873) (lf 8412580088802280210486) (lf 106115691421873) (lf 106115691421873)) (node (lf 13134568226422340206628) (lf 1130534357749841932) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3473723) (lf 666609712812425228) (lf 3473723) (lf 3473723))) (node (node (lf 1026915284114751620) (lf 17046683706) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 1026940568519524410) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324327) (lf 1130496975964553252) (lf 69826438324327) (lf 69826438324327)) (node (lf 3391845) (lf 76972793921548) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1204357) (lf 3473779) (lf 855765297221861396) (lf 1204357)) (node (lf 3288653833) (lf 14227767372) (lf 3288653833) (lf 3288653833)) (node (lf 110514274869385) (lf 954868679756578880) (lf 110514274869385) (lf 110514274869385)) (node (lf 974931) (lf 1130525563401519142) (lf 974931) (lf 974931))) (node (node (lf 42334217674757) (lf 17046790270) (lf 972878684648833046) (lf 42334217674757)) (node (lf 12819226795) (lf 1116978477548388380) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 116555346772044) (lf 1744981) (lf 1744981)) (node (lf 893021) (lf 7453115184498247565320) (lf 893021) (lf 893021))) (node (node (lf 7748434236364146507923) (lf 1035933476472012864) (lf 999889284209819684) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 7822320301741961707564) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810651) (lf 1130485978969063432) (lf 1810651) (lf 1810651)) (node (lf 3244315) (lf 747672311913824264) (lf 3244315) (lf 3244315))) (node (node (lf 4228128799) (lf 10469605404) (lf 118759604551760) (lf 4228128799)) (node (lf 13624729795) (lf 1026920777310191670) (lf 13624729795) (lf 13624729795)) (node (lf 108203214755541699262988326) (lf 1130493676490096662) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3227975) (lf 828747003226963980) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 3473789) (lf 828753600833699860) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 15301640278) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233317385788735498) (lf 981890278997311552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 1130525564072607792) (lf 2023603) (lf 2023603))) (node (node (lf 647199) (lf 819749699509993516) (lf 6272631660065350516762) (lf 647199)) (node (lf 12953460881) (lf 8486403079600620503068) (lf 12953460881) (lf 12953460881)) (node (lf 9003002018649834406036) (lf 126450951569484) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093884496544902398014) (lf 666607518621007880) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10256632915856606773254) (lf 116557561364556) (lf 1071957877524906022) (lf 10256632915856606773254)) (node (lf 69823350956063) (lf 8486457131592242069548) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202699612367) (lf 1130514566271811592) (lf 140202699612367) (lf 140202699612367)) (node (lf 3408169) (lf 909828288926007304) (lf 3408169) (lf 3408169))) (node (node (lf 1297054836638056464) (lf 119858310889516) (lf 8781560015069509140550) (lf 1297054836638056464)) (node (lf 117111478853765) (lf 1035933474257109050) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500755017) (lf 1130494776270176282) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244369) (lf 828752500785184780) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074183301) (lf 12214919222) (lf 972878684514615316) (lf 11074183301)) (node (lf 11068532859376786243596) (lf 139653412798566) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436465223) (lf 109958276939848) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 1130514569895690302) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695919) (lf 981884783653765174) (lf 101166210138144) (lf 1695919)) (node (lf 34638307581975) (lf 954848890023739420) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 9371972926716181774420) (lf 66526426865737) (lf 66526426865737)) (node (lf 3449251) (lf 6272586614173472079880) (lf 3449251) (lf 3449251))) (node (node (lf 85231410240267290920763402) (lf 119855827861590) (lf 7305703380186586021930) (lf 85231410240267290920763402)) (node (lf 864796144030826654) (lf 900819985864540214) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007363) (lf 101164466003980) (lf 15504007363) (lf 15504007363)) (node (lf 3375413) (lf 891787498379329544) (lf 3375413) (lf 3375413))) (node (node (lf 15235113123) (lf 136351656640566) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 7114162234) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 109412288176132714901618730) (lf 16443179040) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3391835) (lf 882806691430170636) (lf 3391835) (lf 3391835)))) (node (node (node (lf 900799099506311300) (lf 1138774) (lf 81370840432660) (lf 900799099506311300)) (node (lf 1433647) (lf 7379517370382741323804) (lf 1433647) (lf 1433647)) (node (lf 12396576851988690042896) (lf 981894677043822664) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 206716307161176) (lf 138002266128458) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 96766755176584) (lf 9060565050) (lf 828759099465662500) (lf 96766755176584)) (node (lf 135802505322647) (lf 1144000075715657756) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610379350171) (lf 139646433312854) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211535) (lf 7231862342004387381256) (lf 3211535) (lf 3211535))) (node (node (lf 51129505521691) (lf 1144039659006836836) (lf 882809992917844030) (lf 51129505521691)) (node (lf 106115624304824) (lf 900819986133090358) (lf 106115624304824) (lf 106115624304824)) (node (lf 125909316706469) (lf 1130494775867523092) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244351) (lf 6493920523659648335884) (lf 3244351) (lf 3244351))) (node (node (lf 1368103) (lf 12885606464) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 1144034160575987770) (lf 57730333745223) (lf 57730333745223)) (node (lf 13503584176538181550126) (lf 1130507971080994852) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3539301) (lf 675621314945531924) (lf 3539301) (lf 3539301)))))))
set_option maxRecDepth 524288 in
private def p34106 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d2600f8051032e05d2986c9f3261a1a5c4ee834314c54d1e06480d525b54d16352854a8dc31b843e85285852e4a12986d30d13e54d0e34b837906c14c3698686330c821a3435182c706461dc4423875f05a607840f5858517594cfe32b867ca61b1a34165933f03c24c329a0c0950d3205dc0b986a70d4a00cc00f810f03e609a40cb47df90761f7a99fd33f05961a3419187710ef6211c3c7875f109a0b4c0f5868d24a618cc32086a30b0a1a64681852d19e54cfe165868d06461dc4423875f0c66190434b86a305a607840f585851a214cf634c869714c629342968a42905320ac414533b8e0a030a99ccdc7252236aa3e5c83b0f954cde16382d4a66b111c72f51f5849a38aa5bdc36b16f64cd48fa4c518b72300a5d9c3791b892dee34b8b7b06660d0c6284b7b8d2e2ecc19c8b7a8f0f0dbc3c38770a66b0cf45b55333858e0b4a998ce5f08d2399a996c09526594cbe0d88368a65b092c124803301b649aa948c1af25214cae165834306452116423884524cd4ca66e085d51b9547b68f68d20a4df49bc5a853278456388a70cc46b08ce3862992c10f25494a3606480cf25194c8e15493218d46186294cc073036a4a6296ed2dd0c194c7e163930ca5f74bec6cd819b1b394b1e15492c6a63b04fc08581031af54c6e34c8e2f244238b298cc8230e714c5e399931590461baa0a6c07302994c4e34c8d3f244234f2988c69908d211b470cce1b24423862987c06b01864b5c0a1530d85a6076c191530b908e1dc2984c0dd06d14c1e34c93058132110a981c0f301de348a980c2d325ff498c33e52fd812602d297dc19d034636ea379c8350de5479e31786a123ce206a97cc6e524cd4bde02d80b0a5eb20d43a152e188ee4b82979c0c3014a4bc637e88330de14bbe35386a500a2014c0ca52ed88d211b473846dd8f46030c36e8706a5d71c0406152e981860f6c38092e790461e7a972c69908854b8e1c784cf07bd4b8634c86970a8538ee34c846908da38f49108e3aa523025494852dfa44239d296ec45b0eb54b6e029807ca5ab4b5406152d990461c4a96bc71310461c0296ac703242604fa3adc0c30e0a0ac436cc6d90eb54b4e2ea8daea5a302340478dc0a59f20cc38852cd80d64aaa947c0c3251e1b9a965c2a3259301d4177820e8e43204c390527f8d4e1a5c064927ea58f1a8c30a52c583ae0932961c69706f20bbc1b052c1812602ca95fc1a3027d1b463688710a57b20d438e52bb83a2093295cc4730a854ade419879aa56b1c74959c8350dfd4ac6947872ea55f1a646ccc09502e535de6cc817d012635da956c0c905814aae06192a98dfa1b46368872f037d4a9e07c807ca54b06c493552a38e2a204c39d52a18e2220cc373529f8e621c2e41a870aa53b0bbc1b441fd812e07f2904c09924111cf636c873ca537014403e48099076202294cc2f1028d4a5e39e80c30db21c12948c699252107f614f824883eb07d401081fca52b108c9415293812a4a4608a8176a51f20cc37e4d9982f205ec0be8d991aee4a3602c80b0a5171a642358467251339e49108e80a50f03240658368a50b073c107528380e2020a940c52b0a9549fe1c28364a4fb1a8c320863300aa015c2c4527b8cae1af493cd1db0cf549de3518610a4eb01dc1cb83e8a4e7008c938c03703e549be2968b488dcb21143728837906e1a82936c9bd09ba26da935c69923bb02540bb43638cae47721b0c36301b60d82926c697054e183406e83648edf180436346e38dc61dba0edd24d0ee107660ec81db0c991a1632784e70d0949a625587d10cfe1b86370882ea4cf195c928523fa47e1dc2932c2d524c7209c930c83b0ec1497e413867e8dbf20a436f878b06dd4976368925b8f7611fa92cc66f0c9e0c3c34352578cca0f5c26946898cde193c1878688a4ab075401c47878dca1e1a929c6630d7d1dae423876aa4a31a3c35f47638ec60dc436f878aa49f2114926c8470ebd492e16a920d8d4248343b15249858a081417147cd90561f32923c6970cd61b1a922c64f0cda1a1c921c3790c2d49063e487dd908e1f7291fc847104948f632786848fab211c3ea45638ac6193291dc82b0ec548e615f82b701c1158e01980350ac548de0ef82a1048d48d619586b4a4670a7412352318c7618d42728684a45f19442c186af097948b6331833d05c548ae26c9229891212a2913c01f006a0f1a912c071244703f403e5221813211c41cf8446a43f32842e38c9a87ff0ffc7b583fb1ec10ffe90c8f6d07fe3d7a90ec131006607e290dc3290d69486620883f91ec5485e03b83e4a42b1e84909c8130e29484606980d90071483e35087f9241b20ac41e41d583a60754326520b80ee11c41f2520988e6111a903c0770d0a19b41f652058c22186414d920388f60382900c113093947fe22e8480a3fb01c403e407f80e2108c03f51fb821a04ca345c4e90d1547e6327868aa3ef193c3358688a3eb1a5c60651f380e203f404051f190661eea8f7c6a50a9d47b669f84f31a8547ae350836f107220ec3c451e98a2a1a4c21a85e509ea1a843ee91e7908e20da8f2c67d0aee478e41387f790761fda8f0c6a10ea6206441f51df8d26145421a84faa3bb19f435e91db904a47664238844a3af04740b851d58cba19fa24bc495092e00e28e9c62105a5474634a82cb06660c8220cc3d70831) (ReplayFast.packedGroup 6 0x27da70cc0590165382e1b580ed027a095c0cc806926ae17e46df808d263a1c4438a883310261bc43818e0b018638646fa82291c45386612b8dbf011a0dac07680c901b60ab470792f705823564127803d1c75382e06e80db0d32191432086390d2e4c4470c8e251c3e18340dc830d1c2e4e3c5bd84371c3648842d945f984ae4bbc0cc821f01da01a4046931d0e2a204c381873b0bf2086c6fc45f98bf2086c1118e0a9c7705f405145f980d2066498e871510261d1c39d8703011a03b406e80c901b61a5c0e68289018608242c682c10c1a093c120823f271217e418e81b91ccd37e60cc80dd01b61a5c6fc81cd0512030c1048e3b0b1a1834720535786d6095c35386a503264e949ab808d0d4e1a9412b819300d206649ab931d0436087c38988230e3e042c0bc80db274e05840af84f31c0e37e471f823303724daa703c0db26ee4d4c7038df703724e1c6ff535784ae036c10f821b26ad4ea64098735037d4d5e9ab8dc2a74f1a9c35282570326036c10f821b274e380c9a98e3ca74f037406792e4a74b095c0bc80ed027a066406e80cf00d21a646df808d02164c7438a87131026208c381871f02be05849d284431c354e9604681990c8a18e42798e1f03720c3470b8b7b066a10dc06153a385160a0471c53a181ba036c34b846508d239d4745939f8b5618329cec5d51cf94e6e0348043081e01ea70cc6991c314e661498e36a72f03b40788deaa72b37dc1148e34a72716ac70082291ced4e46951813ea51711bc945538f8d321a5c5d4833916c94e366f492211bcd382e70593651c694e2e4098780a563030c95881c29b4b38e416f8da4a7130a240e6808f0d2e1c0c39d80c3041216342fc860d25163a2a997c69705324cba9c3c10b0346023c18e82df02be4c7496c871ea567006406192b30da54aee3f787489bf337e4713809725754e161789342a70704349bf5381853618329b2c1d126c9052e039814aa6ff01cc0db8148a6fb111c71e479590461e529bdc1d104f14de608692988f471e143d153778126098c1245375a67e4dce9319332a5e34bc4061537180b609940e881f2a6df1bfc06152b5863a030c95a815ea3e3030c24191f10df94db614d8610a6d7389c18e8e38a6ab025c9aa4373868e0dca9b4c0fb05814d9e0bc817d25ee35829b2c09704c2092a9b1c2a50c254d861778380a597073c965535f8cee0c5a0a3c073036a051a9aec31d02bd4cf603480e5014601ec99cd3150de94c76085813ea58b0c7411f527d8d2e35f26eec075250935f60d8829906c935ee047823e911f180c93b4173812a1a9c3528699052e0b0406480fb02e649ac08781968ee70abc1b9477186720dba35fc295049902ee04180bb04af06cc9a241e38e2220cc39781c281774c3435f8771061e0dac034807901064a4404a82db0d32191431c868d0d2e05cc93581790202043c53189f31122293453082c7111e2ecc6be8773027e1c5412b881301764c0c3a38ddd06f24d041868dd7052e078c0f392c50482376a3b9c1ab0352499c191876190920d1641d877284af00fc16380690e221c5441988130dce1c243a3807b0256172c289933f104e20ec41c87610ee61a841698323064e095c0f1834504812ece03480ed033a06f409f92d90e65223e35f8771010622444f9869714c64a44353868d1b3a03b44478da507020894198931e911f020c9488d9d012a1a640b98179261a0dac322863906f24d0418693391b3e0a5c0cf834503c6079c96281bd1b464c7439a47718d7e020c948930d0d4e191431c8385060e06c49a086450c72020c948930d060e18cc198868d0d2e298c4f982c706461dc44238825111e1a1c530488fa67e08a46fe46bf911e281c35f836f044a49f235fc9f30d2e298c34687890f1a20ec3c78773109a0c8c310933d0d7d020e99080831af62ecc6e7c07100a6488a5d9cd211b9e2ecc6e780831af64c3432286390d2e4d74183830d061e298c4f98a61058e0b543b4878f10624cfc1148dbd00be073c15d81f2a6bb020c6bd810d0d4e1a949ae8dbf043636f402f81310326024c07d80b4a6bb4c341798dc4a6b71f143c286fa9b9f1a5c9ad829906ca06e499e8dcea6b7371c447c697111d4d661cb83e48df31d243f786f8a6af36f49a9c0fb04d20b0298ec8130e8e090297bc09301f609a497b434790521e2a041c083068e49f2977c2231ba149f6346869714c627cc5038339263d020e1a386971b8a0c6c0418d21044a086c6e18dbf2586371c447ca6313e60ce4503408382421a94319864300e2223c9a884bf0986139c02b8082911f01c435386a5032a4bbc9534347868e348434689f3111e36fc93e8dbd263e0cc49a9527d80e207ac10c8a551b8649f4911488f912227cc449888f0d2e298c1a38d211b8a4c3409082db05e60bbc6cd8dc703524c741a2871510261d1c9a98dbd03c6079c1208dc126ab075c14e824ca6a71a9c9a9922507010d1e9868dc5061e048434b8a6313e6224453083471076209c99f85c1045608a41118a5b1b8636f46df820b05764d4c0f94347858e01a498682db0d1a1d843b982d306460c9c0f181e704360d141a382411b7e1d1417988231b361c4c98e535382421a9c35286330c86018c02d84c3032a4d4651b8127135502d613480b4a69f0a5c107534d8cfa4d2e3508827107620e23a0c8190e81)) (q (ReplayFast.packedGroup 6 0x1eec38e87431c82057c009823f048a093c1a58e751d1648849ce434b84ae02d49aa92d1033201a4061870310261e0422193210192036c2798e4f0d72387c1a54d9381ba036c34c8d93251639d49d08e0a9b2710e473a84611ce535ce0bc80b526aa110c71e81b51c7e0a2c18e825725a20664034869901861bf437f8833106a1eec3a18e411caa39d47458ded244205ec0be8e7d1b2635cc2ea928d049e090a72ace3f063a13cc72786b90d2e27da727c6992511390622180b501ba036c21c8e771b8639ca71fc6991cba398c91084f31cbd38f698d84f31c6538ee715828d1ccd110e22192769c73368c6a78d9f251a2dd60e58b749c5301a40a04e1f86d60b0205dc0b526aa095c05d8e0fa652374a6fcc5d5087d378612b80b526aa37040cc80691bc1371605a93551bb6095c6e0819900d21a9c3528d5b032605f46e28e331bc306dc6d1931d07a60ccc0de4dc58d321a5c35c84f315ed36a614593988f3f0b6c107444381ba033c34c879f08ca117c2218e7a8f3f037434b80db0c1a163405a825726aa4b440cc80cf00d21a646d48dc51c6a3a1414583fd01861c04411879f08860f6c1c78e7e9b8b378403480cf01ba066405a935504ae4b4406d86970c1a16346d484031b8a120c6f54de180d2033c06e8199016a4d5412b92d101b61a5c306858d1b52100c6e284831bc236a49908257016a4d540cc8e831c6237340db831d1b6208a41e98e0502f205f497b8d6e9bc301a406780dd033202d49aa825725a2036c34b860d0b1a36a42018dc506624c8406a852b0376120c1148e051c9e0bcc9424dc58d321efc3e288230f0a1e7c38383db01860e1c1c7828b088e38ba6d4d321016a095c6d48dc7258637126d4c0dd0d2e036c306858d033236a47328e85036a06e41fe8db71c1e3a226d4cda91bc64c8405a92c31bc136a620180dd0d2e036c306858d00d236a429581b91bf2398470f8e2587b61dfe3bf879a9c3f002400b8e249b534c8405a8da91cc64b0c72a4da98806037434b80db0c1a16340cc80691c3e06d46d48e0f8216383a70fc0dd019e1a6473084830f7e208c3cf83db070e0e3c99a4da9a64202d412b81bb258636a270cd3150f7d383e03484cf028248541ee44398d2e4e7a170c28b063a005400b81650872091216ec2e105ba479a705d2211cf937f69768e7908ca3a026fcce63036e36aa6fbc6fd018537d69d182851c55370e20a84829aff4b7c73e40b5a68a02d40db8da1044636da6b1c0db019e071c0e6824d1b45358634c846908da4e32388c1b91bc502d638880b5044637c2621c83b103a18ba5bac24f047d1dfe41987bb09051c4605a8dd884031a6434b938f06660cf45ff41e38d321a5c5ba8c4306862eea05ace0b016a080438881e305b64d0c70a41e39c1602d410082571b7e03b40cc806903c64c72388c0b51c16080470745f9872e12e41e34201837203b412b819901ba033c03486990bf21c443bf87330e6a208c40986d50e06358410f82030402370c71f808d0216030c00c8467070e4df26b0c0ed033203740348003043e080c71f80c308ce4c1c71e477f83321cee07681c28e2b017c09847118bf20b6c0dc93431caa1c4410d8dfc8e23095c6e2808d01da066406e80cf00d24d949b38e2925520a24061846725ca39322fcc257043e1c446e18dc506f217e2388c199043e03b4034808d02164c745d9871502f205f440985f90e061cec10d8df906f2358497b8dfc816b382c0768257033201a405a8d7f043e1dfc6e38e3902164c745d9871102f205f44198e071ac61b9c03d92f7008237fa3bfc199016a35fc70580db019e01a4353828f0436088c6fa82491c32042c98e8bb30e2605e40be88230bf21dfc1c08349063a356c97b8df69c33095c6e84df59afe02d435385f91b4b0aec1c04d7f816a095c705819901b601a46df8e1702164c746d28bb30e2635640bc817b104635fc3bf928d1bea38341458d85863a0d2205ac2571c1603b406d80b51b7e385c6d28d591c3205e40bd8d7f251a37d4706831d1c1e36144f14e0fa64e383a6fad37704ca37d270ccda51ab2095c6df80ed0332036c06783d3063a3834126937703a237d670782251be9369612b8dbf011a382c076819901b6033c0be81bd07a61cd418e88131c1a1bdc124824f007a028a6c2c19901b64ddc706831d07a605ec6bf82bb25190f4e085808d1c46057a05ac25701da066406e80db01aa01a435386a505be371c70c808d021636140bc8191032636940de805907021ccc39a93771046204c71586d50dd61c4c38182890282030c05a807b00320fbc1e9838707ca397205ac0c9019e010405a8dfe9b0b0b7c6c24e0b8d2e0dac70582db06c2387c16f8da51b09389612b8dc70216023407680dd01aa033c03486a50d3201ec37388330d9e00641c384471cbe153c1c5838f1cb6397420e83e49b0b381c6c280c9019e00ec01e80b31ac5361612b8dc701da0664034807b0dd6208c3998d849c33036c06781c7039a47d26c2c1bf0192033c0bd817d1b0a38646b14da58d2e0b6c1b082df01da06640bc81bf0e66208c3758da51c0f39841f780dd01aa0ff42048e5d26b2396a6d2c6a70d4a095c0c981790d2e0b6c1b082df1b8e04f40dd852b01da01a403d8041043e381c6d24e238e3a20d439881be9c3f0dac34b8e0b05b60d8470b8333067a) (ReplayFast.packedGroup 6 0x2a360388055010102ce059932094fb1c0c0614a7b962610d4588470780a201c495340b3816637446df80b51a4208740f18dbc816702cc7328e17016a34d410e8dff03c7015491240b3a4ee2a3404680c10332037406d86970c1a16340598e1b1cfe01b414781e31b5e042c16f8707039a4e441044707843a35ca0f1ce7b07a2066406e80d5036e37a438380c30dfa20cc3dd848307de101c9ac8e688167030406d80c901aa033c05a86a70d4a191431c8b6b061a02cc9b282e10492093415d80210326078c53d807d1a5129ee16f8db7043a367a0f1c1e314fa056453d40b38c8a18e45b5830d018202340cc80c9019e02d46c58b6117fe0c746ac8da11a5238746ec806b0216014422e80f501861bfc41a871d0166057a6acc0c901aa02d453e82df2536347a5ffc0c901aa02d494d8d2a96c31a9c352819317fe0c7453e8d5b05be38746ec8b611ab1356e6ce8db116c2353a5ffce311bb638346ad8da3089a05f416f8a8096d703040db934496c305f42268a9094fb1a6453e4a8d818203745ff4a7d96d62d845b24a7b8d2e2a3453d833914f937e62678ca49beb00a46f9c02100f937b697880a696c310d45b04d619c1e020a060d2771ac2030435292e10a9537a673d80f51bd1378e73080f51bc5378605a8d2301ea35026e2d29b1ab5021e02b80869b73038401681489b17362c14582891c2d362e6c58e2a8e1f204c3874daba4fa4cbc1bc83088e2701a438980c28f3f116c23284391cb91c4e034870110461c4c3cf813e9b530db40de4d8d9b1a36e26c9d3a31bea389a6c6c5d51b45362e1478e0c9aff10d48ff4d79a56e1b9a6bbc0c324ba1bf26b9ce2f26ca380a100d2bd0f39078e10081e2816705e40594d6b88f6152a6b3c52b2689358623d934497ff030493b4b7b8f3a2dd641a87aa8e23025c14a80e08e0f1a64230845d1afd1c1615e80e08ba7030c96b8140816b4d1434c8697016a174c2a146d585fa0da22fdc0fb0b99175e34c84478132111a2e9d34508f649da2e6c075052e0382060c6410c721a5c0604443881211f221cc2a50871030614d80c0886f0db455143e587ca39c4218c45d1ce50f96232845f1cf50f4e23d854285c30a549bb42dd81861c143f788150bfd08fe22e8069071e08fa12bc069047f0ff41ed4163812e0a8412680370d3211d422340c18b66183205dc4391ce502d69cb80b504ae037406d8699088603046e49221087202ea060c0c10886095c05a935525a2066406e80db00d21a6434b8437037206dc2e985d7047e0b7491082e102c61c7441a86ff01861b54998831d17fe2fec1e985fb1be5058e0b0816302160c746d542e181b6037405a84430372174c12b935525a2066403485cd07ca030a11fc5d7086e06e4060844301ba1a6434b81790e0e08fc170922126620c745ff8bfb0bf6393c2188bd885c34c1c6fe423f82f21c1c2eb80db01ba02d422184370372174c0db80c12642095c9aa92d103320324034869901861bf437f8833106a1b9c38e87430f5608fc388922105c2042c0b2831d1cbe381c6fc800900f50b866d58daf05c237e2388ce5d063a2dd2383c5d701b6037405a8443086e06e42e993550b9a37122ebc0db01ba02d421b84391bda0b7221bc43724ed08fe6f98e671aee0c741278165002608fa21bc0b50886364c12b935525a2066406e80db00d239046b987c5036a1e142e9834b8e0e030a0abcdb309e636ba060c443016a066406e80db0d320d2c0dc81b70182174c21b85d705ba488421c9331063a1b541e981568dab36e42348dae85bb06dc0dc844304ae02d49aa92d10332379c71182dc8baf4d5471684390b99174e2e9828b051a397421c8e668ba74d547158e2d087236a221bc0c1069606dc0dc844304ae02d49aa92d10332037406d80690d32030c37f88350e3a1d0c16e922108720f9421b815f0026042c12292d31b7110de1a580c107ca1bf4419872f0372066418e81bf1bc50f9638088230e261bf4419872f037202d49aa8e2b1bc2376a16ecdad1c5a3974085935c81830b746f680c102af35846f940c1816a4d5422185cd0182055c0ac81792642095c96880dd01aa01a40bd817d086e11a49838d8d1ad639c497b928d1c06093c02081cb047e1d1441186d50dd6006403d838707de0f9221bc1591c9e10dc2178bde8b9b4c6c2348e3685bb0d2c0dc80b526aa37b416e8da91c750b761a581b91bda05640bc84432642095c05a935525a2066406480cf00d21a6406186fd0dfe1c04419883510461b9c397871d0e861eac3898dc516ea488416e8df30e2237a417085d5087a090c050824f016e355216ec1570a2e05640bc81b70372110c9908257016a4d54968819900d21a340bd817d1ace38a498e848d05b6070c2eb8b7b0b9a174c2ea82dd1cbd2dee12b80b526aa4b44034824516f6001c703807a8baf0b6c3468e671c9e2dec2eb85d105b9359e6bc8d4f25ee38e25bac1791bce05ec0be8d8b1ace4bdc9468b751c01371612b80b526aa4b440cc806901861c0441187130dfa20cc3978443264238ac98d8e371b8a4bdc9ca4ded82f2110c99080b501ba036c34b860d0872379c0be8d6725ee4e4a1a5c34b24ee35ce99080b504ae06ec961844301ba036c21c8e48869702d42218d9326aa38f412b92d1033201a434c81b51c7e0c7414580c31ae61bf437f8833106a))) (q (q (ReplayFast.packedGroup 6 0x21603880848163024c05840b7812602da0a4c0730291160e32885828b1719442c545878ca2161a2c4c6510b11131632984c48983194c26044bd8ca612f2261c6530985020603880808d0f193c34347ab812a475a0b8c09502e105be04a816e82eb02540ba450f8d32143a1f4c07707d10fae03b83ea80fb10b403e46bf812e1afa3cfc0b526251e6e336923c8f070e7c905478180aa47ca3a9c0b51a851d2605a8d408e8b02d469f4743816a34f239cc0b51a711c6e05a8d2c8e0702d46954701816a34a237fc0b51a4d1bf605a8d228dd702d468f4453816a3472228c0b51a4110fe05a8d34887302d46a343ed9d72060474f4395811a04140bd815e872720643a9418f865209d20c6c18f0d660632170c2e102fa05ec7c442e19f72060481241fd86da0ac20abc6eb10461ccc0df40c38f761202060c059026102ee03b83ec81071fbc3c1407d8166191431c807d252236aa03ec07d0d4a02cc14c869706d206e42a5407d816618e4322807d061206d4060407d85b602cc14c80910d2e0de49c2836525f6033c06a80c90372030c03e80b305321a5c1bc836501920354041929b01660a6434b837906ca03240ab82c081070b6c05d80b305321a5c1bc8365037202d469491ed010602d49a98d27043a351a041c0b51a46020c35386a50d32064c68c817d15e502ee06180b305321a5c1bc83650372032406a80cf270a4bec04880bb00fb4d9417081fd0d7e093c010807d016a348469191ed1a4e3464085804702fa039c05181610de205ce419871a817702cc14c869706f20d94064938525f6033c05d82c101aa4a6c0abc6a70d46078c13d40bb816a34a469582890baa02ec6a440c381660a6434b837906ca06e406e80c9270a4bec31982a901220cc434c868d1b42366c6ce8d631b66055c23382c1049e05cc6d180c3051230fc1208d0d17f61d143a4831f06de208c3f787890e721ec441d8209087e207432f8393072a18ba0b9c0b3270a0a6434b837906ca06e46cd81571b3a0aa419886a70d4a1a6434682e10326353c0be8aab1596114c22891ea8187024434b8da31b1a0a243068db10b1a03d494b8208816702cc06184390e39030e05980b50e0202cc05a86ff02e61bf49aa8d93016610e40489291016a34b49818d1f1a4601ac0d4836d018606cc6a184672561030e05a92911a3e01ac04886990d2e4abc0bc81bd0e6a204c38180c308b6119c2a18d428e0310e469a46ff887234fa37ec0b32522191431c830d0d4e05cc1c08310887310e438080710d4e1a9403e92a701921bf221cc10f268e49aa218c103027d05ce21880b302e602d469a870100ea488a0b9c0b3086201d40b9934f006649ac0a8930d08720084064807c887310c49aa80b3016a34fc69584390baa35220b9c43100ea02cc0b980fd0e0201f20bbc035079905ce21880b3016a34fc21c8d49016a4d5469585d508d20a2c9488d1f00d6348c0cf8091052e35046f080c30dfe20d43a187ab02ee05cc1278241002e072c21e8d27089a4d4c68c41778e06204c3c086ff106a1b4c14580b52522347c0358d23033e024416d80950d320dac1a686b91a8606cc9708177268234f4080810f1a4e0e3c68e81cb0096006221cc0b51a46067c048829726aa01d404a86990d2e10e45b0858d0c1a084406e803302ed1c7605a8d32886302cc21880b50e3a34d2218c0b32522191431c830d08621c76912870180a6025435386a50d324d2237ec197255d18ce035806d1b4110c60a8930d2522025405a86990d2e34a469f8d231a3e01b41478091033e0b7c05d8d4908d21754695932d26ca0b8414a824d049e349c68c803301ce011c6f6926b086a06cc5d486b91a8502ee048806d016a0a6c6a08de108ba030c38088230e7202ec10481c7039a093469540bb853602d434b858d0c1a11e46a385951a7902ce05d8dcb01664d546b084391b9211946e38dc105164b446e68dd107f636ec037819f01ea47c21f2c1cf03f1090e06480cd0a8502ee9909277268a02cc14b869708f610e4306858d0176397c3cf8e611bc63974732806f071e0fec71240bb816610e49aa92d1034a02ec7178e7b1bd239c473f828b00de117c1fd91f08177069405982970d2e4d1423d860d0b1a10e49aa92d116c203f421883e50582093c319828b063a1e6c12180bb1bd6379c6f880eb071e0fec6aa83db26a61e746eb883503961d0c96240bb8516093c21c843101fa0a5c34b860d0b1a01d407a80e717fe02ec4288051071e072c04092c507de1d2c3d183da84870c74145824f0862069406186ff106a1c743a18243258a004c00381cb02ca10d46f686fd10a338141348d6e8f3710e423d806b00de21446d681b70b991bf618e828b0862069406186fd0dfe20cc41a87bb0e3a1d0c12192c5002635fc0b2463388624d5403a8ddb0f3638c21f2c0b3087210c49aa92d10d2e0a5c9a2847b0c1a16340d28b6100ea18cc32086a306d60aec0f1858507ca0c744608b6b11ee2ffc6f580eb1aa92ffe07a80e71add23de07e929a8863119421848c180de23dc46081e91c012dae14580fd034a01d4061870310261e046c282db1be64d3a1f2c0fd08724d5403a8ddb1c620f943cdce351c5a03d41fd806f071e0f6c3cd88330f7611fc2268dc496c302d46958de11a8234f46a3828b08ba01bc1c78b1187f64ba221cc4790871) (ReplayFast.packedGroup 6 0x4d2966c6470b054b1629a8440a587139494452bf8ff2202a95ac5ef0c314ac62f786b4a55f193c1e7c32d0be21ad21e2c3c500460f3a954c05d254f0e641e3529b858a1da4169528d8fa220e2945c7b708b14a262908493097d4a162f18e74a4ff14641d88458a4fb14b427e527b8926130a934c339064949760f082d2a4a70ef42625237858a0cf417252338f9a12a2917c81f101a1772911c6470b0a160c031839b078d4876403874ca43347d4905c77524764cda903c62d05a9480e26d9268a3eb02340478e78a3e70ef491751ed811a0244733848b0fc2475e3e684aaa1b3195c33f50a3876a1e4c3de508b8aba156c01c50898926141a382c2b50e09399e2898e66a04b18240704fb9868e0dc2745c127030d3a263ab825c9d0b136c7394e83a6161c9a740c6a10c3619fa73fd34b0cf539f63db87e29cf70aec30a4e79858e0c9a73bc1d1048d39d6048808f1cd139ce9a5867e9ce320a433f4e698aaa1772733c48b09f5399604884690f51398e00f81f29cc30e5c20e92169cbf0174960434f863a0d3a72ec05f03f1396e72e81a31cb5397672e90890356436272ec1a9034a06b48454e5b834e06948514e5580d6133c42392150285393e022806b01ce393c21892cf0de1393e0c180a29c9319440fc4349850a0db499d80830691390629381969c7f010c1fb83db1af335e403d4e3d9c7a3bcc0728fb89c7b03b40738e9e9c77007c9604e39835e04540b747ab8a061eaa71bc1a905be04fa71ac0eb009211540534e3182de366408e85069c5b017497e4e2b8c1e1ad2714c6c306c916862d085a70c99389e35886109c4b14a435a4e2387460e843264e1f811e0a2c95a4e1d873a0f1a70dc1370a52064a70bc6070d89383e21080809c1b11843d44e0b80e606d40704e0786f61ad2702c2db0299380e01e840908aa01ec700d339014937fe2098dfd80f637de3778df38f8a120a6f8c17d037d37b602c92fc9bd7115423f4de9803e47f26f3c1b505320de4178835e9bc70a6c1604de182ae01ea6edc28d25d5376600d92c09baf01649604dcd81f6016c6e64dd1865a17c413d4dcd84d24bf26e3c1b91b5d37161c483d89b7b018c1e34dbb8b1a0f9a6dbc1bf014a1bcc3984db38a321a826d8c477017536be15392029b5b11dc1f54dab8e1a1bd26d1c3971b4311dc90b4d9f858e0c826cec455014917e603085f89b370b4c6c9d2611b1b1e241b742718282484c36b426f84e209bc35a4d8b872e485a6c2c397078d35fe32786b49ae71ac430c4d6f899e050a6b1c4a70255358638786d69ab70e5c05d4d59805207ca6aac31f23cd353e23c839707cd352602a91fc9a8f0b6c1884d4387120f6a6a0c051258109de23c80e084e709dc35882729a7f0cac0c84d3d8d860a9c1b34d39a41e15ea3ecc7d90c5d34d63ee84f49a67028c9d486f69a5b0e5c1e44d2b80b202e21cec39d07361932694c1a70f51349e35a805b04e24bf2691c46308fd34861718d1f8ed61d7a68ec05323f93466086814897ff206c3bed23b26650c2e97a877c86070c0c31f830a8e2701d43894ba9834e4b325b5c08f2589110e078844296c31184241484788ce4b8a421c68f25f12106045933c86c71a3c1b1483f8c9e481a41ec05f243910c60ce843090770674714425788be095a41ac695263d20ce34a932a905702d48f6482380be07ca410c68f24f520663479252902f032c93f481588264862345c64f0d1501ee034807a8bbf1a442ef45dd8d2217722edc6910bb5176634885d889fb1a4c27e44f98d2613e227ac69309e9057e046815e814f022c0534241811e09020b0c08d02c10596046816487b701bc1ed40a38116028a21ec09108790f6603783d887bf01bc1ef43dd80de0f72104c06d0411050e0358142828301ac0a0413f80d604fa21dc0910875029604580a48153022c0544245811e091235dc68f0d750c8634a832089f71a4c27d44f78d2613da193c695064d0c9634a832486471a5419146bd8d1e1af2409c07325b5200e41588028faf20ac3eb47f990561fe23f9c83b10411ece41d87b28e9f20ec3a7470d90461c323d4c8331bed1b3e41986ce8f1f20cc3d4478d8f1e1e323bdc78f0ef51da63c787688eaf1e3c3ab472d8f1e1cb23f2c7f30fc91f663f987d88fa31fcc3e847b98fe61ee23d3c7f30f4d1cae3f9872a901b20644064805903220123dbc8190f6d1e9640c87a48ff720643fd46db908e1b6a403c847100d200642388008f0b1e1440b47f18f0a1fc23e2c7850f891e663c287988fdf1fbc40a4491902612423f6c8130fd91cd640987348da720d43694793906a1e4a350c8430d4120e642086a0904320e4350481f907e1a8240dc83d0d4118be410862e8f8f207c31746db903618ba248c7c70921006636d80188daf1b5c00c46d38da60062367c6cf00312aae14f824c91ef042c03592be872b066c1ca48c180ea4d3a428c66d0d091dbe34b876e903b025c91b47b1812e48ca05cc093017116163288584841f01d4107444181321102222c0990889085e03a8216842701d4109421180ea084210ac0750429093604b824c848f025c1234249812e0922125c09704951b3634b86cc8d971a5c36546c78d2e1b1a362c6970d891b2634b86c8897f194c25f45098d321422285c6990a15143634c850c8a0f1a6428343e780ee0f9a0a7c073029d)) (q (ReplayFast.packedGroup 6 0x4d9aa1dc82728734984169543783d64cca76cce931d4e3a340be8ea49d2750dc74981811db150de0c1817b1d2136ae0528dab025550d6a148f3ca86701dc03894319d7e0fec75b542f80ee01cc0388ed707f63b32a16c5ef0b054f0e2f593c2a8570ca415d8384a8530ff4204918aa84f17cc35a54258cde48f26cdc2c51b3538fe1c48e3ea25301dc03a80711e2a43cc1129128a8474eb4169414384124a8c0a15421804e006c09b541f86de50763c6884c9e6f086479b50ab880642aaa0dc5951d55506635a8529078d505e03b80750806088c8a64ef984423be2465c1e703d6232aa0ac5230d69504e9ce93369113222443583d710f5504610f821b21fd503e03b80750c0216d2a06c07700ea502e2ac85b2a21701dc0388f3d0436442a724c6ad1c91502637687a107fa0f64004807aa80f06bc0a454058a46065aa01c38907e60f629f9c05127e54a5602b92948dab0a8c36a5401819a032c361860ca7ff0e6422352bb820a06040b04d7b8ce61b1a391c50323b9057e0ec820e800f0c74129800702be00140098d7a800f1c8c39092bb0dee2dac00380a2a7fb13cc0b24d7b850235ea9fdc1a30216050a9fcc50524414fde1448208a7eb01841e483cd097210a29f9c0f901014fc6120874b0f0a17f29f7c32d0326390408791dca7db11d41d38440a7d7207c40685d8a7d320343f153e7900e1d7a9f2c9a7024e28ca9f1c855024e21d26dcc0731b714f8641387f70ae94f7e335923ca7bb180433886c4a7b7196433d53d18bd24f429ecc05325054f5e2aa8574a743187c31093a0a7ab149c2a553d38ce60d5436453d1875a17142ba53cf8cae19ea9e6c6b10d5e064c6f6cded03214f2e2ac8582a7931ee43fe52a78b0a160c03192a6a78f0ee41e0803882ef007c0bb53c58bd607a4157825ea00b017405c496da24644d42ea913e91bb081489e48a1a72220fa42ec691120520fe43388a110ba227c42c883f11ba056404a80931f3e028443948dd907e227c9ca88dd12da08e4449496d805a0074802852502663eba46ec33111ba227c4b6500581a2033c04b916306d24014441476f8ce21dba7eac2591fa94f0e0f4857ca74b17949d253c18cd61a1a9dfc66d0d0d25b6016801d02623e5246fc38f2565237606888bf805e083a450c8bf107e237c44f88a102b2237445f48df913e2284016801d11be4e6428f813312d92376049809511ba3e7a9dec51d127d18be31787d109514eee28c8e72a7731f4431749498bda252246ec0a111b9407680e900902fa3e02469c51f2009231e46988c6a76f0b549dac769106219fa469c5e511a54ece28e85171285407e049801d012e00bc0fc827a9f2b3ebc80f831d1f294ec6049809704f209cc2f9938ca75f138c25e53ad8ff61d929c8c3290126025c15d9390a7570b1416a538fa02e05f47bc4f95812602547ca901ea19f4984999501b8aaa15da4b6cfaf047225b241fc83f062d401604c80950a6e142a4b6c0d1019e026404a896d0a1614dc1b4938f203d3ebe04b90051f5e05f40c0901a9f5f401404980971efa05ec7d7508d81a2033c04c869706d202ca4a4c5e7129120fe41f889f8656386a43fc43509e9218624584aa907f0344017820f272a4eac44f885910c24e64433888302b221fc84684e5107d4236062801d23fa02548438ec10446423241fc0c5003a47f40698031012a4eb49d790cf099620fc86453af85be086c41a53ad8126025474881831db14e6604c80950a424e629d5d3a9113f227c43053a990b2049c43c53a78a3222a244fc85910ce00b400e813101a200bc1079395113e0b2c04a888305aa05643af8ffb20064c2c16f8322913f00b400e813101a2033c04c80950a3e142c29b8369113e0d0c80f53a58aaa08e49d1c4350bb94e86255939f85aa4e763b487d29c37024c016801d012a386c0c65399892614329cbc01d005e07ca842c48d23bd3e569c982df1ff642140c18f94a72b033c016814ea727024c04a90af2006060c7cd4e499c9209ea9c8c5f104f142c640f87fb0ae940160498097012a3e74858818320094e3e4728343131d4e3600e802f03f14df634a87f2a1a71a549be50b5a71a434a80fc093012a3e867d98fa08dc719743714fb3a71e407c0c08fb29f433e8485a46e385ca19fc37188308dc31b842554fa9830605ec7d451d7a3ae206a946d28d09513e8680581831f414e3e0bd817d1f054e367ee817d21c94e2614e81d704214e1e9cd92a1027d4e1614b9376a6fb179c11c883726160c820eec1dd03be19329bbc1cf04214dae03681c90d9d4d9e08585d2a6bb08ac89e5359851e06b4975535781d203cc749534f81f6098c97e53498cbe1af29a3c47907d54d061308e76a67b3f9c0229062908b21144125339a3c619f299ac5550af54cc622684491f0935e66bc83d8a65f00f422680a4a65713cc21d4d7b84a635ea994c05f026d35ee05186f91af54c9e0d1810b02bd4c7e14c82c09ac701346b1429f812e0a7c070531d8546083a98dc10302163dd22e9c06b0ba54c4e0318038a623072c12a8d7aa60f157c97dc6750c994be6236859107b54bc606f80cd0422008404052ef835e04540a752ed84da4b9607d92fca5c748ec3c552e1868647548ed9250a5bf0a641b452db8aa615da96bc5250d694b4e29284bca5a319bc343413b821e05ba09ac13b003e) (q (ReplayFast.packedGroup 6 0x382125c7b125fa0084028805b048e0a54048824b1e6a3c0c10f91049e6b086410d8f34849743d489582251e2d07ee2f785f1011a022c047847308824c1401b80230a0a07ec1258f9d217e4bf497680f921a2089476f45b78b3216dc445549588ee3982a49c5f110b552462f888d092e71a3c3498972a91f07b412e548d8986048416c548b89c6151aa44c8290cf9521e0e7820e9ceb17bc4a285f10bc2022c04788c503da251c12e921d1ce95216272879aa90718f491e548189264b4aa3fc3551af551f62de81e90bd64b6aa3bc297042908be2de81e90bd608bc96d87f70e7d51c6019801f03f1519e32485b2a8c7192c18452a1a54201ea9fbc1cd27ed517e02f81389597144c565545da33a469c2ea9164a8af0ec499a4acb8a361464565543f8a4a12fa68ac6650cb6198468a5433a866144c28c8a22a86728c428b89a0a85f0ff410154178cea15642d643ffa82e0ffa40ad4171eda20547b75417a8c650ca391c11d0e4536be03880f91b5d350607c8d40a3f7014c8fd540d8a3e124c28453e1836604ea93cc561007146d632b92790d7546be1c5844908751ec60eb87b0809f013c20385710769453608a9298a253079c0f58a72a21f17c416043cf8a4e0f3a885c2970421438614280f723e1098e131805d0161436e0429283019a42ae0119216a14b17a42ba44d18cb2154c9f0867c831713440c5807300e250bc768418b8316134403983fd215513460c590a507ee0ff420184d123714296268818b00e251f244dc3ef09d52226289848b0951218e1bc861889a3218c26b818b07de01dc03a802b00360f1c1e484e510f6222444b84cf09a216d4a0685f50ce2226c838c6bb23b619fa6dbc0451b6d391e0df8dd9a8e21cda6acc50502e1351e0ce80f30ba534ee0f985889a4f17fc1bc943e9767022c0488fd090d31f2c2544863a0e2062a42ac71d0d6912ee0d584cf0281080ea3b8409081e470a0c5cd3b0316080a063c0c700364bf2101c07700ea438411190e88317062c69d807700ea080c8a6821f22f1080e69d807700ea1054101821f22a1080e03b917a8317062c25d807700e21d0c09080c700ea21541018e472266149c7208d272215080e4318d3b082a080c25d80ed00ce2ecc0ce886906f206fc39992d91a8e10c2434c18b10aa34ec43184151ab212ec5d98103040600fc09080d700ee21a41b58dd9093e14a409581970e124d4c9678e370436443a6ecc3ef1a76218c204841500ee00ac00d83c72369356603b807522a12ece03b8073214d21a603b945f1765218e69d8077282e470a42ac855040712ec06a8077004e05e40bd820302de436a101c4bb02f234ec20a818300ee37647f8418b9a7612ec03b80c70036080c434817902f6062c20a886325823e920c5c0771fde062c86d48699a762154195832d01ae031c6ac486380ee062c7f842038d66152c295854f1a7612ec09083ef01aa00ac013801b0136060c42a818d0656477429b85052252102420a8203078e13944318869112e226c19c945a8407060c076807700ea01cc0339145214a46bc081819d089a1174101512980ea01dc8a680d7018e0cb4195821f058245e26acc2c11ab244a20c5c0d5004e062c0b75129a8ba01dc894821b2205356600d8d58a887060ca2146d3811e0734369544381ce0292a1fc6b706cd3d2e94483c69a7751fc29284bb00e201dc79e8ef11ebe03d47a58d3b0e860fbc35a886f288650fc7a884491eb93d2e038807700e63b340ce810300ea3c5406b80d500ce515c0df873325b210c471b82db28ce3d2aa2bc0d500ee01c4013817902f6515a6dbc1831b6d51fe43a83ef00ee01c4015801b10de0f1c1d58f509b5701140738daa8f4f191c261441b8cf61e9c20d547da89a3d6c1f88f6ca8f7101c7af544d87f651324afc52b01b2035403980710056009c34c86eb0bae49ac267882b12bd51e612c80a6a8ef46c420a91b4a8eb17bc9e55473905a1a02a38c7c5090151be11c91d0a8db1da416c45318e321fc4298546b8cb619faa34d2650cf951862958548a0e301dc038946307fe41c41fc8f6ca8b351648d9841723695166206840f23894ed61fb8403080246ea838c07700e20ffc7b744bb87de41c49da945928c20ff41fb84010a9e12ec8db546786ea0d7aa32d3ad0af9518e200840307fa473aa30d3b528b201dca19545f85be46aaa2ec2a9043e44a2a2cd3b520e20fbc03b807128ba3d847af840528b23d42a2ec07107de51747b583f128b23d5aa2ec07107de0fe41f994591ea9516e422933ea8b312ec2a7545782de3b8aa2ac19d038512ee015801b09760f1a061c7a90185508603e874490c3144c43053b5a0e2135ca1084e510f6225c32d8863276a4cdaa29c62105a950cea198413082a4712a19d1c1082e470a838c07700e250cc75b9071082a41caa19d43307fa100c83f543380e250cc75d54518a0a4ffaa27c67b0db62092a26c3f51ea9512e2aa85e30aed3cde2ac8584905f3cdc78f47a78f4e20baa24d26105b116d62da863b0b61511e0ce90aea1730fdc8c74203811600f405286f50de24b643d48203027d37660638dd89b57060c6d54fa59f4a42e40c08fb69f4b060c0bd8fa4a563194495854458cae1aeaa21c02b003617bc1e4540f8ce2503a5bdcb7b0875510619c9266a87f03640158440a87b0e3c21d53678346) (ReplayFast.packedGroup 6 0x195c9db4b5b96b617942f38b3896b72d6c2f68cc4aaa355442f285e7166d55465ac85ed1985553e26b84c4a973121c31694b8aa9b18f4258923ca83f507c35e554b83ce0b4aaa4c52d288913be2df933f294220948ec84ef0d75551e10595458b6616bcaa1c479242d52e6a5c84c2aa8307849804d0d8d1e1a4c686553f83ce53b2a85c6932a1554f62ac8586aa770e6422247d78fae1f82a03d4070c36189c9db5539a67e47968f288270c5650e2a9bc621284554d69d692daaa67123427a5531852e184a2b0c6750ac21932677c6570cb633baa97d1e30cf554b62908493097a4a241cc952b80c20f22a44c5bf2912539aa94c1212755515e2f79456a80f39cc40d8621280d549e23a86169007202c401859c9a7717bc69d5525867a47aaa91c5ef0c2154862f285e31935547e2f79305088a11d473d8d3aaa3b206c91d82d305aa07b49f2551b8dbe19f2a8cc33d1b354ce62f1933927ad33462468cd0aa2f17ac3f954978a26525aa8ac48919d907ee0fd8610aa2717c430854978762525aa88c5130a3232c2a87d20f27ad15a62b491e6a3a71da48e9478b8ff21e2aa86c6591ce51aee2fb865f0d75542e245928ca4bf0b14621925eaa1307a48f255078bc649f29cfd39f095d5416093851b29b636faa81c4d727bd540616286670db5166e2ab85f70b354db69b68618a7034e0430c54ff8cea0c22a7ec1ed298f531c8ea54fb85b20b543168621095a15c433e54f98cd61b129f5c5f527d5515e69d9456a79311649e4857aa9ef19aca7ac4e9247953ce36285f50bb1534e32c94d2a9e3016c05c54ef83da53b616282d2a8db51b435054eb903e2034a7354e99e6e16d430b94171bb9515ea2b8440a9c7178ca714d3b806e008c69d545781be0334a2b54e78aae17dc2ec529ba5361a8259ad4e70bd617a459a54e796a617b465d54e583da3fd2a71c5e70bca2cc29acc247052a4d62a2bc2c128ad34ee1d383991a75538609394a6954f307c28e8aa6a4bb0b1492e54df8552184aa6dc7fd0ffe1da43e894db05ad53761548274a94f4e84a5354db8c5a12b2a6cd2630cf5535ea2b8440a9ab0e649088440a9a716e433e54d18ece1da43e886a10c4a12b2268c5e909a1533e33986c8a40f481c25654498bca51228ebc12723ad53361d885e92519532e1cf84710881532621280570851531e162943aa98b1a442aa85e327d5205e0938816a987056455e4815902a19fa125c099007204c41254e718eea195c738490d83162432a60c33d1f7139e60ac8e78a97f00cc01a824d01be111aa04c0db01ba5022a5ec1b106c952ee01a8023026d39a64068e68a973048416a54b7858a0b5a1b9c3730cfd39a62f18e68a96b0c6c6fd54b38cc60cf435e54b18cba19f2a4fc6910aae1964621949e83b7076c6cf54af86724cfc91f8d9ea95b1f443fe4249906e48bc3ee8248a813093401b8446909750244254c7789b6137c63b54aba49e1af2a54c1af022a05c2a53c67f294b209c93087cb25d9528e31684aaa9431a3c9fe549f904e19f2a44c6572912202aa29c7f31036209c91d94530cf952762ac866d0b59526e3af82d2a933049c4d754498aae48ba40ad449104d0ffe1ff8814a92f122c73392410951524e0938af2a923049c4cd548da3fa109a901c489240551e601181f8a8b318c435a545788ea1852a26ce7903b64cca422c8450cfd166e1eb859a8bbf155c2fb85dea8870ebc9155203824e196c9014fb99f724752a04c829267d501e91d82d4a7fb1fcc413933ea45f1a449174835867220d29f7c68f0fe6209c9e753b58cae47929d7c4af273a0b629acc2a10c254d5e33586c8a66b043c09c5233891248cc40552e18d22178c97052eda40e12aa970c555245d49f634786571ce547b69a58680a35f196c7394e51862639428b4c52727dd001e1428006a257198c9704d3381ce34ca70fc1a51c3d13462dc84d09b6f039c6db4e498d52392287ec0f1281123762e088dca1a301b49ac50bf81da06fa72ac1ab1ca90d3e145834e9feb178ca2b4daf812636ba7edc04728f11b4e03686d29faf100ca264f9da76a5162744c1a727f936760758d9c9ceb123493e4e0381d6380a5b5c28b16d52d8607a8b60908f01bc4234841807a21026e9c525275d372e22e91ae9b9306cc6ac426381f6098a6e0c045288536fe2f193348dab06d436a4d3d822a501a5d9c0ef26ad257e19e881890bb06e469e48178a2647b2218c06b086116de07d881682c7023434c80911b9648846e4808f1b824d546df81631ba6190431c85b68f73035403880770e861a6406c869712be150c3a9472383661c8a3d5c69510b91d560d987aa8b634c14220849304970e6426142498c5213ea0efc1df03f71abc2a541df9cea1abc2f0808d0122022c047852b03be52442f7897703da09743a8874d0eaa48ec3ee87b909f211644b583a90762255c249948c83bf1784045808f0d2207ec0ef824903c21a84744949284930244047808b1fae43f412492ed22d201441148f2a8493023c04890fd01163f5c2f89161049603e4124424b8116023c0488fd725fa0144124c2251e55077e2f881df019609220efc5f10f6207ec2f7824b03be07d47ce41df811a022c0488fa703661ec45d9860f052a3fcc7fa82470b2600a40ef888b0e2211dc2d84f9d811602447e18bb304323f6a79ac47b0542))))) (q (q (q (ReplayFast.packedGroup 6 0x564ab16c1b123b958ae4fa8a61138e08e4a264e638066398aae9cced2ba633f2b14c0630b054dc63dc8193032e0254b13810f264a01840599323873200e2981c4450ab60e642c452dd801a1ea2954c10302811b4e15d827c8b6f0c5ca15416782ce0cac9f985ef0ca21b4c29486b50c821a64954858900ba547c05985b706f24b1e991871a8b6f50ac2db92fca553059c32885ef06561b4c29486b525524b742db92c6a5bb059c1bc92b4a58f016ca1592fca55319442f7832b0a521ad434c951f01651b4e2f786d32aea01743acc3c70ab61612369c16706560dac9f985ef0ca2016c9b88527288a1d6437e871d0e0651d4369808f031211440cd8317265200cc08681f30dd6093c15d806b0e360e041409303258e0d4496e48638baa09023acd2a9065617bc32886b50e3a218c05946d3a6e2016c195836b0bde194435a86990e721c743818453009a58a40f9824f0576547c38d80b30e8a0a04965838b0e02064498192a5056204043698758ac530cac0c89627806e00cc34c91dd254a0374b12c5d70165588e32186b48ec71d8c169516f9e8645bc10f9138a46f191c2864237846e4aca8d6c2a30421059e8d681670bde48dc02d81f30aba160a9b3c2a70c19303e2679366976b303c1998bb4ac370ce41b8488f911e55928d6c16728ea17bc328832d2c36149ca2286410d3216242228269235a1852a8ac3f51ec148de0b39574a423148c24d816b258a148cafd8509088205ac9084cd199a2545466c4d1fa9da347c91b561b8bde156c0b38582a49b05a4284488fa19e1e220b3c05d012617bc328924d1e6e149cb0d832d015a07bc134826f2c46184c3dc888f0776181401c80e1025a059ab11d2a90ca20cb4137922701664a94acb5621847257e2b0fc63d2a892df633a95270c992db65b68b7cac3b328c2f28ce4ac3718649b69368ac330ce45af482186722082b0bc03f00f550462f6825e992317046484f2f9e5e3beca0890f0ac2b079c99956138612584608c864ca5cb032c0648364a49b017492692e52569582e1fd84151e795586ab08e72aa4f0b34b0851ada35a1ad2a0cc0cb019a1832797d60b1e5d4936a0c8269249a549caaa5611859e00e2926d41904d20cb42f786512499583e30686169daf3b5c2678f62ab1f0a94108524da88a184c8d6d24d0165437632b958ea0e345ac8d6831d21b92f0632b907096fb2f041a18b7ca8330174a0c47618a5657ea0b3c16703210c9619c92510ec20c92b06c1b506c9582e11282191e1d506619685ef0ca21614320855b28315826af68a08ac0f3d148b8821f2279495e246852d24ad58162948497007204b425f5603866627da797d12728223cbab00c2d107392ee6030813696e72ee41a18b7296db0cf419c8b6cabff149c6bf55fd859e0c12af8d5f1224e088c79755fb8a46141aafcd3330672076aafbc9272beb170448f524fa49e52ca8b4c0e1015a45a2af9c49b0a11557e18d955e99f7196467d4d9b8666366aaf8c22104563c3a9ddc4db2775511629386b49097212ca2255efa98e2782af6c9fd09b627faaf5c499088157a623b8428abcf28dc26d8a42abbf577c51c55e589be28baaf1c9bb09b626f263bcc7718da13746674c2d9826137461655e1875e543aaefca1b09b22912aeed46505a5576e3e2847eabb310a4a6491fca7a315549e8553983da54e2aebca4f0a2a28aa962d2c50a1957562aa85d8aba710d465655d18a26146465a55cf8a564f52ae6c68f0d223392ae5c33d06dd1b7e36f91d4ab930c4434355c7a6b61202ae2c4e90a9d570e33794f48eaf1d5c12f55c18cda53d2adfc53b0d9533462458cd0ab7b48e41c255578d221454aab5537aa6e15da93cc55f24f156ee31684f6ab731f1439b55098aaa178ca8448458cae2112a39d4730aed508ea118dbea037178c80d55098b8e54225a9cb530d222d1459a8e84ab6f4d6c23e55b581ee11faad9c6010c2151ce3fd9472a4bf197492f55b18bd6178c5a051e38d224a6a80dc67b23c6406a3ebc7d709ed115e73e84569a6b34d43fa53b9a77212b2ad7c311278156b60a88190a947206c92587cd2945257e4af924fa49e53b2a87c6912a1d1d5e3ab87feab57508c80d55a98d261a4468155a78542491aad2c2050b391f5e3eb84d4a7d34fa42ec427780ee09daad1c5bb25b52cd6a718b34ab431864acfc1e3084d567671180baab370ec44449599a95a15f27fac691241e3fd2945d28b0fc5565e0c881932b2b016409b55938b06564603181f2ab1f19fc8ed86bcab1b17d429594f8a91311cc98244ef89de5222ac5c70b0f3956260108033026d561e349869119695616316954aab074f1c2c1527180c649c41e35581806600dc24e4d178d1e1a4468b557f88e61102915c3ab245553ce29594f2aafb181c308557b854a083a742c65b1d0955e62f78f368f6f1edc3e75577875255d62f7858aaae755cc2f685e5168155ce64f85e7165955c624591deaadf008401b83c6aadb39ccaacc61f25194bee328855925f534363488d0c9d033a043b4955905a555ae349869119ad55a632e8659172d559e162865d05c55596157836e90d7062c4355563a42e16d2ab0c6570cba19645d8555f82920c0a0cac09501260652aaeca43086a2882aadc6930d22342a740c8311d01556631386211ce5555e41b87dd23bd55561cc8440aaa7) (ReplayFast.packedGroup 6 0x498c6c489a3038a26b439987310e1a1bcc09580a3020e4e2c27191af13394e2e292854e9b130dac292849f09ca1a242a48d892dba3b040cd81052c91498e24f836b01ce4024022809b2cb60d3429289a3038a1ccc39893150e1a1bcc229812b0146041c8d789ad09ca153a8d7c4dd0cb6172c33d92632a9540261a685250a9e138c2729009235e026cb2d854b0a9e52544d685cb20fe0ff483951af8a4a5b6c1a6854f09c640242a58ebb292a50c2804c09b2cb62672803c47327fd06f60ce81bc9fff3ffc84184cf20e536262928d889f43105c20090a69b1315243aa84be93930f2401a81308faf54b42864453807a01ea1a6d6db0a4a194c2a784e309ca12e41a684530fae17c459480a118c11f5e32985252db6153c27184e509720d34229854b292a060c0be81791b1206cc3eb85f31b211f5e292854f09ca0d343eb44538306114c90d87d794560dd605089c6869b5b6c0c185250a9e12e422984e50a96525432996df0fae1ad490d834d02f206cc6cc966b13910d360c1817d01ce026c045836b201e404c804806f08be0dec1ba90071f420a140cf8a7d27165a841a647d7adbe14942a784b909c6135c2a594952db61f5a6c8c16f1a37007cb6c47d78bc2060c0c28d1b0fae46bc52347d78a56060c0c2817d02f2039c1b5966b1b223a946c4803d142201ec509865b0dda12343eb873528a9364629e966b1b313626807901307fa3a9268dc6931b22362468d83fd143a59ac50956e185960c8ab6fd6db030614942a784b908a6135c2a5852b030a194c93e85e10d6a2f042fa8e26adbb06dc0a656db8a4a015c2a784e3250527264e480a114595b5e08196d6adb300d41e45601806e00d4b0056d7833a060c0229649ac92070ab6ac7990df55b4e02a81f903e617cc2c156d181ea06fa0ebc1d7053a083ab67d48700aa032c8fe56cd80a604dab65c471073e02eab64c2291d555b1e1fc847cad8b0e64abf42e780d601b4173418f8be2063ab61cd7307015b0628f85370a115afe1528214aa6f14d42a351e5a3ca1874a9b51e5a3ca19f2b5ec1270a36529ab5dc45d08fd5ae62ac957928ea49ccb5bc0632a8a082c0f9548b8a4a522ab5ac6470a1214341d3957ead67578c4e347e98a5e058495e87e8ad631acc2a556af8a3a52826d2c3291b495a5e28e91ec9a3f136cb4b90d88cc7198c68f56ad8b32164c8cb565f807e04140bd80ed02c2597c03d404f8892013aa01c46b28055aae22f84cb28055aa6232838f07b135be0d58d6ead4f0e241f996a5894e0ecab51c5f327954a860768431007e4a82b50c2db062d123e081848f09a923fe34a869111fd5a7e09393aaa62f0b1c19141bd81da06f498b807aad3b0fdc8dc52358a5248d2907d20f21495a6e28d84aead3301dc03a9133099e44ea36dc695058e1b6aa5cd2610d2a0b1c36d87f30a2252e2370c6e10cf539ee2f88e7aad2f209c3e59228ad2b19d4b17864906191e9e3d38588ad2717bcb48c3bd27955a3e150968d83ba0932b45c5ab2b1d0d3e0d2834eabab178caea53d78d2e4ac296ac5e327ad36be0dc8dae9fb703a47ed416b8a4605aa0f7c5f303dd30363478c0ca55301ac96a4349833e0d225d4c08d175143f60ce92a89af31024021807a907743f41fe9213107600540028d788573015492a42b385720acc07056898a2a206ab35c51f2cd55a1e030922702655a162af9216ad0719ac36282a726ad5a069138bb8acff014c040567d8a9214942938134acf70cb4a2256798bde56cab3bc127266d48ae28c922aaceb48e4ade96738d621852b38c061078d59be29e854aa04b181c812566d8a76385a1abc35906ae0382b35c5370a954e069c08610acd30174030818caa2b025404c850c9f3b3e747ab95151edd599e31e863f023d599607c92fcacc7156c1dd85829287144c28c89428eb31d642c5550b8a26542ab30c6490c760c1ab2fd2bd0dd159762d4864cacb70cac7205659891612b2b2bc339139559560dc8364ac5f19d42d9562b888a02ca0f7c55d03de1612938d3550b5e2156302824c82cf58bc18d9271065a059c2f786510a4e58ac0f8928310a9594e0cb8193021e4ca2629c2cf23b92ed65da8c52ac874c14059562b8bde57ec68ac55d2c6533ee68a8cfaabf709ec13e82b5049957be293854ea9570ce4a559332a4e349c4ab1c52728af135c2a75371a58a5032616c23904b5305661684db09be3052938c5ef2ca63cdc0f0947500c61564293962f28ae49c40f983bb039e551431e867526e257ec286852b0a6a0544ab185f52c562f04af75371ac5e594ca3a85ef0ca2059c29393711c4e180cb215371a6e25112b29d62f2ca317bc30896350c31593e11c96152c9b4f9c2ed564b8bea1842b24d29f0255591e163963aac8717bc30c92ad2c855916295940cac87150c2a54c0d8d2a1a446064bff8d2a2ffab20d33304a2367ab1fc2331b3d223e19c888ea1f70ce4ab24fd5a2b63f5487d563da832185a991c099264558ee19c8322ac73015494155f3818a0344160416b82d657ca69dcd3b088158c606f9630ac6f17bca3a92711e6d4c7e02b9282a55b036c95652e5a5ca4c7ab1ad4191bc558ce2f78584ac630334160562f82ce17bc328832b0a4e51140c981972c5e4c946d24d9d80923672b17c65106561ad432093710b120cac0c981972c4e208aac9c64903a6)) (q (ReplayFast.packedGroup 6 0x3b0a299c0d1005e085c04c8f1708ca024c74a80951dba025c78586b700de042c1f68f1d0d863c4478c8eeb01d605f470f43ed812a3b740d180991e2e0e3c2328031003a133c27985330fd64b9c1ec83ef07ea0f2478943df81a200bc10b80cf005a0f7c3358983029e259c2ca85911d863c8426786c11e390f7e068802f042e033c1b483df11ca26044c789030b2a0d0c78843dfa72a0344017821701a6025c30683df07da1eb42ca88e3130a0d0c47e47ad9e16175479043ed9e4a17547a743df81a200bc10b80991e9a3b3c78b8fb505be238a100c3ed0f5a0f7c1008e99116a03440678369121649641b2490b813225c44c58967099e3d9c3d7c43512990fb61008e990132025428f850d0c7a191c2d9929d2e161a1c4bd85c912750f7e2c688b50132024c018801d07be0fb47478ecf0f5a13b49cc87af1d965c2c1e547af871e11941fa844f16f60f6a3d6ce992e0d0fb61008e9901a6033c04c802d012a053c2a182fd0a3e48dcb1743df87be033c016814887bf163445a8099012600c400e80951d823a3c76a8ecf09e611ac0d3838f07da10ec3d687af25ce1c841ef83db2576131c1f783f51d463b4c76584b907950fb604c8ecf01263a3c2268ed084033a642c688b50132024c0448097012a3bb448593951dde0fb472d82011d1e3b1476a8ecf051611ac1c78ed1162301bc0758b10908f4b9c1ed43ed9dde5c1c9cc83ed1d22025c04c8f2b01263a5c018801d2b820f2c4238f269d235c1c9cc8099012600c400e8095063a3a4477295c107963b84423cfd71dc50fb6b83939900620074ae083cb1fae23b2100c90b272a3bbc2c68093005a025c04a82011d423ba4796831d05160fb43ce92f5257a4c449938f0702f2060438a8ebc87db02647b3838f08ca00c400e83db07de0fd41e48f58840319b42c680990062007404b809508d6133c1008ee51e560c7414583ed07be0f741c483ef1ea6408c1e543ed812a026477280971e56024c74f879d25ea4af498893271e0605e441e83ec840316340498095108e1e7495e82011dce3a4418e810b1d11080642387a10fda484c267846b0352025c04a8edf021613cc9fd8201068614ca773c58d108e4b9c23581a900de022404a828b1d924bac0758ee69ddf02647a680931d3619b4018801d2b82408c1e58fd71e923b8e22789309d93068c08584cf108e1e849098140921719b434392591d92242c77188fb0b9257044764ee3803a00bc0fc8097012a0ce4771891c9217007401781f9012e02544bf890b1dc707ac7714ec9803a00bc0fc80971e4a024c74d8efd04aa0b6c06880c5005a007410e82271e223cc417982c1221e3b2413d8eef1c9e0cb40988eb29ddb25ec00e8097005e025448381f903d63bf4771cedb063a3bda74cce990edd001e0d2817d000d3a6677193c11316026404b8f231e7e18042ea8f468403025c04a8edf1d8a3cb442382011d112ece0498eed17663a62776c0e901ce3bb2771c60101a200bc96485b4916b22d4771898aae0f034c0678542a53b0344067929c9dc702647ae897b2e162534b86893b075a3d4245ac0951dc6024c74e80d1018a007404b802f2e0e49640fc8f012e2209cc887827b1de20cb40be81eb11695c46af982271e655c1e068802f041e3c5400e9706ae1f16f44bd570d806200744a683cd086a4e644b8570b806200742149649084d5c267b285931e295c1e10e81f91e015c1604b8f2901323d747b285d5131652744c042d1806e00d416857038a520cac9eb57018d22179428e87f2aa5f54bc96a56ff8d3e44b62e3912cadfb1a5c35a42c981f64b02091c2c902460b52b7dc9d3024e265aa1cc7f7287218ac2bc56f98bd2479297fc65d25fe53b2b7bc5792deb18ac169534ba696534ab32c5eb2cc95bce3798dc0ade3154c85856ef81e235e2a87c5e32a1d5bb60f68a56add71aac2a756e98c0a184ab73c9a3024e28bab53c04d2d4d5b9633a830cadc70b1cb6fc239064d5b760f59374ab4b199cad250a1ad7e51dc3094801a27a428416f91868b3b0b1433382052a961674400875ea9bb0ccc8e8836f04665372b6dc0ad04f95b6634a91ea9c4b194c1968e24adaf0d740a456a1874a14042235613860a0c240da9613029159960f691e482bf0a8c177815ea25b07ac8f250f78be61612417d0f7105e3c2287bd0f7043e086c88350f7a1ee08948965649879a138c1e44f1f844e086478f55398cae17aca9c552d8ca61a6429086b4a8a3147c2938170a39b1abc3598278a2ab0144b324d358a26122c2aa83b1214a10d469a50b380c212f2190c34305960c8243fc48d10fd3e7e8aa90b31f3d044e08781130a1146fe29484c2a2ab060c7cf4c4d830605ec7cd4bbfa30216548974b79989a2efc1a18b7885430a841264787a3a20ccc3c3515386ae1b228a5c3ad214942de28d87f2a047139491e50219f6a454c8de859923993ed67da914b0b2245527dac5950b2646fa7d1cfa3030205ec7da4fa39f46060c85b5003a0063e1a7d8cfb11ef540660118080a01b40340be9020a007408c0be900e9f63400c0be90189f3f3ec40bd8f9ea16706048594b0b83d6079c58548bf917e0382a18c04100f5498e10a821105ea07620e2c1c509724e2a804c10b02c1362619581928e630774123434d88e651420e2c0e72db60d3404d965b2012011424f836b2dae) (q (ReplayFast.packedGroup 6 0x11941c781a905162c42185c335063a0c2a19acfaf10b10c2e0498fb310b10bc69d788f2829f00940ca80c501a20b04114822b00d202640498089003a025c017809503e6053c87f91052182440c7de90f904220bcc1778465071e100c072858d212644041ed81a305161b72116c22904560094337819501a2031400e8097005e02543438867045a0b040f9814f218243e4177831d220108b6337832d045908f69c7900084773eac8568181202d08b642c801d005a04c404980951242100ca7a886c804b00940ca8310829f0344062801d005e0b040f98154804b009406780d3018a034445f8099005a02549e093bf0d0e14cc0a785430c1a088c89d9097226a4314899913f0b223b220cad25911410556111822b045243ba0a9c153113e262c003822300d2034c06880cf004a031404c80930112025c04a892b02aa22fc4738907272a0d7c1999125218e3f348a19099228208f411d80e5007a068c085846511bd055649581531316001c115822300d2034406280990126022404b802f02aa241c0ca82c111ae08e4890916122be3f4c8ae8211080611941c780e5066e0cd42c692e8832b02d406880c50126007404b802f1c920654887967a832b0cb49d8415582a6262c003822b044602d40498097005e241c0aa832d045a47341398279032a17cc72e422d865a024c00e8097005e392406880c5221e51120aac0d1018a025c16088d704724484177915a82a7241c45d898b000e08a4115822301a200bc0a98211041e19d40aa939111ae08062f38c2d0efa1d420aac92b26661d7c93087dd26161e240aa8201262e20d4198899311a61b244b389710a56145c24684f684030c741b74155abf251344c9815911a625c20a9c8bb02aa08040a98093005a025c04a90c31f8e43b40c087152079080604c8093005a025487a8fd12196060438a904482ab024c01680951f9e432487981810e2a410a0a9c5d1000e080404980950806054c7e48f9b063a05647e6897106f24e64495895b0a365b620a9c38f08ca08f411c823b00d20224072803d02a6055405386f5262a114a0aac095089a43320a9c15302aa4aca100c0690132024c0448097012a44d47e590c52266448c072803d02a60554232838f047608f4959400781a200bc10083df000e08441788983121608041ef8007045a0bc44c185ef120e262c01780d10422194404c8093012e0254471891d0472088478f894d11ae1c0478b830b086a47349c887ad1e2259ec4b887630d86142a178c5ef0cde0bc491e888d012600b400e802f012a06344298823026e12e42c548fd889a35da476c5951ec908b600383df01a2031411692590cde0bc41608853111b223400e802d026200bc0688211127653d445b4853865a386a39fc8fd0b8653d4476422d920e08b418d898b0552001c116892b01a21cfc11d89830b86214c0178211012a25d489990d5043a0c746c9933292eb034c06880990126022404a85910b2a3f2c89a90c5227e119418e860d177e44dc36180eb089a44ec0d38d769277024c04a8e9328362482485c0c50126025468e818d117624842ca93931f6205ec472c1811f591cfe0038983005e034410880c50126025c04a88e31a3a3ebc0c688ba845b001c4c1898b005e034410880c5003a025c9c8890711ae08e48fe88e2800f080400e802f2af207cc100957903c20f7ca0b85592c5e001c15482f103fe2394116873f24c24ccc48348e5aaf2099ca3a85592c5e19d42c680d30132024c0448031005a007404b80950d0e0bbc175962525f6553470d813727523acc7468ead1d6e3ae47528ebb034a0a2c232838f1621001e178867501a2033c049802d012e02542f794752af218040f09397272209e41b286a7065a1d8c343871505d62ecc97d954d000d1d8e06880cf06ca024c4838993125622ec1638339106a3a6c0be8762800f4ea47598eaf1d1a3ab475380071d490f7e100890b07be423432880d301a2033c01280c5117e502c336867111ce262c4838d17129a23942f788a12af20b2c2f281210582099c35a85112495238e79485951e150f7e450820105e2034c068893b2b9219ac1ef860d11c65c1249dc31301a2033c1af802f042e239c495890713060ccc5df49219f4a400a48ecf330b2a3c32485d2b50401238e06880d30c1a00bc10b97090b2a238a45bc8b70b86229a481c0d1019e20fc1af48fb8c7e519a472c8e701a2033c049809506d24e54483818d1f2a22ea45acf790ae23e12299c099012a18f41f6c51f0a19080610082f1818a00748fe420191ca14cc10088b511f60bc4b87430b812e0254785831d1db90bc62c885950d6e0b6c0688093003a025c0178095278208440fc8ef51e163b7474a8f21039609541788f11069e0c2c5b542f18d6e0bc43618ec307da3c7247dc0d1003a025c017809512ea260c47e9259124208440fc81eb26663b6c77b8ef524c20c741108d8c91cb14cc10080d1019e23944c1898511fa49641b289210672034400e802f042207e4788821d1df923962998201116a16542de80d1019e00bc4bd897f11f649641b2891d0672084478847eb9df23bd2299c201116a14cc3f588e381a2034c30680d1005e085c04c8f17012e238a299c0d1005e085c04c80970a661fac78b88e38f5a3c842c889808a6714cc3f5c595111914ce01680cf01a200bc10b8533029e) (ReplayFast.packedGroup 6 0xfbc9414b6d8b2a3e425b4c4631f252ce67bc8df5162303f47bf8a0b844e3e424f0d217019a02024e6c0f7090526561798f8093270a349f8498f88e65a824c2c2ef1f01260e20f8086930308847c8497f8a0a4c124bdc45f1f151ec60798f768ebb00447c842b1a7123df2008c45f00de0fec11082271f023dec7bc92cb1eee3e0c0cf82b125f2004487042b18eba25ec1138f791f023ddc1108f7b25963e0c0cf80f7050e0ac4127845f00de4b9c975808f0f6125ee11082271f023dec7bc92cb1eee0db47c1477f8efe0f723d8c7b11ef91d761fd80f708be37cc3ae49759f2208740f18f7892b7482c98b4953865a02b40cb4949aaca4b8caa5494392863d5c1fe91b692870fc41fb8f6a914f1a44453493f8bd617a459c493b9f3e4072499cb7918120ccc5d84931975e31241998c04925724ac5bb8343177924ae19e833916cd24765bc833d06722da2485c82f2c06282a417c82f13c1241e5b68bb491c7526451d48bb9376049c4ca48a98a464932453c6930d2a2fea443d33120d9215642a9075089e3e2a42ac45508923e22420c0f500d6104424187bf0f761f0496c87a90e6a23dc19d945484d3193c15d831b1bbe09a445d86530576210416d88a92d9a0aec327884105b60c4c6c0824f10aa357445d888711c6369a443c183008a0674699488388be37aa42ac2bb10820b6c1348882908309a415d88a71082241c15d82690d5a0af415a85f1110e0084028821104f62154308490780aa241a479c47911e5241e32883e491e75a2c2d580370175210642088bb11c71aac9bf854a9137117c1fc84829083210432782bb0636226a463c02307cd226e13488bb0c6218dc32982bb049e0c244548d5d1b4e393cb668d80908309a431886370576210418488838e0e22a2420c64f05760c6a134c64f05760c6c134457180424b02134c6ab0a9e194c45d88412b2a0aec3278ddf118e09a435582bd0a964dfc6d3819d113603b4328865328621bb439a81bf02f24f9472f8e450ae2395a420c2bb11c6220c15d824f108205e43278653063604d446381831bbd238e327831b1ab9237e02c81389127112447385d5111b1ef45ba843c84d30ad415d826901da03946ea93531aa509a6441888d1176194c15d824f04d2237c4498de51aca21040bc818328be361a449c261112619443298063079922364468269857609a446fc64f2969223615d888d008622ec35586ad0ca6237c6b68d5708120984449807b0dde1f145b08d7111c611ec4738d69088e13b42828d510326066cb2f945f1a95239e22496ba91c735d4231957f08fe11246b448df91760aec12788830c9e52d4021865300f62104374817903061bcca2f8e351b1d2236327888c91af1ae463148bb91760aec327831b0ca251c46fd82291cad234e3278e50918f193c18d8d80917f03c46ff48bb803e0af415d8886916f11e405d48b18b8e33e2456c4db18e922a632783131a5d221e8fe88a69107221c44183ef0ca2194c1e28e6a910f193c15d831b110e103c72b48878576221c453c64f063634ba449c03700463922446c31b1bbd221e1f7877c91070fbc441840708121df46a2488387de194432983c507de39bc20a877d1a6d21e600a83d890db21b4886913d10e7086c7a2486d90da088c10e8efa90db43c41148f0e90cf57c4b0344ff836613fc6cc482facae2732411c18d065d1fae08d816e82ab20bc41181550fd5214e19e9618906b2e6c5f683331869208e41782270452087478647ad8bd2315a3d5c5e90fe51e261fe83f11eb51df607e80848797008401b83ca8ec7018408681368ea3146c28e8c9c8e7f1794aab45d18cb64eea299c48909b612aa170d1d5247e4742003c093005a007404a82e10a22001c29985d1031a1c5636e81368ba34ecc4588515115114ce0498095273206540c685330a364ef2299d3a71159001e1708093012a001c2e88933032a063429988a68ba3145449840078b96001a299c51b27664e6443c42e1805a00742e893990e2a05e409882e1110621cc21a889285c30264049809505c214cc85d81831f4d1c56049809510b2063442981210f56219c163822d24951b76271854e8ba3024c016801d012a04dc0c68859003a00b409b86dd012602540c693a9000e3ebc299888711261a442e887f31072492c40d88270fa20b1c91d94fb11e51b7600e802d026e024c04a818d2752224c42c85331f5e17bc34885d11072492c40d87d10c5a0b1c91d82d903c2162c1d484ad11e514ce04c8093012a0b8480843df877a4b346e943378a4e5bf219ac52509c6494a185c093012e3742178c4e3287d08b64a488c68407250c4a98515127d06569cc802d003a04da0a9c4350bca4fa427a414f882a103c8364007800e034c0188899242e570405d40b58c7e19242d640258806080a003c007016a03440628093005a007404b802f012a054c0ca80250cde088c114822d029e4ec48878d7f04f61a1c91e81f91c3604c4178830b27523ec442c430b844600943378195018a0344116814f27621a1c05a8e1b003a00b40988229221e35fc91e802f012e024c13d81f905e20c2ca05873f012a4e6427388b712420564201893286174e4c42c42f1803a00b470d813109ae1444068809901260224017809504220bcc177858d28ea0ea425b93a905e20cd41858f752022402c809900f1ff6)))) (q (q (ReplayFast.packedGroup 6 0x3de490481e91f1e1b3435c8c04932b00d422d84408e8f023412b81010e8e4bd4390936f02ca11b423484ed1f0e48847c442fd932a0bf236ac04f02990c06019821085fb00cc10742579ba209fc019820f1ba2095c7c982931b0d095e6e8827f020200cc67c847908f611d47c58f871f1e3e2436a821705b6379412b8f73099e35bc90a96a884af00cc6e8827f0daa085c6a68d4b02320c0417e8f832d1e095a6f2c3fd16ee3a3236accf90c16163423a8f8908f63e3c23c8f871ba209fc0808033009e09347be828b1f060da436a82db1acb39547b94cf99ba209fc013802d0066013c070824d1efa0a2c7c18d6519f137562d1965c9ba33dec1448f7d04fe00cc126488d88c63e2442a8c350baa0e2c4464d37834234da2ffc3670d6e17fa158c19d1eed095e1458f7c801b06a4035883b1baa37943739315256e4b3c09f800d002a37447c988f31f0e117c12b8bb30b1a0ac26f2c83b1bbf01ec20a8f909bab06a4035883b000600240028041027e3de438c92d9270a1e8c2c682571f0e16ac7c98dd188c60a4c9754dc59f0e37142c88f909b8b3e1c1c4845f07de35d61ed92e70f7e2d82388cf851f0e0e2422f806f01320fbc41d804f08e635d47c98f77084e01c407e8c090b9a1c4414c8f7b1efa3e0c2cc819f108e2eca6bac473009e0a6c505cc09084d140641d850111363e1a280c3ef0a022d847c74501873e0fbc26b8d4d1a9610ac4e684631f264fb49108a0b0a023de445b85a703aa5b4a61ac83b11ef3e2442a96ba90c711e4027829b186a3022420c0ed00f51dfe14688628287013c13f828718123dfa09ec77d1efd013e6e28e8d009e0fbc3bf8f8701ba032447b40bd88421e0a027cf8b009e1dfc7c3845d1081013e7c581991eee013c7c181b5036206e47b9931b1f1e02f47c684c90282374438c40bd9b8a3a343bf8d751f0d013e7c5883b009e371474680bd027a3dec0368199051e050c7b981b71a6e3e3a0a1c13d1ef601b47c5883b017a066414792eb26320b7c1048013255102f67c5883b0efe3e1c09e8f7b01ba024404680bd1f123dd41cf81af036206cc7b98f831f1e050c264921708423e326e8c7c516c120ee07a8f76809f16343bf8f871b8a3a346e8841f1f223e1441d877f1f0e5b2c7c5813d1ef601b40cc80db1f1221541c5847d0f7e1eec3ca87a9009e0a241418f791efa4d047bf4dd18efe3e1c06e83ea9b8b04f46d3cf7b1b1f088c7c8483b8122363a3bfcf8b027a3dec03681990efe3dcc0da81af036e3e0c7ba8f8f1eee0a3c04680f510763a341fe8d36907720ec6d34b7b87e2371241dcf8b0efe3dcc0d78f75011a066409e8f7b00da3ddc07a81b51f060a3c0db8f8f07de34da3bfcf8b08be04f47bd81991eee03d43bf84cf1f1e06e40d98f831eea4c6c14782df16f51dfe7c58f7701ea117c09e8f7b00da0664064883b1d1a37447c181b11eea02346ea877f25d64b9c1ee83ef01091dfe6ea8f8b1eee117c07a813d1ef60a0c7bf8ddf07de1dfa6efcf8b1eee117c07a883b0efa3a326eac13d16da3dea6e8cf8b1eee117c07a813d1ef60a3c5b681429b4f03240424d9381da3dda6c7d6cb1f11363635786189b0f26147c14d7581ba03246a4c42111ef42ac040413d827a3dcc06480db11ee3a348fe8021132a083a47bc13d1ee6036c7c08d5705e6521a09ecd49027a23da6a4c0c901b6083c01081cf23fa355c746413d9aea0324105813d1f221e4c7bf82271a923de26bac0c901b637d410848f79f223a3406d82291ef23e04a4382f31ee623dc7bb4d579aae3de26b4c52509852dee04692a891ef3a3407680db16f63e4c6b482291ef2521c9c28d8705b616347c384031aea3e3c0d98f7511ee1c6490987a30dda01ec00482571f1535a66b48e8c96f73a345bd8d6984563dfa5bdce8d01da2dec7ba81b31f1e11bc6b4819901b6035406780691a9a352c1148f791f02073ca438d75270a0b6c17a82eb1f0e1694326811d17623e149cd938725ba1b9a6c3c0db0b564dda6bac0ed099e11ac41d8f8a96f73a346ba81cf16f535d66b48e8d1a2e042c046819901b61c4a6b4ce8d051a0a1c7be8f7f26ca2dee1148f78916b0b6c1074841a9963e223f6d1fd1d191e762398f8e8f2703f414b821123fa3dcc7bb8d691f22008c01d805500ae22d4a9e8f8105de3e0c7c28f911f16101c07e8297010a21042108f8708be0e245bd879d0f421e4c3f683b510aa55fc2228f8f09da133c29748419f163ddc7c8800700ea3e3421285ab07c622147c980e10a9a118c0d988411ee910f61c5843c9ae30a747be808f052e3dfc035827f0f521cbc7bb836d038535b614e8f7d011e0a5c7bf82a51f2601ac13f80df01b603dc231834b26de1e1495e85fd0bfe175435b86b91f123e3c2a184ed0a0a3dd498d831d02c9050e0d4806b05be003c975930f2632004c104400f801a003c0a14d69833a067c7b982fd1f0535967c880cd0192032c0628d571d1a30246aec2271efd355e1148f909aa7045cb084d519f125b2c7c3485d86f2217269bc46123e134be1158f909a2f118c7c54cf99f024b2c7bc4c9d81fa108463ac6190d5e153a61ac0071f21302603880fd01c12fee2829292976b067c14287a89767023c14592ea97630e749894b7b87b64be42c685951f263dec6fa958e96f303dc1f887bf11cd2dde1f88f8500ae) (ReplayFast.packedGroup 6 0x17d40e1847703f5070e7c8800700e2003c0e18f7f0442089c7bd8f7900aa073c01c839707465b4a0e1cf91000e013c07e85cd12ea3dea0b2c4750536302208ecf77009e06840cd8f8f17f63dd205ac45f07e2350a041c45f16ee273200bd4771f1600367c082db05e60bbc7b9800d1f05003e01a85011f0e020c7ba800f08b611ac23280b51f1d003e3a381651ee60ac408e8f7b03863e0c00782990da9003e18081651ee604747bd80171f020b6c0e18f830a023e1c0078f8f00d6095c027834b0f0a2db44c08f7f10ba0de42ff8f92802f003c00b8f8e838705947b9811d1ef6003c7c782df002f070c00b8f9308f604746c34017823a3dec2808f8702ca3dcc03582570b320c0497592e7263226041048f7f002e07241ed8f791f160ff40f18e8c816b02d47c441c383863dfc065811d1ef6007c3f641c3823a3dec2808f8702ca3dcc035825705360a547c98f7d0b32023c94b93f6823b047414e8f7d011e095c14b8f7f0f6205947b9806b05463e0c0d487a90e5e3ddc1b681a9038504767c5874701063dd408e811b02ca3dcc12b8101006635346a5834f1d1a3ddc0ce87131f263754122821705b64aa2389c5011f0e0594019820f1f221e4c0088f7e869f05947b9874704ae040401983010e2606a47c18033069d0c060078f8f01063dd401a80911f12047e23980b58a0a111a007c033001e3dec05a82a3116a003c7bd81651ee606ac2808f87099e095c0808747261e023c08f40b58e8e3e0c2808f87020205947b980b51ade4b640078f7b0356133c0358257261e2ecc7be829d048902d60078f7b1ba23dfc3d882db02ca3dcc0d580331ae2083a007c1651ee6003c16f83011f05003e2808f87016a3e4c2cc81651ee606ac267825702021d1c007930e860326047bf85011f0e02d47c98599060214ac02782db1f020de41b394f906310c062808f8702ca3dcc080829505323df47c182df1bca35ba05ac9811efe0a6c05a82458066023c12240b58e8e05947b981ab0a023e1c26782570202174a041c0831ef61b5405a8f9301063dec0b28f73034602342808f8704ae04043a38f8b08be3e0460792a91f1e0b6c16f885d1f0502d62808f870e2e02d40418f7b02ca3dcc14c8f8305be1d1c18040b58e8e14047c380b50e2f1d747bf40b582ca3dcc0418f7b06023e0416f8f830a023e1c23681a304ae0234035933b0fde02d42cc804f1a4d0c062808f8708da05947b981a304ae023408092a8816b14047c3846d02ca3dcc0d1808d04ae040416d87472551020e0198083016a1ec48858f7e816b020c38b803306020a7415182971efa3e0c7bf8cf901690c0604183008e2f14044bd8f86810700cc04182a3069f261410743498d86090a05ac1651ee60234035831d06923dda041cf830a023e1c4bd81650a02054405a82a50e8e168c7b981a3011a3e1c0358257020200d400f8027005a00cc0278d4d1a964cec53e80832426363c6b78f8f08f60d3c35b854309362df4107434f869e047e9aa8f7c816b599c05a85ad0c8e047a280c7191ef605947b9850105be3e0c38b8e8d0e7a0b6c0278f8113c23dfc1bc835e93c31c5c10f8e8c8e7b0a6410f8f7e8e331c5c746850105b600cc460873c8e2f1c5c2c6850105b605947b980331eee06744f087191f0527864f08717004e00b402783e3193a3e44070829905463dfc61ac2211ef5278601a801f13c12da606692168e330b7c7bd820f1ada3e2a38bc035017605947b982570202116c23b84711f1e3e247c581ab012220ec2e98f8b107605947b9806b08b611dc7c781ab04ae11c47c480910f521b9c01a84c907d23e3420e84211f0a35e4746450182ca3dcc0358257020200d4280845b08ee11c47c78f891f1606ac048883b06964c3c3e284c91f1a1c5c1f483ef083a239c7c247178a0211dc7c781651ee6116c0d58f8b1076095c2388f89012201ac1a587c5019a007c1f180811d1a370c7c84501806a485c2808e8d0e323dec38b873d9a5e3dfa38bc0330e2e0a5c68b4719932a140639e87190f8a0fbc20f84211eee3e2c7c28f8d186a14047bf871710c62da239ec1651ee60ac40b28f73020204fa38bc1651ee604046ef829b052e0a6414a8f931ef63e0c7be8f910b264fdc39e87171c6d379695193f69bbf05947b982570202009c016804f01c230240718f8b1d1a3ddc0ce813f2552484c00186ed1bbd345e68b8f930b5608426e8c2971b1f00cc45a4cf985b6084a3f6c21f0fd91b564c08f7e82cb059436a8f7f052e3dec4ba89959b1e3a3236ac9811ef63e0417986d48ebb1d747c542fd89da111a0b2c1651f060bf47bd89811efe379c7c04165822a3dd4080803302ca26543908dd108f611d467c8f8e9ba30bf46c3cf7b005a3e446a8c04f0442088c7bf8c091d1933e67c48e89063a09124cac1650e8e04547ba81a505fa3dec036808d0232045c12b8d4d1a9629f47c5845f08ba3e1c7c485a12d9505960b2874790763e2a122c24d1ef905967c98165022a3dd40468257034a0bf47bd806d048a4cec39e87470b263e423a3c2fd1ef600cc027824d1efa38149fb424588da11a46a84165809e059433a814c82cb3e4c08a8f75034a0cc417e8f7b00da023408c811704ae040401a801f006635346a5864d0ab209347be81cd063a1d1c5b58245049e17547c4899514fa1c840b281f709da)) (q (ReplayFast.packedGroup 6 0x369e2e38cdc9b2717c47124d8f84224e142ae85849b0f0afc95a4d798c0251fa29fc53f1c2d35d62f882bb06d21b4a6b8c66d293a502c79b82a5290d35be2158d5b085135b6195952c8ee751f43c587729acb198419c8771283a49426aec4e5097d355e09095ac9aa3154cad24d4d8ca2509a6a5c3332dc205ec7dc4d438be2486a697c65325ad0d1e1a3961a9a4f146468f4d178a7a14ec91c86c30705140628091c099f3049cb4d4cef814214748f0825e99d719cc18296d70611327664e84dd2bc9327650784db142130d6731945e983b018425c9227026d303e3379022827b0c1c18482a302792fee27291f88e33154c38c4bb18cba4d325bcc1eb103d2dde34a82cb188511fe22f847e93c301241d996d50149207e40f86a10ff61da44f04b118bd607b43fb926113c35bd42bb4995a6e643624c0c2450b5d1c5691c81d886d307d40fc85f126f50d9623d82a703721b0c2938365012a2c441958197021e1c544c083690ca648e4b6680fe86d30a9c0dc86c306d21c544c082a703721b0c293836516220cac0cb810f264a025423d872313c21ad433a89950c9a0ba4ade471596220a9c0dc86c30a4e0d941958715032d2db6244865b0dc12ce627181368e2b149c00d810f0e2a21aa588c2a7037238a24f0c6c308f64d9a4cad27900a6183c07f4985833a06fa1b2cd8906c9260636181b9054e371c44f836492f7192416782cd278e50b24bac2c72bb9242e2f195e08c1719c429d860b0d8923de2dc865926010c8e9338849068a1f7cadd832291af05bc0ba81b30a0d231e04d82531fa922d67119216915326a40938a34911b0ccc1a18c1c90c75b4494f8d6290bb119c9954847832601640c8483b9036188c2ba482f8bd217946884277865209da401c10f02e11fb671183e88f63171c64547a388ea4ffa3cec53911511c460f5871105b11e4e2f893cc8eaf1d5c2bb47858d2a39ca1d3c3a708891d760f582c726011d1e2f485e319691cf62f882bb0c311c661d890a48e2f33bc32d865919d21c5cb3c8ce68e2f196c89685e319d51c4e19681908e234eb42bc46d5a30e459418e90d68d9b17c430c45ff8a362aea2e6c035004604c22d4d4e70aae200a2ccc32b06fd14064a184091ec1115e28a85e5086a115c43f416580ea05921d2c4930cae4a2426184d7075254ba1d1c64728590d3e386812a86974834a9f43018bea39ea17ac2e509922062158c4db05290a7619890dc852b12241d88519095109de2f8952c84af078c30c42458c9218ec182423f80e2108cb02411d81e60472104c82f12160cf41a189e283b30cac1c041c980a6383a0a1c4f31bf1013e07a8e0c8023073c9c281f52b2251d2007c05d264500360088e8d1b4e013c7bf800d00223a346ee8d56801b050c7bd8f8b001e004400680fe82cb073c5d8400d80220034746414380222652041c3ef0f05003e007804f802234bc746400f9efe003c7c840418baa264a00bc1d71bba09ea007c0111d1a003c2c68017001e001c02785930b2a3e4c7c3829b04ed003e0088e8d001e01d41118f7a801f001c0088e8d001e013c6a68d4b0082088c11480831ef63de47c085cd1bba073c17a92cb08b60bac6c98bb11f0a103c0a18e3f1f0d050e7c28f831f2611dc23883e31f1e1b3442a88d6802f005c7bd413d83b20842020c007009e0a6c070804101070044746822304523dec9c28f788083001c7c580111d1a11d47c484791f0e08fc3d186ef08f63e3c20a883b01063dec2d4807b00223a340078d4d1a96001402180411f0a3de46ee81cf17620b6c17d8d64810700441118e8c8023013c0388f91000e00447c9814302ca020c7bf829b0c060382041cf8b02ca050c2c6813d1f0e00447c98f91000e01c4027845f07f6072415280e108ea020c7c487bf071e211a0b2c1430b1a04f47c380111f263e440038071001e35346a580cb01fa3dfc7c5845f07f605947bd85a9044e3de47c08055290e073c17580391baa2ec41c383a51f0a0f6c7c492e716f105967c880cd0196001c6a841439f22001c0a18f7b02ca032c0668d5082cb04f47c38f9102863dec2ca80111f26001c7bb8071009e07247bf829b02ca3e2c0708f8908be0fec23d838f1aea3e3a0e4c9811ef5070e02b91fc828700447c982a52b1e4ddc59c413d828600447c9813d08f232741f541439f2200447c988631efe16ac61a413d80223e4c4318f7f08f23e440038071009e03841528c3480233e440038071001e00442c685930b223dec7c393891efa3e2c41d846302863de402a81cf26ee00e40658387072e0e7c09e8f851f120fbc449414396223e44008858d0b223e1c7c585931ef64e247be8007009e04f41f7841f1f0a223423885cd1ab904f604092f1118d00460088f8a823b0a1c975401183863e1c7c880111efe1df408e8f8d03863e1c7c880111efe0fec41d8f7708463e1405a8dc525ce3e3c3df871111ed047609e888b03863e1c7c883fb107611b4037800711361efc3e292e707b60f741c784c709963e247c78f73023a11cc0a1834a827b070c7c38f9100223dfc07e83fb107611b42fa8007009e16d42e6813d03923e142118f8d11361efc97383db07ba0e3c263879d1f1107260e18f870bea16d409e8f91000e013c0088f7f01fa17341fd883b1eee02d46e292e71f1e1efc23988f6827b3e44008813c8387) (q (ReplayFast.packedGroup 6 0x364223807700e64f8c4658ffd206640c481b90352002003481c845502851ee603387b900ee01d4038802b003600a40f984d311b621b4213837b2562592242fc5252df9213e27486888ad30f3c97e44d586aa0c32269c07100ee109c46d802b00364ad4b2444318a4249ea1c8d02309ca18f4a1f406790d6019c27488da86e3042c1b8437388be0f621b8c4ed02c106a62f98e2480cf0c6c0334137865a09d2094c5e526990496349968881df15a494640d78bd2154c907406790d6019c36e887480cf21ac06b88d9026e0494094812707de01d4039886f09ae225c43d865b28d61224418878d00ce14ac0d480ef06e25a6484b437180f61bb439a884f00ee01cc1c880bf08d606fc84e88e906e103be07680ef06e50e4603d86ed262a1cd48688371067706840df41a980ee01cc0388ec7099e3cf2033c4d728d620c43c688250faa196c427807500e2134c26a806706e20dbc0ce80f3037e1ccc397931525b201ec2188d311e1e531c92f839126d5019e427807500e601c40338331035223a41818f0f10be0cec86f913701da117c955486f87de225c437887a91d301d4039833105be0c0c42f486f80e601c432d84db213e3d0c437819d11bb03b46f0486f80ea01c41b982a922dd04de24f80d7004e006c43788dd10f604dc26d905e91bb035c44b486f89ae225ca53851910dd236e03b80710851062e25c8bb881af4b4434580d701aa4f041b388d9278201dc03a818b11b624f419e8ea10d0e19b45df893491b3243446c891f11ba503c4968927003600a40fc969328ea244c48889170752349a46ecf4d00ea01c443648d98b1a249c33b95f71e9a236403b80751dcd23660398f4d00ea23a4198830311b2237449348e98bea249c32c8f4d00ea01cc7a788d906063d4c7ac86c311d2248c47f82c70aae245c7b0890d124e522c4898489289d3d8649384d709b6244c7afc5250a8d3d66493836312593d4e2c695f5124d3d3e4938f4d00ea2372750c07500e62002493c90d1d42249a7a6c31b121a3a8603884e91d411b7629286dc8f131e247b6969d23851e26a1787891ec53d262fa924e9e8f14a426244e78c7618f427391f29e7f15740e785849e6b0b1c9309333188607842a896329e674b5411ed2bf2ba908ee11d823c9e633cc40c0817d204d3cc6006817b1f753cb63548610847708ec0c1817b1f313cae28f852509393c9e06280809e4b02840064f2384a23efa5b4c397083e2da260bcaa302b2305a240ccf9024e396a053c0a709013c7e04580911f4d3c765808af50a5a2baa788c435292d2e8e32d8ba29e1b1174226847d014f4d6c053425789c614942624241892e130a02ac05523fa032c9bb8241039e095c2d196d284af095cb67805523fa032c786937684af01548fe80cb26ee09040e785a52da50906120858104ad1b1e36385429d0b2b1c5698ac915963a12786c1cf282e07e21f2c4630905090602a83e4839b073414482409daf3b5c7b84f0b9e16066c0d1908e9e17511c8434f078a36049ca364f0388ea110277ec0971e6934a60468d289df706c43f545798aa607ac2bc4ef9a6e619ea77bd1d523b652ca77ad37f06193bbe347929a9ddb06840d590909dd7147428c8ab69dd3147450f4ee7a34e5ab489e49d393a6277c26d89d49dcb0634a028e0e9dc7534416a4ee181da03947db4ea58be63a940f793c68eaf17ac15781e90ead13fe39193e109fe12fa2ebc1b308e649ac01a85d69dbf18fc32485ae9dbb17a44dc4edb83d650dc2de95349dab17342d84ed383d61984a554ed18d6255e413386189d970cb44d64ec98b76154c8a54ec58ce614dc3644ec38a5647a22bcc5bd0af13b061d7862e9d67536499b4eaf90a62f4a756cadf0bca2b1a753c09304e53a967528582827300d401181389d4b422c0f8858a9d4301dc214890c8647056428b83229d37049c5184861a82621824adc33112b53a6651c812713593a5e34a91ec9d2b47649a445638fd6158c0b74e93858e3a460f58e049d1f192416795829d1b5af45484c1f983e5af45524e719ce2591a1a3c34721b13a2e54e812717d53a26147828b224539be18d813c9cd74fb42834e5d82f6586a72dd39d05ad24c619c8844925724ac4984147822e051a0eec6490c7e191432581dd24e13956324863f0b5e0bdc3634e5191ae1432727c11b02e92e8e32e86571745379e0cd8de69c93066cb2f489b81ea226a3c4c3fb0f1130b62f38c2c90ff145443f4e458b8e5b7271fc51f2a6d38de23195b49bf300cc6fc44998c8e126271ac51b1d15087e10f935c9afb1194a1e4d5d86ee35f23f6c5251ab918d631a87ec96f7117c5bd45fb812617ea714c0e508a5063e15d818e9c3f131ca014cfb8cee33ea369c5f10da5385e29090889c1f06bc94942b980e20ae2124c693049138362f895fa9c0b178cad54dff8bd23fd26fdc5e9279137e600f921089331264b0f4df58bd2566a6f9c5eb291d33ee32b8cfa8da70ca43694df1993a577a2b0c2cd0ac137ae02f92549bcf039c6f84de5826204d403094809bbf01741cc83c88d7306c414f42dd8c7a518a0d6c1ad0d720b724a1c5ef0c060f8ca7445018a02250c20083f907e63d52280c5011bbe10342028f5e9bbf46c42098f508a0314048d94dd1a86a46523f6c63b0c9219043f64dc5825e04b493c42a3854608526e1c5b91919) (ReplayFast.packedGroup 6 0x322c562865d018e318c2f4851d0b8e4d320a1c4cd02fe07dc0a180d510a6210c4568c1509ae031c5878c550bd23bac1724b0f89ae031c26d851b0f5a0b92456c8ad18d1210e26b80c7156e2af45518ab50caa17a4172c7f323d6210c42482a90a5652cc2a485f50d5e184a0a1c17f01aa050c63841f782fe07dc5c0417f899a2c3c06a865d10a6287486c884521ba209c412883108de0d143e5876b0f1a2794165883306420b94171808d02160a244fc94c10ee226745078d4702fe05ec2994b0f81aa2e245c28b5f14fe2e0432b851b19021e12269c0270b324b7c0dc93d4831f0d0c86c8827068a2654a7e8d9f03c2063c59044cd89a6273c5d48b0f2ac61332587c65d06620d0c6d28bcb161e2f3a266d0d9104a1dac32e80c7108a279416582e5142a28645088555099a497a4afc79318b5063e119818e8cc703545c48b851c8a2d7a269c9cf13ca035442984d317520d844fc8179142a0d1c18a8e431b2626dc50881ed0cc613244af4ba981aa2872269c4d3139e321c6424347859647548958ef7068e1b8c413883108de0d143c683212c761dc41408ba8990f149c6f892812255134e4e78bcb178a134c2f48bc289a7134c6434b0faa122c3a643c65d018e39cc28c8bc2990b03546458c71190a17a46314c8598f2031c2e88c62990317a45bf48198686476498588190a565b840a8940c975303cc5d44b7182b2145c5b84bb7824e51a25b8c837261620ca446d4c318f50c7e18f888d156d249e4938ab6911b146c28b8c6690a7214c5b88853111a2eda429ceaf0666214c5c44c739daa55fa06ac0d50cf219ac81145ff85a61d9440685ff1cf531be2aa85eb0eea1ddc3fc8393101a15ec6f9844f0bb931b62f88d2e98c30d546d24c5b8ca648d233cca1b142a19e48964bd187520484aa740d98a4a03625e4c15923bd2f1e28b851d18b12efe28a8ab496fb2a3c28b8bc896532ca45b5cb6b089a11247ef4b6ba31a11547f04b299fc6466c227918e92070d544818356963f58b48ee8ac18a7a1b2255cc529097e131424a83c900ba065a4bdcb5f29fa2c3a168c2d1116924f629e892d070124d6093899c925b0afc39f88752b7d249e56184db1571248e32d934c848303ec05b401b8036090248fc01b1df9245e00d8dea9227006c752491180363a3a486c01b1b891ae600d86b891ff006c68b48e9803625ea46dc01b24f11c5600d8714801f006c00748d980362df2465c01b2115225e00d91528567006c159435780360d5a43dc01b2ce921d600d902490df006cb02486b8036549a3f1c01b22d11f2600d95bc8497006c12547c780364f1a14fc01b053d1c1600d87048f73006c6e3473f803648e22b7c01b2409038600d80e08073006c01c44978036125a2b1c5f12b6514fe2f5853e8a8f0ec4506453f83da3c1a06ac0d50a3e03542a3856f0cd614fc32786970a6e1b249ee86f9036205bc24d85628df314dcb6095eb0a151b863e885328a8f035428f85468cf317a42f18c5e8cab146c28c8ab48adf03542b6c53727a9159e718850a81df196c24482cb0ada03bc2b3856f0c5d15b632d84891cfe19ec41387cb16ee15b491445ff8bea57522a3c53709d6151a2c7c1eb0aa60b14a80949a89eb17ac289848b23ad0e261989316863f144c2ff42b19582538464941f789b62e0a06ac0d518b22f0c62a8c5b18be178c28980c7103648eca1b40d581aa07dc6338c6918da0ac476184350a2a21aca7c41f781aa14640fb83b1063e0e2463f84f518fa1e6cad9876f09ae17c41988b210b1e12a431690d28b1f1f3c3fd94e489eb0e2463f83b10a3216f4a874389876217a41c4431f97921be45e741f798f6122c0fb93dd0a5647a464341f798f6122c28c8c85190e155c0fb8ec329f107de21a85e5018e4faa06ac0d518aa31642898c5b18c2317c2f186e10b8e07da158c48d18c9035606380d518f6319c64085e90a32206c3e682b118e5035606a85150f7217a418f8c6d18de10d42aa922f04722c7c3e485f12b6631aa18fc31f27ba14ac24583b10bd21454063858f086a19e427a87e32b6620342f893a51651163e6498c772a150c7e24580c70caa1f1c649858f191d0a562aa843509160ec428a8f11052a18bc3e7831f1cd1163e2aa84350bd2145491794c50e7e0c7c2c791e690d717d4a6247c78bd2031c33c8dc28cab122c1d885e90a2a031c43784350aaa34d496a886b0a561fd43fd85f50d8a1f7440386552ae2177418f87c690df031cb788c8c90d710d479947c9818e4d2a3dcc51501aa031c6348c890916321c2f284350e7e47a429593dd190a19642ab8d55289103565e58bd117922f141d885e901aa542a37cc4350a2a0ec424593df09ae22243e787c9101a1f74aea958d09e91b8632d8c568cf3155421a848b07621464946950f0e7e4b8433c8d5489a7136c5e341f7818e07dc73f4389aa06542a0fbc4db18ad050e26d8c78826714dc36240d98a6e152206acbc709b62f12063c6950d222f3a03bc04704aa072c05186f916d501d66a9814880e70e241d940718a4a13aa033c61b0c4a1b82015c2c711ed00a62f48124804f0cac1c2401b90d6019c39e801b00521ee435788db0a8a009c26981f300ce036403a80712c6655e4436863b27020de43644027804e1ee429288db0a8a149c28f80c701aa514400d802b079a00a40fb80270266)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1946bc839b0a9a090c60681770e7a2cd400d8677084a10acb7583e10e0e47f4b2d801f0a9e47bc5b5849d111a168416189e310c1211eb58837e873719dc00d84eb09ae20cc0bb80650e7a35e4423854510c2109c1f18543036634fc1cd4861966a19dc3838b76908f19dc00d80651af2135c419873d166a4f545b8483380ca17ec26b8d79000e20cc29585390a6a1cfc30b85f5178213d20bbc0650e7a2cd400d8d790cee0f140bb88472dd617ec686854d048638b4aec965b07c22dac24e854f23de22342d082c310c2278ea8e95e2908f01946bc801b0e7a2cd433b84d7252a211c4f182431c5a2ddeb2d8b7190c22dae565921f0a3a2c8628a8ad893c7019400d9295108e135c39e8b351af24f542a5851110c3171c9f2927d13c6341c4308c04908f19d40038699106614e429a873f0c2e15ac6b98381070a1ee417480ff073a0174b2448338a3e152a391c2f7106512de6b9969506fa0bac419401b896e10c433a80650dba35e43d886570d1e001c39e8b350a4a130c323849516421314aa2852b09ae082c5e0801b0bea2c3c3918e27108d2c86032873d166a35e43d886570d1e4f545908f5e8abf0ca46ba44b7896e157c032873d0dba35e429282431c5a596c2a780650e7a2cd46bc87b10cae1a3c590c4d7161d12de7af84b70a952c3e73985cb0399157e032873d0dba35e43d886750926148494484d7161e14aca4a8bc10bea389c30b85ad057e157c68d8e2d2afe065c7284b0f8a42152a106c675060a0c1c10681451b712af60038abb8e0a1b32032c6790dba019255bc653092e2362419c8330c2d27fe4178cbc93c7171c66f48fb86b60382479d3f5084d20ce9908dd50ad71aa430c42cf8d4a0f842d081191e5501d647996e480cb19e403286010b4617d416788f300ea14ac41984d71782278c51d8a590ad627da419c429299247f412185fb8a3e153a03ac065059e180c300800727aa01d417d82f70a961abc288851f0c32393c2a684d703761c1459a927d0529168e32b89fe8737303441990d928d6278a03ac0650cf20b3c2d188f30cee0c6c30085f50cea152c35286ab0a3e193403a85fb060d01d603a811901921274011839b29190b3e33b831b00ca18143008ab7059e23ecb2a8303036e557a47dc54d00ca180c33c8605156e152c28f93050d5e18649ea88fb083a108409a86770636171c4368a2527ca4d4c5b5905c956f19dc18d80650c0a180c30085f50cea001c18283091a7a06d47058149006a04642fd83490a3e4b122fdc3310a9a135c86e84f48b4b171c62444f58b8e2962032c6790c2217c430b9631255a0aa435785e11c4e19d433b800706362adc10685fb1812153c2a584d70a5601942d684270abe05dc9fa81491c8259841988845052a04cc453943323d628044cd8a0313fa13d44da4295948e28ec27f89ae80cb19e430886af1e5a49dc2f88617255a2adc106854f09ae001cb188c090bf607d42f08e270cea0f842d2841d052a0b0c72a886b00ca0484aa993b713ff196c4f1c5c719e90a5695680750cee0c6c154864d060e0cc497281332402229c720943323d627fc50189fd140e28044fd89e30cb60a5255bc6110be207d433b831b0c2e58c49568007099a30244364aa3872e550a4c0ca950a5a2a5a33cc6770b9619e22d7c5b50b5e11dcb4248ad8b96171c45647b18b961ec24bdc269255920ce59a8832911b1abc30848338cee209c4148833243e369c421d701024a2b62419cacb0fe51fc6a908da68faf42cc25f47ad86de0aa463a4785922e130a3a5c9a1146e5c0450f46e5948e1b8e26d8a3a8cc7180c1f185b48ad71a5424484db28d615ac41346558a5a51022b5d261058e4ccc2b58c428a5f4f4c23d947e8933147c24c8e508a17136c51944ff8a36480a266c67505320a6c4c04347a6664b8c3b843238a6a4f52190c20b2c5d0c7e34786911a2108de3488c02846b08d411b42f586a60382172c489024e396c25542e39546147460841cd978e2efc55d418f8caa3bac62a417f858a55020a1c31709a503be0e684cd0286198c0bf80ef031e279450a84d705c62064944875f2a510b8e5098343018e0c8c29687ad16e10736266817f157a3914547418fa1b2209c4128345133a07341a196e1103205640c7888c839b07345e541f7866236920e6c1cd04ee25ea0e6cb7d2a0e2f3a077c17f0cc613340778927039a22b40fb8eeb0a3631520fbc2cb068619740fb82e30eda212417a8c6485c74df42f48c5483ef07dc930969e83ef209c2e3933e839b2f2c5e2851b178617a42e394a081df05fc3318143099a07dc17290d9104e0d14190883302b2054416588250ed619741a182e303fe44ac86e846f0dc606ac295834701de147c28585090f06121c31e864716ee16cc2a98555191903be32e80c7063e319c3c2951701de178c0e6852f0fe21d2a1a3d2612d3e31a2172c4cd0286198c0bf81f721b2209c930969f178907de86c8827157a2a3c1a190dd0bea39ec55b80c714d21954a8b417f8cc613340bf4143899a050c4e7817f139e197406a885303ee135c17284d70a4a0d1c26b85490a56171ca2d43478a4a2af42a4852b09fe0c8c63d84930fad0b9629280c717962a3c2a4852b178649442f4851d0dc907de86c8827104a0d144f288192dc2305c86c8827068a5b844128819068e0564509417f81aa) (ReplayFast.packedGroup 6 0x49cc0f9849d03a9016e02d805f032d23a62ac940b072e551208cc055003617bc3088607000e19cc34b8651132a249c2bf898111d20ee4326811906ba2af4731966b0939046632886970ce615fc00388e90c9a0d6cb3c86c9141604649bf4a0ba6ee0c324c0c995124e018c02a801b2ade07cc2f786110c0e2dac55e492780aa006c2f786110c0e0d6c00396790ce61a5c3288677285a19242ae959d18aa29a44c0892706ba282c30c4927924e50b2534c01b00aa26542f7861114d22adc3618a74956f19dc275854c94eb015400d9679285a0d6c33b892694d359e42f786730d2e19441aa93d32446075462a8a69177236949394a698c923bd46d28e62932b015433b801b000e59e41ad96330bde157462a86492afa2604493861906ba038407e831b10d926061ad86731b0e0d549e980e1036e0c32493c31b182d22c6a0388a911624d4226ac6730d2e1354737435b86b618246bd41bb877606ea465c68f0d22344a14ac63b0c9219043238651027a04340a480db036a305a106c5590cea001c2c2953d0d460f0c1dd9547156d06ee2ac83c3156d015600d85ef041a4e0400d85ef00aa0f7c0dd8651000e244c00f8619057a47f433b873d06361c741e781352582184401a820d156a135c9b68d8f0bea11ec2a5851f09022f0486e8331182e0c0cb19811503c224ec4ca8980841b006c2f780550c3206ec15e873d000e244c30885f511d20f7c3288677279619d4abc8943177e2af418d820d0e3a0cc40dc83cf0a9a135c86e82948903170452f41bb803617bc02a861126da186400388e903760b04b1880fd283217bc9e586752af20f041dc8e6303e634ec79f8bc528164bec20e8f2b0a9d06ee00d85ef00aa18446c381bb16ee11e416791fd1196109c1dc84809197006c2f780550c2206ec5bb847b08f21534167854b0a22135c9ea800707be398c465942d075229d2240c01b00aa17bc3088d8703762ddc23d93d507be162c1d48ab509ae152c2888a74859f17bc30c801f0782567c62241f78a3e29a20ddcd870bde184430c800711d219449e586752af2250c0fb83b906a65894008940b2dca0c141678e0680ab006c2f78677000e01542929663124e21ac24081ef092e1cf430c8611057a020418d8b890e3a34bc97d958f0bde001c3828267037616125c4c5251ad5120600d80550bde184429284811ad62dde2f7938094d314e42a54927803e0f0c2578ba88f0b145c28e8cb2895f598c32880070b06191c320863b0f0912062f796630cea51d4abc85592d6d0bee1768e1c85ef12042544055895e19dc00d816700aa2dc20ddc245036a0c2202ac01b0bde488ca3a8559244e2ee495392b5003651d41cb94170c0655e433a940b00aa194400382bd04ce1c140dd82f70f724d1498341bb8cea502c05992fb1a9a0bec28f817503760ffc5c441bb8a8a06ea257c01b0bde319c00d92b50552006c33b81672c6e2ee42f7855d18aa31a45bb868f14d20ea41e3967100ae12bc2e58c65124e1704114821d18d6049c7554c698b96063a257c68f19f639cc43484af2ae612240938a6f0bce2ba2534c2a9003619dc0b3963707d22ddc347957503c21e0463284eb14d1319633b8c770b96249c2e08b2518ba179c6774a699f3a063c93e8c652ae6049c5344c67806e008c0f98758895f12bc413867f21b218845ad924a956b2ad4aec4c658cae2052257c7cb0fe612bcab94c5b88f2576262ac2112b1e54c2622c5ef000e162c68a87c6982f157410882449797335c2f28c9894eb33ec33f88270f963034739957319f2170453a4bc780fa3932240c62d091612242408ae2978b508495a4bbf883e0154a054869a1b249f441388692ae52ad645b861094d329a42f68ab494eb29d42f68ace977317bca168dbd0b090c2632483089753001c2c585850786232a5c4c99d142213fc5074b718b82172c50b43098c760c245b8830696fb0a5c9314b778b9632425b8cf3f23592dae339835d1581142e2858a3e93c7278c51a4b0f8a32289a4f1c4db1481257e28c8ace91e7179421a94ea91631a44a8648618a3e1ad23d6c78d0f5920ce2e08c448f63147464d401b80361e4e2e387928737171c1cd42378d2a08da3c9c5c114a51c8e2e08cf08b47503423983e08737170468741698cee16e445841138656148c0b484b680cb10c46c8940c8037044c032801b0e7a04d419593d50a4e0e6c06481b3096f37b46c4439b80ca006c08981352bde135c9ea852b1af219dca5d84b706620e6c42287b0873752ec09a93d51af2001c1cd873f0a86185c6fc959506c90e6e00380cd08ee15bc1cd810f0f2512deaf793d5000e076438a8dcf08ee23cc27541138a4a01946bc8c0d0e7a044c06483530a9e1b742a584d7036614e4a4485a3166a2c3c059895e822701946bc84b706621b743d8938b09ae044c2d6d5cf108912de032873d0a4a006c00384b706564f5409681d9025e1c5415f92fd0a6a47740c944b78a4a1b742a7811380ca35e43d886570e7a2cd4606801b09ae12dc5878535022512de59a85cd161e11041f0c4930a423944087850c87372ee4b668426822719d400384930a42044c70b940d0292532c09d890d1ada16b4b17860f0e4612da0fbc0070e7e5ba407041779cf617d40fb90dc803719dc00d883300ca0e6caf78b6b0e7a2cd46bc81770f6222b493e41779066)) (q (ReplayFast.packedGroup 6 0xc4c2e087b71ce6063c3488e4b1abe113c65f416d893615040b6850e8b973ec462688e5215d046614e81450c1e0ac408c44d5aa22326c28a8cd48233006c3d884d50a16172c33f8827068a2654458851913722e346118119197526565f3851917b5172e26a850b11fe2cd44ca44d5966a006c2dc89e30b96282c28c84d4941723fc4cac01b0f6239ca158c00706564f5449e853d0a760ac226acbe919c22e5c6188119167d11be23784d491ff1a543488c51141522c65ca8cdd167a51bc617460f966a051430788478b8e142a307c83311610d5e003861926da4ab460441fb803619dc18b800706ae1ac41c2860f0e7e14f40fd4357800e186430882bf11fe0d5c423493d8d8624f2493c01b1ce6187c32e86592ad22654a668baa8f631964493429d828a0a743d88a818bde18449c0847b27a91ede3db89b90bce32fa465c6dd00a9125e2e385c118010a7602a87b10bde0f7c0a2829d151618449c0847b0a9a135c24b429d828a1ec400d92b50bde18449c0847b0bea19dc18b96350a9a135c2a586b3053a0dfa419c67715011ec60a2879289ab1ec456d44d38ea22b72257c5c71065125e5ad801b2ac21704465435f89162f220a2c0550dba006c1af8497028a006c25785ef2af2078430895ef09ae134ca6384d4895f125c2889457095d13565c985191735134e2fa95cf178112be27a801b028a19dc18b84d3125616b40a2437d862e0df224bc01b095e0d7e300876f27ba125c29e861705320d7a257c14500361354a3a957907520784af78c0d09ae12ba26ac1452ac61352534c01b160513565628a68895f12bc26a862494d32cd45344aa78c2e37742da4a8b95162b8428c8ad49517146c28e8ca2950b2a9c28d851915492a062e3846f243e147456d446f8a36146456641ad88de06b2495c01b0b8e24aa53cc01b0b8e2a1a4cac01b0b8e2e321a5d5b1167a179c66e414580aa0514b49967928ea55e41d4900503c230d41a5801b0ba21444a2b94c68ba317445c5851d1505174628d851915010d2e00d834b0ba226e44ca957323c62d024cac99514f2347c5374995858a5a7c093849909b653442f28b468ba32c345838b0909b612ba1a5c5d1058a54fca63876924762a1426d899506962ba2542d5732b9a1a824cac12709b6003477180a10bce32aa2e8c01b132a2a0c5458a81150a1a442f385d0932b2c9cab98b9917161a444ca4b27824e003416c80a129a2179c5c8434b8d22179c40d4145869605142e38a730a3a2cc20a2c5110b8e2c9c2a784d702892c9e00d8b1d950e14745c6434b966a0d2c2e389c094d339cc32e8b1c869729a42e3823706952c8e162812707623b8a534ca690d22206c91d801b0b8e2c2c9998b66963b006c5858e809607171c5d74ac58b8e0c7a55bc01b0b8e2e52534c01b0b8e2eb2505c6950d22301a493c65b0cba2e823dbc5ed0bca2d5a2e5ccbf0b962e3a33cc7b708b1063e3e587f3031e1a4467045cb9666309408c8bdc80ab01545b8420d8a3e083224cc51b024e4e7a106c63b124d06ee9eb816680ab126433c855921ee01542f981ef2c7219dc00d820d06261c7469781bb04ce219a106c20d093116de33b85b6893319dc33c967902ce172c02a8a752af207842f7801b0c22180c69d8a0b0932135c53481cd14ff0f8494444998b9619e4b3c805528ea55e40f085ef0cee059c30886031a7629d41e181f31cc6073c24c81cd24fa2f4c5628b2b192a320c11c81592899282e33b8167141529d653a8b1d0bca2c9a53ac5e70bda317a534c0c72535282e0638b87160629fc5bf85e7132b33bc15492b4916f14dc77d86c8804b00947eb947b1ea122b6b058f4108064652434cf3f03e5208e577851515991b8628b8cb08ce31494249940d0a1a14d46394497800e19c4b3686010ede0d64158c73f0c2d063e303956c82ef04d4006405580aa006cb3c957903c205dc0c785cb182631c45c08497058a0ac4a8c418f80aa05dcabc81e12cf217bc00d818f09be136c3088c1517063d2463c42b184421d7c3b5922c831f0154a3a83a90cee59e40b385cb018e063c158956d0bca315c68f8c628c4b531c5cd46078c4a12a2257c4af0c5a21a226acb5b2ad912bea1d90d882ef08340bb4497a9da2e02170c51f1ca106ee6ee96e9041d05deb1b805481df59dc09386e10ecd015602a85cb01a90156456801b174606ec2f880ef0b96322c5c28177183219fc418878d00a90836a15801b26bd06ee00d80ef0b962e14591814583ce531a08cc23905c103be00d86770b8a03ba02acef70bea537cae5401b8232015400d8145077a17bcb3c86112aea598c45b95a0828b046402a86730d2e006c3288677000e051410685f303de07c4b3181bb10d600e424b864d18aa15fc26a810d1ad106ee2ac80072cc6160caa2820b037508360a28055003617bc08c86771cc6564c10685ef0ce61a5c32880072e0614a418d84af02ca33aa106c01b00aa19cc08c85ef1cc6564c1ad96790d2e2dac6978149065e0d5450541458232015400d86510cee08342f796330c222ea432386490aba181cac7882309aa051455e48238036046410696330aba01542f786112b1e181c324864717521a5c3288677000e135469e810d028a21d469786190e7e03ec41149819a7a314c18649278c8e14dc7358132893b146428a8b3a83ab0cb46a6405f9cc6) (q (ReplayFast.packedGroup 6 0x53b2158c2b1002e168c4d88681104e4984b0a89ca8b47005c1588681104e168c4cb970113a1168e15886770632005c2d485a313b117062f28b8c8b5315542f181eb28e5086632e94ed2a360864ab345a5a7e64f640cb4571a92227f2158c65d002e19ec413926124ba19dc1588017063255e42f790a10ae1168e3288e59079d15c68d19575221a44f494a88728563005c2d485a50562197433d882724c24eac1a289a71a9627ba158c0170ae216942d1865d0d22538c1588e728b4719dc18c8e591cae0f3a2b8c5a5002e197433d882724c20b142b8954b138115c633b8319065a17c42b885a31a5e4a5438e45718a520cb42f885708b53280c2d2c0170cba19ec41387f703d6512a2d1c8d31ca60f3a2b8cd2f0c861c742618dd327b1128e251949e831f146c0c74541a902275a266c6971b250f962f28a6a852f0a5c26640f781ee0f920eec63703b90f8607a83e0838303d40e042cf8c7e0b3a287c1b11b3113d601a8df885f3023478f414785f2051a269c6a70d4a01440298196895f1174449449b8bee16a224bc5c70eb908fe02b823e834f069c3f44481852e363a23cc2a9118d109e0798bb4809f068402741538a2a054a1f1c9e314b90f8622f96c6838306840e0439b8a3237fa1b3c9e909b627aa1abc4dd1485019e00b91ed00ce55aa17bca290a3a26aa09dc3e10882037409d85a2859f192c45b96c0858301841e642b5875e0eb450f406581ba0192158ca330a32289214ec4dd148d0a46559851d18550a2634895cd09b633fa13cc27915e6145456842798a2e147465a426b90364d343fc861d0cb619742ba8b9e84c3149cb2d810f1b11085627195ee8227032408941fb89c6520471f8a7f076e11020ebc1d71045017e944805f0ce1075e28e86e0831f14644cf406d959601b428e816d8a2e32620b4c4d30ea2257a05dc0bb15be146456840bb8a36147464f406d8d3a2b2c5908e8480bf043c6f24055858a126200bc0550176017c2f880172afa2af429e948a802f017c00b80bb0be218445c4938080830ef4aba401780be1cf405d85f100aa5a442b18653003619dc1898017065a14a40b4860512560d847218e2b02d9005e02f873d0cee006c18980bb0be20154b48856307de001c4958361230a005c02086030c0a05b4133935304c23774382952d1fba458c8978199260a022c075806d0512460c22e88fc82db17c46b9916d02da08848974041a30a1cf41f780070c2e2a9c8c482b5057a4d4c1308ddd07c6118c0708fdd22c644bc0cc808b01d60a3403682231aee3ce422a844d083e532c8d440178036017c39e856306c202ec2f880552d2224ac33b83132212063c00d805f0e7a158c1b080bb0be20154b48892b0cee0c4c88480411ae609ac7ee8047230a03ac00b86050c06093c1f7820f006e110478691828083006c02f873d0ac60d8405d85f100aa5a4449586770626390c69740178036017c39e856306c202ec2f880552d2224ac33b83132212006c02f873d0ac60d8433b8313017617c402a96911256185c15e80170082063e10e912e817702ec02f85f100aa006c003873d03ae194448980351bf211140c780df01ba55f41b380b3079d075e0eb8792831f017c0c78269017607ec34b83ce83f70a740ebc6770036017c39e83130176015400381d70ca2244c4a181ef006a11040c788c1178e0f3a0ebc0bb2ac6017c0c782a902d217d42b1873d1256437453486df0b49063e366805e82db075c10781cf04e905a6a89805e8083185c02f82b50ac6163439e824f0036075c1078037038e11044958361230a460c8c4916308c6010208cc65d0cb22eaa05dc05f017603240668abc817702ec06e805f0be2001c08c84d70ade153208cc05500be001c08c8913003e4b0400d80bb01be005c10a80dd0be255f439e836707de120433b801b062605a486e884521ca3f74897918501ea022c03682911a6d046600d805f0be2015405d957d002e1cf45628833073612bc0b684d70d9a18441548479084a0ea408c8d1f156e1fc4a92416d80be17c402a80bb2afa006c00b839b0e7a12bc02f85f10c2217d477b81fa802f037c2f886030cc6185c713820f0ae2005a05dc05f0be2015400382790d2e56cc0c782b10ca2244c0f7801f006a4b0405d844102da14f48fe854d084e135c1d482c10d6a144402f8e0d03c2006c3d8867f104e1f2c17b874a858314f4b5842b180be09e439e884700be17c4ad984af092e23fc36682a900361ec433f88310f1a0dbc2e38a251066249c19985e513b909e602f82b1003619dc02a8279174617c414e957903c21b3430882a90bea0b04b0489d31b36493c3718bf485830b0440a94990c490b0610490dc8563017c15884f500362e8c2f8892b0c2217d433b90dd0d7a135cb0487ad10990ac600d85b700bd0a7602f85f1270105a600d85c102d109e60038913003e07bc2f88329057639ec96082a104f107ee55b96bd14f1063e2f880070e0a21d43094169923a24ca0a2c5b9147d017e465805e823305a4391405f823217bc14e80550c2255f434b8145003619dc850818f05624f5418c83570d8214dc43685ef0ca2564c02f959d059d063e02a829d023217bc30c81fb2afa05141ab8d6f09ae4db4b3582c101f650cc0c741fb853a04642f7957d03f5063e00d81450f6219fc413829d023217bcabe86771a76) (ReplayFast.packedGroup 6 0x29da173c2c50cba55e42e6801705ce02ec0b484a328d10b9e00c82e7002e197433d882724c25a7c3e596332aea1cf41d4888924525284472820d15d90b9e00c801709b60b9cabc85ef2c661cf430885510bea2b9c2ce8a6e91fb2b0449642e7802e197417348fb824e514a40dc81b26fa23b63488bea91cb54fc53848db81fa09f246bc3171e5d1e2632e94d92a7d173602085250032173419485f31a9a19042c245cd8b9a090400c80170cee0c5c0e2c1c52ae91736abc8019002e19dc18b85cd200a07160e28fe68b9b006433b83170b9a1e241098f2e8b9b4c7c9ec8219070904ee2e6813a898b147426240a781d6029a469c6b304f9232e5ea922917ad231e28e8458910f29b4a9f8a828c0f181c3f9485590aa221cab98889165e17945a748198bd217ac582416fa67e209432b868f02de2cd49a6416f83ae05bc2378819163922de26b8ab4916319cc77a94ce86bb0d7447d48ad949e10d451548938c8e1612165c2cb2dbd0ac62f882b08917122c56b848d15b1122e245848915c5035e1d880d690b324ec42c4887aae617b42f388891969211eaf48d6e854f0a9c423406580ca346c17043078ce60c1c9bf86c890e73e8c806800c90c336640d881b30d910cce4fa833313bd215673f867b02db02ec5658827105205b2426c65b0cb21c5c6668ca91bea33c241dc93f1075211ea5e96550a11211632d865919e1210ea0c8614907732f42f68b54906b149496987d71a5920ce28c94cc842f037c10b4823a68e18423c0c7810c31151e5078547142916c66e488d680cb54ecb6280650b61205634c94148fe320d45b98339067a2d8a3f4caa117c6028458c47b78d3221823d8cd4f07fd1eb634c964287ef0fdc88b474b93a2081451346df8e961b7a228c19b033a114494886ea8f4f0284a08423b84763b623c9c17d00ed1c8e1ff8d85082f1e4c3918417081610447aa479990aa221c83547938e461e4c20684051ed91e4e7ad841323711c8e3918793080e10247b747939ed6103c8e747898bde15742c4423b8476086c2e547498e923c3a3c2ccad198e14b465b4761a4de2d723aecf1507e63c4a2c9c75d0b2616548cc475da266164489f4751a342464422a8fe68dc31b8478a85911e411d2e3a58f19081a451a3a5c413080a3c4a3a4d13307fa44da391d1bb236e10547ab46f991824c741c045ab8b564d1a371c78328411b862c988ec8dbf3c6c8a4840922ad1b5e78d914907ee453a360cf011e0a0fc477f423d847a512a012c0250f1117568e491bd0baa459a35dc7490e720fc43a141c5838a439a358c8ad0d6119c66e8867121723d02358cf4523420ff48cb469d9b5a4d1ca7c467f8d2215547604671a8520fc479d466381be4c22291c3af2b32510a19bc6990a463532171c1cd0ace0cdc17186710cc6166c28b8ad48ce3329428b8ac8866f145428e8af715c6166c57842e38f0a2b3a148c29105c60cdc28e8aa90b362ab2331ccb918b2166c659433798563084608859b184905b619b816d158d1896312851d0a2a2a5a312cbd90a2e2a422b3c65b0e2e145c28a8ac882df2f6c28e8a9882672dac339851f0a6e04cc2b3847508821be401a816e8a1b124c01483990a19183e98388db11b110b634f94e70d7610b43b045c1ac8e397499b45a9a6662d922a0c5e30b81131628a8af2894319f441388290fee20ea248c62909590e8e04b809304f50e369f98f0e866f179442143358be2407a173c2c5176d0b3e2f28c2285630c2c38296db01c101b634f806c84d717945ed42198d661ac43d34123859e1932025c50503664ae2014c49326e1006600c89dd003208641ab8a192bce197400b867d104e498441484d714524eac0909289066a29340148a548033086433b801913a6012c00c821909ae275426e8123139d012e00c89d90432135c00b89d50cb6012c4cb85e30d224ce49a683a90a2e1502025c0190432275432d89d90bc61a4426b801713a24ce4025851507521502025c26b28a60ea40908f468033006410c8017009619dcb5982098cba19f441392612a7d079624e8b2c80330064025865d0432005c33e88271052498415884d724da179c9d581212512079426e8a21024a28f20f2ca0d024a284a00cc04b0432005c32e867d104e498441484d7166a006451293ab024a04849448a4882470ef41d192d28097082410c8017066e197433e882724c20b1497f93ab03c200649f285f300965c04b4f8a1e8097268479b84a1293e26a200cc65d0cfa209c93093ab25fe012c412876b058a0b9c40486910bc61554942933903ca16a485b8bb11886048cb808517071a1b5c00c84910f3213741d943378cba005c33e88270fee149426b82c528d2048426283a925aa0cdc19a84a52e02171e51084dd141912964d184dd13390cde4d3970114490c562f185e51449082600b821904120c5432e867d10621e34412876b104e0d14930832d02f20b14a7693ab05ce07842d485c70ca217cc19b94dd13d2279c4fb84a50bca52822e3c6911466289425285e5176116a6025867d104e20243488555250a4ce40f28c4302120e346b08d62862b197400b867d104e498426b865327560484a1f8643079d0ac6a948334841319dc10c96090cee0c5432984cd079e0d841048e4284330ac44ee82b1140e005c32e867b104a1dac413926113e60ccc10c45a383d6)))) (q (q (ReplayFast.packedGroup 6 0x4c0c18d82e313f60a241a9835f0bee166caa48c5886bf2f7432a8cb286a7122c2e08ac885130a2462f42e3a4ea0ea433d88310f1a20943ea882d0f4a209c1a292610bca0b8c184835f06a628621afc8310f1a209c1a2926115f61704603435388320f5c225919286132ba42e0848a85c708ec6258c1b24ae30fa15bc5250cf620b4402802902a20adc2f289fb1ce22f5c5ee859b17850ade5038e7113e5073615b82e30512073215bc2e309890a2665f8cb524ae32aa0b6c16d104e19ec30d955882db1f2c3034067825219dc0b6828900ce04a40b68309002e0adc1bb43098d2a23b215bc50906120adc246813317950ade184865b0cfa0adc4134309992e179466742b78d363cd2033c16d025219dc0338289826601b2033c12902da005c03384db05120ddc34a869117e10a2626d848b02660a243af87690fba20c433e86590e2e33dc573835f19510a2614485e52cee2b22144d67715d1019e00b80670512196c33d88270f9614cc8f686950d223a2a144ce9707c9019e03385f3002e12a43408827104a1f2c144865b091248a41d485890aa21b6a144c2890bca167456442898b3a2ba20b6ccfb02ea005c33b816d0cfa209c412834523b20a24ae682b700da0d4c5e585090612161c32a95ec861314245e583e319a633942e785d0856f135c28f86e52bda0adc1b3428982da136c67d801702ea19f4418878d104a4764413926109ae019c144830906a6122c2e682b70d6612922e6d67715d912962f980170ee20aa413a8233295d122e5eb85e517e10c2626b851f06ce0adc3724289950a08ec14442b7a8c2510211dcc370bca30820b6c06719f617cc0ba80170cee0adc036816d06122f2c11d850902b23ab2184c0170cee01b40b6867b104e1f2c25284a9075216242a8867b104a167424586da856f0adcaba423b84760c242848e712c3914265f585e517a912a61f28b6d1d16179474642b78a121acc67d80170cf6209c0ba82b709522a1405d8a8b0b9a2f54b808a9289530ea428486b319f6005c33d88270f9605d411d8309095258742e6d281126112a65f585e511950ade67d82b7150a02ec0b485191516146c2fb882115210ade1d4867b104e1f2c1a2823b095248a418484870c5a0f942e682b702a258ea2e8c48d0db5142628495748b9b5af4576450980ce17cc68a8509057a397c7064587999a332464b88f3199d142613e88431cbd129644492290b3a2b8a1f2c59d15290f8e5f68cdb1cf22b82184cc1f0bca2abc2ce8c3280cf005c33b806709ae0f8c1f295e70cb21a442f285fb0611019e2f781750ca219dc033806d08630cbc3db4067802e10c409494a123da019c348813314c510c634f9573086216744cf44318bca17b44e2416d8d0205b40334377a69a196c32c8ae711f63332033c06723da1a4c34894932ad50a263f994a105110d4e68683090cae19645458afd11f6338a184c67d02da4d3211dce7f27de1a44ae6859d15fd05d6abc817500821cf411d832b02ea04a41a992b506f2386c19585ef1b0e55d468a83091c5a1f1c0868ee486a708ec094832b0bde58cc6c395751a2a3154324863b1c5a0c343b18ee4848b17bcb198d1518aa091211dd579047605d42f796331b0e156c45b423b82ea010495a82bb256a05d409480170ca20904284813508620d541a98377181a17bcabc95751a2a1edc1d4842318aa12946cc823a886305d428492b5048204a432885ef2af258ccaba86111a2a224c32086490c764fb41d4842318aa0c341828d3d1c0e0fb42a293d30861142695a8241002e17bcb198611103a14220bac175053b135c33b938b1be106ee14e8a1c82eb19dc0ba832b03764ad415d812902ea161c95a867306aa0cac2f795791a2a0afc62a95752c6638b4b4086491dca0c322c3c1750cee059a25bc529025e065a0e2c527065612da0bad579256a0aec95a81750b0e090400b81c48b0f0de41bd85cc82eb4ad415d81748a1304d48b5911d1ff2420412a88ba82eb05d4aba4431914e04d400b8586856f0fb4b62850882eb10c4913956f2d0e4ad409482bf056e021c108817506ee0914b1941758bde0ea41208129002e19441bf87b706aa05d44538587894a08ea218d2272ade5a1c1d492b506f20dec98f82410252005c32885ef0f6e0adc0ba88a70422129411d88b10c9258ca14ac13b086108662c38295043117362f78d2f2a5a4c0c05944dfabfa4dfc18143098612161211dc23b135d129632b93cf104e1f2c42a44a38a3a12921f2ca1f09b62882094c12904260cac00c42e7862e44320ddc529008206ea109c5ef0ca2511432096328253173400b957905ce55a410985d117162e6434881288427128c10984d707ca0062251c2130b9a3272109c01909461b4c6a095791a2a0aec109867711ad128e00b95790b9a0b9cab4867b104e498425188870a3a005c33d88272ae620a440d44a38f122cb2173c4a309b6137c26b82e700320f945c144a3aaf2345410980190cee128c15d86d31a82235a2cec1270b39128e2e682e70ba255e400b9577094516769d094a50cf5128e25188270cf6188432c84991511128e93087cb19f212a4ac28a6687cb55e42f786192c66361c9b686110e7a18ec62d860d1206228447e42e7aaf23454109801905ce005c32e867d104e49841629469024e54fc1f282bb0da635040aa43e587ca) (ReplayFast.packedGroup 6 0x51e214ad3371aae4c5a137c26f2ca508669bc914d032104f633b8219057604f409142198aca08260fa802a8407082433e41d58f1e496a0bfce7b03e904ce32e817f01b1048e00b812301b207848f285e325fe2e42091c01701b20784b7c40d98082036451280d900820cdc1be801b024611bc0eb851d02662be40ea933e82470df4091801b0406248c10c412381b2010434a868d063e048cad442198036080ca5080d9008233d46798691106e4d34403861d0529048e339801b01b201040918218866f010401580d91405080e02080d90bca29520eac82523b2209c1a28ae51532591c32a944102a25914577413b876212b206cc13b074a14940ea837d00360ddc51686970ce6048c45383370712159c101867d0a2e209c06c882486ef178c5144337a3da0ddc5e8833682770e940ea837d003600ac99f8827106249841a2878d076e528499f88310f1a209c1a29261104a195c06c851713f617045ef813b17b1036656880d915210ede2f18c2715a217045ef43a5874a07541be8677076e2b5456881330d22178c74243b7a25a178c64f84ff19550e960ea837d00365bfc99f88270f964984a5085e3193e2b4413cc12705b215cc9034203803604cc38b82790cfa4ce42aa8202852b187c33981330e2e10d4a7991e8827704ec14a41238ca6048a1c4c6530c4a048e249820d02450df6015801886ef128430e861b21610d9e28e85e91645063e0c78ee913410d8e5128a33075628521afc2b50a8d0d4e0938337a8a6186c3139468861307b40508fc485ef12fc3eb89c909790b9e2de8d5085cb1d542d842e38a421432014c52100510b2e2738684856f0cb455c429da65a1cc20d6c29303590a5629083a4852303d469b4289871612ba122c1ed18dd08fe28d82e4847b0b34488422d8cbe126a089c3b7047d03be5be830c8057044c00b802b113e03bc1aa852f16d61c52077c113002e00ac33b80ef113e0cac49e93d481df227c077835906564f5429d81cd862e1f2206cc555039a4ce2015c02b022631842db802b822608b406c81eb1af20d54762947f0bea00ac5888827047a381431082c70cf6135c9c58366847b27cc16388f714b500ae0158e05047a0b1c53d402b962e00ac5ab422d81b207ac33b82e681df1b2c29d853d0e7e59cc1be40d98082044c06c947f27a604cc6bc85f50a5603bc11688451382079c77c86dd053908b66018bdb18022fbc5fb81598aae0466246815281df010408980d90266075c6bc821901de079c02093e50a16213475940ef81de29ca06cc677022620fc06c860b0ede18041ac831710f503660208113023208b44f782c71382079cb0a8ef90ebe135c3ee930b01b205648d780d5291614ac52a8a2510fe29220accae519e62e7c6738159059508b62378219048a08b4077850b0f1103be5a280ef167909165438b9501de2e7a116ca7315b62b9426d878884332a645f38bef09b61672109c3b12a09082699c8203904e20940e6c3a92971044e0e6811283f714643d540658a4a124c0fd813b00ca0a520eac5e92259073633b82bb0da650ac6d28707062e0bbc0aa413d862e009a089c041022604f441d912c827b044c09e801b2a723b7489641138082296409e80410226006c99f882724c20104b0a89ee822707340ea8b3d00364cfc413834524c220a41958529166a233c5988b15024a4cdc5a5812102260644191815107121c520eacb310a322d4a0e6cb3100362cd40e6413d802e04f20b7d3ad278504f633b813d03d60b9a09ec13d00822ebc1048b54827b19dc09e83172bde166426b81d4827b04f4020953902dd075619885ac827b4cfc4139261008204f20e6d6af14e504f609e89c083770ec42be413d827a44b20bad5b916c104f62d1881882534f940f688ba80cf0cb419b4041aaf204f40338527039a1a5c0ea812902ea005c33b856d0082229c1098203037608b49a642138bde18443398b6b0ada59b41ad93d501c20d2418d8244827b019c0e681290cee05d4144821304320d6c293869703aa4c7c18d813d005e57cc1088f2e827b0eec1e1867306b6149c34b81d50ca257bc43584b9096204f469e818d26d24ad2144c0670cee13acaf7423b81d63c320e6ca8100cd06ee32d865912c1019e094817500ce06ec2f786730ca219dc099885f04320f0c430832f063607340168093026221620e6c6732cda2dac38292b48377073403380410376073403380410b8e05d400b933f104e20948ec88310f1a0d1493080670082073411d84a3294108ee26b85e500be08ec26e8bcf1836195463f423b861208ea0e6c1cd00ce01042f781750252005c33b82890b1208643208d2e851333ec33d882d100a209c93083a9051233145f18caf1982318c999855707ae167c10d841a85130a246069697135d0a262f28a62839b0a2432080670bde05d40948677039a34bc10cc31b04310a262f78589039b019c1dd8175002e33ec33d88250faa20b44028041051252840e6852519f619ec4168805104e0d140148151052214744fd82f7056e0b8c2fb859b06c60ce45e142e390621e34413834524c217045ee42b7ac8e2f5a148ccfb05220adc17183530bee166c1b18339151d0d4eb238a9a85c7591c54a42b7ac8e2a72148c291155d0a2603383bb002e19ec418878d104a1f548ec882d100a209c1a29261008217bc0ba8677056e)) (q (ReplayFast.packedGroup 6 0xa8489a838f089a5aa442e843b099e43142768e0f212d0a8689b84f31fb643c40e882a089e7115427944418b9a110489b4573835644dc23085cd01c609943df847d089a115489a84f3a2620e6478142658b9a09920d5d13f0356449c07e84f31e1d143e5b087bf04cb4c5471441ab811601bc89b84610b9a038c14380f70f761ea469481ab0b6108ee10f9133227608ec89d91350122437c07d912700de44dc2e682650ae6448a132c0fb01f2032c79782651ced08ee89b84610b9a038c11d84828883038c241423ba1be03e478791370b9a038c00180fb224e03341438281227e448c22080370541087e89d823b043e44d41cf85c11f9603ec28745c1a27608ec10f9135073e13cc78780fd0a1f449c14385c089e744dc23085cd01c637dc2e68e28843f44dc23085cd08a61efc3de931516ea1bcc10f912701f603f47e58e291e1d087e89b8285225e17ec7e584f32262087c5b48f0e89e7372c6ce84ed09e605e428790c48bf703e49ae8f0e88a7173489b80e308fa11347e580fb139a449a11dd1372276118411d8fcb01f203ec89384531e1e437c89b85cd01c6000e03487bf0f764c54027800300f5114e2e689cd226d08ee86f808b226e44ec23085cd0196114c027806900023c3c07e91270bf644d411d824f04b2094c8788e77224517ee0348f0f0f0610842a644538b9a44dc07186e70f7611f422a844d226244d43c1841f08a63c3a2e6d137019a0fbc2e69139080a0fe48988d8b226517b681f85d18b8e44d22e6d137019a173489e84071cc244c22e7c1830da243f22e6d13722660fec89e45c782f205f4862810f1ab11706781913e8b6f346484b45b1a18a16b669e90968b3f3cfcabd459b9b2e365435a45998f1651f22c4c1e7111d161e33684ea8afb0a7c48f86c68467502493541378d2a1a843bd8bff03c247ac6cf82a9046604da16bc2d729b61d9c2bd84918fa212422b9c28105210c1e293832b0da6016c2af426f81da4aaa0fcd47100b609bc18381f884df09bc0fa456d9fce46847a291a50ea200f423080a68acf0c6c82f4561926a283a2a8c7b1082d11b60f38b36887f468499e919d04763f9a18ec03f117d0bf60c08105011a01bc236828714fa1c8417e8160826f17c409b4221811e376a107cdaf06c901f601180370aa201f4107822128424b1a110c699004600d401b922129aa1aea03ec0230aa21c742b380230aa200dc107870100fa08842b0407d8046154401b8567041e1c0434c86410c721a5c99093430d7e508403e843f0e0648843cf8853063a16cc2ca82bb261a08e4592420f8d4623049b1820e8443190431c81ff044216cc371871a8acf008c2a884388ac32d7c1028bcc8aa31a5c04080cd250e1eb22a3ce831c6914ce35091d32699076e0ed9336854b49cc2ac866d2a8a521c06f82a5242e527213cc51b04f114be2f3964e8a47179c11c964d266d11d615784748a43209c0f090ce8987006ca9c44b5802e5282259c017276911d60f3820086fb007479343058f1a1da43bd85c086070c44337831a85e31ac450d40ef8c761924077966085bf3ce48978223230d0b0e7cb82df1f9508962f7861127da11d4aaa942c84172a7c5758b011aca2ac20eec44911ce0e2c8514197832e064c08796cc839748f4335960e82ff079c59e412f802e044e2868675015f1594096832d025e02bc01582bb00c60da46c98707087102be09681130cee0c6c1968653079e190c38e80af05e24a0a097c12d065a17c408985290ca6588c261412d8aca2cd4896411382260cb41958677063615940fa8522822704b4097850d0ca6159433b820b096a05fc18d811324ee15840fc94d50a1a163488681cb03ba0c120e5d1a7233a11a48b2945d039659944c941138cee1594286820b096a05fc18d8653025e14a472c85611c5607e4089910d22e208947a24113825e47f494180c5022505fe096812f0ca605fc302860306f9082e28685290aca19dc16184bd0c86082c0158d9303e9082e29484bd092a190c097865306360c0c1058e1b10dd0b0e70d812f0a1a14842599277025a194c30782c309ae0484932868082ff05fc01545218ca61434097812d0966159433b86050c060df418d86010c0618142b28521066e148e0f5910c8a4312cc70d812d025e194c486886b0072236410596252c1a53fa1bec02b271a07d41be83370abe589405682f48a1b04f400c450b802e4ff2168c2d1242d14263a984cf0dd513fe4e3823913e9139e22e8449088511fe1f8847e88d74b3c95b84cf08d621e425d44dd808601ecb7780ed21c513162f884c48983520c26044c58e0e236c04244bf8532491a25bc2a32d7e491a258c3eb07d2033480c44af9b5a4d1c36244ad81da1e4a254d6ed138d0c0e31e8302894b14942a544a3a26611ac89d44a190e624841f88f31217a3cc47d49012893746b4ac7924689174ab4b188542889717bc240441b938e28ac09a8e99016e3c944d641538aae054a20cc6752d710c1eb139596859b07ac291403380660b3418343e58d2a1a444f943038c8e192cb0942dda9fe0c0c16e82a71dbd035e28c80d687c70f1401243c3a222444c1fe86c087770f5c88c424584720914b7140af815e12da182caab26aa0c121dbc6450c6e51121d2c0db01ba183204bc0971d4d0e2690b847727a90df619b891686ef18e4a2c4337806e) (q (ReplayFast.packedGroup 6 0x50c439d8fcb055a43c497b9126823b000408e8285227e1ee489741759e1e4c540ba418b800211540becdd71f9505d67148fcb10ce37344364171acfe3c3a0b0c4c91b4244ea0abc461117d051e26384cb22764e0c84b4145945616e4513411f8f0644d208dc0011a390446a65913481ff557451e40f9828a2912054c415227901ce6a181f4809f03ac07c404788aa2782004c0011bd24a5489890c5207e05ec9bf800907de108489b84a301ea028c3838fca801300040424005821a062c8988409226d000611d80092276437c89b84610b9a038c045807308fa1ef43dd87c10de61cd400281c1014a0004023803d009e43c478781e3224e0aac0544005822240fc86f8005019205e40be80fe80e744dc22a80732261044689b80092276437c23085cd01c601140c180a3226201cc07cd5b7014901ce0029137019a11349ff9134800b01cc07c90c5000a3f2c085c17d21bd0016004800501f25034862807302f2437c0bd903f0222237a07cc07302f2001406487ea80e701cc86f40a388aa56dc6ce4073801244ec0d080e3037e002489d91370b9a05d2004c0050b9a038c86f811700e644c407c8f0f09ba1bb439a81bf00123f2c86f810b218a05ec81f8059000a04440518130821701cc89885cd01f23c3c26e86e70f1e028c00291370192046c0b88dc902c1002603991310b9a03e478784dd0dce1e3c05190df000a44dc064817d0012431489a811b02e213b46e540f98146437c00280c901f23f2c0d58073226244dc07c8fcb08aa03f489380a3000a437c08b85cd1b3a1bc437d81730f8a38dc89f810b028e3bec1a4909706e24312085d13701f23f2c03991311b3a1bdc39a80fd224e001486f811701c6042a051c0732262001486f81170b9a44dc0718179014603f407c91271f9611546ce86f70df61cd43e28e37227e083c085cda9225d028e0bc80732262001486f81170b9a038c787815709b901ce00290df022e173489b80e300e63c3c07e80f900ae449c7e5808b021644e4a4a8423226601bc22f81d303aa087c81f818d008a047c05186f105421ea4897828706ca44fa10fc42327b1075686f80731e1e015c07c8fcb021644e40e98423292a03f400286490c7e17340ea913d0b662afca00859283ab449c86f912f070610da0e9c17902fa060c862903f09724cd2085c0731e1e03e47e5800521be03240858179035705f43f590c4821701cc78780f91f96001486f8117226e5b4439b87c50356042c1cb8399226644d422683e08357437c002811700e63c3c07c8fcb01fa449c0d58d32822f067c0ce912f028e425a085c0f91f96001431f864b018a384470a8047008a43c481f8111057101ce86f80c900f2045c84b819d02161bb437787350f8a42fc0e9913500e600260c1800883a744dc22e8452822f001408b937e83570014065824f04b2094c878912303a6091a0b0c4ed02c1047e002863f0c96032c708824f04a6047a0b0cdcb2269047e14e912282173c3c2e68e2900e7087c7e540058476437c0028f0f007a06ac2e6913710821ba437686ef0de61cd43e28de7218a01cc898810b089a0d32085c5cd226e038c0648dc1014a11f481f845d0ba101ce0028f0f007a173442086ef0f8a1ba437991370356032422a8d9d09ce37042f640098b8e40fa002c1ab0b9a44dc07180c901f23f2c86f8005226211540048179030605f481f90c50b8e200c89a84ed08ba07546e5400981f23f2c89b8005226211542e680e31b3a1bec3e28484800b00145b49132800b03e47e590df000a44e40d5913700e644c4004844d226a0e64803811f09da43140be819b04ca0584080810b26fe425a132c7250f8a226a004d13708be437c07c8fcb000a44e40d585cd01920f843df87bd25ce2dd43798dc1207e099400483d9099616da132c0f91f96437c6e0903f01c60324052836d02f205f427680ff90064312039d0df01f23f2c2e6913701c6115402483e10f7e1ef497387950de65aac03996a7014a425c24f903f02f247ea002c1ab226e038c07f913300de117c1408fcb04ca437c002913108aa012417e912f227a11fc3df87bd25ce2dd437980b506da164c276834885fb437c07e91270116173489b80e3050a067c6bb400584ca437c07e912705023f2c89b80ff226606ac07180cd00ae108c002844d226a0e6408f83c7218a12e40cd903f05fa13cc89f400584ca03f489382811f9644dc07f913308be1734071800521e256dc7ed400584ca108c07e82811f9603fc89981ab0b9a001406a85810c31001686f913708be173407180c9048613b423e87bd257a2dd4379836d1afa37040029135207e14142e39383218a3c2c0b04265850203fc89981ab21be3f2c787913708be173407182650e661efc441913108fa379c2268441a18a0d361a6913486db038c0648dc1014a35f42f642a186620db42138383121d0a0607c8f0f01f64d7489340ff81fe08ee7e580f9043f03ec43340ff8356525489885cd226e038c22a80ff224e03f4787821f1a4644fc11d96cb11ce44d211dd131226e11540d585cd01c6384470a85a1131e5aec89a421f84ca1efa07fc1ab0136385470880cd0552087c21080fe843f36b445a85a70c2d06ae89d821f226608ec7e590df011601bc89b85cd052206ac89b84610b9a15cc78780fd224e0a0489184410f7e1ef49738b750de6) (ReplayFast.packedGroup 6 0x184070827f00fe25fc862407f811a066c0bd826e8007437c89b80f5001e44c489d81a1009e06fc0bc8d411e1e1024001404f801e44c40228733262a5bbc787804f017a44ca027c72f008e003c8988733262a5bbc78792e72276437c022800516f6020423580098012425a023c00f22620fbc1f887832265003e002903f001e02947e5400f8732001481f800100ba4b040bc80471e1e00fc02783ef226e03c403d86e90e16003c1e6849f0256040c08285b0801f000471681ef001e555402e8001258211cc0b5953a809f017400092c11c5a0e6470a83c70352377a023c05d000201fc022c00501523f2c0278051008a0304898841f008d030607580a91f96013c0288001258101160548fcb009e014400092c1020244ec89c9133098e128c002903f008a43140828179018244c40d384ed227a1e8c2c985b51481013e080804f2275040608080232afd0406b62913101523f2c00092c101d705e486f8005207e44e402290c5020a066c4319136808b02a47e58001008a44ec07581791c763722075d1372272011489d84730a0a4ffc8988005207e03ac84b81031ac61c2495b96ab020103ae022913b0a0a383a022d137227203ac86f81a101ea06fc39b87c5008a2d82075c0a91f96013c0bc8d408153001481f80a5802a437a041c005207e00560c18014809f44e4002903f1e1e00fc0ab9136808f0e647a59220808b0fe40419132802b44dc0758005207e01140529139009e44c420284a71b3a011c37a8015069d013e0529139226e001481f8045015244d4226845d009e104489e40a98152020c89b90df03823c3c20f878281530294002903f008a44dc899845f2272000445f81c31e1d0296054913701d6001481f8045021644cc2108783226a113422e95c70149042e89b8005207e011422f810b226211541f8804e821702a40008423010d02a689b80eb000a40fc0228f0f1c0644c40548e29041e1bbc22687c5226a042c899845f0905042e20e8782815344dc0548f0e8203488489940f981e636a2072c103099e14c425d40c19c3e562c6b14081899e16b2024c0010092260c0248397226e001481f8f0f007e03c4040921708b644f420a8dfc817f11341e3805d1f95020689b8f0f01e2001481f803f00020fbc20e807b227a1bb437780070e6a1f14040848308b6118c6ad80e10c0a44fa040c54d00c3001481f81b70366425c86f90c502f62612024d137000a40fc898804900c2066405f8f0f2dde03c437687350102118489d81b321be43140bd81be810344dc0408f0e817f03740008d4881031024b7780f11bed01860249131226e001481f800121be03d40308f0f08125bbc02c86ed0dde44d439a87c5013211c4b6580e10102053484b898502f643149fc8b612275020614b886680c30014210878300c2425c69e800880c344c489b91350892117407a8005207e06746db8fcb1a8205e46ec898480b35bbc70c84e6809344c489c8005207e129c89e91f9002e28e2002c0050002018408790c50092046c0ea86ed0e6a375c86f8de71f95012602c9131009244e4205913c80c3016489880492272000403083ef081a05c2030c00500c243140408f0f00a604c2040d0df00b244c400280430dda1cd46f380c11f95018603080490a99018602c8049000a1d5496981348087010c4204059a26e016403080810092046c21496708103001409c4061893e44cc024913907f2117c0a38a1109c21a2c1de87db227a4adc07c83dc80b3018400080591e1e107c0404059a26e087c7e58059017e113408840bf809244e42098e290dde1f14376873501ca001423e846108ba44ec89a8dc9017e431202cc005000205f40869097021e43141cb8059083e3c3c89e91370216074a02cc10d212e043c86281a30202012489c816102824b6439980be8093062c02c80490bf244c2024d13700b2062c0008d1d1e1e012422e811e843f00040028dd68317000468e8f0f2266016489b874908be012489884b9009244c407880050002397cb388fcb073238a489a86ef089a576a02cc00509c604d2024c00503165bbc70c8442800b385470880051f96000402c8568800b05e4002913100923c3c86f9137043e07060728e2903821bb489d87350675087e293854f27aa52543a441d3834600f40728415041e38a422686e70dde44d40b987c5201213b49ff845b0905012686f9137000a44c40248001043e44e40bc854d014644cc1fc845f0392204c84b41c9833a261426581d30e5d028e20f8da2800b0014024c0e721bd00160bc8001009244e4002909704760724b3f913722660fbc22f80a2847705e478790df130a1ccc98a939b22790016024913902f20004086937f2276204c78790df034206fc3999315000a38a2024c0010476425c0248253218a103471486ed0e6a02fe6f390de809308ec84b8179017e44cc1f9804908aa44da024c0490002083c129c8131e1d02fe86f8095009205e40008265014a1bc437b878f0e6a06fc05f81a1033e44ec897847727f21ae43dc913512da10f211dc04902f2094c3d086f7047602948998265889e0442129c1790e6a261486f423bad5644da107ce2901ca38020eacf0f1c52219c43692f71f95074e95b92cf07b200540a041c181ea38a437486ed0de61cd49978de7088106ae787800396c2068407a87bf0f82000c98a87351c52))))) (q (q (q (ReplayFast.packedGroup 6 0x29629d853d0e7d028e6058be117e6115c5fe40998aae14ba043ced71f42100426491c68107099c6f14081886a411203fc65f283d01eeabc85f510ea010452e898b129a25c40ac896680e31534038854a80d715846f8856680c328ac1ba89ac80b307449ac400583d60012028c51b0b39013e347866109124ee2024ce9902ed011e2038eb4808b037406680d30add010e9f98196807315642c18e611ae100569e58f371ae2018c6c240138cda5722005d2590cda55e400582a4801f005c491400ba47a17bcabc94750ab20f0420e88690b65002696d87ff0ed20b4c313881e800b079c4e04003800e02641898019233a25c43d7898a8003437c000800b034244dc04180f51f96004c8988e5f02f206fc3998005226e020c7e58013226200040048e5f00ba4bf4196800f000644d470a8397017e0f242948d4c8013020c7e5800f001201a41c64009801644dc07a8003226a119c0d080910186020c7e580132262003c005913701ea000c89a8467034200540028aa3227e0a1c14691272246098c0bc8e46800b003c0418fcb226600149f98748800b000c89a838f262a4b9c89b80f5000a40fc1b980092c2e3c3a00ad13701ea000c89a87bf23fd004e00780831f9644dc001913500b20e32007c00b226e03d4001913508ce001481f83ef002644cc0079131009a0e2c224805908fa3c3c3df84210f2a5a9489c400f802644cc1f780831f96002c0d08005207e000420f8f0f0086003a009c3ef01063f2c00591370342000c89a8001071e005489880132272131c1b987a10e6a010cb684015800644d41c7800b226e03d4233844900b211f478787bf00124b9c1b9401387de020c7e5800b226e03d40d08001084605d43998043037d00260058005098e020426780092271003e01f88dc8017000c89a800b08ba44da005c00f22760054009913f007244bc0cf913b000644d40488005207e00040058f0f007e03b442080470dda3a2439a8061123d002e002903f2276004c89f8001007244bc022800b00923a2448f81b3218a05ec08281b7212e067c0079139226e218c0e49131014644ca005c00f227244ec0019135000a40fc035800b00de425c8999137014644c42538449009d012689d8013227e11ec01c912f033e000c89a8091000a40fc000933b0db2020c7e5809300a201240bc817b0162431412781b301c20a6c0fe91268093067c001913501221ea439796d1226d004e00980831f95011e03480468027003c89d8013002b005489b4013807244bc149819f000644d40488005207e004c7878069007e03b4023d28f1081004e0099131007244bc149913b014644cc0379137033e000c89a8091000203d4955804382f2397a009c039225e0a4c0cf800f2272000c89a8091000a40fc25380431e1e004c035800b212e01247e58047009e112489b404f800644d41c58005207e01341d987910f2e1e3c387843b025613b40bc817b29524312024c44f1b55004e00191350122003c89c8039225e067c14980431e1e001481f8013008e3f2c073844f2de64dba023c3ef27e5004e0079139007244bc009804581ea44da009c003226a02440cf829300863c3c1c58005207e129c02692eb26de3994386879525ea1cbc1d9844f1f9601446a0915502f2093c07c8d63224e004c9a7877f2245010e034840d01da4a3c0214039801e44e4002903f226e00e418e8f0e8073003c89c9137000244ec0418fcb01261ee489f801501ea00e48998003226a0e3c89e92f925ce1efc44d40398002024c3dc913f0372000c89a8477008e038414f827f0532448c89380f70f860a243f791310bfa0e5c20f8dba802b44e41f7840507f244c46d19132801f44ec00780150072020c0228748808f000c0008daf03720a7c4b64039800a40fc89d80491e1e00fc076807b0dce05cc9679315008e000c89a800f22661194037809101063f2c02e8039212e040c0ce813f0f52013c0d981b9218a44bc1a08394807344ec02380831f96017404980151422003c8998003226a11941c78005207e0124787803f01da01ec37392b707b6199498a806f09ae02440008e111c2638540db804f0336045c0cf90c5225e045497787b905fe44fc1ce85970072071c367810702121f64247404f8126000c89a846500de024400087a904fe0474070912708f644fc110934f2245012602380150002021a023d131002a000c89a800f22661194002903f226e03d4224805908fa3c3c3de86f31b8201169f98fca802b001481f8015226201341f78003226a003c899838f08ca13a489b80f5089211f43df92e70f2a44f405a83b50b1a051200ac3ef000644d40079133071e11940378091000a40fc0008423226e3c3c89e80f5007e01ec00381750dce1c7c95b92cf07b6164c3dc912f033e109c5d99123123e06cc0db90c5212e04140bd8395037a1e1c09f400f800644d4a4a9131226e03d400783ef08423c3cb7786ef0f8a239a007c005292a11dc90b83a11ad20122001c005207e437c00180151f95000e86f800f226244dc07a800308e211cc899913b009e0fc40d081bf02f235040d54003800644dc86f8045000a40fc023807f226648843c193f909da10848628e491e1d01fe0018045000a01fc7878d4122aa15143898505291101fe89b800f22625bbc376873508be01bc00190df01ea0264002903f0002) (ReplayFast.packedGroup 6 0x429c8d5915102060a3c95440158bde19449df879b0cda13944748e1d05d60052003c5ef001a00e401e963300b254ec0058651000e00ec9df879b0cda13944749223002a489c96582eb0166183a01dc0030a9a00f400585ef104600b43a1806900760e440359223001a1944341864d00ea0edc03d407580065ac2035c02d00b254ec00591930d6201c2034c0590016000c60e967c807700b401e85ef0016208c02c83911d6e55bc2f78c550446410a006c0592a7600f4016800b0006194432086490c76156c2ae85590afe48c431a8e1d0d0e59c4913805d00d200ec0a48d3d2532052c06d9669049a4d5c17983a500d6248403a807b001a3adc819900f20ca4134770807680f715842e188a880eb17549a8807480d701ac03a856111520f5c07f4075801a3afc815903b202a41a4256905080d717bc03585951152020c04f8ea880d7172c03588a9157e100c755406b8b221b8482584030ac100ee0348059007a48c432886410c92002c31d8e1d00ba00ec2ad96710ab218d42bf855d005a000c2f7806b00ea01ec0418ebd1d46133c05085950139028667b8ce9086a32a204fc21d013b315475540838bde08a41118c55205901ee75b8229206501d62f78003005a00f42ae855900b215fc00586350c76156c91896710ca219043248e1d00760174034806b01fe01c403a807b07ae296c5258435144d01ee74e8ef11d9a3c040c1819d1a66093c12a93591e5101d620182290446315487940719426286421a8a0c80d703fc76b8fff00d6447c10d8c5522b101ae776806b099e3fc487491190306079c699406ba12a086c62a909a80d300f4005863b0d0e016491886510c82192470e805d244e156cb3885590c6a15fc2ae953b005a000c2f78e3d00d201c483c91cb21d646f47f990a91dda01aa034c05d1c7a052469e9299029659a417c935705e60e9481088a920ee3ae4833907b00d206b2038c071044608a462a90f480e338f47798f671d723d7474f8ecf034201ae26785ce80b300f400585ef0b0648c41d394751046162c01680030c324f540128dcd026a15843cc8a0c80af22b4530403d8006002c0384039ac521612016c00b000617bc3c085852aea156c02b84a5078d002e00192b50a9a002c0f192952ae9002e00183ef256a002c9ea86dd0a9a13a40168241007a00e40308fe48073000c36e93d50a9a13a400592b5005a09041f7803d00b200e409a8e991d6100e600183ef256a002c9ea86dd0a9a13a40168241007a012400183ef256a17bc00593d50dba1534274802d048200f401c82232cf21204000405980c23f9a01ec041002e078c8d08f4521ce3f9c28791a4805b0fbc12782bd026a00b402080171b9a078c21f953b0ad900b609a824f1d32418482e906308c2001c489801f006a4b048fe844500923ac482d803d089a029a005c0030a9a13a4005873d0635002e001854b0a22153427484d727aa4ad436e83ef0482159409a83170636547c9e9837900160034045802d007240a483e907701ce113459b846d15a6328404e81dd275d00e678e876101421e12016c041002e4d940f1902b1d7e420c83f905120d201a41458290801722ec9a88e9911c6179c25a40038016000c2f7802d016214ec01c402d805a002c00194890a5617bc32880c901ba06cc0dc81b70a7a369405983cf256a0aa430893812af251d476881f11b9a01ac35a8d2f0cea151402c8bbf047a01d4214406b80320c4c48390b50415016654696870e4601aa016c00b000617bc016853b0a7a00e63828618805b002c00194890bde02c406e81b9016600b41d29522805b17bc328957928ea1e6c33695c1277e00e40f888e909ca0bac70e400b8bde002c01695b300f500b600585ef000600b402c95230c1214f49ef861926d213a42729223089619442a296fd0d8619ac34b95c913020cbc0c68c1d1a3203bc2c14059891602c41d28612805b002c0168003015214ac02c96790a7a2974041952310ea038c04f8b51016a342a04fc09f014a330a04fd67914ba02dc24695510a2a054c4c4898716b2079c15780bf2a6613dc2178433017a1d941c9825b04be1134227809f0146056c0ae8234817f1f8491d80bdac2a302a05bd5512ba632b46768cfd1692054c2ab862d0bb24f9caa540b588ea2ff2052cb3708ea2f82041cc4f188230e40ac8c2880b3020c005d523005a11ec02c83d303660e94a44800304861ee405981c5016e0294005841a814b17bc30c957928ea018c328852507be1df4b318e07242e002c73181310d6224ec561405980060292016c02d0a8a144400b85ef111a186423d80591bc6122c07e96791ade229c2a88a751246284202cc5ef005a1864446847b0082016429394f10a8a149400b8003015214ac05282bf0e7e1ee40d9884b0dca3fe483887e8805b000c05494890bde00b405280b101ba06cc0dc81b7016617bc328804100b2005c29593810c32153c2ac94751c0e135ca4a8063236a07cc0e7832110021b545b740b1848615ba052c5ef014a1862016c5ef008219dc00c80832cf214f41ad861126ee1b0c01640838bde01ee2458618805b398caaf4003aa46034c067854301060344017967904220314016801d0a5601ec36181f31b4a557c001408381a6033c2a180c5003a17bc32893df2782151427284e92dfa548c30c875906f6020a054c5f52a45)) (q (ReplayFast.packedGroup 6 0x21e2cc956480f701ec04389c50aaa01342f0856503d617242bb87fd0fa202544de89b9009a48ac4dd84e5106a1e6c1d083e8812b01ec04389c50aaa178402685c903d615dc3fe87d10aca07d44dc89bd245626ec272879b0776270a043c04d00f626f404389c3104616ec1eb80938aca07ac0fa9118810f01ec026866d204627144dd85e3075e07ac2e48975136501ee3278565010e1494272807b079e0adc32184bd2a564c7c19b81eb0dfd01ee292856509ca01ea043c565009a0f1415a85f103d61724366877d0e72445419b82671afe2234aa180248107049c040c1eb05b21c442488766809b013450c4071a3d62ffc35082a903c21decb1f8274809b01c42fa9513009a26dc03880810aca07a406a8a1d0bee285c336808724b2273c16280832845021e2b280d5143a26dc0f489f92c422792038c00301aa285450e807113f227947698a1080e32794040864f010e0ca42f887b7000628540f582c700e217fa043c003142a15544db852f13c9020e811835e8103286c0418081018e035450a8a1d0bc6142a040c0811436005c06381672cf2285c32c934d0bca2832041c00314365bfc50a4081933a286c00b8083143a0354b3c8a170cb2020433e4083933a005c99f8081904e5c04506407d800601ee17b863d204501de002933280eb1a64119406f8a3204ea035d66b163d01a6289965880cf0cb415840638d3201f4b154059800607d2026c0031429011600180d4807f006c99f403dac721312000c2a3000100e62f293a2805f07b42aa85e7058e08e4999944d28461d943af804d072620349858df3185a176c2ee8d9f01d20604227829308d20694979402da0fe1024837401583c20362008c3ad0bd217240f594650b45003674c812327c9002ea7a83030d15001e1338612800719442f780030f6e147c00692b50a9e59ac01795790ab251d4768841d000e18f400885b2800f001c001851f001a571432885ef0f6e59ac0178ed128ea0ee40059579256a078c03194f10ab2152c29a81f7044a1a64a8a83ed11b21cfc9778d5d1bba0c6416f89df00c20b0a006c2250006147c2f7800d0a0e14dc00185ef001a089428f800b002a00d472840158006147c2f7800d044a141c29a9217005a14e4a8a80070d324db430c9381181255e4a3a8063002a0c5c178402d800600b428f86510d32350c20c802e805b00b40178651000617bc76887b6805f000c28f85ef0a9614d49c0402d8bde002c00186510861002e32885ef00061edc033832b001600b401784192ca100be01c802f005a002c00186510bde1edc19580670d32184495a823d25f658d201cc02f005a002c2f780030d3213d432887b70656019c31e86470c960034a7a9633285a4ad40b292e5255a557a017c003012a024c0ca818c805b002c001851f0bde152c2a785350c324e04016957928ea54546ee94950c7a502a016c0030bde147c2a5853503ee153c328800b0f6e0cac1b080070c224db430c9381181251d42cf9495281619b4189890705bd00362499222801759ac0014007800659ac32885ef00061edc003832b00321a6427a80410cee147c0b386dd256a4ca46e6854b008a06349c080950a0608f497d40078006147c32885ef0f6e010400385832d6a08340058e6305ca152a005c5ef0b06157431d86490c8e51d4194826718aa006471c8613054e0c32003c0410ca217bc00187b7000e099c95a40078082018c33b80030a3e17bc0f98e63005e073c30892b50a9659ac0fb856f26fe14d439f941900320c6c16e40038016000c2f7803d00b254ec00696330072001c1e8803f005a14942728548807f4efc336801528164b2c059402d8bde00f40068059001655bc62a80750ca254ec01c806f007e001c1d4802d000601a403b806b00f6100c6468c7d18ba088c040407b9d7a133c751406b87ae01aa03bca1108063ae47558595014101d6328800b007a0164a9d85ef001a00e4037956f244e00b4001807500ee005462a800b007a01642f7800d0072000c016953b244e1944037807500ee005401f80071422100c07f8a410b2a3c5a03bc1210d4a1a9c05992a51056064474d8ae280df489c0a4806f036a02ca03ac007005a000c284800700ee0f5c005803d00b217bc0068039002a55bcb198075115101de005803d00b217bc00680392ade58cc2b080758a4e4abc0f9406b80e2285c5098a0f143228342ab85910a2a179408c85d9098e48ca01fc00707a217bc006803900b254ec1d4803d005a002c0018651087200540348391078e0e1c03a806b00de00fc76b807b00e201dc8e5407b87ae0ff452d8a4b144e115c21a8077899e42a201fc03f142101be913814b25a219bc17d403f80de03fc5208a4310fa28848e590eb1ed242a41ea85e5034200fc07681030ba60394116820704e101ae91384392a7641e483186831c3a01ac176814a80eb0164005803d005a10e42f7800d007200540348391244e001c1e8953b0006152491e85270cde052c01d907900d73ffc07f403b8ac222a41eb96e6800f17bc006803900b254ec01e802d0016000c0038439002a208c03491bd0722489c03880ff007648f48e2866f0296021a01dc0592a76001c01e85ef0016003401c802d0872005441191bd21d201a48398f6307220f1c0768003238e06842338091232e19443418e1d2c020b6c17682e905d6) (q (ReplayFast.packedGroup 6 0x972071c8090e9e022c047928501c5036e1a280e501b60d143d980b323ea23ba059c091011617a493f4039904e1f7c40480b3011a023c4b48977128a477c3148038816720241a29285016503968fa88f881c737cc46840dba3ea23c2059d1f51201022602180190006246c04488a500860234048892501ca4a14461880b101e02cc6c988290fca245401f8e6701b5037e021801701a3017c34040a5a8964afc9424089808605e406c81e1011a023ca2688ea80870224021885a8113000c07740438086022405280d101be22bc28988aa81bf145c28d895081a3039c052851109ca1524295804301120344451851711e90346073808d012247d490c877902421f943f6848709fa2202052c0e70086023404880df0a4a13942a4852b014a1f9c27c8880814b03443bd91f50149037e046809101c61c9c3ee930b01be010c8fa88f481c7022442b80e910ed037e73384fb091a253a068c89d01a2010c4b9808d0122023c06f880f0fca03ac00180e30a2e092497085e51289038e0218091011e25a4970851d1281037e073804301be03ac00180e281d70234048896b1cea258a071c08d0122023c94285df12d2222c733866d01c5037e02180e701120234048808b011e1f9c3f2872d0006037c94285df12d2222c28b866d030e408c9f240df808625ac4bb8517107217a44a34043acd6037c021890881bf022402180df2cd622f206fc0e701be4b0c090921881bf59ac021808d011625742a391f48087010c046808f01be240449292690eea48ec001943712ed037e06f80d10122023c8fa800311f24b8428e88ee81bf0344048808f0eee1de4406872b250a177c44580eb01ce19b4046808b1c6a037c071d02312a9037e046808f0be6037a068c089011a024404788a3117203442f88777101a4a142ef88b31116037e79b81e1289903460448043011a023c45192691149022606880890e9a201c00180e28113034404488d5008624a40458003278a25e2044c0d1120a252c06889650086034449491f50ef21f9406f896f2cd626443ba87cd26161a54044808d011e1984192852b02d603b44ac8519245620dc49c85e9122625e2076c0d123ea1de43f280df12de1a640bc8ecb18d9037e068808d0122259424684fb0a2a252a068c52701a24abc059c1632c4e1a640768aab049a02cc06f930481db058c048808f1c5e359c2eb8e3281d7000c47c40d18116023c42d886523ea1ddc1c98df300eb000c442404381ce017427484e501d603c41958527008601d446480ed2bfe077c28c88c480eb024404780d10d32058c3818745297e01d2078c0e701e203ac02e84d710b60ca4438864f0a32077c3db8857102e2202078c0e700ba139443b40eb80ba139407580f100062552078c08d011e07b4a2688f081d7017426b84e901d6093c27288570656149c02180ed2bfe077c28c887081df2244072888481db023c0b1932d0e0503ae28d80e90e5248ec3e6812725d903a6046808b1c69039e4c4800312f24a14408877b23ea2412072c08b011e4a1490e8df281c725e4942898881b72464b35892e817f0d4417a40bb87861b0420483f6816f4d841c2407d9b02360c35a405dabde017429280db00f90176af7879b026a036c02e8689017e436c3c183eb016e49d41f480cd00464b04071804d0dbe0814b7d80ba81c705a4454804d144e276c51a82c5075613649cf40bf81b6038c98f80bf0099038e06d804d0a02153c042877d0d5e1acc28f854d07020d2430a40dba7be153c06d851f2b82153412181c323fa008c6d8842481b71534ae0884681a70874b6440d18c9e0f3a063c875248d02760b794ee80bb1e6c0688003018e07d4af7883d00ba02744d181270abe28bc1df84c081a329043448003018e07844ea81f5296e1d944028a3f06020b9a063c00300ba57bc4d18a41144228fc2de86d3061226f202ed5ef018e017472f82c9019603340e540c78e0e10ac04e40c583d6079c59840c383b601e205dc7990e9502763448a11148227543338205018a027406880bb096249d436f40bb8d1227545208667040a031404e80d11422031c05d93d9018503464ea84b7148e0d0c03c40c78d12275406293ab0eca1fec52083a90af2000c51f40c5abde268c0908127072228ba061d0472092101482040c18a3207ac2f483b105ad02fe1ff9275082d02f600183c481771b5c3ae840d0802451205bc3e907d600dc10b405f816e000c18a869100be005cab180150a6502deaf38357016b1b7402640a9a66e01e202fc4d72bde017c05485170163147451140a9934a14544cf405f89ae017c054800308dd02a6b35869f01b202ec54581e10aaa12ca051c29b097d02863508d390ed25bd204ec2c51a424eaa03cc09f013a028442789cb2b8227c42748205000627bc39e854d1366211c03c822e8143027c005809d809a279c4f9809d014a27dc050809f075a543c96a85190a3a14543fa89e9133227b48ec880709ca124c21680a2814b027c33580a5204627a2052c09f0cd653d4026800313de59ac4f680a10a26242c4f940a1813e028405289ef0596013405485c313e102a60509485013d029605280a78b920132052c09f014221442de89f081471e6c4f840a1813a27a42de89f113d6027c3cd84d709120f9441989e6813f000c4f789f313ea178c896409d800627ba04ac0170cf9) (ReplayFast.packedGroup 6 0x1adc1a5808d0fe61a4c3118cd5005e452c64c408d89aa2c440f2406d812a038c413966b0cee01b402f88a70fe6014606c81e101c6209c930801b26660b640468050813f135428c851303da2cba04dc66b0ce600a404ac0910031010e7ea80431e463f62048c0030121024ea38802a81231cf4104408f8a822eb2031c71d2686018a046c5e51d15022e34885e5294500e614180388113570c188407783da013a01ec32d007901d603b809e80a32f540288a9080e3038c413801b0fe652843498a5080df14cc30d8627260100e601c875a80d314ec2be4059876207ac2f480c10c5618b42bd94ad00dd013e2f5881e8067159435b802f07de016401981f500d207ac02740698ede4efc03482ef2b5d013e02786b700b200bc2e4807107de01d404940718d6e00bc1f7869c809f1adc01780890b7601c4019805903d6013c3ff876926662eec02c81eb0d6e00bc04485bb00e215940fa910707de1a7488c83d7055e2d0a044c071011200cc02c8565187a2d340f681f5055e441a044c6b70b9200ba038c6010c2d00ce02c86b7005e0fbc335856503ea07ac03885c90066033c06480dd06b2225c6d696c307de446403ad11b0efa0ff4784404fa8963424a3e8b4e806701c433586b700b259b40198075057e5b0c02793c080eb240c45080c680e31adc3b7804f277d016635b8059278201c4017407396d60c42038c3ef0aca0c44038876f05de01a2038c5f107de19ac34e83ef0c32408c3be83e280b30164a1540698cd64f7430085ae80c35a34ac0824c80b31adc6d2804f94a20c3c01781eb00b2013c3009244809f1d1cad1804f075a32ca02cc7ff0ed20162027cdbf2b463422019c30f06aa00ca022c4e500b900be52880450006035401794f70be2342c6828b5103da1b7465b839b19b100be528804500060354a7b8d050dba56ccaad957d0c32334452e89710b1e2e9c5b5873f005e3102022c0450cee013c195889f0a4e4f5449e966f0a7651fc0e6404f81b2000c027813d18c207d2027c1e100062fdc5778ce7058e013c66a84db047d013e00186970ca614940394045808a013c030806580062fda030c04f0d2a1c5c0018cb1002e340c2f2934d09aa08540eb404f802e013c5ec96652df22c4c0f0856301b22fe426684d107622f92027c0170d2a599438b867d104e498499981e101b200643a3804f0ce60d6c5b5830b2cda1f8a02cd4ed0b51015e3578070809f2d3c597804f001e2d0a027c555093a1c5c10140338cd61b24019849b09bd0126811830317f5010e7ea847904aa43fa014c0590052010c02b8089138e01840278e99026a106c02480cb019a02e407d93050042414c81a824704a2413a027c0030052010c292804f0112018402b8a2b135a147402c8a6114ae12a42aa8dfb1f8634ac03a404f888a00dc01a8023092a092a021c00314ae07ac0018a57005226b45158a610426019451c4029800628ac52b804f00520eb436e8a1a8053013c045812114ae00bc5048a2b14c22264021849306461e74014815100f209144e382b312b60762014c043005e2824195804f0926149c02c819300520b8c1f6839f1ba601349f980bb04ee12a2021c08b024229840178a090a4e0cac51585e52bae015c0218193013611643da923b0151010e0458a57005e282402c8a6102a2062402187e10ff236fc36984a88087293c515804314c1013e045812114ae00bc50485271456298451c83b1011a026c6c48151009e293c03492412ae1013e52b8a2b14720ec428c808b024229842aa966b14ca01e4163804f1489023604594bb0582295c5158a390762048402c808d09ea56540f58fc0811b28ac28c8a610bca293c02b867900d1022e5308a570aaa00bc5048527065628acb2d819101360544045808f147214641d88091149e015c046409180f259ac5328a2b14721464163852714c21a4452284890cc2515c317408f805e2824195852703220544b2d809b145601d4522827714c228ac2f28a4f2bae015c24684591cfa477a046c5e507624a2cab8408b805e28241958527032205445308a571456271c122809e80b30164044c02f0e7a282203ac3a9075a095c50d4043a10a291201fd33300f100be5158a610006295c01785f1007e293c28a84352c965312017c03f00ae575c5158a61138e179c03c84ff005e2ffca248a5703c255e452e402f8072271c0f68a610aaa225403c84ff005e5884061852314ca17d41988d7b066500fe01f966b14c900fe04f8a2b007e1794530403f86720b1c4a489c70086146401f86531471010e19c868f0d4204dc18289ac807f17c428e8ecb0f6d00e603a803f128e037c41387b3007202cc4ab403980ea00fc4a385e90086005c046808f0fee0d1401c83a90aea18ac193890080731f7c04487b30fee01d401f89470bd2010c00b803906d60064048808b1ba624dc76483ad1116231c33a80af1171022601f8947011a0244243849312d6145427d403f80ea010c00b9285101620a40684039808600e40018017007e036ca5888e0807f010c00b80950072022409e80a5007e03944c640958006010c04480e7027a238432e80390129039e0f580da81cb35e407240db808600e401f801b0006022406d897c81cb534c44540e38036034206dcd7900be4f6c44540398112209c00180390e9e022c04780db04ee038c4668b3503ce)))) (q (q (ReplayFast.packedGroup 6 0xe2013c527004e1c741368064805b136402640258be2029200ec003001a13a40268a2d0a3200742f48a470b920b3200eca59001b4f7c274804d00c2011c012801d008e4f7c02084e9001a368401b802307424f04335869703e605542d58091248d0076023806100824f7c274804d004a00740188da0803b028c020853d0a76038407d804700c24f7c274804d09ca00340128dad1b4200dc01a8023297600740c6802d03e654f2023c0410a7614f49ef84e906fa011c0518c08808f4f7c27493f300c2010429d804d09ca0034b35963900d2011c94193d9003e008c00e8447031a128445d879914d501a69ef84e921b5011e0348047080e0fc47f8911904b245ea023c073008e0fec7f68259222901a6034806b07ea45d488982591fd501ae8be911b04b23fda034cfef22f2096488b402d83ea04d401693e50252172488d8f0908124452020c0410cd61b249e095c906f201a2020d4f90cd61b249ef84e9009a010403080250efa01a66c6854a80c34f7c27484e50179010633586972a864f041748040808f444412c8fe8803b19ac035400da7be0034274963909d2007434e860b1b165a8c00684e9003a1a74305807c803b1394274804d00060f8a006c047057a4f7c023966b0cd613a4272801d0a4e1514364966d0d5e1acc1d180a30cd61a5c1ae80b100c2003413d4061809a4fcc72f8024803b007429d854a803b13a402684e500c20074018837d242e0f1c0124061814659bc07040338be200ca023c04700c219ac139809700d2152427296832cd6030a034d66b0a7a01a204bd3df09ca032c02380c704e501ce8bb83fb22e5011e05c91f700ba030435786b304ea025c03980c9008e14ec2a640c981821abc359852504ea032c063d66b0cd6030e34b800c808f038414f95a6805b00b40a780471d7500b60168ebe8183153c05cc4e9009a4fcc272866b000617c41e295b3095e0092030c6af11a500360068060816b00340fc40b1801a0b42057c00d1a8502a600687b6814b003440a4093801a0f3a048c00d02bd0196006921a808300347114033801a1ad2008c1eb02fd002e0058a011446004402e84d70066010402684e513ae28c451e82c50cd214642448a4d0cfe029202bc67100990106008925900162802019c01109d247e400884e900ba0222005c0110066029400589bf03da0abc1a38078805f162403c400b849e26fc005832d002229340178529000617c452483770d0a01ea017ca23002200bc019ca5100660292017c691146214642f28db30ef61da40058079065a0ce402b808c8023000c5248041002200bc01486590b7e19f441387f71d92002c528805b099a5994597404180160044528802900b6133401780410b8a04bcb328b4c80830104005801114a200a402d84cd0006024461d8ba516963404071876f104e20c41989261068a1e341b7964117ed01060148091012500460488029003200a400884c30149004605480650152002c008832d0052038c413834524c2024499981e1008230ec293808c8153002c008832d016202a401480e3104e178c1a2926100164df4288808d015d02c6054802901c6209c3fb868f01622f649e880b4802300a40018011169502a60018d03015200a4005812f01c6209c3fb8cb51a123b2405a40a9800600a407188270d1e340c0548cb481632f640fd8be4815f024450040a983f6335a008c0e3104e1fdc00d856503d6512c054400b814a02bc01489a50066294405c89d7001617ac0f680b11ddd002e00880af0052002c03d40b9815e00a460780b8817701dc2a98773030a1d5a05cc0af005219bc0198a510d1e2694518853f29ea01ea059c3af009902be06c81e1015e048c00d96f9144502be00180af01c6209c93080d903c24ccc03240a9969e130c6814015802a4dd2008c011012302440144011a4b2000c054801101222bd45d38d0519b20d9c65b401180060044057c123174a005c0994011800602a468280a9174e02d40088cb681530174272809f009a135c0548b9d15c63324162800309320ebc67340a980ba027c26b80a9134a275c1628003047e29240f6807a815301742728a30814b000c524409f89d2017204dc82f197a512c662409385b60062006c00d0ad501f619b9216801b01f400686510c9e1df46a2801704d207d42548d2480fb194c0068651078a0034026864f0ca637c42758e6d081e3a1a006c07d001a005c72b400d801a01f432783ef06360c5c1bc801b01c637bc413882d24c21d04049809b0151024e32783170ca20bcc0a48e21003e51c49128e0904363512006c65300fa193c1f786ab0d5a1aa44bd800d062e0de400d80e31bde20b43a08093026a166c04d81b70a95026e327831705b60aa431886371b6a0c3495081ff0461024e327831701c620b43a0882724c2006c6f782db12f60de415486ab0c6218dc35686530126565c0d78db5061a07fc05492a10461024e4bd86510125003632986ab0ca21ab472b837f003606c400680932b2d01f63278028801b1aac32886ad0c9e194c3548135001a01f2046c339052901b611b87f280cf0b3c623405b80da02540718827011a0d6c5b5809b2cda000c2938697065a019c1e7833504d2038402d80ad06d10236046801b0fee000cb35805f166a027c3f9816d2b520ec4ac3409faba2544404f944a811b006c001966b0fee) (ReplayFast.packedGroup 6 0x5a03dc07b002d02760028302813700142b84097800a58c204ad5c1002d02460028a84811b13a400b4089800a311a040c00513f901de0028aa480d300144fd4063800a280a02ec0051335016e0028a0480af001458d4055800a26d2029c00517790136ae18016809300140448016808f005ca7a80a6808b005c26b94248083005c3458045233e011c0209194808f011c02484b11e8101260238045233e014c93a918e808f005c022879a8083018c0208f41263e463a022c003008a463c01a801e808b02f401ac4e5002d00c69688016804f47e400b4013800a012400b400d800a0c42005c017000a0044006800b0fe2005c002800d1736009c01a801319c5009e3b692610b46009a005c00b004f000c519400b801600440028017002600144fe833d0b461d7c3b580351469002e00b80050022000c0098b95172e16f4013800b0bd22e2a013c003172a1a7c76d8b62804b16f434780ba8023005c0c795c3002e000c0068a33147601ec053806880171a3c5bc4005802e027c39e8003004a001400880310189001601281f5008a001409a800b00ea011c81b400b83ea01140028135001640ea012c017009a07d40228005026a0c3c02e802700ae4a541e5802520765bec9f2809d1175009600b8055009a01140028135061e01d4012822b118240ba02bc045000a04d48188075222901560228005026a3aa403a8f08804f005c002804d061e017426b8b0b002201548944005802e01341958527013e1694013800b061e011400183c503ea001400f9031222a3bfca5d807700b6088c1c486f921e500460228010809b005c039809f00ad008e98f80852506415c82e80cd004601341f3905880fb02cc040405780ae01140058135001d015e00b8003008a01f41e293bf06560e143be93d51b5a015a03ec09f002d0196758806520b101de0229588804b034c0124075814e019e00193e480bf49d40338f3d00ce017c8cb4073a77e005a030d27522fe01848c2405f80be4652036c79b002d00a62f480292de1019e036805b00ce3d02036c06d1e8901c60388f3b00ca462a038c04d00c23cf2037c01b2c7900ae74a875e803f00ac1b1400fa0c6003c82b927520b2019c82e400f808e4172005c00b008a003c00f403780624a3200fc73d0016011400193e5014e04a40fa93e5078a00ac88a400f813e003a005c32b0242596c9ea800b070a076444f801f01561ee4921401f86560484b2d802727aa002c1c281d925fa006c943830f002d002e293832b032206cc44f873f00160afc013965b25fa007c01b4045808a005a036c065234101ae27585870d0d01a63478076809b0fc4026406787f60132032c3fd0099018e200804c80c31024026405f882a013202dc4030099014e206804c80a3170c0264047880e0132020c3f3009900e61eb804c806f13b48ee400b8a6a002a01ac667249100ae2b2835e80530eb402640259d52088c816401b801a005a00cc0250015003e0078e98802f003c0144015997a2f6c59885891845003e0018047006e0064007801700be006c67a865b0cf6209c57c8d112e0232f2007c019001e006c00b80151805003e04a85f1003200dc00d831f0072036400781e104ce51c419b803529ae124c170400f80be005c99f8827003600ac2378051001d00e62f880a9003203640f08019006e00d600b933f104e1fdc00d81d700b601ba015c01b15ca006cb808ca68033006c00c80e3105200e4005802b00a604945ed402b8056006c01b80190072018419680e3104e0d149308527006a27fc0468066806b006c01b800b01c620948ec8827068a20a40368125006a308c0208cbc80c3006c00580e310621e3441291d9104e498403180610caa43ec5a240639a222d546028475189100e634c809300720062030c01b2c2a2c6a00cc0370cee050c00c405b802e006c04d937500a709ac60140378006016c01b84cd008f025401cc0e3104e498433b8074806f000c04a867316d659b406c81f5271a2aea015c0270411006e28681eb006e00ac01c8017003604b45eb84cd0cb6036402f81e120362f7a015c03900562f8a01cc02b008e00e4657865b092d011e09180d90a42038a01cc12d099a006a015c6b700a6005c99f882724c21fdc00d812d0bc64b54a2583a903c2036419685f10152024c36e81130016190c02691bf09de048499b8bdc80371434015801b01c6209c3fb806103c2512c64f803780365be2015c01b01c6209c3fb806103c2512c015805b025a00dc01c832d0a4e011a01cc01b01c6209c3fb81e1006e512c3e5926100722b42030c12d01b20cb401585f10cee024c18d871d0e0e134c912827c80a72f7c7228cc4804b0cb4012404781c6209c1a2926117be309c0468cc4805700ac09683290be2038c41387f7003615940f0944b008e327c2f480a90069011e0f0801b01c6209ca1c83b10fee512c5144041ac8e51040a8852b09e25034005403984f2146c1a940378bd206ea01ac05b00e25bfc26a403187560132013c0030a4e009c018870704c2596c2a78053167100c629382bb258e02ba013c52706561694183802700620c3c01a826d00c635fa01ac32b0a4e00c402280b50b4a00d438d8439044e1bfa01ac527015d00c6293832b0b4a0c1c01380ad113e093c1b583170576076405b8219017e116c05786fd08a21c6c380863301e6)) (q (ReplayFast.packedGroup 5 0x3e000806d002e003600d800d002a007c0538e93001d003600380250042009c0148013055e080400640278016001c19680190a4e024c01e8031005610e400686ff0a5a089c6b24025814e0094749807880030004013801b000200cc52f81eb0d1e029c03d8001161e013a019c00114a5004e009817e8063004c05a402d80260f12015c013199500a60098b3c804f004c51a4025802628da010c01319b9007e0098ce4802b004c519400f80262fb2006c01317cd002e0058013001e01ea005c01327ca11bc0058001144a294c0368a5509ae022a004c013003d001e0038001012a016a003c013078a018c04080b30036001c048800900ee029c04140098026018c040809b00b1001e0098081016601a40038093007a1ce2003c013010214642f480b3181a0082000c009002a004c0018001003600940068009004e4f9457c800715320ce40159336804f024c0268051007a10e2012c0250036000c0048a58804b004c0bc800b024e146c004868f004a49843e590b72d3e0b5431684ab008a000c0474025800e197c42480270d790036004800d0036000c52c400d800600340048025004f0ce403c4025800e01fc15789c0801b000c0048057000e014c04c80888013004c0048081001a197c00381eb295601e2006c0090026006c651800d17d9002600d8025145a07ac2de851900110096003865f03d616f403c803f29561d9403487fb0e3100262f4800880471464244802d006d008602a81ed014100460538e90801b17a476d40078002000c2fb858d0d1e17d40268051002210e452a81eb001a290c01c9119000e14440148a28802302143be806e800f000c0fa85f1000e00ca006c3eb1046185c2f8809680030034000400f800200340268001001a004401182af001e027400181e705b21d943fd8021134e011c05993c28043079c16c87650726146c3d380211449008e000800f013a020402e851b003a0054010c04700f900760248000802b000c031400f8136003c033809500ea079c9a885e70d22063c40f400f9152006c00188e327ca1a3c01285bd010e1dcc2a989a1067e1d5c06b8db6800300c4039800f004e023400d800109620fac33180611e7100060138035002a0074b7d88a9001e023401d9181040a000200ec027006a005409a808d0046009c01a8015026a003c82a801b011a198c1f580650081003e0138035002a04d4046801b001e238cb7d833d013500562938027011a006c00a93f30efa021494a963925064f649ea818d0196254c010804b048e2ca402189b8802b00540138035011a01ac02f40158082009c01a808d00e201ac6d693d4800b001400a4017803a) (q (ReplayFast.packedGroup 1 0x1e005802d012600f4004873880030034059800100da135c0058007003222243e787fb0fa61da405381eb2ded001e003800f005e01e416380111389) (ReplayFast.packedGroup 0 0xe8003001a006c0008007000a2cd418f8023147d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34106 : (runProg 6 (evenMask 217) (s34106,get4 s34106 0) p34106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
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
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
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
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h20 h26 h28 h30 h64 h76 h80 h84 h90 h93 h102 h104 h107 h112 h116 h117 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s34106 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3784,Z7054,(R u1 Z3 1)⟩,⟨(R u20 Z919 20),(R (R Z4830 u12 12) u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1827,(R Z5572 u93 93),Z1827,Z1827⟩,⟨(R u120 Z2856 120),Z6376,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4019 u12 12) u76 76),(R Z7168 u116 116),(R Z190 u84 84)⟩,⟨(R u7 Z1132 7),(R Z4955 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2054 u48 48) u56 56),Z5685,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6672,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4407 u93 93) u117 117),Z7513,Z387⟩,⟨Z1387,Z5056,Z1387,Z1387⟩,⟨Z2332,Z5823,Z2332,Z2332⟩,⟨Z3385,Z6799,Z3385,Z3385⟩⟩,⟨⟨Z657,(R Z4696 u117 117),(R Z7734 u28 28),Z657⟩,⟨(R (R Z1656 u80 80) u128 128),Z5444,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2605,(R Z6130 u28 28),Z2605,Z2605⟩,⟨Z3610,(R Z6891 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3840,(R Z7074 u80 80),(R u65 Z22 65)⟩,⟨(R u20 Z977 20),(R (R (R (R Z4850 u12 12) u76 76) u102 102) u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1853,(R (R Z5599 u102 102) u107 107),Z1853,Z1853⟩,⟨(R u57 Z2941 57),(R Z6442 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z267,Z4064,(R (R Z7255 u28 28) u116 116),Z267⟩,⟨(R u71 Z1171 71),(R Z4978 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2140,(R Z5715 u102 102),Z2140,Z2140⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6728,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z440,Z4452,Z7567,Z440⟩,⟨(R Z1469 u30 30),Z5250,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2380 126),Z5968,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3446,Z6817,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4741 u12 12) u76 76),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R Z5476 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2651,Z6184,Z2651,Z2651⟩,⟨Z3647,Z6923,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,Z7099,(R u1 Z38 1)⟩,⟨Z1046,(R (R (R Z4871 u12 12) u76 76) u107 107),Z1046,Z1046⟩,⟨(R (R Z1920 u102 102) u117 117),Z5630,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u121 Z2958 121),Z6532,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4197 u93 93),Z7309,(R u7 Z316 7)⟩,⟨(R Z1229 u84 84),(R Z4998 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2186,(R Z5746 u102 102),Z2186,Z2186⟩,⟨Z3254,Z6748,Z3254,Z3254⟩⟩,⟨⟨(R Z515 u12 12),(R Z4523 u102 102),Z7598,(R Z515 u12 12)⟩,⟨Z1564,(R Z5273 u117 117),Z1564,Z1564⟩,⟨Z2443,(R Z6012 u104 104),Z2443,Z2443⟩,⟨Z3512,(R (R Z6843 u28 28) u104 104),Z3512,Z3512⟩⟩,⟨⟨(R Z782 u48 48),(R (R Z4778 u12 12) u76 76),(R Z7823 u104 104),(R Z782 u48 48)⟩,⟨Z1754,(R Z5519 u93 93),Z1754,Z1754⟩,⟨(R u20 Z2675 20),Z6248,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3692,Z6951,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3992 u12 12) u76 76),(R Z7134 u28 28),(R u65 Z70 65)⟩,⟨Z1103,(R (R (R Z4899 u12 12) u76 76) u117 117),Z1103,Z1103⟩,⟨(R u7 Z1986 7),(R Z5661 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3030 57),(R Z6584 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4347,(R Z7416 u80 80),(R u71 Z333 71)⟩,⟨Z1360,Z5020,Z1360,Z1360⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z5779 u117 117),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3337,Z6771,Z3337,Z3337⟩⟩,⟨⟨Z621,(R Z4604 u107 107),Z7637,Z621⟩,⟨(R Z1601 u93 93),(R (R Z5420 u93 93) u102 102),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u121 Z2548 121),(R Z6064 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3564,Z6865,Z3564,Z3564⟩⟩,⟨⟨Z864,(R (R Z4812 u12 12) u76 76),Z864,Z864⟩,⟨Z1794,(R (R Z5540 u93 93) u102 102),Z1794,Z1794⟩,⟨Z2772,(R (R Z6312 u28 28) u80 80),Z2772,Z2772⟩,⟨Z3737,(R Z6995 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3803,(R Z7058 u28 28),(R u1 Z7 1)⟩,⟨Z943,(R (R Z4836 u12 12) u76 76),Z943,Z943⟩,⟨Z1831,(R Z5580 u93 93),Z1831,Z1831⟩,⟨(R u120 Z2860 120),(R Z6394 u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z194,(R (R Z4030 u12 12) u76 76),Z7179,Z194⟩,⟨(R u7 Z1141 7),Z4961,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),Z5696,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3120 u128 128),(R Z6704 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4419 u93 93),(R Z7522 u28 28),(R u1 Z396 1)⟩,⟨Z1391,(R Z5213 u107 107),Z1391,Z1391⟩,⟨Z2344,(R Z5828 u117 117),Z2344,Z2344⟩,⟨Z3412,(R Z6804 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z683,(R Z4715 u117 117),(R Z7740 u28 28),Z683⟩,⟨(R u1 Z1663 1),Z5453,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,Z6143,Z2611,Z2611⟩,⟨Z3615,Z6895,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3860,(R Z7079 u80 80),(R u65 Z26 65)⟩,⟨(R u20 Z986 20),(R (R (R (R Z4855 u12 12) u76 76) u102 102) u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5606 u102 102),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u57 Z2945 57),(R Z6456 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z271,(R Z4080 u102 102),(R Z7281 u116 116),Z271⟩,⟨Z1182,(R Z4982 u107 107),Z1182,Z1182⟩,⟨(R Z2157 u58 58),(R (R Z5720 u102 102) u107 107),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 Z3204 126),Z6734,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u26 Z460 26),Z4463,Z7581,(R u26 Z460 26)⟩,⟨(R u126 Z1541 126),Z5256,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2393 126),Z5980,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3454,Z6822,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4746 u12 12) u76 76),Z7770,(R u7 Z722 7)⟩,⟨Z1712,Z5487,Z1712,Z1712⟩,⟨Z2657,(R Z6196 u28 28),Z2657,Z2657⟩,⟨Z3661,(R Z6927 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,Z7103,(R u1 Z42 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z4877 u12 12) u76 76),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1925,Z5642,Z1925,Z1925⟩,⟨(R u121 Z2962 121),(R Z6544 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4215,Z7325,(R u71 Z320 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5003 u102 102) u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2196,(R Z5753 u107 107),Z2196,Z2196⟩,⟨(R Z3260 u128 128),Z6755,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4540 u102 102) u117 117),Z7608,(R (R Z541 u76 76) u107 107)⟩,⟨Z1574,(R Z5283 u107 107),Z1574,Z1574⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6028,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3524,Z6848,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4783 u12 12) u76 76),(R Z7832 u116 116),(R u1 Z814 1)⟩,⟨(R Z1761 u102 102),(R Z5524 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u20 Z2682 20),Z6268,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3707,Z6960,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3998 u12 12) u76 76),(R Z7143 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,Z4925,Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z5666,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),Z6608,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4370 u93 93),(R (R Z7472 u80 80) u116 116),(R u7 Z337 7)⟩,⟨Z1368,(R (R Z5025 u107 107) u117 117),Z1368,Z1368⟩,⟨(R u112 Z2285 112),(R Z5791 u107 107),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3352,Z6776,Z3352,Z3352⟩⟩,⟨⟨Z629,Z4627,(R Z7676 u116 116),Z629⟩,⟨(R Z1605 u93 93),(R Z5426 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2563,Z6078,Z2563,Z2563⟩,⟨Z3570,(R Z6872 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u20 Z877 20),(R (R (R Z4816 u12 12) u76 76) u93 93),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1815 u107 107),(R Z5546 u93 93),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2789 62),(R Z6328 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3752,Z7009,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3809,Z7062,(R u1 Z14 1)⟩,⟨(R Z966 u84 84),(R (R (R Z4840 u12 12) u76 76) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1835,(R Z5587 u102 102),Z1835,Z1835⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z6410 u28 28),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4035 u12 12) u76 76) u117 117),(R (R Z7200 u80 80) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z4968 u93 93) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2105,Z5701,Z2105,Z2105⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6715,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4426 u102 102),Z7539,(R u65 Z421 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5224 u93 93) u102 102),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2348,(R Z5859 u117 117),Z2348,Z2348⟩,⟨Z3422,Z6809,Z3422,Z3422⟩⟩,⟨⟨(R Z701 u80 80),Z4731,(R (R Z7746 u28 28) u116 116),(R Z701 u80 80)⟩,⟨(R u1 Z1675 1),(R (R Z5460 u102 102) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2619,(R Z6151 u104 104),Z2619,Z2619⟩,⟨Z3632,(R Z6899 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,Z7087,(R u65 Z30 65)⟩,⟨(R (R u20 Z995 20) u28 28),(R (R Z4860 u12 12) u76 76),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1874,Z5612,Z1874,Z1874⟩,⟨(R u121 Z2949 121),(R Z6476 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z294,Z4092,(R Z7295 u80 80),Z294⟩,⟨(R Z1206 u56 56),Z4989,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2164,(R Z5726 u102 102),Z2164,Z2164⟩,⟨(R u126 Z3208 126),(R Z6738 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4472 u102 102),(R Z7589 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨Z1553,(R Z5262 u102 102),Z1553,Z1553⟩,⟨(R Z2426 u48 48),(R Z5991 u28 28),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3470,Z6830,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4769 u12 12) u76 76),(R Z7798 u104 104),(R u71 Z745 71)⟩,⟨Z1729,Z5502,Z1729,Z1729⟩,⟨(R Z2662 u116 116),(R Z6216 u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3668,(R (R Z6936 u28 28) u80 80),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3918 u93 93),(R Z7116 u116 116),(R u65 Z62 65)⟩,⟨Z1077,(R (R Z4882 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1933,(R Z5649 u117 117),Z1933,Z1933⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6554 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4239 u117 117),Z7332,(R u71 Z325 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5008 u102 102) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2209,(R Z5759 u107 107),Z2209,Z2209⟩,⟨Z3318,(R Z6759 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z599,Z4559,(R Z7616 u116 116),Z599⟩,⟨Z1584,Z5290,Z1584,Z1584⟩,⟨Z2507,Z6038,Z2507,Z2507⟩,⟨Z3530,Z6856,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4802 u12 12) u76 76) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R Z5530 u93 93),Z1765,Z1765⟩,⟨Z2729,(R Z6288 u116 116),Z2729,Z2729⟩,⟨Z3713,Z6965,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4007 u12 12) u76 76) u102 102),(R Z7153 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1121,Z4929,Z1121,Z1121⟩,⟨(R u71 Z2016 71),Z5671,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3055 121),Z6632,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4383 u93 93),(R Z7491 u28 28),(R u7 Z341 7)⟩,⟨Z1373,Z5031,Z1373,Z1373⟩,⟨Z2299,(R Z5802 u107 107),Z2299,Z2299⟩,⟨Z3372,(R Z6786 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z647,Z4644,(R (R Z7695 u28 28) u116 116),Z647⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5431,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2576,Z6090,Z2576,Z2576⟩,⟨Z3589,(R Z6881 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z909,(R (R (R Z4821 u12 12) u76 76) u93 93),Z909,Z909⟩,⟨Z1819,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1819,Z1819⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z6344 u80 80) u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3757,(R Z7020 u116 116),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R Z7069 u80 80),(R u1 Z18 1)⟩,⟨(R u20 Z971 20),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1839,Z5592,Z1839,Z1839⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z6424,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4044 u12 12) u76 76),Z7218,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),(R Z4973 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),(R Z5709 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6720,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4439,(R Z7550 u116 116),(R u65 Z428 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5234 u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2365 62),Z5956,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3430,(R Z6813 u104 104),Z3430,Z3430⟩⟩,⟨⟨Z705,(R (R (R Z4737 u12 12) u76 76) u93 93),(R Z7753 u28 28),Z705⟩,⟨(R u65 Z1692 65),(R Z5469 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,Z6168,Z2632,Z2632⟩,⟨Z3641,Z6918,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,Z7092,(R u65 Z34 65)⟩,⟨Z1032,(R (R Z4866 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1888,(R Z5623 u107 107),Z1888,Z1888⟩,⟨(R u121 Z2954 121),Z6500,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4107 u117 117),(R Z7300 u80 80),(R Z298 u102 102)⟩,⟨Z1222,(R Z4993 u107 107),Z1222,Z1222⟩,⟨Z2177,(R Z5731 u102 102),Z2177,Z2177⟩,⟨Z3231,Z6742,Z3231,Z3231⟩⟩,⟨⟨(R Z491 u90 90),Z4507,(R Z7593 u28 28),(R Z491 u90 90)⟩,⟨Z1557,(R Z5267 u102 102),Z1557,Z1557⟩,⟨(R u112 Z2431 112),Z6000,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3501,(R Z6839 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4773 u12 12) u76 76) u102 102),(R (R Z7810 u104 104) u116 116),(R u71 Z751 71)⟩,⟨Z1741,(R Z5511 u93 93),Z1741,Z1741⟩,⟨Z2668,Z6232,Z2668,Z2668⟩,⟨Z3677,(R Z6940 u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3976 u12 12) u76 76),(R Z7130 u28 28),(R u65 Z66 65)⟩,⟨Z1088,(R (R Z4893 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1949,(R Z5655 u102 102),Z1949,Z1949⟩,⟨(R u57 Z3020 57),(R (R Z6564 u28 28) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4318,Z7367,(R u71 Z329 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5013,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2244,Z5766,Z2244,Z2244⟩,⟨Z3326,(R Z6764 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z609,Z4583,(R Z7630 u116 116),Z609⟩,⟨Z1589,(R Z5308 u117 117),Z1589,Z1589⟩,⟨(R u121 Z2535 121),Z6052,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3546,Z6860,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4807 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,(R (R Z5534 u93 93) u102 102),Z1787,Z1787⟩,⟨Z2740,(R Z6300 u80 80),Z2740,Z2740⟩,⟨Z3722,(R Z6982 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4012 u12 12) u76 76),(R Z7161 u116 116),Z141⟩,⟨Z1126,Z4936,Z1126,Z1126⟩,⟨(R u71 Z2022 71),(R Z5679 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3079,Z6652,Z3079,Z3079⟩⟩,⟨⟨(R u71 Z361 71),(R Z4399 u93 93),Z7501,(R u71 Z361 71)⟩,⟨Z1379,Z5046,Z1379,Z1379⟩,⟨Z2319,(R Z5809 u107 107),Z2319,Z2319⟩,⟨Z3378,Z6795,Z3378,Z3378⟩⟩,⟨⟨Z652,Z4687,(R Z7713 u104 104),Z652⟩,⟨Z1637,Z5438,Z1637,Z1637⟩,⟨(R Z2584 u58 58),Z6104,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3595,Z6887,Z3595,Z3595⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4826 u12 12) u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1823,(R Z5561 u93 93),Z1823,Z1823⟩,⟨Z2837,Z6360,Z2837,Z2837⟩,⟨Z3778,(R Z7032 u116 116),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3787,Z7055,(R u1 Z4 1)⟩,⟨(R u20 Z922 20),(R (R Z4832 u12 12) u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1828,(R (R Z5573 u93 93) u117 117),Z1828,Z1828⟩,⟨(R u120 Z2857 120),Z6380,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4020 u12 12) u76 76),(R Z7170 u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),Z4956,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2055 u48 48) u56 56),Z5686,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3107,(R Z6680 u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4408 u93 93) u117 117),Z7515,(R u1 Z389 1)⟩,⟨Z1388,Z5210,Z1388,Z1388⟩,⟨Z2334,(R Z5824 u117 117),Z2334,Z2334⟩,⟨Z3386,Z6800,Z3386,Z3386⟩⟩,⟨⟨Z663,Z4704,(R Z7735 u28 28),Z663⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5445 u107 107),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2607 u116 116),(R Z6132 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3611,Z6892,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3854,(R Z7075 u80 80),(R u65 Z23 65)⟩,⟨(R u20 Z980 20),(R (R (R Z4851 u12 12) u76 76) u102 102),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1859,(R Z5602 u102 102),Z1859,Z1859⟩,⟨(R u57 Z2942 57),(R Z6444 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z268,(R Z4067 u93 93),Z7262,Z268⟩,⟨(R u71 Z1172 71),Z4979,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2143,(R Z5716 u102 102),Z2143,Z2143⟩,⟨(R u126 Z3197 126),Z6731,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4454 u117 117),(R Z7568 u28 28),(R u26 Z446 26)⟩,⟨(R Z1470 u30 30),Z5252,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2384 126),(R Z5972 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3447,(R Z6819 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4742 u12 12) u76 76) u107 107),(R (R Z7764 u28 28) u116 116),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R Z5480 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2652,Z6188,Z2652,Z2652⟩,⟨Z3651,Z6924,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,Z7100,(R u1 Z39 1)⟩,⟨Z1047,(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),Z1047,Z1047⟩,⟨(R (R Z1921 u102 102) u117 117),Z5631,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u121 Z2959 121),(R Z6536 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4203,Z7320,(R u7 Z317 7)⟩,⟨Z1235,Z5000,Z1235,Z1235⟩,⟨Z2187,(R (R Z5748 u102 102) u117 117),Z2187,Z2187⟩,⟨Z3257,Z6751,Z3257,Z3257⟩⟩,⟨⟨Z519,(R Z4524 u102 102),Z7599,Z519⟩,⟨Z1566,(R Z5277 u107 107),Z1566,Z1566⟩,⟨(R Z2453 u107 107),Z6020,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3519,(R Z6844 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z4779 u12 12) u76 76),(R (R Z7825 u104 104) u116 116),(R (R Z783 u12 12) u48 48)⟩,⟨Z1758,(R (R Z5521 u93 93) u102 102),Z1758,Z1758⟩,⟨(R u20 Z2676 20),Z6252,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3694,Z6953,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z3994 u12 12) u76 76) u93 93),(R (R Z7135 u28 28) u116 116),(R u65 Z71 65)⟩,⟨Z1105,(R (R (R Z4900 u12 12) u76 76) u117 117),Z1105,Z1105⟩,⟨(R u7 Z1987 7),(R Z5662 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3031 57),Z6592,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z334,Z4352,(R (R Z7418 u80 80) u104 104),Z334⟩,⟨(R Z1363 u28 28),(R Z5021 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u112 Z2279 112),Z5782,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3339,Z6772,Z3339,Z3339⟩⟩,⟨⟨Z623,(R (R Z4607 u107 107) u117 117),(R Z7643 u28 28),Z623⟩,⟨(R Z1602 u93 93),(R Z5421 u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R Z2556 u117 117),Z6068,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3566,(R Z6867 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1797,(R (R Z5541 u93 93) u102 102),Z1797,Z1797⟩,⟨(R u62 Z2777 62),(R Z6316 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3738,(R (R Z6996 u28 28) u104 104),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3805,Z7059,(R u1 Z9 1)⟩,⟨Z958,(R (R Z4837 u12 12) u76 76),Z958,Z958⟩,⟨Z1832,(R (R Z5582 u93 93) u117 117),Z1832,Z1832⟩,⟨Z2868,(R Z6396 u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4031 u12 12) u76 76),Z7185,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R Z4962 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),Z5697,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6708,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4420 u93 93),(R Z7524 u28 28),(R u1 Z398 1)⟩,⟨Z1392,Z5216,Z1392,Z1392⟩,⟨Z2345,(R Z5833 u117 117),Z2345,Z2345⟩,⟨Z3413,Z6806,Z3413,Z3413⟩⟩,⟨⟨Z686,(R Z4716 u117 117),(R Z7741 u28 28),Z686⟩,⟨(R u1 Z1666 1),(R Z5454 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2612 u116 116),Z6144,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3616,(R Z6896 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3861,(R (R Z7080 u80 80) u116 116),(R u65 Z27 65)⟩,⟨(R u20 Z989 20),(R (R (R Z4857 u12 12) u76 76) u102 102),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5607 u102 102),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z2946 57),Z6460,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z284,Z4083,(R (R Z7285 u104 104) u116 116),Z284⟩,⟨Z1184,Z4983,Z1184,Z1184⟩,⟨(R Z2159 u58 58),(R (R (R Z5721 u102 102) u107 107) u117 117),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 Z3205 126),Z6735,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4464,Z7582,(R Z462 u12 12)⟩,⟨(R u126 Z1542 126),Z5257,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2401,Z5984,Z2401,Z2401⟩,⟨Z3456,Z6823,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4747 u12 12) u76 76) u117 117),(R Z7780 u116 116),(R u7 Z723 7)⟩,⟨Z1723,Z5494,Z1723,Z1723⟩,⟨Z2658,Z6200,Z2658,Z2658⟩,⟨Z3663,(R Z6932 u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,Z7106,(R u1 Z43 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4878 u12 12) u76 76),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1927,(R Z5643 u117 117),Z1927,Z1927⟩,⟨(R u121 Z2963 121),(R Z6547 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4230,Z7326,(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),(R Z5004 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,(R Z5755 u107 107),Z2198,Z2198⟩,⟨(R Z3261 u128 128),Z6756,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4547 u102 102),Z7612,(R (R Z543 u76 76) u107 107)⟩,⟨Z1577,Z5286,Z1577,Z1577⟩,⟨(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),Z6030,(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128)⟩,⟨Z3525,Z6849,Z3525,Z3525⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4799 u12 12) u76 76) u93 93),(R Z7840 u116 116),(R u1 Z817 1)⟩,⟨Z1762,(R Z5526 u93 93),Z1762,Z1762⟩,⟨(R u20 Z2686 20),Z6272,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3708,(R Z6961 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4002 u12 12) u76 76),Z7146,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1116,(R Z4926 u102 102),Z1116,Z1116⟩,⟨(R u7 Z1995 7),Z5667,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3045 121),(R Z6610 u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4371 u93 93),(R (R Z7477 u80 80) u116 116),(R u7 Z338 7)⟩,⟨Z1369,(R Z5027 u107 107),Z1369,Z1369⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z5792 u107 107) u117 117),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3353,(R Z6780 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z632,(R Z4635 u117 117),(R Z7683 u116 116),Z632⟩,⟨Z1606,(R (R Z5427 u93 93) u117 117),Z1606,Z1606⟩,⟨Z2564,Z6080,Z2564,Z2564⟩,⟨Z3572,(R Z6874 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R (R (R (R Z4817 u12 12) u76 76) u93 93) u107 107),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R Z1816 u107 107),(R (R Z5547 u93 93) u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2790 62),(R (R Z6332 u80 80) u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3753,(R Z7011 u104 104),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R Z7063 u104 104),(R u1 Z15 1)⟩,⟨(R Z967 u84 84),(R (R Z4841 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1836,Z5588,Z1836,Z1836⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6411 u28 28),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4036 u12 12) u76 76) u117 117),Z7204,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R Z4969 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),(R Z5703 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6716 u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4430,(R Z7541 u104 104),(R u65 Z422 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5227 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2354 62),(R Z5865 u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3425,Z6810,Z3425,Z3425⟩⟩,⟨⟨(R Z702 u80 80),Z4732,(R Z7748 u28 28),(R Z702 u80 80)⟩,⟨(R u1 Z1677 1),(R Z5463 u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2620,Z6160,Z2620,Z2620⟩,⟨Z3633,Z6900,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,Z7088,(R u65 Z31 65)⟩,⟨Z1023,(R (R Z4862 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1876,(R Z5613 u117 117),Z1876,Z1876⟩,⟨(R u121 Z2950 121),Z6484,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z295 u102 102),Z4099,(R (R Z7297 u28 28) u80 80),(R Z295 u102 102)⟩,⟨Z1210,Z4990,Z1210,Z1210⟩,⟨Z2166,(R Z5727 u102 102),Z2166,Z2166⟩,⟨(R u126 Z3209 126),Z6739,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4484,(R Z7590 u28 28),(R Z488 u76 76)⟩,⟨Z1554,(R Z5263 u102 102),Z1554,Z1554⟩,⟨Z2427,(R Z5992 u28 28),Z2427,Z2427⟩,⟨Z3471,Z6832,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4770 u12 12) u76 76) u93 93),Z7799,(R u71 Z746 71)⟩,⟨Z1734,(R Z5505 u117 117),Z1734,Z1734⟩,⟨(R Z2663 u116 116),Z6224,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3672,(R Z6937 u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3966,Z7122,(R u65 Z63 65)⟩,⟨Z1079,(R (R Z4889 u12 12) u76 76),Z1079,Z1079⟩,⟨Z1934,Z5652,Z1934,Z1934⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6556 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4240 u117 117),(R Z7353 u28 28),(R u71 Z326 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5010 u102 102),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2210,(R Z5760 u107 107),Z2210,Z2210⟩,⟨Z3319,Z6760,Z3319,Z3319⟩⟩,⟨⟨Z602,Z4560,(R Z7621 u116 116),Z602⟩,⟨Z1585,(R Z5299 u117 117),Z1585,Z1585⟩,⟨(R u57 Z2509 57),(R Z6042 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3531,Z6857,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4803 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1770,(R Z5531 u93 93),Z1770,Z1770⟩,⟨Z2732,Z6292,Z2732,Z2732⟩,⟨Z3715,Z6971,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4008 u12 12) u76 76) u102 102),(R Z7156 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1123,Z4931,Z1123,Z1123⟩,⟨(R u71 Z2018 71),(R Z5672 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3057 121),(R Z6636 u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4384 u93 93),Z7494,(R u7 Z342 7)⟩,⟨Z1375,(R Z5032 u117 117),Z1375,Z1375⟩,⟨Z2310,(R (R Z5803 u107 107) u117 117),Z2310,Z2310⟩,⟨Z3373,(R Z6787 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R Z649 u93 93),Z4647,Z7705,(R Z649 u93 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5433,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2579,Z6092,Z2579,Z2579⟩,⟨Z3591,Z6884,Z3591,Z3591⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1820,(R (R Z5557 u93 93) u107 107),Z1820,Z1820⟩,⟨(R u126 Z2816 126),(R Z6348 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3763,(R Z7025 u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R Z7070 u80 80),(R u65 Z19 65)⟩,⟨(R u20 Z973 20),(R (R Z4847 u12 12) u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1842,(R Z5594 u117 117),Z1842,Z1842⟩,⟨(R u57 Z2938 57),Z6428,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z247,(R (R Z4046 u12 12) u76 76),(R Z7225 u116 116),Z247⟩,⟨(R u71 Z1165 71),(R Z4974 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),(R Z5711 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3181 62),Z6722,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4447,(R (R Z7559 u104 104) u116 116),(R u65 Z430 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5241,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2367 62),Z5959,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3441,Z6814,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4738 u12 12) u76 76),(R (R Z7754 u28 28) u104 104),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z5472,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,Z6172,Z2634,Z2634⟩,⟨Z3642,Z6919,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,Z3875,(R Z7093 u116 116),Z35⟩,⟨Z1038,(R (R Z4867 u12 12) u76 76),Z1038,Z1038⟩,⟨Z1893,Z5626,Z1893,Z1893⟩,⟨(R u121 Z2955 121),Z6508,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4116,(R Z7301 u80 80),(R u7 Z305 7)⟩,⟨(R u120 Z1223 120),Z4994,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2180,(R (R Z5739 u102 102) u117 117),Z2180,Z2180⟩,⟨(R Z3232 u64 64),(R Z6743 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4508,(R Z7594 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨Z1558,Z5269,Z1558,Z1558⟩,⟨(R u112 Z2435 112),Z6002,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3503,(R Z6840 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4774 u12 12) u76 76),(R Z7813 u116 116),(R Z754 u80 80)⟩,⟨Z1746,(R Z5513 u93 93),Z1746,Z1746⟩,⟨Z2669,(R Z6236 u80 80),Z2669,Z2669⟩,⟨Z3689,(R (R Z6941 u80 80) u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3983 u12 12) u76 76),(R Z7131 u28 28),(R u65 Z67 65)⟩,⟨(R Z1098 u30 30),(R (R (R Z4894 u12 12) u76 76) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1977,(R Z5657 u102 102),Z1977,Z1977⟩,⟨(R u57 Z3021 57),Z6572,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4322,(R Z7378 u104 104),(R u71 Z330 71)⟩,⟨Z1341,Z5015,Z1341,Z1341⟩,⟨Z2245,Z5767,Z2245,Z2245⟩,⟨Z3327,Z6765,Z3327,Z3327⟩⟩,⟨⟨Z615,Z4584,(R Z7633 u28 28),Z615⟩,⟨Z1597,(R Z5309 u117 117),Z1597,Z1597⟩,⟨(R u121 Z2541 121),Z6056,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3550,(R Z6861 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4808 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,(R (R Z5536 u93 93) u102 102),Z1788,Z1788⟩,⟨Z2741,(R Z6304 u80 80),Z2741,Z2741⟩,⟨Z3725,Z6986,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4014 u12 12) u76 76) u107 107),Z7162,(R Z163 u12 12)⟩,⟨Z1127,(R Z4952 u93 93),Z1127,Z1127⟩,⟨(R u71 Z2023 71),Z5681,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6656 u104 104),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4400 u93 93),(R Z7502 u28 28),(R u71 Z363 71)⟩,⟨Z1381,(R Z5047 u117 117),Z1381,Z1381⟩,⟨Z2320,(R Z5810 u107 107),Z2320,Z2320⟩,⟨Z3380,(R Z6796 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z653,Z4688,(R Z7716 u116 116),Z653⟩,⟨Z1643,(R Z5439 u117 117),Z1643,Z1643⟩,⟨(R Z2585 u58 58),Z6108,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3596,Z6888,Z3596,Z3596⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z4827 u12 12) u76 76) u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1824,(R (R Z5562 u93 93) u117 117),Z1824,Z1824⟩,⟨Z2839,(R Z6362 u28 28),Z2839,Z2839⟩,⟨Z3780,Z7037,Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,Z7056,(R u1 Z5 1)⟩,⟨(R u20 Z926 20),(R (R Z4833 u12 12) u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1829,(R Z5576 u93 93),Z1829,Z1829⟩,⟨(R u120 Z2858 120),(R Z6384 u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4027 u12 12) u76 76),(R Z7173 u80 80),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R Z4957 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2056 u48 48) u56 56),Z5693,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z6684 u104 104) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4415 u93 93),Z7516,(R u1 Z392 1)⟩,⟨Z1389,(R Z5211 u102 102),Z1389,Z1389⟩,⟨Z2336,Z5826,Z2336,Z2336⟩,⟨Z3388,(R Z6801 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z667,Z4708,(R (R Z7736 u28 28) u104 104),Z667⟩,⟨(R (R Z1658 u80 80) u128 128),Z5448,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2608 u116 116),Z6136,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3613,Z6893,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3858,(R Z7076 u80 80),(R u65 Z24 65)⟩,⟨(R u20 Z982 20),(R (R (R Z4853 u12 12) u76 76) u102 102),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5603 u102 102),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u57 Z2943 57),Z6448,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z269,Z4071,Z7265,Z269⟩,⟨(R u71 Z1174 71),(R Z4980 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2149,(R (R Z5717 u102 102) u107 107),Z2149,Z2149⟩,⟨(R u126 Z3198 126),Z6732,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4455 u117 117),Z7569,(R u26 Z450 26)⟩,⟨(R Z1471 u30 30),Z5253,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z5974,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3449,Z6820,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4743 u12 12) u76 76),(R (R Z7766 u28 28) u116 116),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z5482,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,Z6192,Z2655,Z2655⟩,⟨Z3656,Z6925,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,Z7101,(R u1 Z40 1)⟩,⟨Z1049,(R (R (R Z4874 u12 12) u76 76) u107 107),Z1049,Z1049⟩,⟨(R (R Z1922 u102 102) u117 117),Z5638,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u121 Z2960 121),(R Z6538 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4211 u102 102),(R Z7322 u28 28),(R u71 Z318 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5001,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2188,(R (R Z5749 u102 102) u117 117),Z2188,Z2188⟩,⟨(R Z3258 u128 128),Z6752,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z531,(R Z4531 u102 102),Z7605,Z531⟩,⟨Z1568,(R Z5279 u107 107),Z1568,Z1568⟩,⟨(R u112 Z2481 112),(R Z6022 u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3521,(R (R Z6846 u28 28) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R (R (R Z4780 u12 12) u76 76) u117 117),(R Z7828 u116 116),(R (R Z784 u12 12) u48 48)⟩,⟨(R Z1759 u102 102),(R Z5522 u93 93),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2680,(R Z6256 u28 28),Z2680,Z2680⟩,⟨Z3696,(R Z6957 u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z3995 u12 12) u76 76) u93 93),Z7138,Z87⟩,⟨Z1108,(R (R Z4903 u12 12) u76 76),Z1108,Z1108⟩,⟨(R u7 Z1990 7),(R Z5663 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),(R Z6596 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4356 u117 117),(R (R Z7444 u28 28) u80 80),(R u7 Z335 7)⟩,⟨(R Z1364 u28 28),(R Z5023 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u112 Z2280 112),(R Z5785 u117 117),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3341,Z6773,Z3341,Z3341⟩⟩,⟨⟨Z625,(R Z4615 u107 107),(R (R Z7650 u28 28) u116 116),Z625⟩,⟨(R Z1603 u93 93),(R Z5423 u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2560,Z6070,Z2560,Z2560⟩,⟨Z3568,Z6868,Z3568,Z3568⟩⟩,⟨⟨(R u26 Z873 26),(R (R (R Z4814 u12 12) u76 76) u93 93),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1813 u107 107),(R Z5543 u93 93),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 Z2780 62),(R Z6318 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3739,(R Z6998 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3806,Z7060,(R u1 Z12 1)⟩,⟨Z961,(R (R (R Z4838 u12 12) u76 76) u102 102),Z961,Z961⟩,⟨Z1833,(R (R Z5583 u93 93) u117 117),Z1833,Z1833⟩,⟨(R Z2877 u117 117),Z6404,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4032 u12 12) u76 76),(R Z7186 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),Z4965,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),(R Z5698 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3124,Z6713,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z415 65),Z4422,(R (R Z7529 u28 28) u116 116),(R u65 Z415 65)⟩,⟨Z1393,Z5221,Z1393,Z1393⟩,⟨Z2346,(R Z5834 u117 117),Z2346,Z2346⟩,⟨Z3415,Z6807,Z3415,Z3415⟩⟩,⟨⟨(R Z699 u80 80),(R Z4719 u117 117),(R Z7742 u28 28),(R Z699 u80 80)⟩,⟨(R u1 Z1668 1),(R Z5458 u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2613,Z6148,Z2613,Z2613⟩,⟨Z3619,Z6897,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,Z7082,(R u65 Z28 65)⟩,⟨(R (R u20 Z991 20) u28 28),(R (R (R Z4858 u12 12) u76 76) u102 102),(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨Z1871,(R Z5608 u107 107),Z1871,Z1871⟩,⟨(R u57 Z2947 57),Z6468,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z287,Z4084,(R Z7293 u80 80),Z287⟩,⟨(R u20 Z1187 20),Z4986,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2161 u58 58),(R (R Z5723 u102 102) u107 107),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 Z3206 126),Z6736,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z473,Z4466,(R Z7586 u116 116),Z473⟩,⟨(R u126 Z1546 126),(R Z5258 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2413,Z5988,Z2413,Z2413⟩,⟨Z3458,Z6826,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4749 u12 12) u76 76),(R Z7792 u116 116),(R u7 Z725 7)⟩,⟨Z1724,(R Z5495 u117 117),Z1724,Z1724⟩,⟨(R Z2660 u116 116),Z6208,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3665,(R Z6933 u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,Z7111,(R u1 Z44 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z4879 u12 12) u76 76) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1928,Z5646,Z1928,Z1928⟩,⟨(R u121 Z2964 121),(R Z6548 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4231,(R Z7327 u104 104),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),(R Z5006 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2202,(R Z5756 u107 107),Z2202,Z2202⟩,⟨Z3263,Z6757,Z3263,Z3263⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4548 u102 102),(R Z7613 u104 104),(R (R Z544 u76 76) u107 107)⟩,⟨Z1578,Z5287,Z1578,Z1578⟩,⟨(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),Z6032,(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128)⟩,⟨Z3527,Z6850,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4800 u12 12) u76 76),(R Z7842 u116 116),(R u1 Z823 1)⟩,⟨(R Z1763 u102 102),(R Z5527 u93 93),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2723,(R Z6276 u104 104),Z2723,Z2723⟩,⟨Z3710,Z6962,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4004 u12 12) u76 76),(R Z7147 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1118,Z4927,Z1118,Z1118⟩,⟨(R u7 Z1996 7),(R Z5668 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3046 121),Z6614,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4376 u93 93),Z7489,(R u7 Z339 7)⟩,⟨Z1370,(R Z5028 u107 107),Z1370,Z1370⟩,⟨Z2295,(R Z5794 u107 107),Z2295,Z2295⟩,⟨Z3355,(R Z6782 u80 80),Z3355,Z3355⟩⟩,⟨⟨Z638,(R Z4636 u117 117),(R Z7688 u28 28),Z638⟩,⟨Z1614,(R Z5429 u93 93),Z1614,Z1614⟩,⟨Z2566,(R Z6082 u104 104),Z2566,Z2566⟩,⟨Z3574,(R (R Z6876 u104 104) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u26 Z882 26),(R (R (R Z4818 u12 12) u76 76) u93 93),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1817 u107 107),(R Z5550 u93 93),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2792 62),(R Z6340 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3754,(R Z7014 u116 116),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,(R Z7066 u116 116),(R u1 Z16 1)⟩,⟨(R Z968 u84 84),(R (R Z4843 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1837,(R Z5589 u107 107),Z1837,Z1837⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6412 u28 28),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4041 u12 12) u76 76),(R Z7213 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z4970 u93 93) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),(R Z5704 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6718,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4431,(R Z7544 u116 116),(R u65 Z424 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5229 u93 93),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u62 Z2356 62),Z5868,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3427,Z6811,Z3427,Z3427⟩⟩,⟨⟨Z703,(R (R Z4734 u12 12) u76 76),(R (R Z7749 u28 28) u104 104),Z703⟩,⟨(R u1 Z1678 1),Z5467,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2623,(R Z6162 u116 116),Z2623,Z2623⟩,⟨Z3635,Z6901,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,Z7089,(R u65 Z32 65)⟩,⟨Z1025,(R (R Z4863 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1879,Z5616,Z1879,Z1879⟩,⟨(R u121 Z2951 121),(R Z6488 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z296 u102 102),Z4100,(R Z7298 u80 80),(R Z296 u102 102)⟩,⟨(R u120 Z1212 120),(R Z4991 u102 102),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2171,(R (R Z5728 u102 102) u117 117),Z2171,Z2171⟩,⟨(R (R u126 Z3210 126) u128 128),Z6740,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4494,(R Z7591 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨Z1555,(R (R Z5264 u102 102) u117 117),Z1555,Z1555⟩,⟨(R u112 Z2429 112),Z5996,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3472,Z6833,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4771 u12 12) u76 76),(R Z7801 u116 116),(R u71 Z748 71)⟩,⟨Z1735,Z5508,Z1735,Z1735⟩,⟨(R Z2664 u116 116),(R Z6226 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3674,(R Z6938 u80 80),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3974 u12 12) u76 76),(R Z7128 u28 28),(R u65 Z64 65)⟩,⟨Z1082,(R (R (R Z4890 u12 12) u76 76) u117 117),Z1082,Z1082⟩,⟨Z1937,(R Z5653 u102 102),Z1937,Z1937⟩,⟨Z3018,(R Z6560 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z327 71),Z4247,(R Z7355 u28 28),(R u71 Z327 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5011 u102 102),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2212,Z5762,Z2212,Z2212⟩,⟨Z3321,Z6761,Z3321,Z3321⟩⟩,⟨⟨Z605,Z4567,Z7622,Z605⟩,⟨Z1586,Z5302,Z1586,Z1586⟩,⟨(R u57 Z2512 57),(R Z6044 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3533,(R Z6858 u104 104),Z3533,Z3533⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4804 u12 12) u76 76) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1771,(R (R Z5532 u93 93) u102 102),Z1771,Z1771⟩,⟨Z2735,(R Z6294 u80 80),Z2735,Z2735⟩,⟨Z3716,(R Z6972 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4010 u12 12) u76 76),(R Z7158 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1124,Z4932,Z1124,Z1124⟩,⟨(R u71 Z2019 71),(R Z5674 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),Z6644,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4391 u93 93),Z7495,(R u7 Z343 7)⟩,⟨Z1376,Z5034,Z1376,Z1376⟩,⟨Z2316,(R Z5806 u107 107),Z2316,Z2316⟩,⟨Z3375,Z6793,Z3375,Z3375⟩⟩,⟨⟨(R Z650 u93 93),Z4676,(R Z7707 u104 104),(R Z650 u93 93)⟩,⟨Z1633,Z5435,Z1633,Z1633⟩,⟨(R Z2581 u58 58),Z6098,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3593,Z6885,Z3593,Z3593⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4824 u12 12) u76 76) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1821,(R (R Z5558 u93 93) u107 107),Z1821,Z1821⟩,⟨Z2825,Z6352,Z2825,Z2825⟩,⟨Z3775,Z7026,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R (R Z7072 u28 28) u80 80),(R u65 Z20 65)⟩,⟨(R u20 Z974 20),(R (R Z4848 u12 12) u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1846,Z5597,Z1846,Z1846⟩,⟨(R u57 Z2939 57),(R Z6432 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z264,(R (R Z4047 u12 12) u76 76),(R Z7250 u28 28),Z264⟩,⟨(R u71 Z1167 71),(R (R Z4975 u93 93) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2131 u107 107),(R Z5712 u102 102),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 Z3182 62),Z6724,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4448,(R Z7562 u116 116),(R u65 Z431 65)⟩,⟨Z1461,(R Z5247 u102 102),Z1461,Z1461⟩,⟨(R u62 Z2368 62),Z5960,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3443,Z6815,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4739 u12 12) u76 76),(R (R Z7757 u28 28) u116 116),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R Z5473 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2635,(R Z6176 u80 80),Z2635,Z2635⟩,⟨Z3644,Z6920,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,Z7095,(R u1 Z36 1)⟩,⟨Z1041,(R (R (R Z4868 u12 12) u76 76) u107 107),Z1041,Z1041⟩,⟨Z1894,Z5627,Z1894,Z1894⟩,⟨(R u121 Z2956 121),Z6512,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4119,(R (R Z7302 u80 80) u104 104),(R u7 Z309 7)⟩,⟨(R u120 Z1224 120),Z4996,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2183,(R Z5742 u102 102),Z2183,Z2183⟩,⟨(R Z3233 u64 64),Z6745,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z493,Z4510,(R (R Z7595 u28 28) u116 116),Z493⟩,⟨Z1560,Z5271,Z1560,Z1560⟩,⟨(R u112 Z2437 112),Z6004,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3505,(R Z6841 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4775 u12 12) u76 76) u107 107),(R Z7821 u116 116),(R Z779 u12 12)⟩,⟨Z1752,(R Z5515 u93 93),Z1752,Z1752⟩,⟨(R u20 Z2670 20),Z6240,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3690,Z6948,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3984 u12 12) u76 76),(R (R Z7132 u28 28) u104 104),(R u65 Z68 65)⟩,⟨(R Z1101 u30 30),(R (R Z4896 u12 12) u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1981 7),(R Z5658 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),Z6576,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4328 u102 102),(R Z7393 u116 116),(R u71 Z331 71)⟩,⟨Z1353,Z5016,Z1353,Z1353⟩,⟨Z2250,(R Z5775 u117 117),Z2250,Z2250⟩,⟨Z3328,Z6766,Z3328,Z3328⟩⟩,⟨⟨Z618,Z4587,Z7634,Z618⟩,⟨Z1598,Z5312,Z1598,Z1598⟩,⟨(R u121 Z2542 121),(R Z6062 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3551,Z6863,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,(R (R Z5537 u93 93) u102 102),Z1790,Z1790⟩,⟨Z2744,(R Z6308 u80 80),Z2744,Z2744⟩,⟨Z3733,(R Z6992 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4015 u12 12) u76 76) u107 107),(R Z7164 u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1128,Z4953,Z1128,Z1128⟩,⟨(R Z2052 u48 48),Z5682,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6664,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4404 u93 93),Z7506,(R u71 Z366 71)⟩,⟨Z1384,Z5050,Z1384,Z1384⟩,⟨Z2321,(R (R Z5812 u107 107) u117 117),Z2321,Z2321⟩,⟨Z3382,Z6797,Z3382,Z3382⟩⟩,⟨⟨Z654,Z4691,(R (R Z7725 u104 104) u116 116),Z654⟩,⟨(R Z1654 u128 128),Z5441,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2586 u58 58),(R Z6112 u80 80),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3608,Z6889,Z3608,Z3608⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4828 u12 12) u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1825,(R Z5564 u93 93),Z1825,Z1825⟩,⟨(R Z2848 u56 56),(R Z6364 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3782,Z7039,Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3801,Z7057,(R u1 Z6 1)⟩,⟨Z930,(R (R (R Z4834 u12 12) u76 76) u117 117),Z930,Z930⟩,⟨Z1830,(R (R Z5577 u93 93) u117 117),Z1830,Z1830⟩,⟨(R u120 Z2859 120),Z6392,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4028 u12 12) u76 76),Z7175,(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),Z4960,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R Z5694 u117 117),Z2083,Z2083⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6694 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4416 u93 93),(R Z7520 u116 116),(R u1 Z395 1)⟩,⟨Z1390,Z5212,Z1390,Z1390⟩,⟨Z2342,Z5827,Z2342,Z2342⟩,⟨Z3390,Z6803,Z3390,Z3390⟩⟩,⟨⟨(R Z677 u30 30),(R Z4713 u117 117),(R (R Z7739 u28 28) u116 116),(R Z677 u30 30)⟩,⟨Z1659,(R Z5450 u117 117),Z1659,Z1659⟩,⟨(R Z2610 u116 116),Z6138,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3614,Z6894,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3859,(R (R Z7077 u80 80) u104 104),(R u65 Z25 65)⟩,⟨(R u20 Z983 20),(R (R (R Z4854 u12 12) u76 76) u102 102),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5604 u102 102) u117 117),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 Z2944 57),Z6452,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z270,Z4076,(R Z7276 u116 116),Z270⟩,⟨(R u71 Z1175 71),Z4981,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2151,(R (R Z5719 u102 102) u107 107),Z2151,Z2151⟩,⟨(R u126 Z3199 126),(R Z6733 u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u26 Z459 26),Z4462,(R Z7578 u28 28),(R u26 Z459 26)⟩,⟨(R Z1472 u30 30),(R Z5254 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z5976,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3451,Z6821,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4745 u12 12) u76 76),(R (R Z7768 u28 28) u116 116),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z5486,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,(R Z6194 u28 28),Z2656,Z2656⟩,⟨Z3658,Z6926,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R Z7102 u104 104),(R u1 Z41 1)⟩,⟨(R Z1072 u117 117),(R (R (R Z4875 u12 12) u76 76) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1923 u117 117),(R Z5639 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2961 121),(R Z6542 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4212 u102 102),Z7323,(R u71 Z319 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5002 u102 102),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2194,(R Z5752 u102 102),Z2194,Z2194⟩,⟨(R Z3259 u128 128),(R Z6754 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4539 u102 102) u117 117),(R Z7607 u104 104),(R Z540 u76 76)⟩,⟨Z1569,(R (R Z5281 u107 107) u117 117),Z1569,Z1569⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),(R Z6024 u116 116),(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,⟨Z3522,(R Z6847 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z811,(R (R Z4782 u12 12) u76 76),(R Z7830 u116 116),Z811⟩,⟨(R Z1760 u102 102),(R (R Z5523 u93 93) u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u20 Z2681 20),Z6260,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3703,Z6959,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z3996 u12 12) u76 76) u93 93),Z7139,Z88⟩,⟨Z1113,Z4922,Z1113,Z1113⟩,⟨(R u7 Z1992 7),Z5664,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),Z6600,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4364,(R (R (R Z7451 u28 28) u80 80) u116 116),(R u7 Z336 7)⟩,⟨(R Z1365 u28 28),(R Z5024 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2282,(R Z5790 u107 107),Z2282,Z2282⟩,⟨Z3351,(R Z6774 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z626,(R Z4616 u107 107),(R Z7671 u116 116),Z626⟩,⟨Z1604,(R Z5425 u93 93),Z1604,Z1604⟩,⟨Z2561,Z6076,Z2561,Z2561⟩,⟨Z3569,Z6871,Z3569,Z3569⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R (R (R Z4815 u12 12) u76 76) u93 93) u102 102),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1814,(R Z5545 u93 93),Z1814,Z1814⟩,⟨(R u62 Z2781 62),(R Z6324 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3741,(R (R Z6999 u28 28) u116 116),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3808,Z7061,(R u1 Z13 1)⟩,⟨(R Z964 u84 84),(R (R Z4839 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1834,(R Z5586 u93 93),Z1834,Z1834⟩,⟨(R u120 Z2908 120),Z6408,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4033 u12 12) u76 76) u117 117),(R Z7189 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R Z4967 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2099 57),Z5700,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6714,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4423,Z7532,(R u65 Z418 65)⟩,⟨Z1427,(R Z5223 u93 93),Z1427,Z1427⟩,⟨Z2347,Z5856,Z2347,Z2347⟩,⟨Z3417,(R Z6808 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R Z700 u80 80),(R Z4720 u117 117),(R (R Z7743 u28 28) u104 104),(R Z700 u80 80)⟩,⟨(R u1 Z1672 1),(R Z5459 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2618,(R Z6150 u104 104),Z2618,Z2618⟩,⟨Z3620,Z6898,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,Z7084,(R u65 Z29 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R (R Z4859 u12 12) u76 76) u107 107),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1873,Z5611,Z1873,Z1873⟩,⟨(R (R u57 Z2948 57) u58 58),Z6472,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z290,Z4091,(R Z7294 u80 80),Z290⟩,⟨(R u20 Z1193 20),(R Z4987 u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2162 u58 58),(R (R Z5724 u102 102) u107 107),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 Z3207 126),Z6737,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z484,Z4467,(R Z7588 u28 28),Z484⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5260 u102 102),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2423 u48 48),(R Z5990 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3469,(R Z6829 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4750 u12 12) u76 76),Z7797,(R u71 Z742 71)⟩,⟨Z1726,Z5498,Z1726,Z1726⟩,⟨(R Z2661 u116 116),Z6212,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3666,(R Z6934 u80 80),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3895 u12 12) u76 76),Z7112,(R u1 Z45 1)⟩,⟨Z1076,(R (R Z4881 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1931,(R Z5648 u117 117),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6552 u28 28) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4232,Z7328,(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),(R Z5007 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,(R (R Z5757 u107 107) u117 117),Z2207,Z2207⟩,⟨Z3317,Z6758,Z3317,Z3317⟩⟩,⟨⟨(R Z545 u107 107),(R Z4555 u107 107),Z7614,(R Z545 u107 107)⟩,⟨Z1579,(R Z5288 u117 117),Z1579,Z1579⟩,⟨(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),Z6036,(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128)⟩,⟨Z3528,Z6855,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4801 u12 12) u76 76),(R (R Z7844 u104 104) u116 116),(R u65 Z840 65)⟩,⟨(R Z1764 u102 102),(R (R Z5528 u93 93) u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2726,Z6284,Z2726,Z2726⟩,⟨Z3712,Z6964,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4006 u12 12) u76 76) u102 102),(R Z7150 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1119,(R Z4928 u107 107),Z1119,Z1119⟩,⟨(R u7 Z1997 7),Z5670,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3048 121),(R Z6622 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4379 u93 93) u102 102),Z7490,(R u7 Z340 7)⟩,⟨Z1372,Z5030,Z1372,Z1372⟩,⟨Z2297,(R Z5795 u107 107),Z2297,Z2297⟩,⟨Z3359,(R Z6784 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z646 u93 93),Z4643,(R Z7693 u28 28),(R Z646 u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5430 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2572,(R Z6084 u104 104),Z2572,Z2572⟩,⟨Z3579,(R Z6879 u116 116),Z3579,Z3579⟩⟩,⟨⟨Z897,(R (R (R Z4820 u12 12) u76 76) u93 93),Z897,Z897⟩,⟨Z1818,(R (R Z5553 u93 93) u107 107),Z1818,Z1818⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z6342 u80 80) u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3756,(R Z7017 u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3825,(R Z7068 u80 80),(R u1 Z17 1)⟩,⟨Z969,(R (R Z4844 u12 12) u76 76),Z969,Z969⟩,⟨Z1838,Z5590,Z1838,Z1838⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z6416,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4042 u12 12) u76 76),(R Z7217 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),(R Z4971 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),(R (R Z5708 u102 102) u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6719,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4434 u107 107),(R Z7547 u104 104),(R u65 Z427 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5231 u93 93) u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2358 62),(R Z5871 u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3428,Z6812,Z3428,Z3428⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z4736 u12 12) u76 76),(R (R Z7752 u28 28) u116 116),(R Z704 u80 80)⟩,⟨(R u65 Z1689 65),Z5468,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2625,(R Z6164 u116 116),Z2625,Z2625⟩,⟨Z3637,(R Z6907 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R Z7090 u104 104),(R u65 Z33 65)⟩,⟨Z1028,(R (R (R Z4864 u12 12) u76 76) u117 117),Z1028,Z1028⟩,⟨Z1885,(R (R Z5621 u107 107) u117 117),Z1885,Z1885⟩,⟨(R u121 Z2953 121),Z6492,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z297 u102 102),Z4104,(R Z7299 u80 80),(R Z297 u102 102)⟩,⟨(R u120 Z1217 120),Z4992,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2173,(R Z5730 u102 102),Z2173,Z2173⟩,⟨Z3211,Z6741,Z3211,Z3211⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4499 u117 117),(R (R Z7592 u28 28) u104 104),(R (R Z490 u76 76) u90 90)⟩,⟨Z1556,(R Z5266 u102 102),Z1556,Z1556⟩,⟨(R u112 Z2430 112),Z5998,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3475,(R Z6837 u116 116),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4772 u12 12) u76 76),(R Z7808 u104 104),(R u71 Z749 71)⟩,⟨Z1740,(R Z5509 u93 93),Z1740,Z1740⟩,⟨Z2665,(R Z6228 u116 116),Z2665,Z2665⟩,⟨Z3675,(R Z6939 u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3975 u12 12) u76 76),(R Z7129 u28 28),(R u65 Z65 65)⟩,⟨Z1083,(R (R Z4892 u12 12) u76 76),Z1083,Z1083⟩,⟨Z1945,(R (R Z5654 u102 102) u107 107),Z1945,Z1945⟩,⟨(R u57 Z3019 57),(R (R Z6562 u28 28) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4248,(R (R Z7360 u28 28) u116 116),(R u71 Z328 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5012 u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2242,(R Z5764 u117 117),Z2242,Z2242⟩,⟨Z3323,(R Z6762 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z606,(R Z4575 u117 117),(R Z7623 u104 104),Z606⟩,⟨Z1588,(R Z5303 u117 117),Z1588,Z1588⟩,⟨(R u57 Z2518 57),Z6046,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3534,Z6859,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4805 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,(R (R (R Z5533 u93 93) u102 102) u107 107),Z1773,Z1773⟩,⟨Z2738,(R Z6296 u80 80),Z2738,Z2738⟩,⟨Z3719,Z6976,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4011 u12 12) u76 76),Z7160,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1125,(R Z4933 u117 117),Z1125,Z1125⟩,⟨(R u71 Z2021 71),(R (R Z5676 u107 107) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,(R Z6648 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z344 7),(R Z4397 u93 93),(R Z7499 u116 116),(R u7 Z344 7)⟩,⟨Z1378,Z5035,Z1378,Z1378⟩,⟨Z2318,(R (R Z5807 u107 107) u117 117),Z2318,Z2318⟩,⟨Z3376,Z6794,Z3376,Z3376⟩⟩,⟨⟨(R Z651 u93 93),(R Z4679 u117 117),(R Z7710 u116 116),(R Z651 u93 93)⟩,⟨Z1634,Z5437,Z1634,Z1634⟩,⟨(R Z2582 u58 58),Z6100,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3594,(R Z6886 u80 80),Z3594,Z3594⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z4825 u12 12) u76 76) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1822,(R Z5560 u93 93),Z1822,Z1822⟩,⟨Z2836,Z6356,Z2836,Z2836⟩,⟨Z3776,(R (R Z7029 u104 104) u116 116),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3839,(R Z7073 u80 80),(R u65 Z21 65)⟩,⟨(R u20 Z976 20),(R (R (R Z4849 u12 12) u76 76) u102 102),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1848,(R Z5598 u102 102),Z1848,Z1848⟩,⟨(R u57 Z2940 57),Z6440,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z266,(R (R Z4048 u12 12) u76 76),(R Z7253 u28 28),Z266⟩,⟨(R u71 Z1169 71),(R Z4977 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,(R (R Z5713 u102 102) u117 117),Z2136,Z2136⟩,⟨(R u62 Z3191 62),Z6725,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z436,Z4450,(R Z7564 u116 116),Z436⟩,⟨Z1464,Z5248,Z1464,Z1464⟩,⟨(R u126 (R u112 Z2377 112) 126),Z5964,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3445,(R Z6816 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4740 u12 12) u76 76) u102 102),(R (R Z7759 u28 28) u104 104),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R Z5475 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2637,Z6180,Z2637,Z2637⟩,⟨Z3645,(R Z6922 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3877,(R Z7097 u28 28),(R u1 Z37 1)⟩,⟨Z1044,(R (R (R Z4870 u12 12) u76 76) u107 107),Z1044,Z1044⟩,⟨Z1897,(R Z5628 u117 117),Z1897,Z1897⟩,⟨(R u121 Z2957 121),Z6524,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4196,Z7308,(R u7 Z315 7)⟩,⟨(R u120 Z1228 120),Z4997,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2185,(R (R Z5743 u102 102) u117 117),Z2185,Z2185⟩,⟨(R Z3234 u64 64),(R Z6746 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4516 u102 102),(R Z7596 u28 28),(R Z514 u12 12)⟩,⟨Z1563,Z5272,Z1563,Z1563⟩,⟨Z2441,Z6008,Z2441,Z2441⟩,⟨Z3509,(R Z6842 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R Z4776 u12 12) u76 76),Z7822,(R (R Z780 u12 12) u48 48)⟩,⟨Z1753,(R Z5516 u93 93),Z1753,Z1753⟩,⟨Z2674,Z6244,Z2674,Z2674⟩,⟨Z3691,(R Z6949 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3990 u12 12) u76 76),(R Z7133 u28 28),(R u65 Z69 65)⟩,⟨(R Z1102 u30 30),(R (R Z4897 u12 12) u76 76),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1984 7),(R (R Z5659 u102 102) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),Z6580,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4340,(R (R Z7413 u28 28) u80 80),(R u71 Z332 71)⟩,⟨Z1358,(R Z5017 u117 117),Z1358,Z1358⟩,⟨Z2256,Z5778,Z2256,Z2256⟩,⟨Z3333,Z6767,Z3333,Z3333⟩⟩,⟨⟨Z620,(R Z4590 u107 107),Z7636,Z620⟩,⟨(R Z1600 u93 93),(R Z5419 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2547 121),(R Z6063 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3563,(R Z6864 u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4811 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,(R (R (R Z5538 u93 93) u102 102) u117 117),Z1791,Z1791⟩,⟨Z2745,(R (R Z6310 u28 28) u80 80),Z2745,Z2745⟩,⟨Z3735,(R Z6993 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4016 u12 12) u76 76) u107 107),(R (R Z7165 u104 104) u116 116),(R Z189 u76 76)⟩,⟨Z1129,Z4954,Z1129,Z1129⟩,⟨(R Z2053 u56 56),(R Z5683 u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6668 u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4406 u93 93) u117 117),(R Z7512 u28 28),(R (R Z386 u80 80) u104 104)⟩,⟨Z1386,(R Z5053 u117 117),Z1386,Z1386⟩,⟨Z2325,(R (R Z5813 u107 107) u117 117),Z2325,Z2325⟩,⟨Z3384,Z6798,Z3384,Z3384⟩⟩,⟨⟨Z656,Z4692,(R Z7733 u28 28),Z656⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5443 u102 102),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2596,Z6120,Z2596,Z2596⟩,⟨Z3609,Z6890,Z3609,Z3609⟩⟩,⟨⟨Z917,(R (R (R Z4829 u12 12) u76 76) u107 107),Z917,Z917⟩,⟨Z1826,(R Z5565 u93 93),Z1826,Z1826⟩,⟨(R Z2850 u56 56),Z6368,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3783,(R Z7051 u116 116),Z3783,Z3783⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34106 ok34106)
