import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s37822 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359091) (lf 57349) (lf 57349)) (node (lf 7046832167) (lf 116560447045686) (lf 7046832167) (lf 7046832167)) (node (lf 14832672909) (lf 137998776270870) (lf 14832672909) (lf 14832672909)) (node (lf 13503584176538449985582) (lf 792716007721795606) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 900799099506311300) (lf 900819990092513334) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1450033) (lf 17046683734) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 138001058709546) (lf 1777753) (lf 1777753)) (node (lf 2023607) (lf 8560009908611962896406) (lf 2023607) (lf 2023607))) (node (node (lf 14161191059) (lf 119855827861590) (lf 14161191059) (lf 14161191059)) (node (lf 11732417495893667069982) (lf 1026937269984608340) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690034775) (lf 138004682096720) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260687) (lf 1044925280483409956) (lf 3260687) (lf 3260687))) (node (node (lf 10671579287) (lf 1144024264971190296) (lf 10671579287) (lf 10671579287)) (node (lf 14295801989) (lf 134699301863432) (lf 14295801989) (lf 14295801989)) (node (lf 1099005867796758692) (lf 747672310303211528) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3195205))) (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (node (lf 1053937981860438154) (lf 8043735279319965663286) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7449862223) (lf 1130522264061280282) (lf 7449862223) (lf 7449862223)) (node (lf 17114718415) (lf 792721505279934496) (lf 17114718415) (lf 17114718415))) (node (node (lf 9887652990688889487364) (lf 14228217940) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 417811) (lf 7822320312737077985344) (lf 417811) (lf 417811)) (node (lf 66526426865689) (lf 1130522265537675312) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007707) (lf 8560289131788860375062) (lf 1007707) (lf 1007707))) (node (node (lf 84022336846697872777953286) (lf 1144034161448697946) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1581121) (lf 1008926169741606998) (lf 1581121) (lf 1581121)) (node (lf 1144037465621479582) (lf 101165002981384) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3277083) (lf 1044926379995037734) (lf 3277083) (lf 3277083))) (node (node (lf 123708011454609) (lf 1053962166686400536) (lf 123708011454609) (lf 123708011454609)) (node (lf 40136939708425) (lf 1130493675819008012) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577519783) (lf 1071957875511640072) (lf 16577519783) (lf 16577519783)) (lf 3178833))) (node (node (node (lf 4630585349) (lf 1138712) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 8412724203990356328502) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 1130525562998865952) (lf 6107619411) (lf 6107619411)) (node (lf 13651140118577370775602) (lf 101166211039270) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1302667) (lf 16644104312) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578662) (lf 9371927879724791709760) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 138004682702958) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529086) (lf 8560036935707285307424) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10330573015638421454856) (lf 900819985864507416) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1597507) (lf 9371954915616207143002) (lf 1597507) (lf 1597507)) (node (lf 123709958095064) (lf 7010438362724686807048) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522857) (lf 1044942878038360132) (lf 3522857) (lf 3522857))) (node (node (lf 15235063971) (lf 8633895976193365557292) (lf 15235063971) (lf 15235063971)) (node (lf 99135754527527676485861384) (lf 137998776827926) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2040041) (lf 8560199052099731406856) (lf 2040041) (lf 2040041)) (lf 3277145))) (node (node (node (lf 188423) (lf 136348502523928) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 125357748158536) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237829) (lf 1130525563267301412) (lf 121510599237829) (lf 121510599237829)) (node (lf 9224480056518695862450) (lf 108861583917126) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473609) (lf 981894679258415176) (lf 3288473609) (lf 3288473609)) (node (lf 9076626847213796245654) (lf 1144024264971305032) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224362949183415074970) (lf 138001997496390) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3350935) (lf 6494019616045590200356) (lf 3350935) (lf 3350935))) (node (node (lf 156136825421836) (lf 16643981336) (lf 156136825421836) (lf 156136825421836)) (node (lf 55530236715075) (lf 1103469878763061256) (lf 55530236715075) (lf 55530236715075)) (node (lf 15772442787) (lf 6493974564656153624584) (lf 15772442787) (lf 15772442787)) (node (lf 3473717) (lf 8560289157077627813956) (lf 3473717) (lf 3473717))) (node (node (lf 125355869642914) (lf 8043735273822407524396) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663051) (lf 134704671129688) (lf 1663051) (lf 1663051)) (node (lf 109412288176132714901618730) (lf 855765302456598540) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3424613)))) (node (node (node (node (lf 548869) (lf 3408249) (lf 548869) (lf 548869)) (node (lf 7046733833) (lf 125356540198966) (lf 7046733833) (lf 7046733833)) (node (lf 120959836651660) (lf 1130534358420930582) (lf 120959836651660) (lf 120959836651660)) (node (lf 17114718443) (lf 82473304850454) (lf 17114718443) (lf 17114718443))) (node (node (lf 109960827576452) (lf 1008906381149601846) (lf 109960827576452) (lf 109960827576452)) (node (lf 11215908654132681342992) (lf 136354072559706) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106603545) (lf 1130512369530224682) (lf 48934106603545) (lf 48934106603545)) (node (lf 206716307161176) (lf 8560027923010472411158) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013756563) (lf 123154631229526) (lf 12013756563) (lf 12013756563)) (node (lf 106115691372703) (lf 8265123246295321624660) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825498701855) (lf 5534653800828964536328) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211543) (lf 828759099599880230) (lf 3211543) (lf 3211543))) (node (node (lf 14966579351) (lf 1026937269984591896) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 1130525561388253192) (lf 1630279) (lf 1630279)) (node (lf 16577847529) (lf 7453250292487068925960) (lf 16577847529) (lf 16577847529)) (lf 3211591))) (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 9371900852629469298742) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 1130493677161185312) (lf 14966972615) (lf 14966972615)) (node (lf 1949872) (lf 87970862989344) (lf 1949872) (lf 1949872))) (node (node (lf 774698310208405636) (lf 14630469643) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 20669939748) (lf 8412616123096857378880) (lf 20669939748) (lf 20669939748)) (node (lf 66526426767385) (lf 134702926594110) (lf 66526426767385) (lf 66526426767385)) (node (lf 1007709) (lf 8191210137324945391642) (lf 1007709) (lf 1007709))) (node (node (lf 100615985488019) (lf 1117015862219309152) (lf 100615985488019) (lf 100615985488019)) (node (lf 175926222913568) (lf 1144034160575987798) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843297) (lf 909808497716707336) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 8560199070791429079082) (lf 3440925) (lf 3440925))) (node (node (lf 1008911880453079184) (lf 1117015860944044056) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57730333745223) (lf 138001058463756) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108013066850189478) (lf 7453367386077380771848) (lf 1108013066850189478) (lf 1108013066850189478)) (lf 3293521))) (node (node (node (lf 9463472261) (lf 109960491499544) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511117) (lf 116561118134336) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569923) (lf 1130496975964553252) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 1044926382948024358) (lf 2007251) (lf 2007251))) (node (node (lf 1433735) (lf 17046683659) (lf 1433735) (lf 1433735)) (node (lf 101717107957911) (lf 9371954901322555981888) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 138001460625470) (lf 52232909840411) (lf 52232909840411)) (node (lf 140203773386943) (lf 999900283084193824) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10404368998033136959498) (lf 1008906378532012056) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5570617411) (lf 8634103170363527299168) (lf 5570617411) (lf 5570617411)) (node (lf 123709823844512) (lf 7969669054559328321544) (lf 123709823844512) (lf 123709823844512)) (node (lf 3260715) (lf 118759604551760) (lf 3260715) (lf 3260715))) (node (node (lf 12013887651) (lf 116559775957036) (lf 12013887651) (lf 12013887651)) (node (lf 128107668906183) (lf 137999716352036) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241481) (lf 8191327221019652587528) (lf 15638241481) (lf 15638241481)) (lf 3440987))) (node (node (node (lf 1237127) (lf 11543085063) (lf 1237127) (lf 1237127)) (node (lf 7449468967) (lf 14227783764) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834406036) (lf 1130500274633703462) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 1071965572898340934) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 1053952271081603079) (lf 5436219409) (lf 5436219409)) (node (lf 12886417590) (lf 9371927884122838220872) (lf 12886417590) (lf 12886417590)) (node (lf 6241869909) (lf 1130531063107223622) (lf 6241869909) (lf 6241869909)) (node (lf 3178761) (lf 7305703376888051138596) (lf 3178761) (lf 3178761))) (node (node (lf 4228128799) (lf 981890277923356696) (lf 4228128799) (lf 4228128799)) (node (lf 11953940565910847266820) (lf 1130494775062216712) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 59930430971941) (lf 720650712538939400) (lf 59930430971941) (lf 59930430971941)) (node (lf 3408183) (lf 1044943972181082182) (lf 3408183) (lf 3408183))) (node (node (lf 125355869642884) (lf 9150539918246993887276) (lf 125355869642884) (lf 125355869642884)) (node (lf 12175328513094792527882) (lf 138004682408046) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1126030764498763978) (lf 81373256351756) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 3359083)))) (node (node (node (node (lf 548875) (lf 3506553) (lf 548875) (lf 548875)) (node (lf 58826892337187) (lf 864791189785149494) (lf 58826892337187) (lf 58826892337187)) (node (lf 5436465223) (lf 1130496975293464602) (lf 5436465223) (lf 5436465223)) (node (lf 1958095) (lf 765696608980779034) (lf 1958095) (lf 1958095))) (node (node (lf 352267) (lf 1144014369970962486) (lf 352267) (lf 352267)) (node (lf 106114751766673) (lf 136354475212896) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882121) (lf 1130525563669954602) (lf 66526426882121) (lf 66526426882121)) (node (lf 136904835801273) (lf 8560036930209727168534) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 116558232961156) (lf 139646433148939) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200551833775) (lf 8412724220483030745172) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862875) (lf 8190984947447971807240) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326231) (lf 909828290939273254) (lf 3326231) (lf 3326231))) (node (node (lf 6509830175) (lf 119852807929880) (lf 6509830175) (lf 6509830175)) (node (lf 12027664488512300269574) (lf 1130534357481406472) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577798311) (lf 855785093397463048) (lf 16577798311) (lf 16577798311)) (lf 3342663))) (node (node (node (lf 1597579) (lf 3539327) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 1053942375477067830) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502259728) (lf 134702523744288) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974947) (lf 747687708029403172) (lf 974947) (lf 974947))) (node (node (lf 647199) (lf 15033524320) (lf 647199) (lf 647199)) (node (lf 1499191) (lf 954868679890862144) (lf 1499191) (lf 1499191)) (node (lf 136903762026697) (lf 138001998348358) (lf 136903762026697) (lf 136903762026697)) (node (lf 2056381) (lf 1044919782925271066) (lf 2056381) (lf 2056381))) (node (node (lf 100066162565254) (lf 1144050653854679160) (lf 100066162565254) (lf 100066162565254)) (node (lf 106115691389089) (lf 1144037459110920278) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332287299617) (lf 1044916486538067976) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244321) (lf 1071957878195994672) (lf 3244321) (lf 3244321))) (node (node (lf 2617548835) (lf 1144039658134208536) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874309) (lf 1130512367516958732) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 8560172030501967134728) (lf 66527500738633) (lf 66527500738633)) (lf 3424597))) (node (node (node (lf 10000375941) (lf 9060401176) (lf 10000375941) (lf 10000375941)) (node (lf 846773498580123788) (lf 125357211287616) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12544200349672429731908) (lf 1130507971080994852) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2023635) (lf 107764488765508) (lf 2023635) (lf 2023635))) (node (node (lf 1695919) (lf 105562176667712) (lf 1695919) (lf 1695919)) (node (lf 135802102669479) (lf 8412670170690432434248) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584816600607743361050) (lf 1130512371275055172) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1148555359906676926) (lf 8560181050895361425440) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 119857371897994) (lf 12885426200) (lf 119857371897994) (lf 119857371897994)) (node (lf 14161584323) (lf 9371999957110039068772) (lf 14161584323) (lf 14161584323)) (node (lf 1876195) (lf 7010456377123196321800) (lf 1876195) (lf 1876195)) (node (lf 3391789) (lf 891820483728162884) (lf 3391789) (lf 3391789))) (node (node (lf 368677) (lf 136350985551916) (lf 368677) (lf 368677)) (node (lf 119310502109321) (lf 16443179156) (lf 119310502109321) (lf 119310502109321)) (node (lf 61030211084331) (lf 675621317361451020) (lf 61030211084331) (lf 61030211084331)) (lf 3375457))) (node (node (node (lf 1140924421) (lf 1008900880973791243) (lf 1140924421) (lf 1140924421)) (node (lf 12819243183) (lf 128657088397396) (lf 12819243183) (lf 12819243183)) (node (lf 52232775721031) (lf 1130512369261789222) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800663) (lf 999917874464931928) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805715081) (lf 116554004594699) (lf 10805715081) (lf 10805715081)) (node (lf 136352328261814) (lf 9371954905720602493000) (lf 136352328261814) (lf 136352328261814)) (node (lf 761941) (lf 1130525565817438282) (lf 761941) (lf 761941)) (node (lf 3326217) (lf 972878685588357156) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 1144019866924613656) (lf 6375596059) (lf 6375596059)) (node (lf 15369543875) (lf 134702523547656) (lf 15369543875) (lf 15369543875)) (node (lf 13134568226422340206628) (lf 7231862342004387381256) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3309887) (lf 1044946171204337738) (lf 3309887) (lf 3309887))) (node (node (lf 10846928735012479320070) (lf 1116987273641639980) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15772278987) (lf 1130494776001740822) (lf 15772278987) (lf 15772278987)) (node (lf 7315742821) (lf 1071938084570775564) (lf 7315742821) (lf 7315742821)) (lf 3342701)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736874783047434250) (lf 8265042165009354391606) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6375989323) (lf 1130511268944838682) (lf 6375989323) (lf 6375989323)) (node (lf 17114718443) (lf 1044919785878257690) (lf 17114718443) (lf 17114718443))) (node (node (lf 1400971) (lf 12886040640) (lf 1400971) (lf 1400971)) (node (lf 864788446912544912) (lf 139653278580836) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769429) (lf 1130507971886301232) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121530463204868280) (lf 8191210135125922136086) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1237015) (lf 1026940571136852058) (lf 1237015) (lf 1237015)) (node (lf 1144019871287656606) (lf 8634103163766457532500) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 140202699612367) (lf 738671711876317192) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522841) (lf 1044936279760633894) (lf 3522841) (lf 3522841))) (node (node (lf 6510092321) (lf 136347495612440) (lf 6510092321) (lf 6510092321)) (node (lf 1646665) (lf 1130485979237498892) (lf 1646665) (lf 1646665)) (node (lf 15235342503) (lf 101164197216264) (lf 15235342503) (lf 15235342503)) (lf 3244363))) (node (node (node (lf 7158066364012550996100) (lf 94560952975371) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786243596) (lf 8412697182392592056374) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1513262256791027728) (lf 1130512368859136032) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1007667) (lf 891802896105521188) (lf 1007667) (lf 1007667))) (node (node (lf 1187975) (lf 15704342535) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 1116998268757917760) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354476007636) (lf 134704671424600) (lf 136354476007636) (lf 136354476007636)) (node (lf 137455329837244) (lf 828753601639006240) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 48929945346057) (lf 900814488306286616) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115557105825) (lf 1144050653250650198) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025212121) (lf 6051207670890045292552) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260711) (lf 972881985465417790) (lf 3260711) (lf 3260711))) (node (node (lf 6644097059) (lf 7379517379178834346028) (lf 6644097059) (lf 6644097059)) (node (lf 57730333810761) (lf 1130525561656688652) (lf 57730333810761) (lf 57730333810761)) (node (lf 1621361843598295112) (lf 8191246156226359771144) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3359063))) (node (node (node (lf 13221666949) (lf 125351036649483) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 116561655005256) (lf 3288719403) (lf 3288719403)) (node (lf 1531274456747122756) (lf 1130514568150859812) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 2056371) (lf 891820488291565636) (lf 2056371) (lf 2056371))) (node (node (lf 2214731789) (lf 1144019867529101376) (lf 2214731789) (lf 2214731789)) (node (lf 135802505322647) (lf 981894675970048072) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245001371) (lf 1103509465208782916) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 6494001601647080685604) (lf 3195139) (lf 3195139))) (node (node (lf 156132798840844) (lf 14630469656) (lf 156132798840844) (lf 156132798840844)) (node (lf 15235342531) (lf 81372988268552) (lf 15235342531) (lf 15235342531)) (node (lf 1925347) (lf 8191047997842755108872) (lf 1925347) (lf 1925347)) (node (lf 3326257) (lf 8560199085085080240196) (lf 3326257) (lf 3326257))) (node (node (lf 6778298373) (lf 8265042159511796252716) (lf 6778298373) (lf 6778298373)) (node (lf 972888033719779464) (lf 138001998053446) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 58830516477995) (lf 747678911399510028) (lf 58830516477995) (lf 58830516477995)) (lf 3514795))) (node (node (node (lf 4899086345) (lf 12214919222) (lf 4899086345) (lf 4899086345)) (node (lf 16040452267) (lf 15033172054) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 1130531060959739942) (lf 52232641372183) (lf 52232641372183)) (node (lf 2040055) (lf 6125039690877872898070) (lf 2040055) (lf 2040055))) (node (node (lf 1812127763) (lf 1053958870366240852) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 9371999941716876279880) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 138003205521488) (lf 15101305045) (lf 15101305045)) (node (lf 3326221) (lf 891802891542118436) (lf 3326221) (lf 3326221))) (node (node (lf 10805829787) (lf 1008916274136809496) (lf 10805829787) (lf 10805829787)) (node (lf 13490495621) (lf 1130511267736879112) (lf 13490495621) (lf 13490495621)) (node (lf 1099005867797004484) (lf 8191093033839028895752) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3506497)) (node (node (lf 3288653861) (lf 9150611975841031946284) (lf 3288653861) (lf 3288653861)) (node (lf 129207314800843) (lf 1130507970141470742) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 891789697402585100) (lf 1957999) (lf 1957999)) (lf 3285391))))) (node (node (node (node (node (lf 90117) (lf 3391859) (lf 90117) (lf 90117)) (node (lf 7046750217) (lf 12214517814) (lf 7046750217) (lf 7046750217)) (node (lf 14765605060) (lf 1130522263792844822) (lf 14765605060) (lf 14765605060)) (node (lf 1648386740299874350) (lf 101165137297430) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 900799099506311300) (lf 954863185621057590) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719405) (lf 123159932829786) (lf 3288719405) (lf 3288719405)) (node (lf 53332287348821) (lf 1130507971483648042) (lf 53332287348821) (lf 53332287348821)) (node (lf 2039929) (lf 6125057705276382412822) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 119856096297046) (lf 10403111059) (lf 10403111059)) (node (lf 11732696719620923834398) (lf 1053958868151484500) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 69825498701915) (lf 1130531064717836382) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293455) (lf 8781623046772594769956) (lf 3293455) (lf 3293455))) (node (node (lf 12819095707) (lf 116554004594712) (lf 12819095707) (lf 12819095707)) (node (lf 15369543813) (lf 137997836746760) (lf 15369543813) (lf 15369543813)) (node (lf 16040927459) (lf 8191102041038283653128) (lf 16040927459) (lf 16040927459)) (lf 3227973))) (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (node (lf 1053936882281627786) (lf 8412670160794827784246) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893198023) (lf 1130525562596212762) (lf 13893198023) (lf 13893198023)) (node (lf 16040927409) (lf 101165808386080) (lf 16040927409) (lf 16040927409))) (node (node (lf 9731940485) (lf 1106006) (lf 9731940485) (lf 9731940485)) (node (lf 12282388643) (lf 900825484362317888) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769417) (lf 1130525564072607792) (lf 66526963769417) (lf 66526963769417)) (node (lf 2089211) (lf 6493992588950267789338) (lf 2089211) (lf 2089211))) (node (node (lf 84023517438318590189256710) (lf 1026943869671735392) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356162593) (lf 1026940568519524438) (lf 35738356162593) (lf 35738356162593)) (node (lf 9371954918371161129118) (lf 855765302188163080) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293467) (lf 8560289140584953397286) (lf 3293467) (lf 3293467))) (node (node (lf 105563922088080) (lf 1144034160575987736) (lf 105563922088080) (lf 105563922088080)) (node (lf 48933703852103) (lf 1130494775330652172) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108016365787955398) (lf 7453340364479616499720) (lf 1108016365787955398) (lf 1108016365787955398)) (lf 3211601))) (node (node (node (lf 2483134469) (lf 105562176487448) (lf 2483134469) (lf 2483134469)) (node (lf 103915460059277) (lf 9371954895824997842998) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698586323) (lf 1130531060557086752) (lf 14698586323) (lf 14698586323)) (node (lf 2023669) (lf 891803995617148966) (lf 2023669) (lf 2023669))) (node (node (lf 1433739) (lf 16643981323) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578646) (lf 8412724209487914467392) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52233044189211) (lf 1130511271360757822) (lf 52233044189211) (lf 52233044189211)) (node (lf 14093884496544902398014) (lf 8560081971703559094304) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1261056276323049480) (lf 954863182198259736) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 4765294659) (lf 9371972930014716657754) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714764448) (lf 7231799291609604079624) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162411) (lf 108863999836230) (lf 3162411) (lf 3162411))) (node (node (lf 11476983971) (lf 9371765739143089799212) (lf 11476983971) (lf 11476983971)) (node (lf 119310502125765) (lf 137999045263386) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908937) (lf 972852292208951304) (lf 1908937) (lf 1908937)) (lf 3342681))) (node (node (node (lf 319495) (lf 139647037456408) (lf 319495) (lf 319495)) (node (lf 4228243499) (lf 128656283091016) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237781) (lf 1130531060825522212) (lf 121510599237781) (lf 121510599237781)) (node (lf 2040053) (lf 972886381096009798) (lf 2040053) (lf 2040053))) (node (node (lf 5435957257) (lf 1008916276754251848) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651826838) (lf 8265123239698251857992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 1103500669249847366) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3449251) (lf 7969759141945038684196) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 17046683672) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 1130491476527284232) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 828750301493461000) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 8560199086184591867974) (lf 3506485) (lf 3506485))) (node (node (lf 1026915284114751620) (lf 8265096202707324796972) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 138003608666206) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411962059) (lf 882786900220870668) (lf 131407411962059) (lf 131407411962059)) (lf 3457381)))) (node (node (node (node (lf 548871) (lf 3424633) (lf 548871) (lf 548871)) (node (lf 7046832137) (lf 128655075131446) (lf 7046832137) (lf 7046832137)) (node (lf 14765555852) (lf 1130491477735243802) (lf 14765555852) (lf 14765555852)) (node (lf 16040943823) (lf 972859992816943126) (lf 16040943823) (lf 16040943823))) (node (node (lf 1138699) (lf 1026920777309929483) (lf 1138699) (lf 1138699)) (node (lf 106114751783085) (lf 139652607492186) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287348809) (lf 1130514568553513002) (lf 53332287348809) (lf 53332287348809)) (node (lf 206716307046488) (lf 6494001593950499291158) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14161240211) (lf 136348502523990) (lf 14161240211) (lf 14161240211)) (node (lf 140200686117047) (lf 8412697198885266473044) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825364451415) (lf 5682227753418909384712) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227927) (lf 855785095410728998) (lf 3227927) (lf 3227927))) (node (node (lf 14966841503) (lf 1053958868151468056) (lf 14966841503) (lf 14966841503)) (node (lf 98530627489893313900199942) (lf 1103509461182251016) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040927431) (lf 8191120055436793167880) (lf 16040927431) (lf 16040927431)) (lf 3227975))) (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 981884780365398070) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 1130494776672829472) (lf 16040714439) (lf 16040714439)) (node (lf 15973810352) (lf 972865490375082016) (lf 15973810352) (lf 15973810352))) (node (node (lf 385041) (lf 14630871130) (lf 385041) (lf 385041)) (node (lf 2523186) (lf 8633977051981774651456) (lf 2523186) (lf 2523186)) (node (lf 103971162662587912732344344) (lf 138001461477438) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 893021) (lf 882790194729222170) (lf 893021) (lf 893021))) (node (node (lf 819742003734659206) (lf 1144037459715145824) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691421873) (lf 1026943867054456918) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332690018385) (lf 81372987916296) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490077) (lf 855785096081817648) (lf 3490077) (lf 3490077))) (node (node (lf 1008911880453079184) (lf 1144037459110920216) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 48933166964745) (lf 1130507969470382092) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365787725990) (lf 882780299124572168) (lf 1108016365787725990) (lf 1108016365787725990)) (lf 3342673))) (node (node (node (lf 10000343173) (lf 116557292929048) (lf 10000343173) (lf 10000343173)) (node (lf 103915460010125) (lf 12885606464) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569875) (lf 1130500274499485732) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 101166882127920) (lf 2007219) (lf 2007219))) (node (node (lf 1695879) (lf 17046790270) (lf 1695879) (lf 1695879)) (node (lf 105015777091751) (lf 9371972915721065496640) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357961290) (lf 1130525565012131902) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1148555360443678942) (lf 8191237162221244547104) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 120407194820755) (lf 1026920777309929496) (lf 120407194820755) (lf 120407194820755)) (node (lf 6644359235) (lf 9150612004428334268512) (lf 6644359235) (lf 6644359235)) (node (lf 1859683) (lf 8191029983444245594120) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 127555697705040) (lf 3309867) (lf 3309867))) (node (node (lf 15235113123) (lf 119858310889516) (lf 15235113123) (lf 15235113123)) (node (lf 119310502125705) (lf 137999850569766) (lf 119310502125705) (lf 119310502125705)) (node (lf 16712016073) (lf 8560262102494514708488) (lf 16712016073) (lf 16712016073)) (lf 3539291))) (node (node (node (lf 1368199) (lf 11543085067) (lf 1368199) (lf 1368199)) (node (lf 7449600047) (lf 119860995244116) (lf 7449600047) (lf 7449600047)) (node (lf 9002984002601856041108) (lf 134702523793446) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523817079) (lf 118757188632656) (lf 8523817079) (lf 8523817079))) (node (node (lf 9731940489) (lf 1117002667811340360) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261814) (lf 8412724213885960978504) (lf 136352328261814) (lf 136352328261814)) (node (lf 761947) (lf 1103512763877933126) (lf 761947) (lf 761947)) (node (lf 3211529) (lf 7453277329477995986980) (lf 3211529) (lf 3211529))) (node (node (lf 6375612447) (lf 1026926274868150296) (lf 6375612447) (lf 6375612447)) (node (lf 13490495683) (lf 1103475376321282056) (lf 13490495683) (lf 13490495683)) (node (lf 57731139018789) (lf 8191075019440519381000) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522871) (lf 8191327255104513048646) (lf 3522871) (lf 3522871))) (node (node (lf 1368103) (lf 9371900847131911159852) (lf 1368103) (lf 1368103)) (node (lf 12175328519692063694858) (lf 1130488178931875862) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1126030764498763946) (lf 972858892768444428) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 3391851)))) (node (node (node (node (lf 286739) (lf 3539321) (lf 286739) (lf 286739)) (node (lf 10994466657705893576714) (lf 8633941017687197483062) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6376005711) (lf 1130500273828397082) (lf 6376005711) (lf 6376005711)) (node (lf 1958063) (lf 891797398547382298) (lf 1958063) (lf 1958063))) (node (node (lf 614411) (lf 1144014369366392843) (lf 614411) (lf 614411)) (node (lf 12953460909) (lf 139653010145376) (lf 12953460909) (lf 12953460909)) (node (lf 48934106505241) (lf 1130531061228175402) (lf 48934106505241) (lf 48934106505241)) (node (lf 1121531563521933528) (lf 972878684648833046) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14228299922) (lf 139647305891926) (lf 14228299922) (lf 14228299922)) (node (lf 140200551833759) (lf 8634085149367948017748) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025195679) (lf 675621317093015560) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408153) (lf 101166210482214) (lf 3408153) (lf 3408153))) (node (node (lf 4362346521) (lf 123151745466392) (lf 4362346521) (lf 4362346521)) (node (lf 13490512067) (lf 134700107661324) (lf 13490512067) (lf 13490512067)) (node (lf 15637995687) (lf 882806691161735176) (lf 15637995687) (lf 15637995687)) (lf 3457353))) (node (node (node (lf 1335443) (lf 1138695) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 1116992771199778870) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513254010252492816) (lf 138001058627616) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 974931) (lf 792723704303190052) (lf 974931) (lf 974931))) (node (node (lf 647215) (lf 15301640199) (lf 647215) (lf 647215)) (node (lf 34638307680295) (lf 8265096213702441074752) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930377) (lf 138002266783818) (lf 136904298930377) (lf 136904298930377)) (node (lf 2007261) (lf 6125057710773940551712) (lf 2007261) (lf 2007261))) (node (node (lf 819742003734659206) (lf 1144050654123114616) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691323553) (lf 1117018059967332438) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738600517712) (lf 1071938084302340104) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277089) (lf 882802289357127728) (lf 3277089) (lf 3277089))) (node (node (lf 2885984291) (lf 1117021358502264856) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 1130514566540247052) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032805) (lf 7453376393276635529224) (lf 8121032805) (lf 8121032805)) (lf 3473749))) (node (node (node (lf 11074117765) (lf 123154362794008) (lf 11074117765) (lf 11074117765)) (node (lf 846771849111306380) (lf 128655746220096) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1531274456747122770) (lf 1130511269615927332) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 2023603) (lf 108864000393286) (lf 2023603) (lf 2023603))) (node (node (lf 7600842271574581133446) (lf 105558888153099) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642841255) (lf 8634031099575349706824) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825607806998102042) (lf 1130514570298343492) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9408965512754617893054) (lf 999887084515360800) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 119857170497674) (lf 13422362648) (lf 119857170497674) (lf 119857170497674)) (node (lf 15235326147) (lf 134704670924888) (lf 15235326147) (lf 15235326147)) (node (lf 15772459235) (lf 7231817306008113594376) (lf 15772459235) (lf 15772459235)) (node (lf 3440941) (lf 7969885260326791331908) (lf 3440941) (lf 3440941))) (node (node (lf 6778363941) (lf 7379562415175108132908) (lf 6778363941) (lf 6778363941)) (node (lf 128106595131529) (lf 16845832340) (lf 128106595131529) (lf 128106595131529)) (node (lf 59930564976683) (lf 693635715870965772) (lf 59930564976683) (lf 59930564976683)) (lf 3408225))) (node (node (node (lf 1677795333) (lf 1026915282100977708) (lf 1677795333) (lf 1677795333)) (node (lf 16040468655) (lf 136353669906516) (lf 16040468655) (lf 16040468655)) (node (lf 52232775720983) (lf 1130514568285077542) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800631) (lf 1044957169273602142) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456905) (lf 1008922873824018516) (lf 11879456905) (lf 11879456905)) (node (lf 16644571321) (lf 9150611991234194735176) (lf 16644571321) (lf 16644571321)) (node (lf 15101305051) (lf 1130531063375659082) (lf 15101305051) (lf 15101305051)) (node (lf 3178765) (lf 1044936279626416164) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 954873077803057176) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 138001058430984) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134550210374361710628) (lf 7305649318299359805448) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3350935) (lf 1044953867785797712) (lf 3350935) (lf 3350935))) (node (node (lf 12282290339) (lf 8412724198492798189612) (lf 12282290339) (lf 12282290339)) (node (lf 14698504387) (lf 1130496975025029142) (lf 14698504387) (lf 14698504387)) (node (lf 7315742765) (lf 6493992581253686394892) (lf 7315742765) (lf 7315742765)) (lf 3162479)))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 129204227498147) (lf 8412616117599299239990) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731147) (lf 1130512368456482842) (lf 7449731147) (lf 7449731147)) (node (lf 16040943823) (lf 738678309751390240) (lf 16040943823) (lf 16040943823))) (node (node (lf 1663115) (lf 13422878792) (lf 1663115) (lf 1663115)) (node (lf 1466419) (lf 136355146301546) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 1130512369932877872) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056315) (lf 7969885235038023893014) (lf 2056315) (lf 2056315))) (node (node (lf 47830836387863) (lf 1117012563684425818) (lf 47830836387863) (lf 47830836387863)) (node (lf 1144019871287591070) (lf 9150611997831264501844) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140202699612319) (lf 747678911131074568) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162395) (lf 1071957877524906022) (lf 3162395) (lf 3162395))) (node (node (lf 53330676293657) (lf 139646433148952) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120453701) (lf 1130488178260787212) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847495) (lf 972878683709308936) (lf 16577847495) (lf 16577847495)) (lf 3260747))) (node (node (node (lf 1089541) (lf 100064618266648) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 8634058111277509328950) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 1130514567882424352) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 90169886244900) (lf 811091) (lf 811091))) (node (node (lf 1302673) (lf 15704580202) (lf 1302673) (lf 1302673)) (node (lf 65425170161703) (lf 8265123235300205346880) (lf 65425170161703) (lf 65425170161703)) (node (lf 136354006204616) (lf 138003206307928) (lf 136354006204616) (lf 136354006204616)) (node (lf 2089087) (lf 7305658338692754096160) (lf 2089087) (lf 2089087))) (node (node (lf 48930482233353) (lf 1008900880973791256) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115288670369) (lf 8412724223781565628506) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025212065) (lf 6124994647185017716744) (lf 123710025212065) (lf 123710025212065)) (node (lf 3309863) (lf 1044939579503476798) (lf 3309863) (lf 3309863))) (node (node (lf 11208532131) (lf 7822239236948668891180) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852041) (lf 1103509461450686476) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908965) (lf 8560181037701221892104) (lf 1908965) (lf 1908965)) (lf 3408215))) (node (node (node (lf 13221798021) (lf 125353654517784) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 13422477384) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530437) (lf 134701180911652) (lf 119311307530437) (lf 119311307530437)) (node (lf 1859795) (lf 107762072289348) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 1144019866924613643) (lf 3288473613) (lf 3288473613)) (node (lf 7010591510958326464662) (lf 1008916274136924232) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 1130534361507938372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227907) (lf 828753601907441700) (lf 3227907) (lf 3227907))) (node (node (lf 156136825421850) (lf 15033171992) (lf 156136825421850) (lf 156136825421850)) (node (lf 14161633475) (lf 137998642511880) (lf 14161633475) (lf 14161633475)) (node (lf 1859779) (lf 8559982879317617229832) (lf 1859779) (lf 1859779)) (node (lf 3375413) (lf 972885277557784644) (lf 3375413) (lf 3375413))) (node (node (lf 125905692565667) (lf 8412616112101741101100) (lf 125905692565667) (lf 125905692565667)) (node (lf 1044945627757707400) (lf 138002266488906) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 109412288176133265261609034) (lf 765693309909024780) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3539297))) (node (node (node (lf 4899151881) (lf 12214255627) (lf 4899151881) (lf 4899151881)) (node (lf 12819226791) (lf 15301640278) (lf 12819226791) (lf 12819226791)) (node (lf 65426780905495) (lf 1130534359494672422) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130743) (lf 828750302432985110) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 1117009264881107028) (lf 10134659219) (lf 10134659219)) (node (lf 35738356211759) (lf 9372062992111659581512) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843421) (lf 138003608223824) (lf 1843421) (lf 1843421)) (node (lf 3162383) (lf 8560181053094384680996) (lf 3162383) (lf 3162383))) (node (node (lf 10805829783) (lf 1026930672914726936) (lf 10805829783) (lf 10805829783)) (node (lf 125908377215173) (lf 1103490769484300296) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099005867797004452) (lf 8560027915313891016712) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3522881)) (node (node (lf 2617548809) (lf 9371972904725949218860) (lf 2617548809) (lf 2617548809)) (node (lf 8634058124478159274122) (lf 1130511268676403222) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438324303) (lf 693636815919464470) (lf 69826438324303) (lf 69826438324303)) (lf 3309935))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 3288637449) (lf 119858981978166) (lf 3288637449) (lf 3288637449)) (node (lf 13557596300) (lf 1130525562327777302) (lf 13557596300) (lf 13557596300)) (node (lf 13503584176538449985582) (lf 882788000269369366) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 109960357789828) (lf 100064618528822) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362477615) (lf 125358956118106) (lf 4362477615) (lf 4362477615)) (node (lf 48934106603593) (lf 1130511270018580522) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693419988264484952) (lf 6493992586751244533782) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12013723795) (lf 123154362794070) (lf 12013723795) (lf 12013723795)) (node (lf 96114251527134608588390430) (lf 1117009263874195540) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825498701911) (lf 1130534363252768862) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326223) (lf 8560289139485441769508) (lf 3326223) (lf 3326223))) (node (node (lf 14966579355) (lf 981901273039798296) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 1103500665089097736) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638225095) (lf 6494019600652427411464) (lf 15638225095) (lf 15638225095)) (lf 3342661))) (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 1053937981793255562) (lf 8634031089679745056822) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14966972619) (lf 1130531060154433562) (lf 14966972619) (lf 14966972619)) (node (lf 1949928) (lf 891800697082265632) (lf 1949928) (lf 1949928))) (node (node (lf 11611021453) (lf 704523) (lf 11611021453) (lf 11611021453)) (node (lf 12282388627) (lf 8043681241621995257920) (lf 12282388627) (lf 12282388627)) (node (lf 53332287234073) (lf 1130531061630828592) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056427) (lf 828753601236353050) (lf 2056427) (lf 2056427))) (node (node (lf 84023517546408279848181766) (lf 1053965467436007520) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 175926223028272) (lf 1053962166686400598) (lf 175926223028272) (lf 175926223028272)) (node (lf 1144037465621381278) (lf 882786899952435208) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3375389) (lf 828759099868315690) (lf 3375389) (lf 3375389))) (node (node (lf 123156108132496) (lf 1026943867054456856) (lf 123156108132496) (lf 123156108132496)) (node (lf 57729796874311) (lf 1130496974353940492) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108016365787955366) (lf 8191210127429340741640) (lf 1108016365787955366) (lf 1108016365787955366)) (lf 3244369))) (node (node (node (lf 4630618117) (lf 105557411430411) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511141) (lf 8634103147273783115830) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295916739) (lf 1130534359092019232) (lf 14295916739) (lf 14295916739)) (node (lf 2056437) (lf 91269397872678) (lf 2056437) (lf 2056437))) (node (node (lf 1695883) (lf 16644137080) (lf 1695883) (lf 1695883)) (node (lf 105015777091763) (lf 8634085138372831739968) (lf 105015777091763) (lf 105015777091763)) (node (lf 51133398212635) (lf 1130512370872401982) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204310388927) (lf 855785095008075808) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1269787) (lf 100061329932312) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 9371999951612480929882) (lf 5033730115) (lf 5033730115)) (node (lf 123709958095008) (lf 7305586267904576503816) (lf 123709958095008) (lf 123709958095008)) (node (lf 3195179) (lf 972886383511928902) (lf 3195179) (lf 3195179))) (node (node (lf 12013854883) (lf 105564659515436) (lf 12013854883) (lf 12013854883)) (node (lf 128106595147973) (lf 137999447916576) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016073) (lf 999873890375827464) (lf 16712016073) (lf 16712016073)) (lf 3359067))) (node (node (node (lf 581639) (lf 139646432641035) (lf 581639) (lf 581639)) (node (lf 7449468971) (lf 136352864600136) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 1130534359360454692) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007269) (lf 999907978860281926) (lf 2007269) (lf 2007269))) (node (node (lf 3288604689) (lf 1008916277022687304) (lf 3288604689) (lf 3288604689)) (node (lf 9076653868811560468630) (lf 8634058121173113978952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 1130525565549002822) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 828759099465662500) (lf 3514795) (lf 3514795))) (node (node (lf 2214846491) (lf 954868679756480536) (lf 2214846491) (lf 2214846491)) (node (lf 11953868501719538221060) (lf 1103472077786349576) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 59930162520101) (lf 7010483398720960593928) (lf 59930162520101) (lf 59930162520101)) (node (lf 3522869) (lf 972886377069412422) (lf 3522869) (lf 3522869))) (node (node (lf 125355399856260) (lf 8412670155297269645356) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979607107) (lf 134705744871528) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411765419) (lf 891794099475628044) (lf 131407411765419) (lf 131407411765419)) (lf 3539301)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 1333122667527831560) (lf 136351656640566) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1695823) (lf 1130493676758532122) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 999881590581215254) (lf 16040943791) (lf 16040943791))) (node (node (lf 106507) (lf 1116992772206690358) (lf 106507) (lf 106507)) (node (lf 11879702701) (lf 125359358771296) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769431) (lf 134701583564842) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775456441) (lf 828753600967917590) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7748434236364146507923) (lf 136348770959446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200686117039) (lf 8634058127770183745620) (lf 140200686117039) (lf 140200686117039)) (node (lf 105785658228184424664121374) (lf 7305541231908302716936) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277079) (lf 882806693175001126) (lf 3277079) (lf 3277079))) (node (node (lf 8191210140627843104918) (lf 1117009263874179096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027628456416746422278) (lf 1130531058946473992) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16040927399) (lf 828759097586614280) (lf 16040927399) (lf 16040927399)) (lf 3260743))) (node (node (node (lf 1204363) (lf 3441023) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 1008906378532274230) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 1130496975696117792) (lf 16040845519) (lf 16040845519)) (node (lf 1900720) (lf 999887088139354144) (lf 1900720) (lf 1900720))) (node (node (lf 647185) (lf 15033171975) (lf 647185) (lf 647185)) (node (lf 20669939748) (lf 9150485886046581620800) (lf 20669939748) (lf 20669939748)) (node (lf 123709622493385) (lf 138001864130628) (lf 123709622493385) (lf 123709622493385)) (node (lf 208915397443676) (lf 8560172040397571784730) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 86871553228934) (lf 1117018060974129252) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691421857) (lf 1053965465221333078) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332690018337) (lf 972858892500008968) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522845) (lf 909828291610361904) (lf 3522845) (lf 3522845))) (node (node (lf 123158188531856) (lf 1053967664244621336) (lf 123158188531856) (lf 123158188531856)) (node (lf 57729259986953) (lf 1130511268005314572) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365385072806) (lf 7969876220142187741192) (lf 1108016365385072806) (lf 1108016365385072806)) (lf 3375445))) (node (node (node (lf 11074084997) (lf 116553869885451) (lf 11074084997) (lf 11074084997)) (node (lf 846773498580123812) (lf 119859653066816) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 981901281160872082) (lf 134702523777060) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2056439) (lf 891809493175287856) (lf 2056439) (lf 2056439))) (node (node (lf 1433759) (lf 900825487650652224) (lf 1433759) (lf 1433759)) (node (lf 105015777091735) (lf 954873077937373256) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357961242) (lf 1130531062570352702) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1148555360443678910) (lf 891800692518862880) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 86871821664394) (lf 1053942375476805656) (lf 86871821664394) (lf 86871821664394)) (node (lf 13356277955) (lf 9371972933313251541088) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 8559964864919107715080) (lf 7181475939) (lf 7181475939)) (node (lf 3326251) (lf 999917876880851032) (lf 3326251) (lf 3326251))) (node (node (lf 8338730055520019054755) (lf 123156845821996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128106595147913) (lf 138000119005226) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 8560289124092278980616) (lf 1925227) (lf 1925227)) (lf 3277151))) (node (node (node (lf 1630343) (lf 11543863340) (lf 1630343) (lf 1630343)) (node (lf 11879702699) (lf 123159530176596) (lf 11879702699) (lf 11879702699)) (node (lf 9003002017000365523092) (lf 138001058676774) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147479) (lf 127553281785936) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 1144024265575612488) (lf 10805715085) (lf 10805715085)) (node (lf 136352328261814) (lf 8634085142770878251080) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321749) (lf 1130534361642156102) (lf 6510321749) (lf 6510321749)) (node (lf 3227913) (lf 891813892295540772) (lf 3227913) (lf 3227913))) (node (node (lf 2080595991) (lf 1053947873035026456) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853827) (lf 1130496974085505032) (lf 117111478853827) (lf 117111478853827)) (node (lf 59930162274341) (lf 8560009900915381501960) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244351) (lf 8560262136579375169606) (lf 3244351) (lf 3244351))) (node (node (lf 3691307043) (lf 981879282807259180) (lf 3691307043) (lf 3691307043)) (node (lf 99740291233317385788735498) (lf 1130491477466808342) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1126030764498567338) (lf 999880490532716556) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3441003)))) (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (node (lf 90068884478223274941366282) (lf 7822320307239519846454) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 138001058578458) (lf 7449747535) (lf 7449747535)) (node (lf 17114718415) (lf 909811797056897050) (lf 17114718415) (lf 17114718415))) (node (node (lf 1155211) (lf 12886007872) (lf 1155211) (lf 1155211)) (node (lf 11879686289) (lf 128658162139236) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882073) (lf 1130534359763107882) (lf 66526426882073) (lf 66526426882073)) (node (lf 1121531563521933496) (lf 999900282413105174) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 116558232961156) (lf 1008926169741606923) (lf 116558232961156) (lf 116558232961156)) (node (lf 864796144030826654) (lf 9150593983432754987092) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140202833862863) (lf 693635715602530312) (lf 140202833862863) (lf 140202833862863)) (node (lf 3424537) (lf 972878685722574886) (lf 3424537) (lf 3424537))) (node (node (lf 6509830169) (lf 125351037157400) (lf 6509830169) (lf 6509830169)) (node (lf 13893181639) (lf 81373256704012) (lf 13893181639) (lf 13893181639)) (node (lf 16040878279) (lf 891813890416492552) (lf 16040878279) (lf 16040878279)) (lf 3162443))) (node (node (node (lf 1597587) (lf 9060401163) (lf 1597587) (lf 1597587)) (node (lf 11068262641749675245580) (lf 1144014369366655030) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1513262256791076880) (lf 1130507970812559392) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 974899) (lf 101166076821540) (lf 974899) (lf 974899))) (node (node (lf 81605370723245044590002182) (lf 15301640203) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307680279) (lf 9150539929242110165056) (lf 34638307680279) (lf 34638307680279)) (node (lf 1117015867454554312) (lf 16443179088) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2007229) (lf 8560027928508030550048) (lf 2007229) (lf 2007229))) (node (node (lf 18143619768329) (lf 819749693805658136) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115557171377) (lf 1144039658134208598) (lf 106115557171377) (lf 106115557171377)) (node (lf 12986944728738600517664) (lf 5682272789415183171592) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211559) (lf 891817192172601406) (lf 3211559) (lf 3211559))) (node (node (lf 2886000675) (lf 1144042956669141016) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 134699570298892) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258185) (lf 891787498379329544) (lf 7047258185) (lf 7047258185)) (lf 3490133))) (node (node (node (lf 13221601413) (lf 123151744958475) (lf 13221601413) (lf 13221601413)) (node (lf 846773498580074636) (lf 136352327729216) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1531272257522516036) (lf 1103490771363348516) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056419) (lf 12349243472) (lf 2056419) (lf 2056419))) (node (node (lf 1187857) (lf 1008911876090232843) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 9150539933640156676168) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066955) (lf 138001863278660) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162371) (lf 1044923081460154400) (lf 3162371) (lf 3162371))) (node (node (lf 981871590588432522) (lf 14227767320) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13624729795) (lf 1103458883646619656) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 7305604282303086018568) (lf 15369789635) (lf 15369789635)) (node (lf 3457325) (lf 8560181070686570725444) (lf 3457325) (lf 3457325))) (node (node (lf 827429) (lf 7822320301741961707564) (lf 827429) (lf 827429)) (node (lf 128107668906121) (lf 138001461182526) (lf 128107668906121) (lf 128107668906121)) (node (lf 61030076801067) (lf 720657313635237900) (lf 61030076801067) (lf 61030076801067)) (lf 3440993))) (node (node (node (lf 1677860873) (lf 1026915279751708683) (lf 1677860873) (lf 1677860873)) (node (lf 11745452199) (lf 139652204838996) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 137999850012710) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 7010456384819777716246) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879587985) (lf 1008922874092453972) (lf 11879587985) (lf 11879587985)) (node (lf 12953559213) (lf 9371972920119112007752) (lf 12953559213) (lf 12953559213)) (node (lf 14832853205) (lf 1130534361910591562) (lf 14832853205) (lf 14832853205)) (node (lf 3195149) (lf 7305793448880598712356) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 109956934729752) (lf 6375596055) (lf 6375596055)) (node (lf 14295834821) (lf 1103486371437723656) (lf 14295834821) (lf 14295834821)) (node (lf 13134568224772871192612) (lf 7453223270889304653832) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3408193) (lf 1044957166320730192) (lf 3408193) (lf 3408193))) (node (node (lf 12282355879) (lf 8634085127377715462188) (lf 12282355879) (lf 12282355879)) (node (lf 15772246211) (lf 1130500273559961622) (lf 15772246211) (lf 15772246211)) (node (lf 7315693613) (lf 828753600296828940) (lf 7315693613) (lf 7315693613)) (lf 3211631)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 783720904639398026) (lf 9371846809433940754486) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989319) (lf 1130514567479771162) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485263) (lf 747685509006147616) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1155085) (lf 13422911560) (lf 1155085) (lf 1155085)) (node (lf 450611) (lf 139653681234026) (lf 450611) (lf 450611)) (node (lf 66526426865737) (lf 1130514568956166192) (lf 66526426865737) (lf 66526426865737)) (node (lf 1040507) (lf 8560181045397803286550) (lf 1040507) (lf 1040507))) (node (node (lf 47832447000599) (lf 1144034161180262490) (lf 47832447000599) (lf 47832447000599)) (node (lf 9371810785588483047582) (lf 9371972926716181774420) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1144037465621479630) (lf 765693309640589320) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3195163) (lf 882796791798988838) (lf 3195163) (lf 3195163))) (node (node (lf 87046201075363972919787536) (lf 1008926169741606936) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 48933166964805) (lf 1130491476795719692) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847463) (lf 999900281473581064) (lf 16577847463) (lf 16577847463)) (lf 3293515))) (node (node (node (lf 872488965) (lf 1105944) (lf 872488965) (lf 872488965)) (node (lf 103915728511147) (lf 9150566945342316298294) (lf 103915728511147) (lf 103915728511147)) (node (lf 5839167571) (lf 137999447359520) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 1044925283436396580) (lf 811059) (lf 811059))) (node (node (lf 1433745) (lf 15704342539) (lf 1433745) (lf 1433745)) (node (lf 65425170161687) (lf 8412697187890150195264) (lf 65425170161687) (lf 65425170161687)) (node (lf 136354476007624) (lf 138003608961118) (lf 136354476007624) (lf 136354476007624)) (node (lf 69826438225983) (lf 747685504442744864) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1261056276323049494) (lf 1026915279751708696) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 869299194305118384) (lf 8634085152666482901082) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123710025179297) (lf 6272568599774962565128) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326247) (lf 891820490707484740) (lf 3326247) (lf 3326247))) (node (node (lf 11476967587) (lf 8043600165833586163756) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874249) (lf 1130534357749841932) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016101) (lf 909801896888844296) (lf 16712016101) (lf 16712016101)) (lf 3424599))) (node (node (node (lf 1105927) (lf 128649974185995) (lf 1105927) (lf 1105927)) (node (lf 4228259887) (lf 119860189937736) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530389) (lf 137999715794980) (lf 119311307530389) (lf 119311307530389)) (node (lf 1859763) (lf 1044942875622441028) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 109960223178824) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 1026930672914841672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 1130514570432561222) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3252619) (lf 747687703466000420) (lf 3252619) (lf 3252619))) (node (node (lf 1279072873855795212) (lf 15301640216) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 15235375299) (lf 1130485978969063432) (lf 15235375299) (lf 15235375299)) (node (lf 1859747) (lf 6051252706886319079432) (lf 1859747) (lf 1859747)) (node (lf 3391797) (lf 999906875724660804) (lf 3391797) (lf 3391797))) (node (node (lf 125905692565637) (lf 8633977040986658373676) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044953874296258696) (lf 9933119568) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 109412288176133265261609002) (lf 792714907673296908) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3375461))) (node (node (node (lf 79791760533807327459983364) (lf 12214951990) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452263) (lf 15704342614) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151174) (lf 1130500274902138922) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089207) (lf 7305631311597431685142) (lf 2089207) (lf 2089207))) (node (node (lf 10403094675) (lf 1117009265149542484) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956087) (lf 981901273039814740) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810645) (lf 134705744511056) (lf 1810645) (lf 1810645)) (node (lf 3211535) (lf 7969903257133114802212) (lf 3211535) (lf 3211535))) (node (node (lf 12819112095) (lf 1053952271081603096) (lf 12819112095) (lf 12819112095)) (node (lf 117111478853765) (lf 1130512367248523272) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003056068993060733092) (lf 828753600028393480) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3547567)) (node (node (lf 7046750245) (lf 105565330604086) (lf 7046750245) (lf 7046750245)) (node (lf 14832722117) (lf 1130512368188047382) (lf 14832722117) (lf 14832722117)) (node (lf 69826438324271) (lf 720658413683736598) (lf 69826438324271) (lf 69826438324271)) (lf 3342703))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 286725) (lf 286725)) (node (lf 7046832165) (lf 123157516910646) (lf 7046832165) (lf 7046832165)) (node (lf 14765605004) (lf 1130531059885998102) (lf 14765605004) (lf 14765605004)) (node (lf 1958123) (lf 891795199524126742) (lf 1958123) (lf 1958123))) (node (node (lf 109960827576454) (lf 100061329932299) (lf 109960827576454) (lf 109960827576454)) (node (lf 4362477613) (lf 128657491050586) (lf 4362477613) (lf 4362477613)) (node (lf 66526426882133) (lf 1103490771766001706) (lf 66526426882133) (lf 66526426882133)) (node (lf 206716307161192) (lf 828752501456273430) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14161207443) (lf 123151745466379) (lf 14161207443) (lf 14161207443)) (node (lf 11732696719070564040734) (lf 1144030862041071700) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332690001951) (lf 666609719791681544) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162391) (lf 828755801064947750) (lf 3162391) (lf 3162391))) (node (node (lf 12819095703) (lf 1008922871206674456) (lf 12819095703) (lf 12819095703)) (node (lf 8412670170696942895236) (lf 1130522262853320712) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638225063) (lf 828755799051681800) (lf 15638225063) (lf 15638225063)) (lf 3162439))) (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 9150539923744552026166) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 1130534358689366042) (lf 16040714443) (lf 16040714443)) (node (lf 15973810352) (lf 909815095591780384) (lf 15973810352) (lf 15973810352))) (node (node (lf 11610988677) (lf 1138774) (lf 11610988677) (lf 11610988677)) (node (lf 100067571941522) (lf 8265042170506912530496) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526963769369) (lf 1130534360165761072) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056411) (lf 972878684917268506) (lf 2056411) (lf 2056411))) (node (node (lf 84023517546408279781031942) (lf 1117015860944044039) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 175926223028256) (lf 1117012562409111638) (lf 175926223028256) (lf 175926223028256)) (node (lf 1144036915530023070) (lf 891794099207192584) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3391773) (lf 972878685991010346) (lf 3391773) (lf 3391773))) (node (node (lf 123158188531870) (lf 1053965465221333016) (lf 123158188531870) (lf 123158188531870)) (node (lf 44535120453641) (lf 1130500272888872972) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071984269831225510) (lf 7305793433487435923464) (lf 1071984269831225510) (lf 1071984269831225510)) (lf 3260753))) (node (node (node (lf 4630814725) (lf 109960223064088) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 109964048269376) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 1130494776941264932) (lf 14295916691) (lf 14295916691)) (node (lf 2007267) (lf 999890386674237478) (lf 2007267) (lf 2007267))) (node (node (lf 1302663) (lf 17046757502) (lf 1302663) (lf 1302663)) (node (lf 101717107957927) (lf 9150593972437638709312) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909905947) (lf 1130514569895690302) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204310257855) (lf 972878685319921696) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6107127827) (lf 981884780365135896) (lf 6107127827) (lf 6107127827)) (node (lf 5033746499) (lf 9372063002007264231514) (lf 5033746499) (lf 5033746499)) (node (lf 123709958062240) (lf 7453160220494521352200) (lf 123709958062240) (lf 123709958062240)) (node (lf 3244331) (lf 999907981276201030) (lf 3244331) (lf 3244331))) (node (node (lf 15235080355) (lf 109962706092076) (lf 15235080355) (lf 15235080355)) (node (lf 110514274869385) (lf 134701181468708) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016101) (lf 1044909887320621064) (lf 16712016101) (lf 16712016101)) (lf 3391835))) (node (node (node (lf 1122439) (lf 819749693805658123) (lf 1122439) (lf 1122439)) (node (lf 4228243495) (lf 139651399532616) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406084) (lf 1130496976098770982) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007253) (lf 1044943975134068806) (lf 2007253) (lf 2007253))) (node (node (lf 5436088337) (lf 1026930675263766600) (lf 5436088337) (lf 5436088337)) (node (lf 136902151184567) (lf 9150566955237920948296) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321755) (lf 1103509465343000646) (lf 6510321755) (lf 6510321755)) (node (lf 3547567) (lf 7010555471708161441828) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 105558888153112) (lf 2214846487) (lf 2214846487)) (node (lf 11953940559313576148996) (lf 1130493675550572552) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 59930430971973) (lf 7305631303900850290696) (lf 59930430971973) (lf 59930430971973)) (node (lf 3359031) (lf 999907975236288582) (lf 3359031) (lf 3359031))) (node (node (lf 1026915284114751620) (lf 8634031084182186917932) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175256455500754599946) (lf 138004279754856) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 129207851638955) (lf 909808497985142796) (lf 129207851638955) (lf 129207851638955)) (lf 3309929)))) (node (node (node (node (lf 286731) (lf 3473785) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 139650191573046) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 1130494776270176282) (lf 5436465227) (lf 5436465227)) (node (lf 2089199) (lf 1044917586855002134) (lf 2089199) (lf 2089199))) (node (node (lf 221195) (lf 1116992772475125814) (lf 221195) (lf 221195)) (node (lf 12953460911) (lf 128657893703776) (lf 12953460911) (lf 12953460911)) (node (lf 53332287348761) (lf 138000118448170) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905775325369) (lf 8191102048734865047574) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10000416900) (lf 139647037456470) (lf 10000416900) (lf 10000416900)) (node (lf 140200686117023) (lf 9150566961834990714964) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025195727) (lf 7453115184498247565320) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293463) (lf 891813892429758502) (lf 3293463) (lf 3293463))) (node (node (lf 1318945) (lf 1144030862041055256) (lf 1318945) (lf 1318945)) (node (lf 12027664488512367419398) (lf 1103512759717183496) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16577798343) (lf 7305703361494888349704) (lf 16577798343) (lf 16577798343)) (lf 3293511))) (node (node (node (lf 1335435) (lf 3506559) (lf 1335435) (lf 1335435)) (node (lf 59926403964941) (lf 1026920777310191670) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071978770998051014) (lf 1130500274231050272) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1007735) (lf 1044923084413141024) (lf 1007735) (lf 1007735))) (node (node (lf 385035) (lf 15033491552) (lf 385035) (lf 385035)) (node (lf 2523172) (lf 9371846814931498893376) (lf 2523172) (lf 2523172)) (node (lf 136904298930389) (lf 134703463465030) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056413) (lf 8560181047596826542106) (lf 2056413) (lf 2056413))) (node (node (lf 100065692762246) (lf 1117021359777448042) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115691389105) (lf 1117015860944044118) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332689952801) (lf 999880490264281096) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178785) (lf 1044936280431722544) (lf 3178785) (lf 3178785))) (node (node (lf 1335331) (lf 1117018059967332376) (lf 1335331) (lf 1335331)) (node (lf 48933703852101) (lf 1103490769752735756) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908841) (lf 8191237149027105013768) (lf 1908841) (lf 1908841)) (lf 3391829))) (node (node (node (lf 13221568645) (lf 116557561364504) (lf 13221568645) (lf 13221568645)) (node (lf 792728653582860428) (lf 123158187999296) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1744981) (lf 138001058660388) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 96766956011568) (lf 2023651) (lf 2023651))) (node (node (lf 1695903) (lf 954868679756480523) (lf 1695903) (lf 1695903)) (node (lf 101717107859607) (lf 8265096218100487585864) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 1130534361105285182) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1148555360443547838) (lf 7969885240535582031904) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 981871590588432522) (lf 1116992771199516696) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13624713411) (lf 9372063005305799114848) (lf 13624713411) (lf 13624713411)) (node (lf 6778806339) (lf 6272586614173472079880) (lf 6778806339) (lf 6778806339)) (node (lf 3375405) (lf 1071975470918910040) (lf 3375405) (lf 3375405))) (node (node (lf 1351717) (lf 125355869110316) (lf 1351717) (lf 1351717)) (node (lf 128107668906181) (lf 138000521658416) (lf 128107668906181) (lf 128107668906181)) (node (lf 61030211084363) (lf 8781650052977196253192) (lf 61030211084363) (lf 61030211084363)) (lf 3318163))) (node (node (node (lf 1122313) (lf 900814488306286603) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 125358553464916) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834291348) (lf 1130507971215212582) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121147447) (lf 130851816718416) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 116557292945492) (lf 11879456909) (lf 11879456909)) (node (lf 16644513974) (lf 9150593976835685220424) (lf 16644513974) (lf 16644513974)) (node (lf 794717) (lf 138002265931850) (lf 794717) (lf 794717)) (node (lf 3260681) (lf 101166076264484) (lf 3260681) (lf 3260681))) (node (node (lf 4228112411) (lf 1116998268757737496) (lf 4228112411) (lf 4228112411)) (node (lf 14295802051) (lf 1130500272620437512) (lf 14295802051) (lf 14295802051)) (node (lf 13134568226422340206660) (lf 828752500516749320) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3277119) (lf 8560289158177139441734) (lf 3277119) (lf 3277119))) (node (node (lf 3691372583) (lf 1026915279752052780) (lf 3691372583) (lf 3691372583)) (node (lf 14698537163) (lf 1130493676490096662) (lf 14698537163) (lf 14698537163)) (node (lf 1126029114627145898) (lf 1044916486806503436) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 3457387)))) (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 10994736874783114616842) (lf 900819986804178998) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5302214727) (lf 1130507970409906202) (lf 5302214727) (lf 5302214727)) (node (lf 17114718383) (lf 972862191840198682) (lf 17114718383) (lf 17114718383))) (node (node (lf 1269899) (lf 12885426187) (lf 1269899) (lf 1269899)) (node (lf 12953460881) (lf 136354743648356) (lf 12953460881) (lf 12953460881)) (node (lf 53332287332425) (lf 138001058758704) (lf 53332287332425) (lf 53332287332425)) (node (lf 1121531563521802424) (lf 1044936278686892054) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14228299908) (lf 1008926172627337306) (lf 14228299908) (lf 14228299908)) (node (lf 1144019871287656622) (lf 9371954912317672259668) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140202833862815) (lf 720657313366802440) (lf 140202833862815) (lf 140202833862815)) (node (lf 3490073) (lf 999900283486847014) (lf 3490073) (lf 3490073))) (node (node (lf 6509830161) (lf 128649974693912) (lf 6509830161) (lf 6509830161)) (node (lf 927851487757353094) (lf 137998642544652) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040878247) (lf 909828288926007304) (lf 16040878247) (lf 16040878247)) (lf 3195211))) (node (node (node (lf 1597603) (lf 94567060045848) (lf 1597603) (lf 1597603)) (node (lf 11068532857727317475340) (lf 8265123229802647207990) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396644407632502259728) (lf 1130511269347491872) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007699) (lf 855774099086491684) (lf 1007699) (lf 1007699))) (node (node (lf 1187979) (lf 15301959780) (lf 1187979) (lf 1187979)) (node (lf 30239992635415) (lf 981890277923536960) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159866671304) (lf 16845832272) (lf 123159866671304) (lf 123159866671304)) (node (lf 1810621) (lf 6494001599448057430048) (lf 1810621) (lf 1810621))) (node (node (lf 48930482233367) (lf 11543085080) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115557171361) (lf 1144042956669141078) (lf 106115557171361) (lf 106115557171361)) (node (lf 12986944728738600452128) (lf 5903633718300100444168) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3227943) (lf 104465953325118) (lf 3227943) (lf 3227943))) (node (node (lf 3422871587) (lf 100067101294636) (lf 3422871587) (lf 3422871587)) (node (lf 57729259970569) (lf 137998105182220) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032777) (lf 7969885227341442498568) (lf 8121032777) (lf 8121032777)) (lf 3539285))) (node (node (node (lf 11074183301) (lf 125353386082328) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 139650862661696) (lf 1433647) (lf 1433647)) (node (lf 1531274456545771588) (lf 1130512369127571492) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 2056403) (lf 118759605043288) (lf 2056403) (lf 2056403))) (node (node (lf 1140957193) (lf 1116998270033264704) (lf 1140957193) (lf 1140957193)) (node (lf 105015642742935) (lf 9371900862525073948744) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066907) (lf 1130525565414785092) (lf 122610245066907) (lf 122610245066907)) (node (lf 3187075) (lf 8560289137286418513952) (lf 3187075) (lf 3187075))) (node (node (lf 2214813709) (lf 704536) (lf 2214813709) (lf 2214813709)) (node (lf 14161600707) (lf 1130480481410842632) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 693629114774667272) (lf 15369789603) (lf 15369789603)) (node (lf 3309873) (lf 909834882237677636) (lf 3309873) (lf 3309873))) (node (node (lf 6778363941) (lf 900814489246040108) (lf 6778363941) (lf 6778363941)) (node (lf 1044953874296258756) (lf 138001863835716) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 61030076604459) (lf 738671712144752652) (lf 61030076604459) (lf 61030076604459)) (lf 3490145))) (node (node (node (lf 40133852274697) (lf 12214255623) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819226795) (lf 14630469718) (lf 12819226795) (lf 12819226795)) (node (lf 47834326425623) (lf 1130525563401519142) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114800375) (lf 8191048005539336503318) (lf 17114800375) (lf 17114800375))) (node (node (lf 1204243) (lf 1026937272601968724) (lf 1204243) (lf 1204243)) (node (lf 12886450348) (lf 9150639012831959007304) (lf 12886450348) (lf 12886450348)) (node (lf 1810651) (lf 134704670638160) (lf 1810651) (lf 1810651)) (node (lf 3244301) (lf 882795692287361060) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 981894675969933336) (lf 6375858207) (lf 6375858207)) (node (lf 15369576645) (lf 1130507969201946632) (lf 15369576645) (lf 15369576645)) (node (lf 128108474179749) (lf 738665111048454152) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440961) (lf 8560289168072744091736) (lf 3440961) (lf 3440961))) (node (node (lf 819750800901554310) (lf 9371954890327439704108) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15772377291) (lf 138001058545686) (lf 15772377291) (lf 15772377291)) (node (lf 1639370194860933164) (lf 972878683977744396) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3244399)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 954863182332723254) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731143) (lf 137999044706330) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485231) (lf 765699907515662368) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3020038157) (lf 14227767307) (lf 3020038157) (lf 3020038157)) (node (lf 417827) (lf 139654620758136) (lf 417827) (lf 417827)) (node (lf 48933972287513) (lf 138000521101360) (lf 48933972287513) (lf 48933972287513)) (node (lf 1007723) (lf 972859988790345750) (lf 1007723) (lf 1007723))) (node (node (lf 47830836371475) (lf 1144034160575987723) (lf 47830836371475) (lf 47830836371475)) (node (lf 1144019320927797406) (lf 9371999948313946046548) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1008928926708908190) (lf 792714907404861448) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244315) (lf 972868784883367974) (lf 3244315) (lf 3244315))) (node (node (lf 123708011454623) (lf 1026940568519524376) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729259987013) (lf 1103472078054785036) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040648871) (lf 1044936277747367944) (lf 16040648871) (lf 16040648871)) (lf 3342667))) (node (node (node (lf 2483101701) (lf 196619) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 9371927874227233570870) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 1130522264463933472) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 792724803814817830) (lf 679987) (lf 679987))) (node (node (lf 1695889) (lf 15704612970) (lf 1695889) (lf 1695889)) (node (lf 65424633159703) (lf 8634058116775067467840) (lf 65424633159703) (lf 65424633159703)) (node (lf 1117015867454554312) (lf 138004280049768) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 14093884496544902529118) (lf 8191102054232423186464) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1261056275853262856) (lf 12214255640) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 869299194305052832) (lf 9150593986731289870426) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 123709890961569) (lf 828744803935240200) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375401) (lf 107764488208452) (lf 3375401) (lf 3375401))) (node (node (lf 12013838499) (lf 8412535047308448284716) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745161) (lf 82473305202710) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241481) (lf 8191264170624869285896) (lf 15638241481) (lf 15638241481)) (lf 3178841))) (node (node (node (lf 73735) (lf 128652189450264) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 123158724870216) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 1103500666968145956) (lf 117112149942421) (lf 117112149942421)) (node (lf 1728691) (lf 909835986312708166) (lf 1728691) (lf 1728691))) (node (node (lf 2214731785) (lf 109960491614280) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651925142) (lf 1117002666804428872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 134703462613062) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3318163) (lf 8191102056431446442020) (lf 3318163) (lf 3318163))) (node (node (lf 156136825372684) (lf 15704342552) (lf 156136825372684) (lf 156136825372684)) (node (lf 1613893) (lf 1130488177992351752) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 6125039683181291503624) (lf 15772442819) (lf 15772442819)) (node (lf 3424565) (lf 1044942872669454404) (lf 3424565) (lf 3424565))) (node (node (lf 94569074278532) (lf 954857684774584364) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044953874296242312) (lf 16845537360) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 109412288167125515646877738) (lf 101165003014156) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3391845))) (node (node (node (lf 79174032212100) (lf 864791193073483830) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040583343) (lf 16643981398) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151126) (lf 134702523826218) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783927) (lf 7969714098252183502870) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013707411) (lf 1144030862645379156) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956063) (lf 1008922871206690900) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826911) (lf 138004279394384) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 972867685371740196) (lf 3244303) (lf 3244303))) (node (node (lf 14966595743) (lf 1117002666804314136) (lf 14966595743) (lf 14966595743)) (node (lf 15369674949) (lf 1130514566271811592) (lf 15369674949) (lf 15369674949)) (node (lf 1099004218327990436) (lf 7305658325498614562824) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3178821)) (node (node (lf 3288653833) (lf 109963377180726) (lf 3288653833) (lf 3288653833)) (node (lf 13624713357) (lf 1130514567211335702) (lf 13624713357) (lf 13624713357)) (node (lf 1648378493627121710) (lf 747680011448008726) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p37822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3540708b6900ce4402883cc731fbe31c2882c41518e9440e03080b52176049a880c0e101b62da483a8ba2a1ff0d3c20550fd819e0c7a87dc6a70d4a43e67ef8ce0a1ef03940708b62a05740ac34350f58a4e3242879c16702da302a878c04b1f9543be35186590c9a05f484582e1063d1bd640b86f4903319043568819100143b667090e919f543ae40b8744a1d310a486a50e78df6205437950e58836107c66e50e38f221b8605a86e10e091b7636e90e18dfe02d286fc0b5071a1bfc86ec8050f15436e39d87cf0f1d4366031806518e1435e1a384790721435635386a30a4d434e0198224a1a332747ef8c9aa19f175c1a384c907d9419e04b9066a19b3f7c67250cb81ee03e48438c10a19301fc025804d1791431e8368c14a18b012c03f4ba782ae2e9a861c1571859430685d80b48eaf1d5c05a50bf900a1c2a85ec47917ed42ee38588050dfd1d5e3808fc702411b7e05a870305121b7c3ab50b9a16e308c0ba8beaa16f05b40b88c04a16b023c0488c10a16703a40708b82a163025482f50af902a1c1a856c5c30b4542ae035807ea0cb419437450a588f2049a83ec27b20c701ac16581f68e431fe43904c5398a62d9c1d08c56a0731a948554ca78d621a94831907d012a329c81c827b214a0934855c1c30449429681c8cc121371a8c19782cb062d40e66538c6520fa426c63d81fb172201247d34ca7a0fa418c1238ca700a6426c81c8c7b03fe429281cc06b04f606ec81c81f6a15305b409050a59f4e2e4283ecbbd20c6428c8498c4520fa060c852507da0c6428c13886a320fa0c6a853c8170e3942960ab8c26a1471ac435290a184a2095404c82772139426e83186b10d4a1a8c05b80bb017a0c6c148909b04a2427e12a909d837a089284dc0a520c5336e35386a50d463f7c1ff8ced19b634041a1839b0dae341484cc4250a4d425e40a87868daf10440328171016a1bec37f86d70dba1e843c584310a020e2a84ac8170df9424e0be86a304e20ccc18d5091a0ca1cba830d06102ae02545de508f8cb21934034806b05c24162846c0bb0531422e351817d06620c6a844c0eb00fd421e0c1903ea10b014c05450818e1a1fe439c507f8e0e20543745063a10233041978ca720c6412435181e118ca07e463d907f21070b2c18f5081a0c61a8c18d907fa09209ec1388c7b194e07e40f08c64a0fb0cbc660507b8d4a41be04c906ea0f3039c6804fbd81363ef283bc6df0e75418e05d80c1030605f48315075809201fa3f5c81d0fd541ce166812aa0e31cec05a86df0e05419e3539066a0df09dc11041e183c200840f4506d8d4e054604b8150a0d70f448265069812e419e0818154a0cb205437d5063984e3114830c15717d22ef482fc0510151417635386a5083a106482dcced1fbe33d282cc6a3018e032418f50578d46415605d80bd063d414e035827b20a306ec0fb504f83fe329a826c0670109412e2328114a09316ec31250479f061a12822c023006e077a820c6af0cae1914820504381e201fa820c37b08cd40fe353903d812e055281dc4290a4d3e163358f84a0730b2c66043198b5e189218bc319019a0c5a81bc0cf063540d630786cc8ed7199c1ba84fd08cd1b9e373876a838f07140e38660a003198c25890008dcb1ed434486e5102140ce33386b8a06313bc0ca8534a05f19ac809502d855640ae404875d903a1d72371c80b0dc61ddc192502985020c92813c6d70f4210ca812c4ef0a69408e0c5831b01a21492803c663200d40860e08038a03f19cc361501d83360c9a3b3c8290ecd406e2e58624a0331ebc40e87d2a02f06641935015833214d2809c69d0d851d7e3af83270dc61dda808c82710521d6a807c2ab1f871ab47e1875ea01b13dc35c47b1901a1ec23e2c7c510521c92805c76302861c5e3728716a01320a43e250078b821a4a802c0f50531400e33190018b961a4a3dcc8290f713ffe3948ffd901a1d7a7fdc297051e034a7fcc675091e047423f4ff784ee08727fac275043d3fce27e837f08053fc627b83f708051f56405880d0fa93fbe33285789fdb19cc17e82c09fd710f42284fe988523eba7f3c0671fcb03cc03f4fe380ce0f540424fe181fe043a7efc09b08460d541fd4fdd81f6043a7edcfdb1b860e946db4fdb9f9e371c1d48db49fb3043c01981e49faf02ec05f851e9fab1a8c7e9c2f50d713f4605f80cf03493f3e1dc83a31b753f3603683969f97019c07880809f931e347e3c7f90e1916162c2858f0cc13f1635687e11f87203440f41c1837e07043304fc180da108c1cb4fbf81361a945c48fbd884a0fea7ddc691097d3ee6312862d04e63ede21680d29f6b04042264fb389f6101a7d8ce711c1a11d47324faf82fe147a7d6c40f08693eae078817b03493ea60788fa780ce01fa7d2c0f100ce0f440404fa381f604420d6c4fb0815069e0d680bb034d1a6625986989f43198c34c46978cc619dc34b4f9f8d461a9454e4f9d80ce03cc0414f9b80ce0f4c0414f9988623e5e3c38f95902a1e82290cb7f09922e2228ec521019e14727c9c4cb0d5a1f1440cc82910313e4613c82209f1f070c10e4f8d8d0e15c47c5c8090fbf20743ef4f898cae19247c3c4fb0d713e1634386c11f07201c7c0c829104d3dfe33684950d11053e085814e9efb19bc3444f7b888a111c01c4f7989ce1a8428084410995) (ReplayFast.packedGroup 6 0x313c64b9199986606ec02b81df048e055c5d451918562089c11d824723220b2c615919782ae2e8a8c8c05f232e2fb45ce919301ae46428cbc05f01be46448c981571731465688686f6a32703e40905191811e017c383870d102a1fe4374874900fa001c01e8ba51756098c109518f8d06082c10482032312463c1798c96a31f419c34186590c9a45e417982dea31b139c22085010999462e2808b4ca2f31a8c8bc518985d631b46278c97230b01ac8285179830645d6138831aa2e7024410951658c221892843d0670cb2193401981bb210e0b928a0c0970d4e4592610c54322723082897c6b10d4a0954129826d0449419635291729fcb03dc0a94c218a8645d483389a1026a44dc5e049a1a26e2f1245dc1352306301a2a1c8bb0a86304c4d08c0b18422d7c0ff8c15181e0b3c5f5813522e930862a1912f178526865e189a116be2b96033804b208526863528a7d0a86304c1058c25182a308434888bb03fe303c1678beb0d4e1a8c4d0851d097a308c1e48479183526864d0807b0a86304c5e18205181a015c35386a30d4a14f408b8c23095a2be42858ae49343150c6098205181a082c6128bc300ae07fc60781bb182a07942bb8c19008222ec8bc8c17059e2fac0b9825d00be1a9c35186a5136a21744d0850b184605fc29e90649843150c6098205181a082c6128bc300ae07fc60781bb03ca15dc35786450cae119c08b45439786150c033804b1fc9150e5af85432282150c45d86590c9a1a946108beb05be0cec605813512bd450e02b81bb20730a4c0ef4c21978603ec8a18c0f03f6462a2a1c8bb0a86308481c91430cb2193416e8c0f040630948c1c69105e5450e45d82cf182940e6610917500ea305c02f8beb228604d41378c0b01ea0a641139039034545f63d587730df140e65f581730d4a03040bf90391846304485a826322fa306c23c8a7ca2fb22ec15886a70d4a3f7c60e8419016a1bf437f8703102e20143e787450f2e1c2c3fd8215002e004c1f681270b3e142c3028c269843308402f88bb05621a9c35186a5212609c4605831b2306037c0b1818703162fac611813500fa1ba440a87070f2a04940908479001a005460d8fdf183a10641f6850b1369308603d91748a8730842a1917d0776307a8aec34d072d150e61086af0d461a94849827118160c6c0c3818b17d6308c2a1915ca2fb45f46128c211786305c8c49185181e450c0fd80fb231730348c3c057021d461602f88bb04de460c8c2918700fa04e460a82cf17d5462661086af0d4a03d460f8c0b0a9214c454751878dda20143d286e9102a1fcc3118c1f184e09ac20a8601086e1af429485311846302c0bf81a8a30b038c60f5183807a00fc5cd9181981a45fe0778247053145f6322864d0b5e1a4c8bdc2f3182945e6165909322e145de04a80ef048e42123bbc80b0eed1b8637087aaa2eb1a944af5173838609d41125171981e07fc609516f8a5214728b6cc050d7a30228b5c26f03ed45a634391678d5a202440e881aa0cb1a9c3518523081a10a460f8c1b01c60e9c05a906500f9459600f8152a267025c8995163a2c62fb409d8b5ca2c704e409b8b629807300c61f8135170d4576239852d1659456605d80c7218922ee8ae916317d6456461181890d4a22ec09851598d4e1a9454391591f3d458e8ae86a5117e4586353915fa0ce054c07e8bc0a0a309bc82847d58faa14d28aec6a51416257c08e8a7ca2b71a8c1978316a2b3142c53e51578cd61a1a8aac27f0c511f1e40e87c6858319bc34382c104020c928a9c15501fa2f528a8c5f90c4d202e406880aa29f1c0c05a514d982e419c5fc514b97ee45268338c148f5f20743d7514787f6331a8a2c225190544fe352913f1f3d450e6078c170cb219343528beb05ca0ae45055141865e305289fc2fd14151b0e33885050d8544ee04b86a5227544f60c1831ea277088c1108033019a40fa89cc17920d9419e0c09066a26f025c353913381fa054a817c0ed2161209e4148827205d440660885d7183907a689181e90502440463681f903fe313c5b98085809a0212290c52116bd440614090cb8b1a18b2852c25904b6319a845c061192232248658175214907a614081e90c5209fc89a908b226644dc88082cb17e230ac8978b69026a24da897c04b010944060f482810c5244cc13f908b226a43cc83d90b50d4e1a8c3529059062e0c7c190818b225e2fc4633910118ee018412c86df220f107420c9106a25f0a040fb858d004206ec042912f171a0814631513784fe422c3518bcb00d60b2c82b831f03ee030401080a9225144d63518187059a0c7a899c2810c5209fc3518183210e0c7c019801f059602145b481df22630814623512f840e082c5b48b67225b06ec0ef512b8176030482f5129978a2e5c0ab8bc283d307a41408085009601340fc8bc8810b019c04291278b8618b20f4c1e903fe444402b8b5aa0e701a40c3907283d307fc1009111171a16ec0f450f3a1e62fac0b28beca24b058c616816502ce30448338bf2a2470a043145121824203e45e1511f8e7207c288ec215223702d484a87448e8720543a14fe3809a3f8a88cc6a70d4a322c7ef8c88a22f05f48458331017a068a88ac1b503e1444e4028736a22307e40ff8b66a21f061c166910aa21b2014376510b80d204c2884c6a70d4a2dfc7ef8b7ca203)) (q (ReplayFast.packedGroup 6 0x10da84ec6bd0c05300e1fd803502a507ae06086a722be07ac6018179019a017c0ff81fb185e312c14587f9222d3f96210905c83d70514610818303f6080c7f281eb18a232b466641eb819a3f940bc81fb0406431c60190670306196432681eb05ca061402f909d012206d414587f9235645848a5917f18c146ae0bc9117212146a63118d02a123424462151a38d4e28128b0c17903f6080c86381451842033c0c28c0320ce060c32c864d03d60b9484e81b50122030435786a70d4a175c8a58c9719e1452e1338c0302c6017c210913b816a46cc37f513998763f7c61c51178e1a32fa84ec6af0d4643fc89c86af0d463184631862318ca445c62e4fe582f207ec1018c0320ce060c32c864d03d60b941908fe5213a43fc8a58c49052644ea8a5c179030a1abc3519139844632446498623192a323c88bc5450d7a14bc52150ff985a088c61450c781be038c61e509d84ce300c0bc818502c6017c14587f90e1a1dbc1828cbf1882310c35e90918c46311265fc1630182017c3538135197d3f9660181790306058c060805f0d4e30d462881350446320c14587f90e1a32fe7f28120980705146108179030a060c0b1805f18060ae461a8ccb03fe07ec10181ef01be04d464c8c51199a088c6418091195a0c843118ccf1992108429780b521220672656c2231906033c06680c10d5e1a9c352917f0c46333c2eb8cc7192f43fc1fd48bb83fe22ea601c0c122c12f0e113829894a71a9c3528419083a2ffc7ef8bfc9177326415c8bf4851709840da911e825f1a8c138913c80e72f0c35386590c9a1a9403d807500e6445c0ff81fb1176313c64b8cbf0446320409780c301920334068827104e632ac16e8cc118062fdc0958033003e00d41fd8cb303be175c145913f14a5300e13081b500be0ae409c8cbb195a431a097c223190209840da805f0cb219340978c33212603d465582dd18062fdc15c8139197632b489c8c14995b05cc04880f913fe0f3c1e48cad196e32c41a18411212b006405a90950db1300e048811900d205ec8a5812b02de00cc016801f01a610340ef80b5044e1c0c1098bc98f9e1d2a097c6590c9a04d45e98bf701f601a4096812f030e0b7245dd11703f607fc5e1868300de2f2412b826704c2312c6018c5121260cbc8df88bb1851300e03782231906424c19791bf237622ee45d8c0298971a946258c7d179f026484e4bc9a22e07fc34186b123562f246178135179e2fd48d191a897931a0c5e19117235607ec5e491b718a230a48df91bca36f46ec8de91b7237f0b348ad51b7a36e2f528dec13500de300c5fc832f117546ee61a832f05e52f265e48683222e46ac17782f90cb219341729067236e45dc89451b981f646ba8dbc0571fb946d60da83010eda46ce402873703e1088e0de822297931a0c5e19117235607ec03a805f18c62f24614813502d22fbc83380fb181a46bc63091b105620bcc190808f23661dc43e78703016a1084311905ca3670c1435e862318c946c6034812ea35f01a40c4812ca35707fc8b191ab19320cc417951aba3562f3a8d6c3fb193946ae17c86590c9a0bbc17291a580d203ec8d24783900a1e0a8cdc1bd04a1445e5e58c6d2336468c5f88135222e30aa8d1c0fb20e5466e8cd8ba3179644dc6078c6d0d06468c07d91a702ae30aa8d4c33f05e5469e03491a582f604b23c8c7730f21468e32c864d05ca0bba8d0c257233e319c13291a0a33f0254352823f0441466e5e58c6d0d060bcc177919f2335441688291a18c4631ea8cfc331059a30ac09a8bf0a337014432c864d1fba0b928ccd0e7016946460de81dea31f205c8c4c6fd0169458e19d82f29f2b02d421b8f950df544ce1398624a243026483250878eee0ca2820c0ef053132860ab91771751088e35280990476088a5e1c5b70b66080c104820b0b5e4104650908722662f2c5e982cf179e0cec5e18bc5178204d489051338d0644cc0359163189606ec0fb917b84fa189a8b1c06b20a22f22899c2ef18d9421e65086830d4e025c8439133188e31a48a0829303be450e0198152a26701ac1778c4f20a2325a843d0672266421c5e451338cb219346368c69065e0b92843d1392282421c0ef86b12266091c64b82cb067d44ce04b90652282421c0ef86b1225b0a4c1284ca18d4e44cc650912d1896325c634907d837641f2896c32f212630546369199189d328634191430d6219643268ca1067a31b462782df2309328634185af2286191432c86550c9a45ec172912d18962fd402b81bb03ca15e408b837b08ca328409c8952a25b0cec149912c9807458c601512d8c8a1954896857b231144b602b912ca31307844ae8bef026a30a28bdc68305dd450e8bd918905de450a8c4c0fb00d2061c095517ba2f60b3416b8c6ca2f703ec8a182cf230e311a8a1c6b1067a31b48a18c4ea08316dc1018209041616bc34186450cb219543269189231e45ec8c882f3189e325c8498c6d00ae06ec07a826f05be01ac0f2817b01f615e48b2811501a61194820889ca2f71a0c8bd919b17a61a0c179519b85e603ec8c38c4ea2f745ec8cd919185e62f4a890d19f233a43cc158805f17a601f48c886ef1f8e44828cfc0df01ae30bc614917717394646322865517e22fbc5fa81bb2322077c0f0805b0af1467601e8bc9172e45dc5e7519ba312196432682f305c2) (q (ReplayFast.packedGroup 6 0x7fc0fd8203140643bc18b8c33185e43fc6218c3f8562431c13090910842440c2398c3f0d2246ea501c1630176033402f911f193231446668299044645fc3118cad044e320c5d58ccf04c2035c210911c9007207440186409177332c8778c408e730c840f681eb0232054c32c864d05f20ae417291a3227e1ce445d8a032277023c13381630176033402f81ff03f6080c6518c611a060a64111917f0c46089c6488bb91a0a33ec0da80d7082a446c1094a038572099c5015085844e084a501c17f011e280c61c8c3d02c6017c35386a301c60e9c2088c47816a1bec601c8150a3a1e845e5c529086d280e0bf808f02c6017c35386a30d4a3f7c61d851d07c614a461e80e3016a1bec37f8815100a1e84385843100f6464a45dcc2302fe302a39cc2b90e63468c3518a0f0a16280a0f6c1eb0232054c06686a70cb2193435186a5181e30ac877817f05ca31bc63b81ed0e0e13246398fdf18e211e450182fd15011c1e35386a323460bf454541ed83d630ac0bf8c77220e033408c90ef18de054c607808f02c6033c060805f0d4e1a940f68c67044a088401b822707f631cc2648285052631a4070825d0dbd0a163538a4c83db07ac615817f18ee1a9c35181ed14ae29340f7c50b149507b6066811903d630ac8778c6f04c605fc63b910703da31a419d8c6c83db054c607808f02c602ec060805f01c21b7c113822b04522e8c8428c4683d70a1445d81eb03da07bc158915b18d907be14288bb03d6062c63b8153181e04d406f816300be464c38388150e5e06742978c7483db22ec0c5828503d618a43168c77031e1abc2c585c318ea1514638852f08f20e9c56d41eb8316037c0a98163019e030402f86a70d4a07ac39c8bcb0e621ccc40287f90db61c2c3808c0303fe07bc0f68c131946023c07c80b5003210641a091ac980704d406f816300be000c002812303fe07bc65180b508f2104c20c90fb19392f2e39c813501be058c0ce818b03fe328c2978c9e9753089c895473983d60ac48ad873903f6313a39cc153194230520f5c15303fe1ce46098c15065e07aa39cc16303fe04d402f91930e1a055c3fc81eb0e7207ec601832f175245dc62748bb826a037c0a9816300be22ec5e581ff2276305c64c91930e0e055c40a910517561ba403e9177007e314289dc16311762f2c0ff8285026a037c02f82670406452c89d91930e1620143b68300a277054c35280cd0182088485a816300be304c6128c11036a188c60f8c27082a44ea8a5cbcb1176063c35881eb228b0a4c19f4bcb9176054c142813502c6033402f8c0f18de464c8a2870b174620145e5876d2256452c6338c9784c60c0245dc18f0232196432682e5050a04d445d91451746460464b8950a30331b43588c69067e082c17585c118f1452e8cf8241226231a28a2c15302ae303a64bcbcb052644aa45dc2b9223e046488288ba850b04643518321050a0ac418b8c970572441488f88bb8daa00f401f8bab18a245dc45d46d582a6305c07c808f031e04640c6813501be033c06380c100be1abc35386a30d4a01f437488150daa00641a083fb0a3a331c2a48345068e330c66283c3072d447e06680c10d4a06bc0da9144a20b33241cc80cf018e0e9c1d98cc522ba330a64bc3210d460a141588317026a31bc17e8962850b0c8409a80df0232054c0b1805f03d6303c04791930e1a1fe43808c97016a0a146238209040a31e463491a1232d0a160a98c0f050a31a48bb9196992f1a9c32c86550c9a1a948838c7703160b9463791a3064644fc1f18c6918e64414145cfdf0b5107ae0a980cf01821abc35386a503d607fc1458c13184207ec6068223040630943118c27192e4402145c16303fe04d402f91930e1a1fe439c828b03f6300a145c05f026a058c8c9870d0ff207ac145805f03f6080c8a5911f04d226843118c930446318a8a5c0cd01821a940d782252287055c5d249a1992a088c632428b80be04d40b191930e1a1fe414541eb826a058c066805f03d6464c38687f90e7207fc0fd8c03233e45fc4d08c489807033462589a1836a09840f841eb82a603340ff81fb2302304a0a9c1eb229605e40c29121180626840a984210826107482e8cbf8b3e33824d0c6af0122024c616911908f21514647852f120d054e6019121229605e40c2818302c6017c0a98c83185a037c65f89a1016932fe8908c2d0d5e09ac64a859f0a8a323c644852f08f229e24d0d14b02f244846169143197d054e8a5817902a604d44d04153a382300c8a1914b0306058c06780c100be1a9c3528153006a03dc1fd81210e1a1fe4380878d016a098c1328cc7199e167c86b8cc4a387098c12c8c98a38305e48634c03a242450c8a58179030a060c0b1805f1996310464880df0122098c60180b5197f1bfc402870b197d300e0c280cf01821a9c35291bd180633c28dec417083633942cf8d04a36f175c6785143a28607ae0f59137179546ce02f8041076e01f2883c6a70d4a441a8d5c26b1929314e06780c100be01bc35386a518b23f7c1fd8c5706820d3c23c8c530715450e15880cd018e0304353914303ed45862cf858d18ae0824674515f87420e328a5d067030a3014529818317f207ac5f8912117e6098c0bc8bed01be058c02f8091016a1c0c3e787fb0df620543d0909d181216342cf8c0717fa30041d691178a5e) (ReplayFast.packedGroup 6 0x20143b9878b0e0a0e3405a8341068e098c1fd8c8a980f14bc7ca46d597d604440a986d5182e426c60a46d597d604442c685f90502058c36a8ccd19fe05f40c3818b074e41746038c2f1a051b5602f83ad0daa300c8a38c35199205ec5fc8479071e1e1e8138786a28f2fac088909b02fa30ca601d11f199605f462046d5875a1a8c02f86a7228e13fc0c5910719921b541c68c030f0d45be8b784368dab002400b86d4a28f2fac0889147199646a684d8cbca28f0eb40b1805f228e061c8d48c2f81f230ba8a3c0cf01821a9c3528cc90a5e10dc3d288050f160e341a08347228d46a60c78beb0222054c0c6909b17ed30be02f813508f2048c7e4838e974f2e9c61751a18bae0fa21f2c263002a005c0a483e5043143fe01b81f6987f11e435e8a80857b106c15e4819819e030402f86a70d4a43fa15ec6a70d4a30fc21091a0856b0af415a8818a34703e42648148a343107c0bf90cca32f3f7c678514d822244846418153216a033c060805f0d4e1a9401f81b3003208541a085d7228d2fae5f58628a29704d48c950e5a1ca33b420b8cf4a20f332c0c48bf897d7432c08849c58df602d23bfc323138907b62dd81e083d7470c12e8c8282231ac435781ed0222061c0bd8beb185631bc63b81eb067e31a4191854518ea14bc52741eb822205ec5f58c2b01be054c607808f03d6058c02f81ed18ee441c05a86fb102a1e843bf862318f231d489cc52f077a10da5f5cbeb0efe07b40ff82032352328a652c41919dd2fb6652858b19352fae3bf85f9022205ec0f6815303fe080c82e90ef17da037c5f58413193d2fae0a9877f21de023c088817b0bf241740f5816300be1b845f550ef9826188c612505da12230ba5f5c77f022205ec0f68bed194a162c64d8beb193d2fb635286af0d4e195432686230b52151467f8fdf0a5e33cc2648a8283d70334088817b030e07ac5f6826704b609848a68c351906465c64c4bed819a04440bd818702a6303c6158c6f04c6097463390ef18d11dfe08881870efe294e529826904d631ba529cc7b04ce333a3bfc77f022205ec0f680cd01821a945298c7b188a34145f68c95044a06f40fd8c6497db054c613808f02c6017c82e80b50dfa205c3a280bb036a084c113906094a71dfc0f686a70d4a294c63b8bed0836107c866d0cd19e12fb65f68c91036a054c611808f02c6033c060805f0d4e1a9405a86fd0dfe205c40287450f1608642eb90ff99e23f7c1fd8ce506820d3c8af8cd697db033406086a5044a2b060de81fb18c1294e3bf811102f6061c0b1805f0d621a9c351842121fe0cfc5299139011e02d437f88050f162fb48a58c2b18de31cc63486bd1581452e06681ff189707ec6254ac186461324560513982a645c2529d0ff02a6294c8b850ff88421dfc0a98163019e030402f86a70d4a43fc6108c0f227242d488080b51fbe0fec37f8c1b06820d3c4028c190f16457a89cc153044607ec60650ff822205ec5299139185607ec87f513988421dfc0b1805f011e02d437f88050f16294c5f687010ff21f340888187019a44e48d086bd22961324645919f02ae2eca8d0c0cd1906465e8cf918182ae2eaa8a5c1630a1a14bc64780cd233e088c0ab913b83f62e8289ccc6721df467c8cb4bed819e0334060805f0d4e1a941f083fb006e0d041a78225190a457c88c4a538efe030406786a70d4a04440c3817b0842058c02f808f016a1bf440b87970e021fe43b78a5307f60d047ef86ff100a1e2c5f68c3d187232b61d3838c97db07b4088817b0d5e151435286a7030e10840b1805f011e02d437e88170f2e1c043fc876f14a63f7c37d88150f421a8c5f686bd06062fee0cc8a9297db33246628beb8a5e2d161d3843094a7023c21081630576331c26483eb8bae0faa15dc6a70d361a8c35286bd15160c1c54e84c9098e130c2ea85d118e60ace15d82b310311cc635386a50e61280e2eb8a868eff04440bd90c68e6330ec2eb84c9150d04460f580cd01821a945f8811117e608940de81fb17dd04460f58bf102221cc4604473981c63002398c1ff04062fd43118c06822307ac5f8826103da3014529815317d6023c0b180cd00be1a9c35186a502222ffc26485d7168a1af45fc90ef17da037c05a86fd102e1e5c1f54111819e030402f86a70d4a3f7c1fd8bfd006a008c1a0834f17f601041d0838d0f0e20543bf8365089e04445e041ed83d606245f881ff17ea080c603862302a62fac0c58bf903f62fbc1118bf303da023c133817f17da037c0b1805f0e62302435386550c9a1a9410c87450b5a205c7ef86fd17fe106c05a47318d4e195432686a5181216b42eb8fdf17fd07b606680c10d4a06bc0da822517e507ae32c864d023207ac0f6873914060be41728730987f1a9c352841b083e44e2398c2b904ce054c0b1805f03fe07ec3988c13181a088c8da8c108e6307ec0ff82b904ce058c02f8731185e46d487f473183fe0ae40bf8731227632f419d8ca2940707b40f5811902a6033488f88bb187e30d460b808f03fe07ec1018cab19320cec5014c3f819a04640f5911f117607b48778c3e98870a4c83d4c3f82a6302c07c808f02c607fc0fd8203186630bc87f8c43187e456a39cc1eb0232054c0668739223e32b460b90ef1815447e0bf818b186932b607c808f0e720c840f681eb0232058c06686a31176)))) (q (q (ReplayFast.packedGroup 6 0x30e4674913919c1206635386a5198a332c7ef84c9198d1b5688c84c9192115e60a98111224242d40b1805f0af21b5440c8c2718222f1413280b4964b175c66348198d4e20645928cf90af20e2432a864d17aa168c2e180f914ba0e9c6004b25903233e436a8579028e2d140c590511759206667c88190af2044489086a70d4a063c0be8c031906333c6618bf908f2331c2eb84c91649433e6418265199d4146088912102a6058c06780c100be1a9c352818d194e09946168bf3192211e426491d519161c341fd87f906820d3c3c6838b0742321267cc8190daa15e40a98111224242d40b1805f0232061c8838c83199e099405a86fd102e1e5c66190cf198d330e0a98111224242d436a816300be20642bc8ccf1906099405a80cf01821a9c3528c5387f6457c1a78cc297ab2d140c58579168a329c0c3811122421a9c35186a5175a09945f98c9108f22c942fe8b28975b2d140c38beb0222426c36a8153224242d40b1805f016a1bfc402870b18662fdc8ea847919792d1640c86d50af22fac0a98111224242d40b1805f1906333c61a826502ae02d45ea8bab0dfa45dc895881718a2089c36c87452299206636a857902a6044489090b502c6017c8d580b50dfa205c38e8bc5168a05ec0bf8819216a1a9c3518a8b029203e48b6481982a6044489090b50daa058c02f8579235602d45e28b4502fe05ec40c8bac9833033c05d80c10d5e1a9c35280a9004601541fd840297af1af41834bad8d462f8c5f48c3f1781206606381630222054c89090b517d61b542bc91ab00be02d45e28b4502f605fc60c91c90dfe20143c586fd102e1d1417c8389019e030435786a70d4a2f5c40c8bef186e089c8958bad239e101a61bc1530222448485a8213042e06cc6328c610bae314a40cc0c7019a04445f583890af20be40a99121216a1b540b1805f235602d45e28b4502f62f5c05d86b1013a094c40c819f05312066088857902a6448485a86d502c646ac8e4881907320eac1d38cf919aa119425b481982a6044489090b50daa058c02f8579235602d45e28b450e021fe43b786ff100a1e2c0d3832106060e3c285881898331a8c64a8bf3187e32425ebc6590caa193482882df0b460cec2e082f2978b1b542bc8153019e030435386a523820fec8af834f18312ea623284be968b054c0889121216a1b540b1805f0af246ac05a86fd102e1d1438e80bb01822d145d49129179a47240a4801304262f5c113805501512ea65a281530222448485a86d502c6017c2bc91ab016a1bf440b87450e3a2fac05d80c1175247340a491d3002a004c8e88213044e02a48e583a7176d2ea60a98111224242d436a816300be15e48d580b50df620543d086e917d6323c61683a702ae2e948bb8c49007e10c40ca807c968b054c0889121216a1b540b1805f0af246ac05a86fd102e1d145f58281239a474c5a28007007e46746248ba11752084a5a2c6af186e14a42a28189168a2f14275814702a6044489090b50daa058c02f8579235602d437f88050e1647645e0844123b92d163578c370a8a062429481112242054c85a857923561b540b1805f016a1bf440b874517d61bfc40291cd23a613ac0a3870b0df620543d08bef23ae11dc8ee8b45187947760a98111224242d436a816300be15e48d580b50dfe201438586fb102a1cbc374869b026a464c03e819d05620e9c89f8d01191e476e2e885d5056930de35386a30a3a30da8ecd1d51781475e0a98111224242d40b18bef23aa2e7461691d718512fbe5f98b9917de475e8959085836642128eac05f026a048a8e9c157185a30a40d9822d042530de2bc815305f2063461b815723a61a8c5ef8be917c614bc35e8a92a3a703ec08791d1822244842bc91ab0daa054c85a816300b201448e48bac986f0444890857923561b540a990b502c6033c06086a70d4a31146168c4123921cc461b91cf869e0fea8e6c1110712054c32a864d037645dc89485a300ae16ec0f251cb82a6044489090b50daa058c02f85792356437a8e4c05f016a1bfc402878b07420d0c1c651c78d4e1a8c5458a810992471623c8bfea38304448908153237730848dad101184d46b62eb83eca28704448908c2d02a6450c60851ab84c646aa8afc6ff100a1e2c1a0805f22bd451e0ab8bb8a0bb0ac40fb46d58af2107c2088d008af30e245f58111019e030403786af0c8a1a9c32a86a50b1a1b5420b841119fe33bc1d683fb069e0f6c2bc8cd5081629842b5917718b91b5606781110b1a054c89090b502c6030402f86d520ba33fc1d38c2f0865417636a80cf0d4a054c0889121216a058c060805f0d4e0eb4617905d228e46b41c7838d08f20d041a383fb17fe05ec61d51ada16a058c3c588050dfe02d41318433191d451e02f80c1019e058c088912102a642d436a83ad185e46b40bf8c91228e33ea8d6d05d00be03040678163022244840a990b50daa0eb46178c2d187a451e1318437016a14a438287911031417602f80c1019e058c088912102a642d435186d5075a30bc353905d228e10dc29488190f16201437f80b504c61474648481980be1a9c351838d068e147440c514797d6054c60f820918ba055c8bb8bb6a0bb063c02f80c1019e058c088912102a642d436a83ad185e0be45f580c709fe063488b820918ba32dc1679050985f1a9c35287a50f56) (ReplayFast.packedGroup 6 0x2e6467780e3082602d437d86ff102a20143d0878b0e6e414466e859f18e60ae488a439789921a9c3528bd5072e026c213802b07f52ece5d982510eff08ac3bf505b80d2044435786a70d4a0e5c131905b01363f7c21383fb01a600dc0118341069e417e20580a501de18b42c685bb03c6417c6388c9b83fe326a82fc57918ba07ec63a505b899205c4047805f19de038c20980b50df61bfc40a88050f421e2c8288cdd0b3e162c639820319e5414620980e31893017c1d384370a020e3a61fc05f002e0e3261bc6af080d2fae05f80c502ae2f6c82f8bb2872f13245ea86d7072e44625eac6a519162f0604c8153a0ca054a5a2c02b01a52c9640c8c5719361ce611481e88e63331c13f913519651b5e04c86a504f2089401b86a7084e0fea1cbc4c902221abc35386a5056a026c21383fb006e0d041a7840b072e15e46478279044915e604780e3074e1b5a1cbc6a504ae0974069822501de31f215ac6a519160264832827902a7089463981bd03f63162088c153056a038c60f82b501c6044435386a5072e05fc2bc90fb0e6232fc39c8b2519e2280c6824b258e721cc415a80e30af243ec1cb817d0d4e1a8c3528a8715162d1435e8b24968b044415a80e30af232fc680473982220ad40719121191d1cc62bc82b501c643ec677839709920ad4071817f19f51bb635386a319062fcc6488c9508f21af459445798af20e5c0bf817b02fa0ad40718c011992340467d86a3187d15e61cb817f02f60ad407187390af21a9c67d847914ed15e61cb817b056a1ce4088858d02fe0e2407180d700de33ec5db8cff099211e41d68cef14b60ffc1ed4397a18e0ad608881530d4e1a942bc82b518363f7c2cf91c0856b15e40a98111224242d40b1805f056a0e5c0bd817d02fe0af45ea80b50dfa205c38e87450f2e1cc42cf86a50d4e1cc47ef8b450dda41446044b45a2322fcc8d18c908e6341445fe43978e620ad42bc86a70d461a941cb8a8b150e17ec5e04397986e1cc40888579072e062c15e8189056a2fac0a99121216a058c05d805f0d4e1a9405a86fd102e1c743a28797168a31247ef86ed8dda414607c81488ddb2fe45ff83e523590e5e0889121072e1bb42bc82bd194e09945f58c03a13632021cbc6ed02222fac2bc8bd5056a054c89090b502c6017c05a8c032136061c653905b20a230cc35286a71fbe054c0889121216a058c02f80b50dfa205c3cb86fb102a1ba415a8bf7026a0e5c8d68cb2872f033c063805f068200241cb839900f9416e2bc8cb0a0a304447cfd1211901300e38087f90f9a1bf440b87970e8a1c7485a8c0299f30f9c88c4c0382c602ec35386a50e0a2d146018cc519873f7c1f58cc698071a9c35186a518922a2c5438fdf17df1af48db4b45988a418411381490026084a382c6a70d46320c6168c91192a1af4286819513451bb6088857917aa054c89090b502c6017c5a28c030f56061c3b982bd06071c1405a42b58af2054c0889121216a058c06780cd018e030402f86a70d4a0ad40bd817d02fe206415e86d517aa02d437e8701102e1fe438e87450f2e1dbc18186ed1fbe1d1c5cc869b09d6174467884c70d7a3e7c8ed8306973330142648bfe8e8f34142648bac8ddb1a9c3528ced19ca132435e8cdd060e0fec15890fe8607054c0889121216a15e415a817d057a058c02f817f17aa02d437d88150f4216342cf8ce919c20ef421942bd857a098c1328cc50b3e333a15ed121190632242cf91aa856b0c0c0c482b50e621bb415e8c448ddb04448908579173202cc0a38beb02a642d406780c700be055c5e08415083643ec5ff8bdb1766337409a917722563164113803f0366084c3a388050db61bb400c807d06820e641cb4bc1975a103c6804b99a232106c64a42b58606062c08891210e620ad42ecd1ab219d0ad618187310af22fac0a98111224242d40b1805f0d4e1a9405a86fb0dfa1bfc40a8817100a1ba4397871d0e8a1e5c3858c3718923f7c15a8c45223e30ec2e8c3e523410ad60a384eb0312062c2bc8beb02a6044489090b502c6017c353869b0d46055c5cc813523aa464c22082b10a3a14a40ce85d9178217442ea85d7056a331a5e0c13502a6044489090b500be086489f8007220a01f22ecc2b10d36333c5d6913f0bb2174c15a4b9997822e648bb8bee989330e40ab8bd9176245dc895908518ad30de08891210af22fac644914322ee3124104859319251cc62bc8beb0222167c61c8157176245dc8b0430382a6044489090b50af22f540b1805f0daa0c0c0c68c03194e099405a86fd102e1d1435386a5186e1cc46724c3782a6044489090b517d615e45ea816300be1b54181818d1806329c13280b50dfe2014385878b0dfa205c3a286a70d4a13246618fdf18762ffc0ab8bdb176645dc8958227186d330e0a381630d5e1a8c61c8bfd23aa140428585451525300e5f5811102a6063484d85790b3e32c2181c1110af20c0c5eac6a70d4a2f147f28ce5237a465a5e2c59f19ca104c6704303822244842bc86d5030e20641318153216a058c02f86a70d4a02d437d86fd0e02205440b87f90f421d143b78b4506063394682873198823f7c0ab8cf117c62ee42eb912b044e085a181c81904c61a9c35284c9175a1af41818bc518723f7c3984bc58d46064c4b14bad8d4e1a9482d4b458af204442c6859f19ca)) (q (ReplayFast.packedGroup 6 0x419463d81fb1341409e8138cdd213b103c6705027882e10446774cdb84ba099c63444c78d4e1a8c08884c3885a149a1cbc0f90572440a0a9c39702a6130c2638b25199617562ea8cda964b409c047816f0d4a1a9c7ef909d1a0a339420f826500be02d437d88150f4210cc67d44c782a6130c648809b20ca31dc59284c6a13b1a943538fdf213a3392592c09b04da2c9284ec3a719f5130e0a984c3204f038c67d4ac184da467a261c39702a633c42618ccb1582336e63b91a90c512b060a985d5898e04443518271204e0c6a261c39702a6341420d808f00be05bc13580b50dfa205c38e87450f2e130c89085d11921130e1cb81531a0a106c047816f00be09ac05a86fd102e1d1463b84c31922175c0da82188987054c63b83971a0a106c047816f00be09ac05a84c3098f07fc65144c381321bec40a86f302a6023c352826d233e08845dc82271779051e0a3801882a70e5c0a984c3213a131c06f80e31992336c31444c7872e18a41cb8fe5011e05c426181531582427436e826500be02d437d88150f4209bc88286a50d4e3f7c35786a3098e43ec2ea5105999243fe84d8cb6a1f70e9c219509d82e2023c84e80e31a021af4351807512c542761318fe500be02d438187cf0ff642747f286a50d4e3f7c6768d0120a3017c05a86ff100a1e2c37d88150f424142867c2710c513e5e06f80e101c6332464f8cdba12630f22eaccc5212630e42a285d4898f1a943538fdf02221a8c2638b45998a0c6c1978cb095830e5c32686a50d4e054c7ef8a7d8caa16b22fec34f01de102a2bccb4507f5131e1d385030861130e35283971fca05c404781110d46130c36e857922421b54641827b063e131c15882d717e603e423c910314fa17f45404579898615e4560827704da333e63781ff19312b062bc839709861b740a981110d46131c5608a5304be09a418d8c69065e31b2560c6a5013608940de8221044e3f940b8808f00be02d437d88150de62b0236ecca7199d15e626186a50d4e054c7ef83971fca05c4047805f192a319c64182690af2131c36e8cda8af30e5c64a8c6704d21b540a9809b0d4e1a9406883fb068215e266dc70b02221a8c18f82b121162fcc89a8c808987130c66d826d072e18a266dc15301361a9c35284c301a20fec1a082570daa15e62bc8c8e89870e5c26384c322421b548908c8f074e3f94047817100be46ac66a44c781c2035c0718c8f193e467c5db44c3872e0be452981531fca05c4047805f016a1bec40a86f3098e130a560c629233e2b045dec03d01412b0689d8ba2898f1af41cb8fe5011e05c417c8a5300be0aea261c09b011e04443528c950442089411381bd18ca336c01f80a117790aee05a870305671f3c3fd860282a70e5c2648fe502e2023c02f8cef01c6054c12b80b50e021fe43b782b319160aec663827b04e21cc215dc2bb04de18a215dc4c9057633d2159c26d0c51054e2648cef01c60e5c67a84c3098e3f940b8808f0222017c35181531582322c13280b50dfa1bfc3808817100a1fe43a2870b0ede0acc0358f97198e0c7c31482b105ae424c5cc914b18753e5e67a86a30d7a232c0698bc101ea18a25e0ccef0d5e1a8c2a28c3b0bab14bc54942b382221a8c63982b3198e335c18d42b398e606d41328171011e1a6c35e821304320c1c2f985d505652b063528bc082a7132467780e3072e33d47f28171011e044402f86a3085e0e240a98c8b04ca02d438087f90ede2b0440c831f0636335c63982cb1965335e0ff8cb3065e3272560c4c919ea0aec386c5930c490aee0b882650575054e06284c90d4a054a1cbc6a70d4a0e5c386809b1fbe109c1fd8ce506820d3c66b83a119f6104407184331f2e416a386c3970e1a09cc13e905e8e1b0e5c67d81110d462b04648870d02de42dc0b28ccb18820c7c84982d720bf328c0ff8c768e1b1a8c1cb8cf10222431c665831f0e1a417c656c40f00be0d1c65650c7881e038c047805f04c602d437e86ff102e201438e87450f160f9482d905f99ca167c2c58c770406340a82dc05f19592b06352839701322b02813c32f19791c361588cf1081e038c047805f0f161e3440287f90dfe1c3405a825904c2328c63b909305ae31048a58b9899ab02d481386fa964b1a94560d065044a2b0463b4397872e09f4139825701a2030c26486a70d4a1cc47ef83fb06820d3c5928cd198ea2f560ff8c9e964b05c4047805f01c6104c2bc80b519a21bec1d990268e63417c64e4397872e044435786a70d4a2f54398905b01363f7c1fd80370056008c1a780d3081603b405280ef0a8a18b42dd85c303c62c9486383a707423352863c6a314ce41862818a5ea0b71a8c3988397099204443578cc719de0c6c830909320b6151461d90858a5e22c2830c62d193a163482fc1ff18e5416e7fd832f211d1cc61cb8bd5099205c404781110d5e1a8c206842b084e3374663873119de0c7c5cc91c701c60ac407c84790a06440c53c82590a8a424c64e4bd58992044435386a30d4a2f5482d809b0dae0fec6478c83223200ac1a0831b1ff615e43168c7d0b1a429282dc1110d461a946638c8b06360264832822118e60a4c0ff8c9c97ab1a94062842702a6322a1cbc1110d5e1a9c352839704c62f5404d8fdf084e0fec01b802b00460d041a7905f01a52f561cb826320b613240b8808f00be) (q (ReplayFast.packedGroup 6 0x1a948618fdf194a33ea490c921174644d2490c3eb174230fc52981470d4e1a8c352910707123f7c4d08921150e2fbc545492199f601b40a381110d4e1a8c35e892123b2034c1368c8ea3b303d48a68157187926860b7808f00be02d437e88170f2e1d1438e81471342474c5d64c3f987e31d28ebcc711a01474e1f283e6a3a31e8421b51c98f1233e640b879687d70fac08886a70d4633e4293515f813209b40694cf997460fae8af8bab07d631bc8e48cc497571a9c3528413081e43321f5c3eb22be051c5d58a53238e023c0b7805f016a1a943538fdf0dfa205c3cb8147011e1a8c8e98cf91516475c8d691d0a3af04448de91cf198133e603686fd102e1e5c0a3808f022231e467c51d38dfa205c38e8f96a39f03d48e54c7984da47025d5c16f028e023c088805f0d4e1a8c35290c304e601b47ef862323822eac8e78c7718f2319c1de8263016a2a2c37d881514ee1e842828436a39f05bc0a3808f00be099c05a86fd102e1e5c61583bd07ce33ca615c05f19a92eae0b7808f00be2eac63b8c79077a319c61582630169470635280990442318e14a80d29857044437d88150f4210dc88b852918562ec607a81a4975705bc047805f04ce02d437e820303f6205c6798c630e3a1d141f2822319250fae8af8147011e017c35386a5018a03442068bb1199633140b88fdf0856331c52986dd016a1bec37e8815102e1bcc3cb83e700122eac1f58c8297571a94560822123822eaa8e4c6a50d4e3f7c35781fb18a245dc2034bb1881a2e868af8147011e017c35386a30d4a05bc5d88a53016a1bf440b879723923f7c8e68ba1239e46b454591d18d7a33c28e7c6af07ce467c88c4ba1a2be017c0a38bb1081a023c0b78a53016a1bf440b871d1741473637e88170e8a1c740b7808f175a26841f286fd102e1e5c2068147011e0f9c5d651cb8676068a8e4c147238f1a9c3518ce519da31c635e8a8a976305bc20680d1018a023c3528427085633746388267016a1bec37e8815102e1bcc38e87450f2e0f9c00483e519122b041108bb12383089c05051bd8d5e15140a386a71a0a46de62291a98a5e2a0a8d1c8170f2e0f9a8d0c529017e032c32c864d026206ac19d82dca33f2b042035125819604b4882c16f011e03dc0a44f9782de051c0478ba1802a05220a3cba11f2e051a85dc0b52176048a5f6c62d0b5e162c5f6815383fe31c20a3c1530d4e1a8c08881470a4d42b61a08347180633ba84cc1450d4605948798c35196f0b5c18f4cb3a1263322601c6a70d4a2d1604d83fa828f054c216862902221a8c0688ba102a610a45a28153085a18a408886a301a22e840a38cc906360cbc65b414782a610b43148ba102a610946018147198e426c65941479742054c21686dd028e10a42eb86a5074e298c32a864d2159300e0a98ba3885a19342148a7c828f054c21686291742051c8908c031905051e5d08153085a1b74212840d01a20314047811100be2e8c84c81471582320c633909304d2441489290e2828f2e845d58147212605945ce50998d5e02742034ba38d461a946458cc704420a4c18d41479742054c21686dd084a10345d28ba304d2051a5d0c15302222e840719099233b13fc876516d8852338284ccba101ae038c5db809501c2327c06a81112132457c8b0c06b04de034a84cc153084a42628afc389218644e28a6cbb71582323a861c6550c9a430a84ccba101c6035c07080ad02a6017c8278cef193e2edc1a38ac1191e174440b878900f20e322e8c71d0e8a1e5c2e84ba18d4e054c351811121322e828a1c3b30861326e04d86a70d4a0fec1a7802b04de034c07781ac9743054c08886a70d462e84206852697ab195432690e921852e865d0826302de054c047811100be1a9c35180b50dfa205c38e87450f2e2f548a185d11935450e5ea815302221a9c351913f97d6149a89dc6a70d4604442918529219633a665f859f0c4610dc1de8ce8872f05bc0478396987f188c1018cfe97d710a42168cec97ab054c08886a70d46149c5d08263011e05bc02f80b50dfa205c38e87450f2e2f542e886ff100a1e2c67783a7187e084c11383a7011e05bc02f80b50df620543d08beb18762f2c7e851398712441e32a864d0b5917460b7808f0ba1430e31185a897ab2e84131808f02de017c05a86fb102a1e840a98bd502221a9c3518527209f10b46804bd58d4e1a8c5ea4ba182a6413c5d05065a1862e92827c6a70d46044484c4ba182a604442639065209e09ac0b78153011e044402f86a70d4602d437d88150f422e848909107223f448435386a3223d44d608890d4a23f323c5eac3a722dd2e86827826b02de054c88f814717422f5264dd03b19b92f560a98bd502221a9c351903b18e12f5608886a70d4640ec64d4ba184d605bc398808f02221a9c3518ba118d22f54068852697ab02643528225037a44c25d0c05f016a1bfc402878b195a2f520a3c099011e017c05a815302221a941368223158208841128227035e051c87486fb102a1bcc0478bbd1761051e047805f016a1bf440b86d9174200fc0fd8c73068e051a5d0c6fd102e1b64047805f18b22e841a3803d028d447e135808f02de017c05a86ff100a1e2c08886a70d46322c8829107a0763222882ccad191d413e0a984c7209d419687490e4a09f325404c906518f6413c4d0cc950132) (ReplayFast.packedGroup 6 0xaf43144073898e01cc0ff8c74898f01cc15e8c9e80e701cc2088415081e2eac2638bac87d70ae450242b58d4e1a948684073857a18a415e90cb057a2fb415e8629074e0af40a386a70d361a8c2fc807305f218b42e185c10b5e2ba47c28ae680e70af459290cb02221a9c3518bf7074e0af4047805f056a470c05a86fb0dfa205440b86e90e3a0af40a3808f00be1a9c52e8149000a18b403e85cb00e62a2215ac2bd056a0fac66d825b18dd0fae15a808f00be02d41f586d713410ad615e8c9918fa1b5c15a4b25857a18a459280d102221a8c2168bf517de32dc85b4bf5884e10b4592912101a20e9c15e81470222017c35386a3185e0c7c15882cb05ae314c634825917ea29da634c3a7011e017c05a86ff100a1e2c38590bd197a32048e24bf5994611e45fa4c53871232446458bf3068e422c23c87110f220e2a617c3a7057a023c02f8c2f084e2c9489082bd028e023c02f8c8318fa322c12e8c70964b0af431482bd085a2c940b8905e964b0af4592820f18a642941308c6898a7044435180d118a60c6c2138c8119ae31ca640c08f00be312e05a86ff100a1e2c6564b2581a2031415e808f0d4a2c9411281bd1902312c12d91309897034415e8c4a9903109c02f80b50dfe20143c58c8103fe32b46394c8181a2312e6258c6898a7109c15e8c53199e0ad615e8147011e017c66d82b518e302d41a385d498a70e9c15e808f00be30be8e18cd4964b31f41f5c1ff18cd0af608883eb22420af45928c2f197e3f940a38111233a280a617cb25081a105c20e86a70d4633ec6778c9b0a452c9620686a70d46104420a840f17562eb4291859f1936337215ec3eb04de044415e8b2502de32cc84c4b25857a0fac1379121011e044402f86a3164a30bc849831f05620b5c65f8ca7191e099405a86ff100a1c2c02f8c3d22963002617cb25057a0fac890814717f232fc6648c71185d2fe68b68bf9189e332461f8a02989f34045fcc42b19c12c9615e83eb21fe0af41f59121011e017c5928bf90bb202d46648c53011e0fac89082bd164a32045fcc05f0c46323c66490ad19fe098c1d690de964b0af41f59121011e017c5fc8cb10bb202d466486fd102e1e5c15e8cb107d644840a3808f189e2c94212904f239a33ba658c42d19f52fe615e83eb2242051c02f8bf919920af4640c14718e31a9c35191d697f3023c2138cef1992323c1a38263016a17568d186fc857b0fac13781110d4e1a8c2ea82bd02de42648498bf78a4e2fba15ec2bd07d617545fb909b226a32f25fbc2bd2126051c35784ff0e5f15148cb42bd8baa0fac047805f0e5e0af405a86fb102a1e845fb8bf9185f44840a381110d4e1a8c2938a038d4e1a946728c911a0a3f7c5018cf097f3167c89d8ce497ef023c02f83eb0e5e0af405a86fd102e1e5c37d88150f4244840a386a70d4a2fdc6178cc297ef17541f5826f00d6051c08886a70b3e33a42978bf918711cbe2ea83eb2242051c047811100be1a9c351872f17ee176405a86fd102e1e5c6298c830dba332c8e685231936331a629c6fd102e1e5c1f5912102221a9c3518527164b051c0478d0519222c948e68cf097ef0e9c1c483eb2242188c89a8ccb028e01bc35386a51922431c5fb8cf08e5f17541f59121028e023c02f86a70d4a1cbc2ec80b50dfa205c3cb8c2f19061b748e68cc70136314a617c5d507d609bc035814702221a9c5fc84ff028e1a9c3518c7123791cbe2ea83eb04de01ac0a381110d5e1cbc6178c3501ea034c619c0950136101a617c4ff17411cbe1f5826f0baa188c890806b028e0444353872f17f303d445580d28e5f13fc1d38389028e023c02f806f0d5e1a9c35285450e5e2e8c05a89a117ef22ac52e83fb06d60f6a397c6a70a5e445c48b8c2e8bab0fac137912102221a8c5fc82f921260c7c84d909905620b5c2ea872f194e023c02f8c8104ca02d437f88050e162fdc8c9813518651cbe2158cb08bab2fe41f581110d4609bc18f82d706360c8417c90932132426c8908147011e017c35391c7194e3e5c2ea84251f3e099405a86fb0dfa205440b872f0f2e147429491cd18762ffc09a819ca39b0d1c8d650bd871600541a3812717fd3e7e1f5909b1f3d3e5e1d38147011e017c27f8f9704ca02d437f88050f1642f41c751c797f20fac84d842d197a2fe421690930d5e15140a391978d4e1a8c5458a83223f141453b4f978d5e15143538c2d17e614bc23c8b2097f32fe47cb816f17de10a46624f9797f20fac89086110bb2051c047805f0d4e1a9405a86fd102e1e5c7cb8cc39906331466186dc9f2f0fac89086110bb2023c02f80b517f2051c35386a5239a30fc6508a870bae18942c98ce5084a3372650cc910852322261fc6a70d4631c25fcc3eb022232840b7816d187e2fe2652c34707cd32861f591210c221764047805f016a1bfc402878b0dfa205c38e81470292005482d4c4fa242324437d88150f42447a61fccab00d60b3c8b5803302652fbe0b7817119952e86357818f0a5e15145d04ba3986a098c6164ba18d4e2a0a4d0c6ff100a1e2c37e88170e3a32b482d8f97198d24862eb8c8087d70fac13881110d460c6c1978c6d02221a8c1f5827106360cbc84981fb1866328462743eb87d633241f5814702221a9c3518921081a149c35386a513423f94682841f0836465c8e349a18d4e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f343828ca1068e0e341cc8081003e04b2382c41b0d7a13248d0850c8223322c15e8c950836319c0318c1103d642d46168111174a1a9c35185270e021fe43e68c95083632442648704822330b46458c950836319c03181eb02222e9605a8b2581ce323a088cc950836319c031807316da03cc37f88050f1604446508347191e0e341cc839b190a0226027808882231bf440b871d0222320a15ec07316da03cc0348273057a1cc6069802d02590af66458c8f081e319c031807316da07ac85a842d08560af405a870b81ba2e942eac04921110af66458c89068e304464884c9081e42d42ea41eb83d6098c1308c6e83d730bc641415388564364216840d216a02d437d86fd0dfe1c0440a8817100a1fe43d0871d0e6e1dbc0a981eb057a307c6058c230ddb14bc21a45fd899232f215ec40d0856436405a86fd102e1d1438e842d017e09cc14c82270426004c0da814918e6132463b41eb885a02fc034807303d60ac415e85fd16bd0af605f806900e60af45bb85fd80fe007c09542bd817e01a4039812b003e441403f852083d70c84180842b21b2445463741538dfa205c38e8c8319163044648811189924492039c11120da054c0f581110d4609ec18f82cb00e63052097d179025e0cbc17041eb979a07ac0a980730222196432686a304e20c6c18f832f22920b820aac05f02aa02d215ac4170b3e33120aac05f0dfe2014385905d0241054e0398153179a305a0a9c2bd02a6432c3144153857a1a9435381551fbe0f842fe8153056917f615e8155227201cc0888427180600d481f917087f7314c604415582aa0af4314415580e604440aa8c2b057a2f340f5c07322e10556088906d02aa01cc60e82bd00e6304c08886a70d46149c039841701260974070805f134202d437d88150f4243ec60f4155857a044435380c508560fec0aa80fd17b20af406886a5018a1a9c08883fb02aa00cc11281eb01fa01cc21689a10bfa163437641eba38607ac63e46ed97c633fc1058c9e8bfb0af46688731081a0af466d8073085a26845fa43fb80e610b44d08bf7085610346098c1d183e306c12e8146857b01cc08886a7057a305c04b9152857b2eb408886af0d4e1a9415e8b25224241b4376809b07f617f48b04b25857a01cc08886a70d4a2c945ed809b1fbe0fec60d803502a92f6e5928bad057a044483680730222306c376806d18f12f36088906c8ddb01cc8dd42bd975a01cc61086a70d4a1bb45ed89a1179a44848d58be9189e323c2eb82bc97d3032c8908be920ce1a9c062811102aa00cc07b8bdb081a45ac1588bf719f63004647847917d702448814be980e6307a5e6c0730dda03440628bad02221a9c3528b25183e055401980fd044a43e45e64bdb81a203140398c2102221a9c352904f084a307c67781550bae00cc1128c8e964b19345d68655071216b2376c0c5175a01cc08886a70d4a1bb459289a117d244848d58c0502aa03f45ed870d085d2fa603986ed164a26845d68a5317d12c9606880c500e630840888beb21d2109459285d719b92fa606880c502221a9c3528c0502aa00cc07e8225179a2f6e7ef8bd8979b01cc6108bcd17d2175c5ed4c0581c6103406880c500e6308402f86a70d4a306c6138fdf220230741118ac10442024c6068b9b044e02d401f90e701411bb606880c5175a01cc61081110d4e1a94602906702aa00cc07e822523561bb42128c6917c7038c206814717b51bb65d68c0520ce1a9c062811102aa00cc06886a5044a46ac1d380e3081a01cc02f89a10dda01cc4d080d10d4a03143538111180a05540198225235603f4071840d00be31d404880b50df61bfc40a88050f421e2c6248be298eb034435280c50d4e04446028155006608948d580e3081a01cc4d090670d4632546488bf30d7a11e4488905098d305cc6048bff18a7175c5f946ed8dda024466a4c05874e038c20680731842017c613826b2272448485a9101084a3012625c6af186530be1338c6697eb2fdc0a34bad80e604445d6906d182d2eb6039811117ea01cc0888c2f175a30ae2cf906d18352eb635286af0d4e430c7ef8bad17bf02542034bad8d4a1a9c5fb8bdf21863f7c0368c2f04e6188c5d68263012201cc088805f17aa034c4d08bab01ea02d437d88150f42312c67983bd1855312e3118bf70bf23eb421983bd1a0614bc8484c2f97ee2f7c5d68263012201cc02f8411074e44d4602c9a119a92fde039811101c62fd68368c1e97bf01cc21689a10856109c20680c5175a098c08886a717ea2fdc60f815501fa2f7a5fbc07302221a9c0a38c1d02aa03f45ed4bf580e604443538c1b02aa03f45ec4bad80e604445d6912120da30425f6d0970dd12eb65fb827300e604445d690c300da0e242c591c12232323c6338c930126103c13383bd21d226846154bad97ee09cc03980c5084e10b42158bed164a2eb44d0826717e92fde06b80e322992fd6049840d00e6017c05a86ff100a1e2c0a38c1f1962419c86b8c00964b01cc08886a70d4a306c5928c8897db01cc08886a70d4a303c5928c66975b01cc08886a70d4a30746458b25a1a605524d0c17302ee30148338c228e0f322c1118c58828f017c0498c4a80eb429c3c4407380e6051c353807512b11a6e1918a4c850b1c1c14244c78d4e1a9486642bd99c23f7c6774073898e01cc15e90ca898f) (ReplayFast.packedGroup 6 0x42245b743eb80e644445b441eb82de020432c864d03d60fac6398c8b0d3605ec0bf82e517fe1b54678469b993a01cc5bf80bb018e1ac419f8c3b0efe1cbc1008cf287d707ac05d80c701021a6c0bd817f186e28fc1f5469b83d602ec06380810d621964326833f0d3606241728c37103228fe397862c903301cc5b48b6f16c62d7419182b913f91cbe02481ef8b86020a0f5c08100e607ac5bf872f193a1ac435386a3067e30ec19184c30d4e29343518a5703de33c23bfcc8b193a1ac45d947478e0202d234dc6b101020cfc34d82850d6209448328ba70e8e1324620877f17711d1e3538a4d13960c8c1158b9c8d3701cc3538b6f16c6148434d41eb810207ac39dc285186d1cbe61b870380923ea2142c04900ce4222111c04d1f5107ae66d816f011e01cc5b48b8316da2dbc03180e9081e06d405a86fd102e1d141098227045608a45ab8b67012a014c0f580ed015107ae35386a309862682040c6a501020304066816303d6305c60e8c0f0126018c1338285175a309c1118ac10442106c6068b9b044e010c09880dd183d0a1614090ef181e01cc5af81fd0bf630320f5c08103d61d1c142864d00e62ddc05d80c70caa30dc02484c70b4917ee0268fe6850b07ac0408623199a31bc0398b770176031c0fe90c883d71d1c04080cd018201cc32c864d0d4a0a1452981eb16fe31cc40c82e517fe0ae42fd8c8b044a1cbc3818cf28bf731cc0318cf5011e058c35186a5036a283c50586bd0bf633c40f8817f0e761f3c5d2914e94074564894479780e62e443b6c521187e2e2239ac15716ad1c1e2648c3f0e690a163a3808f0102058c32c864d0c4607ac6398cf300c6099c14282e517fe03e415c8703036a1b540f88cf10e761cdc0bf87cf100a30ec387876d0242064c180470383fa1c1a36ac2b901f2099c03186a70d4606d45028a0f03e2142c3cb873a850b33bc1c48163019e031c0bd818918762e946788bab016a1bec40a87a1222e0e641d8915d19a507ae357919f0cb2193440c82e501021d1c04780bb018e01cc35781eb050a30dc501870316d2012436a470382fe02ec06380730e060ae483a8b5c8e0706d403186a502c61abc3538a0b140a07c420183e30e7601543e78703016a04441e38f9c940702ec063807320ea2db2142c6590c9a206417287470102033c06380730d5e30dc50182850a42100c1e3915c94070a4c60c49a18d5e151403986a70a422e245c191a916c5206604081890d5e05ec2a280bb018e206483a8406903301cc290919717111d1e32690c314f90f4e1e984028e5f03cc0148021098f0f3404143fb81e60fea040c081085f2b0461b43fb8052054e010807e8263466405040818caa19340408131175a054c5f741318262305c5ea89a082632f545f74081a16a01cc35386a3010204c45d684c70e5e0fec5bb8cc70dba175c6558a03085e149c1c488190e8d10be214842e940703cc8e543fb8cb2193417286a70d460fec6398bff19ea0ae450786bd207633c23cbc7cf0e1e049a1fdc3890cb2193417286a70d4a1e5c5018a3f150e0fec2eb82b918f528fe1c487970d4e1a8c2938a3e9407196432682e5071210a42178a3f14060a1461f833b198128fe2648b99057231da3cbc6a70d461a945028a0b0992175c89f8d048e5f04c488344c782622eb432c864d01020b9435386a31906319c5f98c950572441c1c4903b098d1b5620183c70105131e35386a319221b5435e8a3e82630204861806d085643a413986af07d603cc09843eb8cb2193417280730d4e2da45ae8b770a420faa098cbdf01a5020604081310e5e1e5c0408131175a441c874838903d6131c66388190dba175c3a3cccb186a1abc35386a50a8a33242978b3c898f43a41c48bad216a1d1c5ec8bcd098d2f6687483890d4e1a9420d85d711722a1c26485d11882205c37e80b501ce43b23a3d0e907121d1c39acd050d5e151439a8d00975b46d42a1442f885e0e245d68cc719e233d45e6c6bd17812eb63578545081a07ac5d68ccb18ee34146208cfb00c6039c8c785d0975b1a9c35284c917f21cd461a86dd0a5e175c59e47358d4e30fc8db472f80e61a9c32a864d0d4a2dfc5c885d7150e14840a9d0e90b5904c6034827302a603d409890c301a643a43cb80730d4e1484455413182a601cc098879716bd1c2e397812a826310b40a980730e1604c43cb8b888e1701cc3cb8b7e8263054c04081eb216a1c2c40b873502621e5e034812d0e5f007c821413188564364034807316d206d409882b103e11c2e264842b081a1e5c3858ca519891c2e20687970e8a1c7426491d282a709cc03481eb00e61c2c5af8c1f181603cc07381531896034a385c27300d201cc38590c321d21cbc5c480f301a600740398b8900d201fa397c6af21d21514139806900e61cbc29084c901e633bc61d908501a51cbe35790e90e5d1c2e0f5842d02a62e943858c4101ce32c25d2ccef01ce30ea385c6af0a8a1c162649196857b33240738c34822301cc5b180e71705020603481eb216a01cc5b68c8b1822319c03182bd192a106c08880810e0a1a9c35187010ff21f3487a807316da322c64a841b1822320c35e84c90a1a14a47d5408180e62db46458c950836319c031806903d60204382c0b50e16323a040c07316da325420d8c6700c603cc64180690dfe1c0440287f90f16)) (q (ReplayFast.packedGroup 6 0x2048ad815301b2012482c9057010610bc2a1c6af21860f1c201442f9242329a06cc0070102456c60a80810d5e001c84980d904e21a8c18f818703160be42a29197228e22ea06cc00704e21a8c18f818b22b617f2040c0d9000e0204217909301e6423c34d442f800e423c2ea43e58ee61e7a06cc153010310bc00382710d460cbc18d80bb018e1bec1588081000e09c4351832f0636062c05d9093237e43cc042809300e62da45c48b6d083209840da8299044e085406c8744856b01cc5b187350a8502062178080842f205438d4081800e09c4351832f063602ec84991bf21e603040408299018e41d435885fb04a502060398b6916da09842eb80811721001e003807f80fe01cc89b8b5a80ff4504033807f017641b20a9c07316e502d62988430810b01840318bf08103024c03180730d4a09cc5c18111081e02d437f88050e6e07c40d781b5044a2db2003c0812242001c5d6815300e62d7c0428c13181a081c2c68c2482a7001c040807316be01ac07986fa800f054c040800700e62ddc078806b0df5084e0bf854082a7054c31490cb0101054e0038081224201ac35880f502a6176415a821704260f9483a825287cb03d4137806b0cb2193414c83e50676008400e916b05be05ec8b080870ba3170c8b24217a24242d40398b7f17221b540bf90e916fa0d1c0398b910bae106c07a826f0ba20a6411382170e961f3c3ce83e882a7001c07a808100d601cc0a986fb16fd054e040800701ea01ac15a81530df741d461b464582f6034a109c06b009a410a0a9c59f103201cc5be8c37068e167c0398b7d1706188c5c683a500ca098c07a826f224242d42e8829922fe089c5b381b302a6084a2e8c07306762dca15ac081000e448403986af16da0ad4039912116da0f9607a90aa87a706ec0f241ef881e106c6804007800e07bc31442bd817602fc29342b58092013c20441ef8102432c003c1ef0102001c0398b7701e601ac3578c370c4a01241e9808283df0f9415a85d100e62dfc0798081000e33d48908c8b02de176485a8cef174a189420a80b503de0af22e8c06100ca2ffc39d8cdc857b03cc13786fd0e02205c3fc87450ede084c3228bc283df4484645807316fe01ac0d98c59009a07ba15ac00701020ad415e80ad2242176437d85d70ba2205c3fa85fe8df741e462242bda2422c9461642b58102448485a83e5000e0ad40b785d9057a189437d85930d4a439405a80651172175c67646fb81e609bc03586fd0e02205c3fc87450ede191414c8227042e084c0d981ef009a175c632464581e605bc035832106020ac40f7802122d50af689085d9192a323c20d82bd0e1a322215ec0f30d4e1a8c03280b50df620543d0916f224201ac1cc839b0106013c64242b582de44842ec80730d4a2e445b6841b0bae22e42e880d9902e1bf408880b4800f02042cf8623000e331c15a8cc9057a331438e8ccc800f020435183e50c46167c89090b50d4e05bc0038c8b19de2e9466e8cf304c6019420883a5188d001e0b7808104de0f94311859f0bf2448485a870701e620643228299044e1dfc131878b000e036461e8c39212203741a383a5173a0e348bf87891852205c0d987450425036613182270b3e2064079806b01ce03644568cbf0f2e01241a381b30106084c1cc81538e9a1e441c6400784c6089c40c816f016a1bec37e8815102e1e843a28213000e06cc098879702a610cc61c83a521211e5e62e8247176d1e2e2cf842d00c201944198bfd031245820a9c263103205bc0a980b50df620543d081991f591dfe40c9121185a1dfc64746458102167c40c9121216a188c0b7870700d6191432a8321052617ec2bd878b0f2e054c43488ad187a03745ce48ad81ce03645db486981e641d240cc41721391e5e03288b310d2074c62b415384c603cc0b7806b016a1c043fc876f06020ac40a9916a8f17167c8908c2d191e409c3bfcc931912039c38ec3a500ca0d1c3c3838c8e0f01cc5b6811117062df45c68263081e01941a38705874a437a1f2c3e50efe331a1f2c3e519e230ec35786a70a8a33bc5e0852f1506142c53c43e581020f943cb8bef224242d42fd871d0e0e3104073840f0e091c763838cfa8e0b1abc2a291ab0d4a20643838d051922175c0d988b9223608621f2c08113424484456878b0b3e1c7438283e4915b098c5d18c91191e13245d0478b882e2f12382c6af0a8a1e2c3828cfa8f17039c3828c408e3b1abc2a2806519ca338461c852f11590f962fd8bef224242d432286a70caa02d437e88170e8a188c2bd83e519f6323c62e84c914ad0f9632a86450af602d437f88050f161bf440b87450e3a1bec40a87a10d5e1514890881914a644846488d0307ca167c67283a50719294e35384c914a6295e0d9821303a62a12529c6a7185a324c29791170b6a2cea40cc6a718c230a426491a88e77062487441eb81323e42040c08100e61cec5af4081810207ac40c8c6f193201cc5bb822303f2314240cc1eb0102331c31488190efd28fe033804d010520662168c3500e62ddc03390d5017618b439791808eff30d466584c90d5e1a9c664854523511db607681a28dab01cc3b6469ba18a44a21f5c0990d621a9484f822083d7020431486b101021a940f5809904f2088411281bd04aa00a4010869b211209e43528099044a06f41f5469b80e6) (q (ReplayFast.packedGroup 6 0x1f4c2994c918aae00e2647c66b0d12201c7c08c8b8d7e17e43124c898a06133a642c7b108a5320e3358688990309dc18d4c7d8886136a631c28d18c531462748c5098f7185c0694c798eee0c9a63bc2f9064d31d6356862f0d1131ce2a9857a98df459c3424c69852618a2633c6090d9931960de821e98a7024c0488c52846f074c11b4c61a2ce1a2262ec4ef011e02340cc815c98b320243d7845298af202c3444c538a9a177a628c43f09a1313e04a80ed01a5312e00f81de98931adc2014c4789ee1382622c34d07863f32621cb45069e06b2620c05703c930fe620816d187d31066208e7502ea3aa2620c17302de05dc73b4c3f82e205bc74c4c3d82f2053a61dc06108f220747e48126987319940f24c378ab217a261ac25d0646453c0978300985f01041d0838d17db2fb403e414f89ae053a616c0f31857013c7cd4c2982e60ae40904c2781fa30960bc814c9847037402280a0984305340a8810b09b51c1e2b08706983f130428f4c1b81fe04042cac5950b36198260cc6bb0a4d305e028811709fa199c6064c1581ea068a609c67f0d950d661ac83570cc1303e27d8402981b0ce435c4c0b8c2a1b2a604c0511fb930161e580829803104c3ec4bff80d2061c0694bfd8066043a5fcc3350d712fde1dd807d17eb1bc43d5843697e718743654bf1a0e6007c7d34bef8aa63fba5f4c18704e20cbc166831497c718242f64bdf89ce1b6a322c0690c892f6e06681a296d303d45b44bd9882a1f625b4c33316d12f5612486b8977b062c5de4bcd8ab217ba5e2c34307152f0e30580d297830d441c34bbd84fe3eda5dcc5530bdd2ede2148fcc97671eac21c4bad85521d743ba832497570f147e64ba784961ae25d2c34d1f992e8e33186b8974311e409346018f9e18025cec02903bd2e6e27e86b8973307040f34b9181c20eec5b64b8d809a3e9a5c4c34307192e1e3bd86ac9707014c076824b01512dfe364827f06392df62bb838696f3061c8854b77869a0e1a5b9c6ad06a71dec193435186a60d443304b6f82e21f625b6c41508652da60be81a296cf012c7d34b6390361f5c2994b5f81f645640964b5d81f604b25adc13516790b8e1cc84bc85b70b6c32982e2938b436c1c6415580d60552098c08d026120a607490fa828f105c0a3482581c6450a411c413222d208604991ac872f099c1cb481f80ca445240ec41921ad205e34e8f84902b16bc7ed480d80ae3f62397c0670e5d131e03684c6900b059c8ea48018822416a3ffc08d1779148603985208ffb1a7480f47fb87763f3a3f9c6a71f7d1a66331869880fb017c03e45e18d3e17822efc69f0bbd177634f85dc8bb71a7c2ed44d38d42134a267c6a1099d132e35084ca814302340504215812208520a4c08f02910e36032838c87d3024c1f4438b80ca0e2a1c8c06507210e3e032838e83e3018c0f8412780c2049a091c0610245049603081248243018409043e781260f9a10cc09104310fb604983ec8d7f1a7435f44d18d421342266c6a109991b0634e86c0856b1a8c15a47bd901a1ef238ac80d0e291f8640687e08fdf20744004751903a1d42393c81d0e4d006640280188fb320544e24795902a1fca3bec8150f291dee3be877a8ecb1df43b247418efa1d02396c77d0e591c663be87188faf1f643eb47b58fb21ed2395c7d90e551fa63ff87ee8f271ffc3c947e38ffe1f8a320c8290c811dce41487e88bef1dcc2fb47f98ee61ff23e1c7730f851eae3b987aa8f0b1dcc3c247cf8f9e1fea3f3c7cf0fcd1f363fc87cc8f831fe43e047338ff21cca36cc8170db11e0640b87808d5b2094356481b90461ab2400c81b0d591fc641086ac8db7207c3564641900219022fbc7f10bed006636d80188db31b6400c4b5782de325a59ec0f900c242a2592c06b22d52b06350918c8d871a743614a7d8cf2400252bc6a32069294e04c8ff4940702647fb49a180ae3f822bdc6650af507de03581f68bd71a942f542258132089210ec0990439087e04c821e84430264110492181323e3a369c6a30da51b4635186d08d9b1a8c36646cb8d461b2a367c6a30d9d1a4e331869288d3199c23444dd8d4e13722f7c6a50bdd137e35384de89c31a9c27044db8d4e136a099c0690265021e033808681530254054412d80d204b22c0c6650b0115f6332857c8aff19942bf446f8cce11ba235c66708d5119e333846688db199c23645ed8d4a17b22f4c6a50bd1020e03380828d2b198c34a414f812e053a0a6c0970299138e35384e281030f8404048bb80e6442245cc679200d22ce1aa8fc0915b01347ce4869809e3e92419c073172120660398b888feb01cc5c3479f80e62e0a3cbc07316fd1e2e0398b7c8eff01cc5bc477180e62dba3b7c07316d91d560398b688e9701cc5b3474580e62d8a39dc07316b91cde0398b5a8e6b01cc5ab471d80e62d7a38dc07316ed1c2e0398b8c8e0f157c01c47018ffe1d52095c06902f604aa37fce2702ae379a37ec06902f61c2a37dc17f03451b563d084348d3705fc29345fd88c6045a2eac53d02fe14922a1cfd10a4910be29e81a6856b1824368412f8f9e1dc206cc6b70679020600386590c9a0204833812e8103001c3518081062e310c04080d9000e456c0a9804920b2415c04185430caa19342d284c70b59036606c800704e21a8c040831f2126280c15a40d9800e) (ReplayFast.packedGroup 6 0x82c7444f4780d601a46ff806b026a43b419d8e3e9d2301ac03380270036045468d4e8b9d0622e447384b121121a3c7458e8903fa009c00d811500ce00a48798d189d17080c744c02700360454744806b1c913a26013801b022a019c01490d703ca34c40fd8e3c9d0719ec173869491cf22e474788e71a763a0c1d38067074a0e6c6d8868f0056006c86b838708ca34c2741c06d00d6019c03d8d7f1b7607f41008d732072363a69cc06d00ce34e47b783bd1b7134ee74780670d2a422c7a38d39874e0e946e648e7910201a403390f500d6239c7468e911a76082c1048e8b20723a0a473c06900ce006c014867921ae239c0f281d51d12080c69c51258b96211a6e4c06d00ce37241d38f6a9d3701b403483a71d3604d47674bad853a2eb288dc5c7070d30be1a18c2ea233417415451178196031c292511596fe16aa471d11511c6241425288dc91c7123c24988e2a22b214c423848b10a1422e06580c72115444606380b900ce066c0d58d6a9d1f3a3c45c51098cf2400a845c6770a4940366cd81371a7d3a3e06580c7211614947474ec99a42388c09a8e02824f07c484081269d7f009c00d81149d431a9c8064e8f907a3b243488027003639cc747810f22093a3e03580691d7e3a847474ec9907a01a473991091d2a04d4764510980ce367275fc1351d7d44160338d2e9d4301a47504e47818e032c2928027003604540338e471a5d3a861018ea09ce7031c05c81a49c8f391c013801b022a080c7394e4780d6009c00d81151c8d3d1e0368f46a2031dec41848899112066c43f50ff8eba0aaa87dc8e3108e066c46650f9826a3822874c90503362342845d08b0d2243a287ac11d11b943a633b801b005243a4879d0d703c935866af82011ac13ade101820b1d6d3afe03580671d7e35ac1018ed6a1df08ec14c487383a2075443950ed80d6019c7178e1d0406345a81cc01b005240e417450e980d6019c87490ed1dbb3b741018d76a1db01ac03381fd04123602874c06b00ce371c79081fb1e01422e33b908aa1cf07fc0fd8ee4a1cb073c0ea858111cd437e036806b0c1e16aa86dc1fb1b8d435e036806b21ab15442d450d3803600a40f250d187aa021a866cfa7004207da864c6ef0f1a0e9c1c5800900f9431e32d865f039943160c0812ca1570d0c1ce838a80930124855506b809e41aa761cec303fe3b02860c0cf017e06aa65bc27b196d42f633f86cc838f071c0fb50bb899205225ebc17704d62f5a85bc35d0cc142d613081f0a15b05cc09350ab81d6020a854c2150e9a1fe42ff504fa09e17fa852cc790d1532f66218fb28e6301a439844cd899a1f163e2815c8f67183c33e86ca8aeb012c826445586c61ecc22a863b0c7e15d482e82aa8f671ecc3db87e30eca32f284fc63d055942762a6856ea13718cc31a9026a13319fc18586cea12319ac3424ccd89da333282cc551193d37ee273850309952f3617e83269197026c04c8bcc91573c1c78885d71e35229e7ed887d9bf6231443e886d20b230cc45888a7115620243f7869d0d3e232c7ec88be915713b427388a11c0222aa6fdcdfb211f19e4845c5c10d29295e278903492270be4484c67d14ad240e48189090a06244a844c6790d2942161c38404a0f300bc0fb50758b961a52619c4fb186541ce3038626a0db0aac3b288130d11419604a801d013200bc0f28252a0bf12b4233505d8fc61d827edc2f51fb5416e14e82aa914f3df424688a6a0b3026c04c85f30bea22fc5dc88b6a0a313cc35c504f8f9e453a64ccc990d59410e33286b89c3f15342b84e118132384482181571c3d410e04a80991bb53fde21f84529bf737ec4204e018136025c27a8ff69bf721f4016801d021e030c01781f7016e3e9c7f28095012e229c08e8dff1a2637ec0ff833b1c0137ee6fd8dd102ae37f281ac43d0912114a813c453203f0aac803c7650f6d3fde22184e09feb007401781de9fcb030401681329fbb160c3304e118132025c7084fdb812a02648964fd9813602645f146e78cde0b0c34486e710253f3e01e807d232a1ffa642cc850db53f2665984509f8318243144fbfa36641fc0904fb78c6218ec23e4fab8392072c3304fa58f8e1f4c29a4f9f812209648a74f9d81ea0cec14c4f9b81f233b27cbc09308321f627c8c20b1e313e3e07a8f8582fa034a754c0f502fe034a74cce550766394273bc26d047639d60de821c9c4f05f46794d0582fa09c41998314904f209c4034d039f161a1a680c54d0ae92fb65f6838a99ff37ac09c8dd099f713241f34cf58bae0fa2679c271062933c604c827701a533be07c8dd299db018485d4ce980b615dc0f24ce580b600e2670c1b3045a45ca66ec6810cc1336e14882f5014a0942114c259036608a410a4cd7883e0e32669c16721820492668c18304ee0c52667c43d0906114a666c43d199920be3eb882e999b120c36184530f6220b2665c4f90d71332627c8466822f03f40a64113822e007c0894cc786ea11ba662c65b1fdd330e221876a9983110c2334cbf8fc21fb265ec2ad0c7a15d2659c7b5103532c62818ca789ce14d2652c4f5088611a2629c5f118a5134e28584d29947110c2364ca18d4a1ae264fc5c91fdd1fa6221837f08d9177e3f887e90bbd1d3e3b9874e993b0dfc2bf4c9b8c7e0aaa64cc72d02bd325e2a985e8992b13dc1fb84da9927)))) (q (q (ReplayFast.packedGroup 6 0x14a42978e731c49381e03680671a4e0ef47338e4300d2381c0ba841301c6017472f86d49c8701ac0368e4304b609a472686231cd1397e036808d012637941ff8e5e8b5716ac40b4e9b8eca0aba732cd211ca60e9c72a4e63902e398c2d58e549cc7398c0338817074e16ac6904e63902e01b42d58e529c2719b43444d4da05a1a1a40bce9d00da205c6a68e63077639826a6c3ab074e39aa40bc06d00ce205c6934d33874e3d225acc3bb1e8524b61d583a7075a3dca471c6770d25215e3538526833b04dc0b3819c90a740ac82d48378056006c3338665070d1b563ec86d48e731ce43b7408181021e5a41ac4e91fed06e674e81b88b57119475f44778c6a0aaa1dfc80905c71d7482d42bf857e0eec1de8f6c857f3d941df8f68837311dc0dc806d00ce349c17182be88ef06e403680671a4e39841de83bb07663d1c1cc806700da349c0348e071cca398c29e8e25026a399c729869100d6390c43084bb06fe214442b866d0d0a202440387df0f723edc0fd8572856f384c71281571bc906e60dc83a7075a39b40dc83a1074e0adc72d42bf80f6214a15bd0fb1d3638ea0dcc0671a5e0b8c1cc81b90b8a238c25e8d2c8373019c0358d1b00d2344c690805d1a9a345c0b38f1f1a5a34ac7a3883708220e941cd80e70d220adc23b847b03720d2415f834b811a024c68383ff1a510d26033806b1a3609a412d8d330c46347a15fc1670e8e453c3999077057d06e60338d2d1a421a445ac806b1a3606c40dc81b71a321f7440385770ae61a1449642bf82ce07c4158811d05e20c840ce41b7837206dc32042b780ce2d640358d1b00d2344c02e883512160adc15f82670572438488190dd002a0e4215fc0670b5634ca15bc26921c243741c8801506960d2488182bf056e1a1432088069e3f04dc23a88509a9b14f440bcd2d074634aa2d5cd23102e1b2448742e380ce14a42d585c51a9a3a741718d2c9dff1e3486e8fc721c200340914d4d8a5243d269cc39f1b5531062a685f10ae12ea62a8857a96fb1ae419a82f28b5735345d483ab074216ac5be8d3900d600a47ad8eff0aee310277fceff03f63c7a5d4c5c521be34e484545ab96fa34e42e28f6b17523ddc86f85aa9eef0eac8698f7697533dac1cc85c51752445c88dc3a11ebd445e0368f689ed70e642e283bf075a12f42d5c0cb018e01b42d58f6aa11701b47b24b7d9a722df48459115875a39b2888c75d055d434e06580c70b55422e5be806d00d6390c1018e668b57422c29245a78b56193c2d34b7d9a722df40368e6096fb34e41d08e5b16fa0dfc87d90d31c7543ee03581fb1c892df61cc83a11cb601ac7228b7d03f638ea87ac5c521bd435e1d08f3e96fb00ac00d8b7c9d3715dc8694d39818e02e40d290d7077a0eec69c83990b8a12f474d886110a219b43458809100e1d743dc82ab0c7e11f2879c66b0d7d43a61fb85e8a1cb092414c50d78b8a435c86fc4a30916242a86bc06d1a72019c6a68db6a1870cc40d54d398b8a34e403383a5074e0e8c1718dcaa11719f486f4dc9a3920f9a69cc39b074e0e8c1cc80671b9234e46d65039868e0f9a7cdc16d1f353726015801b073237242dd83869b930e8c06580c71a9a372428f9015994a3a76013801b021d3a3e4048e478eba0aa26ffc6670d72031c05c8067004e006c19b82f5015205346b2cd171a0e055c68a4d4d873234e62e284bc91a3031c05c81ab1d2117162e085c491133a246ca483780da019c69883a51a4d171606385c5017220dc0d588b900d634e444488d1026a353425888cd21da119487282af0eba1dd4194828104163b0a6a6c8d1106e222409a80c70b8a02e40d58d4c9a8b1ebc3e98d449a9b009c00d811521d93516276853491a3222469c80c70b8a02e40d588b900d601a44688e81040639e2468c06b00d2009c00d90fb0962045470782031bfd222669c80c70b8a02e40d588b900d2019c013801b111234dc87d84b1022a344a444c0c70b8a02e441b81ab00da01ac033888905620474468890521d244446af908b057244546b24889818e171405c81ab0196019c4448d6b2116437c29248899a72171441b88b921f62224258867b21be391a69cc0c70b8a02e441b81ab1d1e032c036806b00d234e484585251d3a40548748d45023a22242d485ab0cba1b241724d4580da01a40338d4d074a351274ec06d00d20ef41d38e9d026a3b4280ac06d00ce35b41d28d66906f405474788371a72422c86f50159d1e20dc88b8d3891cf19dc34a483791721714240806d00ce214c421884709620f6c428884b06be10f427684510f5e1f4c80a45c591721204036806711ce171434882e710a620ec14e8837108e12c41ed885110960d7c21e84ed08a21edc3b2837710ae34ee0ea82a8906f171447382e711721a44747866300da01ac0338027003618b4312833520720a4c86188370d72074427e81151a320ef471e45c591ce22e42e284b1108e170469d45c58b8a422279ec04100fa0d9c3c086ea8b8b17144738e8f0b9601b4015801b108e0e9c1d985c7070e3cf22e2c5c511ce211c033802b0036435c88d8d92a1af3a3c0368067073636527a3c06d1e8e0e9c1d98e589e8f01b40338d2707363492748c06900ce3b22745c7d72061239e2e088e69d130e9c1d98f3c91cf22e4013801b1d06239c25890890d1e04547458e911e8e) (q (ReplayFast.packedGroup 6 0x15c2747c29d1d1d482e40487c71ef14826155829d1411481e0cc81931349481611e8628a40746ec34452018a16132a8ffc82f0a6544a604d8039021e44a28fed1fd15d612a44d251fd8946129c4bd51fb8482102a8fcc505164547c60c991f0a3ef1f4c8184c578cd6315a8fac2f517451f863f687e1213947ce07e810e919b017446651f185fa31e28f7c4fd23db0dd4087846ca26f19b489b4e099c120ca2649c7c7192547ae14e82aca3d30a041945087a10e1a228f3c48d16012cce2418b328ce719cc17e86c0a3cb00d40118114a3c70d745a251e198c618a28eec42704f247728efc67d0b5947761128037168945e68bc882ca3b7126424e8aeca3b30ddc82c5069830241a28ebc68923ab20248e9c75d0f5e44ea8e6c63f08a51d7e3af905aa3971a748b651c990121a1a23bc7ef0db620247fe84770d0d47162de85512389471e8ac8452869316f41a451c58cf2168a8e1cffd055d4706281850515f946fe8ab91bd83aa46ee88888088ff714bc36a42bf857e1fea8dbc0e919a946d619487770d0d46b62f88ac2a35740243e851a9804607928d1c6430d7146862138628a33f171c2bd519d8a0a14d28cbc5cb0c59465608c847ea3270de4205518f8f6e1d9482d502d853a40b47be518d833231e663c8f7ca3030e0c0ee857ea2ff17241bb83daa2f3202c8ab51739ffa0aaa8b8c17901a545be0e782aea2db1fbc404915699a70184669516b8d3a1fbc4049090a2cf125c24c8af292d706544b5515d9ffe0aba8adc45922b3401c1575153838609d4112514d817a02ec11280330299452e33b86cea293125c24c848315bd451e2dd862ca28712344c151418cfa1b3a89fc1790351177e34f85f10bbd44ee64d84528bbf15342ef5139a2ce1a2a89bc48d18c1133627584cca097038c82550c981c64322761c0f1010d3ade75b8ec2987705d461d430784c60c1a89ac41f0bfd20a620a8828828f038c0a343c180860f025eac06317a944c613790cc8f270eb43c950bb82e242ea896c41f071d3e3e1388f8e89a711042694c8989ce3222890c26322e5208e07388229043106c410481f84ca207a40ec0651039417e27c905ea07f016c81f4f73881e3dca7b6c1851ed9441e0c28e589a0317c46804cb7830e32da862c1032189333e17e87fc96ff062c5bf4c1d89da333a5f8c0f317e11cbe075872e982303cc26347ff81ae1ffa3f9c0730fe51b5e04786a50d4e024c60e8fdf0122304489086d7220d00ae063806700da1e2c35380cb0d4600ac2938818829f06140a7492184ea2482894c34f08d9445e216827901a544562148c44a1f712b42a050f5837607da872c30b2179437e019801f03c9434e13780ef21c9434634082e1216b19742d4508b8cbe0b8283fd07f00f9148e216818b0d92148a6e5c1b5216911a627c8468925b0e9c69c48158d0215442d142bf857e20523fdc2bf1b8e1fec6e542bf925a0afa825c3bb0169411e0258fa2a07f08ec2bb8ff7837a078a7ddc4f31f6f110c26e4f9f830a045a098c0dd082a04c27bbc66b208e1afa7b9c34507cd294e0e18a528edb05ec3b64047808e0ec42b5836698270c6c60983149edb109426c85228abf157c1fa85e89ed701540544f478912123c24a8b149e3f0d0c2088045184604c437b811b21ba0e2a75fcfd3034539ce07990d09cdf021c82680bf120b008c7e648f3920a23cc24688ee920b126424389049cd313f4236443f89d210fc2284e63865e18b272fc6bf1f061a22371c6e30d15396626c903c9c9b45cc5e48f9e906f180c19788369c8b11343304e4389f61522704c7d70ef1381e328865f05c9381632e85ac9bff05d46c2c479024534e669c83b3076e3da269ccf51077a3d525cec01b17392f5604881b50db120de35d831c902f13ec0d2480f818e02e40d147198cb611b2064c37f06910176064805d1d3a1c622d5c25b0b551e4e1d28d388e33019c7a38d2a805713fc06580c700d2019c01580270d4e1cec601903f08f2148448045ab84c236121a5c10f1c4903261a583b3019201b474e8e60878308c4050434b819201740368e9d1cb10d262a88fee8373203c34540c980f606e402e83a1019211e442840c980d23a74702405d902e009c00d904b0b560d2402e9115069501760dc85ab102e398c1a48dff08f20d7c24085af0d2201741e08793101e1a2c485405d9cc606e42d5834917aa0e6441b841d09f637fc0ba805d0e32393a02ec0670e6e03245fc8de9007a035c02e4dff80d238225eac34900ce1cdc0dc85ab083a398c1cc8837102e01ac034834b075a39b47048e4502ea37fc6f48401019207fc72740c9819202e45fc8bd5053137fe0338737073220dc01e80d70e32393c6ff8bf900bb01ac72280c90172017414c8623044e39bc13481309bff11847dd471980d607fc722434b80ce34aa1a4c1b90b56107473188170732019c1d383a51a621c641bf83490a523eea1a4c06706960d240348d1302ea031c05c805d0daa039c0748d172396347a38cc5ab074e398c1d28067102e06e40348d1308f210746ff80671a620d2434880691a2605d402e87191a2e039c21a87a11f2e1f64694808d07fe341a38cc481031e214448581430e32204c3454dff902e00ac00d8399070e118473185ab00ce0e9c39b81b9018e02e4294852f1a2e37fc0d545ab837201b42d58e611c0e) (ReplayFast.packedGroup 6 0x41ec0f4822b0edd4cbe0c1903c989700cc625532d869e00e295ed2bd14be127453652bd89324af2705ce2b1a5a04d4705532b82464ca600687d8a64f0a4c12a532584ee089239cc6a520de1ce210ac5d704294c8e6018006964f4a0c5938505167d3e6e23c8f9aa6430fcc201531f9e723d3435e8f4ea63b194494a53038d0236343304a0d941a295295fce8f14394a7e548850514fd2ae655c9302a53b4a7c94e52bd89462962955c2e12553041c33051c1817a02ec18d49d593b212644ea51918aa617bc8c8857a9b1b0a8c8e04b1593ae2c5255ccab91b19470615280389e5f19ac95f4e5f8cd6397a584d1c116112c5695592a9257a2c5255cc20503f235f2495c92b123a1404487496592ca2ae255acd9f1e5e07fc78c46bf8d7e19cc503850314092ace32f82dc955b2acc5568ab5092e2b1a559cab3093a12645534b0995fe142c58452cfa59e267428589929347268c873c5011335363678490e71b194c6e02c8114941b0bf4506531981fe04043305317854a0b7298ac17d06354c4e9868f0904063632988c29d140d404680886729927140c64952a585e64a92986c201041635f28bcd17921e52ae655c8ab492cb259424389650942259a984d309090e12844c84ab1a61a121c250899692cb2ac424a8964a613261424a8afca60f4c24983849f09122b7a979d2f31f652ae655c848912dd4c3e24e84a913054c3658184951315275e986849d090e275a986c9df09222752985caa109222ac2984cb05131a124c56a530792fe12144cc530587ba484c7d3529183ae4a42781cae507b13bf617982da9dc73b8c77e85d71e05176e2a685daa60735bc76d81ff1dc94c0634085a4a5ff1a7434f8b1ea5fb0bf419252fb85d21a5297cd17d08694bde1de8b64a5eb19ec91c52f3884a310a978c67924714bbe30b86cca5db145436852eb965612544d252e9891a4ba2970d2e11efd4ba62538994a23344642b852e786ea100a972c49513554b8e1b7846ca5c320243d79034837306e42b84c578d86315c4164e1f8be2387a96fc3e109954b760748432a5b7183c31241b98fc606e23f0c7e10bb94b660da8e4d84b2393296bc60f24613e2e2fa85f113cd387e3428f8b1c3d4b56250848713251eee15587bb08fd4b4e03d820c8af3026c2bc52d185d2239a7d2c4e7091e3e947bc51cd8936403e36d900f0f624732808d01123d54b3e2818505132117762a685dca59b07549664fc58d3e3f12966d1eb20ba387a965c2af25931d7438952c7884a147a962c427216e2d1263bc4ff18ee452a961c05102294b0613e81c6a57f1a247c186c0a57b129456a52bb8fde322e4158c8a9927139c64984caa5730f841af8402991719c42828c8aa5434a8427052b7817e149295ac7ef10561afa959c1bd25354ac625091d6a55f13fc36752ad83360ca266ec6650aa2337263acc750eca0aa431c863518c14aae95592a8961b1a8434f8b0ca557126c24f8aee962f2c5c253898e95672acc2518aa0a55326a44bf849713194a9e1f78402a49b01744235149a49a452494f898d1e8e2c12926d2a9249a4a9a954caff162a124456752a389ce4a8a953caef090a2cba952c12d05b54a8e560850119254a862128524a53f129c24684a312e94a7694e849509522b6a94ec9790922264a63ac81318e94a6e136821ea533194422d8692a52f142c87952958b521694900c42b1f993dde282848d1eed470e22092008ea7470c3a952938a0a14ca6a2c4831a8940c628290308f771d743dd47c98f7a1f228b9d1730c5e18e48365291a2ae3e367c688090c7a391a88cc63522312cb65968495134d4a3e0ca815aa42f485c394528d89f212bc2a0528b8882132a8fcc50323f14a260ca8970a43b064c90e52878d024a162ae8660a507142c2818b2ea50301ec0a1527f8cb6194493f4b298cd619b4594527f83e616b28dac199236945ce63086db0c6a45ca93ec37f24231544908527b813a06b293cc8b30b4d494e8dd868a9a03494c680527783322f3293ac4f5088649ce02d805708d949c627584ef16112eb617e8baca4df16cc8ab4d038be2340c84e526d8bea1fba905d20b0d093f167e2909ca4d7142c59552698bf248c2933c487166127de27889f6a44f13c49135265968a498e2138624a4c313ec2a0525f88f237b2898c0f32261407e80f8458a4bb07e46ec525b8a0a1afa92cc4bb0a81495e0e891ea970f18b41408b87065132462c0857b07063242814c2f9205149562d7862ca3cf479c588516b8be216cc8b55253a0ba0aba899d1330c59494634082e0a31f463c60e42ada4560ab28f4c7b70c5a1dec8f4524f8b8e19ec25b8692a49b121c24e8adaa49703d45ed8298a493075c747ce8f1ef9491e80f9034a48b13c4921c5f1242e1b6a920c1d5055d48fe0e882aea47b0abc155863f0c6a115c2b58686a47719dc36552398966400a91bc5f90c5148d62d79233850218aa918c5c30c4942de1ad90b6a45f3a6c356522d8b8e1892915c1cf243127de91089f6a453121c24c8b2aa44f48845a6522583ae0aba911c2810c59488624c91d6a43f19947e951d7a136475a90ec2fd0ebd486e2e185a6a43315442dd857aa42f07548e152159936115a6a2c5051a8a3072659ccb308b12d2e21e8c8496672ccc5a5521387ae013c1ee52118b763fba907c1d5241b1a7c2a685f11f8a))) (q (ReplayFast.packedGroup 6 0x22bc361852f0f5a047489247ad80d23a7a373c0c70172430a176c8af01961b9c176811d10791b9e246938a85db0b0c06582b100d20bbc74942c38196152c17686e7023a23ac2e284ff0d9e0be433a829d05860b8c3b446e7915e017442384b1231e212a320d00718390bb624080cb0cea0bb4745886086970be495742ed81960bb408e8dfc85db032c14e854b023a120447588af1efe1b9c404880705f21d743dc86cf09fe326c7fc40cb915e032c06380b900ce0d2c27f851f0b8a19040d587ad090220f441d82ed10fe22340cd866d1ac6421c1029202907720f41a584ff0b8a22bc3208895018e01ac01388c11efe204c3bd8e1d20391eb641e806900ce009c00d848f1c16405408a4641869613fc2e280c70196147c02e854b115e19043d68881107622347bf88090f5e307466188828f5b1714457883d11d601ac034830b05ca0a6c460866d2701190606380cb0696147c27f85c50972110c27a84bd004e006c8f6434b8a96210c41e88af032a190405c80c7035601b4013801b0f5a11e41a547ad8c8202e406381ab10c6152c41e87ad00d2019c73d8d3704060bcc3488e8090c701b403580691cf211e475d47ad8f5a210e84c88788f5b22bc24780c7017201a40338027003606ac0878e0a8d8701b40348e7f08f23b3a320c54b115e17143208861107612347099099102223cc42146418b8a2304457848f2711152e47588ed0a96228c3208481115e384c4038f810d0601b4035806905de231c28286c31cbe0be42fc8e0505c9190624088af1c26201c7c080cb018e14943d6864110c604749bf47ad890222bc336806b00d21eb444882e105364e0443147ad9c26201c7c0805d00da01ac03485050d86397c17c85f905b6486c440464180d6141474886c28a9723b4457854b121617143209059004e006c25881148c83152c428854b121623ac02e88dd20ea152c476890b0d22031c05c81a5115e0654876454b9d3a240447688eb115e01b40358069110a19d414e811d00ba23442e285051d0e12c447f843d183a380c5df87ad0d2219042a585a891a32404442811d0196031c29288af00d24dec4878e94910b3a7448088ed0196031c29288af017222149bd81a500d2441471681351c19221606388af017217142828885123a06ac46c88d103361a44876491d818e02e4173892a921f0ac41774901915e218474b85c491db3a7406580c70a4a22bc036806911da24044878e9d018e02e4034806710a20694705490fa70623b474e80cb018e1494475890f1216017480188dc921f22bc0368069120314147d848ed9d3a23ac48788af00d2019c431848f1c16063c47689311c26202440887af0fae307447f8ca51202329c48e48ed80ba400c4764e7d88e611c42968e7c9d233a4478b5383a70622ba9c5c48f10c13a2e14e906c9c3b0be495248f38fae4092475c8f31c3a22bc4758669271621447458688a71720f49c4cf7f1d173a2c408538787c217a2479c8f311d54e1627b84dc91e722bc24688f2a6fb188c1ed4e1d915e23ac9be8e1c91e7017446e865111e54df69be9383891a129c428537d8cd21a24404875d20b64df270ec8eb0cd238729c0c4a720d9387645780c7017201ac033802700363a5c08781a5094e065468b920303f638729bfc48d1c26204438b8195027923ce240876b11e54df633f8878a6ef10f423e4e9180d20ae474a492b834a3a42480c8af125614142818900a0b301747434e9790c6141442848eb8cf223aa743c8dd0a0a23b2475c0cb018e01ac034890b26fa23ac74693770a4a19fc446811d10c123ae9be886100ba23ac48588af00d2019c00d8029091e4dfc69f8e93040607ec74b8e87079e41640f2537f92160474340888ca6fb1a041774dfd90c222bc06380b900d2009c00d810f034a06546fe537b926214144854885910a1414448537989e211629bbc06d00d63c3c23c8f1698b331643425375852618b29a3c8091fd71ebc7f547198e3215fa973c37b20b10c1e0b783068bb717c42ed45dd8be21772938c4fd25cd47762789270a13b17948ee43c18be2427206dc0db07814d1634e9344a1931a749a34cc189ea330278fc0611e3d1d5e0308756986b05a461a4eff80c23bfa5f6c3b3008201f2402c13521920e9c7e38805002a00145f6482f8a6620bc809537389f615122adc55b1f994dc633b86cb04fe452a9b7c04b01054bbe33e92eea6db16bc96d536b8a2e15129b4c4fb18f71a8c35c46158c2a31ea9b3c61501a54556138915499971a8c6654c0b8a2a302a9b2c2731d51476e187830d01a540960cc90249627476c56984a31625209e41390908ffb140c3fe53638bd624842d65361812a026c204535f8c2618aa9aec6510ca604329adc55506e63fba9acd32d09c14d5e8498006a6ab197432782de91bf125425488dea6a71674330535183160c6a9a7c6810b514d362ab81db0af54d2e8a985a52693181c99cc61304492d8e2828b62a617183499c862895474c2c243849d154507a63b881e90e694d1e34f8a9ca68b1a84545534386e6111423653418c0e17aa99fd1c103554cb604d932c8e731dc400387390e954cf605b80c305314cee07a81aaa6630344998533984da09cc2f553378aa648643038e770bd54cd6027904ca323154c2bd91912667016c7f750738b7641ca846c0cd21194cc605f829883d3) (q (ReplayFast.packedGroup 6 0xb3c1658417068e035c01e88cb1d0a3b9c45f816d01f221b41318211212920be417879d05d101d606180b7003a00bc14c8074905f16bc844479d8b5e3a0c453407583be080c10582091db1009603a80250f3a23142d792110aa24d3c34080c5013602540458031005a007404c80970d2a0b2c163932319ba4a6408a8d231a0e34746938d291a2a34ac0b78263082e0d1c382402580ea16bc012879d816e00748ec8082804b229c06280c30182009405b83151bf243544848679111e0bac46b906312651e6e06180c110fa0c52271c653216913166eb856b1bc501d603a80b7003a3e9a03ac0c30182405403a84c50d020c7a262c4e30f3a1e6c03a82f9202a343406180c10b5e22c418f84c51d060c6a262c559013602540458099012e24cc48d892f121a11d423d84791b7e34446ac8d8b082e0d1c2eb816d098a373c2cb8c331b0624a41308705105d22c62d785a900ea40546bf8695202a138c3ce8933123630cc49485031b39138e03a82f9202a026c04b85af1c0230cc45884e30ca2196c2d48d7f0d2a24cc4868929199a23f2458d015186637223cdd015018a03043cd8c330a491e7680a8d8e8f371e6c060802d02591e6e686809b0062007404b8d351a96351c264841d068e0f9c3cc90dd07220e342388399073e344c6a48d43013f11941c34075a02a3434032809b012a022c04c8097118a22c47f28d41210630fc03a8d351a1234f46a58d47099210741a383e704c61e743cd83e517921c8418190bb013e004c890470580ca037438248b7a1ba0e3240ec7911c5901d62d7867911623f946a08095005a026403a8d111b16098c40e878921d633846bc91871a5d207604d8dbf068e105c04b8d59012a344406080b7006200742d7838d07320e7c6d783871c2e229c0d581571ad501d633c809b0062007404c841d08f201d46c48263103a0e441c78343073236a41c38e011c2e240a40ec09b0132362404a8d0f0f1243ac6708d75101a34a203ac095012e20743c490a700ea22dc68580f9217501d604c80971a9e03e403a48b7903a437420e817300ca022c04b8263116e438406e8d569a83026c04b8da31aa2420c6a088b71b49420e04d80950cf200c400e85af1b924bc470b90849b9303140608524916f0d1c20b84c91b922072458c5af1d06030405b801d005e079445b8841113216d40ea889d25e222c40d5819b1ab9418e17e8d90a02b24242d7901520c6239c497809b0132361c6cb860f0bae368203ac099012e353c69e8d8b103a01d485d50638b5e183c061802f20c6169a80ac67d0ab24052686cd0d1189363e06280c10a4d35fe06180c12105343604b8d55012a3434060801d013200bc2d78d7f1d0607946b98d8f049e30540ab8d669b1f4cf41038d8e9aff030c01781f71afe00740fe81e51ae5331e2588cc6a6ff45dc31651bf8b6646fa9bdd1bb22ad4816304920505d90a9e01b8035054d41d62a890748e3313f41bf8718a59b17c496652858d4619f4942536589de13c45365347806a1124495cc471256136a9a0c6ab200f16cc80352cf89d613bc5414b4189de2d02957c4ef09d62aea948c4811c3a0dd494e528987de143c26d4bb98132026c5dc521b8aae076c64e42a185420aaa901c4ef0fdd467e5c5919f19f947b633186670975467e1d38ce6a2cf0e9c6714faf89b23eba8a2c6b3081544962088432a05719bc81591eaa23307540e889f2a203074433286672201441684b87bea20307544f248a38bea228a678c18b19e143ee0528254a1e7038c5f64fc58be23f12861caeb22ce2b425bbc6650cce2dda7dcc0cf1f7142ae7c68624a0f312844ca49a3a59e268c4d5507591da16b282cc35b09aa2d12824d319007140ce16e82e1030e4aac0964f9f988e3e7c26d48a383ae228a80ac6190b4540362e092daa00f07544514ff981e206927dbc4fd06fe119a7d8c60f20913e3621693649d9f10b42128c36853f0a7c15547398d62093439c4ebb8cd617d49484e9f8cce1a9c27a86b89d2f140c8794e958d6e0942748c1d5139d3a1e991834f000d3a063358d029cff15649a04e7d81fa040426e4e798c0e30da559c651156538b60b480e70605387627e846e979b44045e64e1989e21fba70bc4af0d2538366f58e1702ae38aa702ce2f1bde055c70c4dfd83aa07444df4df9a0f2034a69bc03f00f9329e806813b026a3a4a64dc0f90245315e27c903297f73eac10e4bbf9cda0e9c7334ba186561ae2564c07f0e39259e23a84aa926300f403e492b830a053248ec1892215243e02d803906e6079a485c415083e37e23c2c7850df124060268fef03c923fe2a8919e91db070c13a81f691d7012c08a48e3833206544b348dd97f64a2456440b5874602d246cc421082a14ca468c4210c09231e1fb8c46918313cc28884dc9147228c318911891473e34343489589e2475a448c501194d2236207843283cf016c0f34885891a315a440c4f921f521fe27e840a90f315642d2486389d61fba423c2f52289210e2598692907b121c9a38c82907706940d184fb18191eb60bc814d004e313a373c41108ea42aa110c417068e0e2a0e5c221043a072c2f446c38206441a196c32d0d7117160ba8ba08a97154c2f542ed8c1217aa161c4f51f6d032e451854b11d622bc036806901960b0c17685c511c61a5c27f86cf0dce39f437385c500ba) (ReplayFast.packedGroup 6 0x24bc6f54c1f87aa3f8c6eb8d351bca34bc294906b010e378c05d80bf183e3dca69ac59324b934be20787a120d6378c1cd84308fef096c12f87f71bb134a61cd8de3009e0e648264d2381e208146834d1d865e377a099c1331ba134561038ddc9a273f3405f80829a232ef492f4cd7844607e46eb47f78b1a37c23f3c0f10b86021a3cac33b1bbd16e61a18de2808f08241038d071bba377c3ca8deb10d2378c2fd8dd70b72019c0128f8d1bda0d0c3618411067630540bd8dd108f20e2c3c48781008d16e63ca8deb10d2378c1a186c31be20a2466b8ddd0f1e17ec3f384c50b721a0c8b18dde8f2b16bc078838909021e541eb80868f2b013c7d4475981d210da361c3a707460e6c6838deb10d2378a196c6c31bb203a43ca87a10fee437420f83a7065a10da283c2cf1bbd0cb61d3841f100232b41c787591bce141c1968dec87f7099485440ab87f617946f88ded084209b414c823b0156375c6ec81b10b9a09a42ff87f7222607c415882e91bbd0fee1368299047602ac6ec8dd7044a07ec1fd8d068e1b109482c40ab9bd21c340554d0f91da34361658dde815709b40e193491be210548a985cd053208f45cb8b931bca1ae41fe8de306860e6c1c6878f21ba1f3c3d285ff015610ca685c347068a37946f183c7011134261588ddb19a2374a670c1f91bae37a4361c41f01d20a246f781ff1a0e3f8c1118deb1baa24bc1d187a521ba0e341c783470eb211c46f386c31bd9333e20a8de8999b17342ff4bf18b3e162c6ec8bd5840237ba40fc8b31bcd1b0e0b381651ba61b0c6e8432d8822207c12f84110bfe180c2e686bb17aa058c5cb8b9306823ef427b84d91ba605bc0b2816d1bc237546e8827b065a0b5c18e47598022097c074841100ca3352144c25f01d2104403283a5041608041038d071bbe37646eb822320fa37546f081690512335c0088cd485131d645f882071bae082c6838ddf044637541008dd920fa37840b480e904be0a24113841100ca1e3c86e87cf21c244d404885cd14a6376a5f8c20b0402081c6838ddf1bb2375c111907d1baa0c8c6f04bd5871a43744e2c7a525b9207e3ca87a125b91d661d284110eb21eac96e412b882237a2038c41f012209a4031838d0f121e3c86e9077103e0ac4038890b21c101c606f80711baa2f5407b812a9217058c88546fd8dfa37bc40ec1fd0bf6375a37ec5f7073230b46f183cd1bca242c1a189c5185a378c079809104d2018c40f841f06860ac437e8dd51bbe2fc46f0808707320e3440e8de88b1316247ee4c3f8c2a18a25fbcbf71b5a0e9c7ad4bf787360e846e142fb8d3e0bea5e6c4a90946261a506c4a1094e2c423d3ca5105fa2822399cec71ac604e473d43b9941a2a7a17dc6a1150d06760738061026e14c41dc84370f4a1e843d390bf0fb21ccc59e82fb03392dde142840a956b013c205493382ce11d4092492f882202d2098c269026124a68b38cf6924b035c7e7492388661e8c67c83e89233246448dc6670225246614989188e1b167c38649198cc60bcc5e846fb8a921bec2a0491781c62fda486c48715b9240e8be843291fb01545bb48f98cf221e6303887891ef33b477f88f5802a0e2a472c8e11de63c640fd8d9e91c3238410181fd1add238676d82091af9237e4768e7e91af4c4c55a48bf9d6e35846b648a1911e226675982031ab9223e10481fd1abd21b6084814c90bf0bf44ff485b8d3a299a427c193065121260cd8e090a6920be1d3839b1b61206e2fb862c8d2b03cc04445f781e6021a0f3c387006e079a2e9c6070c4908be21e848708a500961178025013649c427884ef186623d2012c22f105e00942fb881b11c21a542e9481b89ce30cc47245f7845e20bc012802d003a16c42e981150d2a30cc420892309ce24622e9c095012e1a0c27885d31c02213c46f84bb1c19174e27784eb1866245a117c0250136174c117884124e2216c2d88848845f30cc01285d3003a00b4087882f1036384405b809510be21b40ca91731baa08bc44785f70df21ffc7d38d16911f007401785630ad2079470d486d813239fc492485f911e009240dc02518664a4237fc4ad0a91174e00e802d022a226441780250132384437f88bf10da39fc42f869f0ba61fbc40d86db10121ed47fe923d114122fe04b882f012a007401681151c1a00943418c330971226644c8025105e00740168115177222fc42fc8f90942217a45fc6ff1c221a7c2e986db1ffa22c691582ae913300944178bb91132475c47c4899803a00b408a888f8dfe38442e991728dff026c04a80970dfe3852436c85b094223da420c4fd06fe4d82417c0c1016e30cc0d2479d979a333a34ace01005a007408a4025804a2312108c3bd076e396a012c025018a026c04a88b9188a1012061c6530cba168a03ac5af075a34e2012c025118a20bc33d85af042201d4039801d04122e8c349802f0132025412981e509021394908835f08c2456c4504075905e1e7405b80c305320824105805f01360254045801d013200bc04b81df00ea3b947758ea31dd237cc77082cf0596105c1a383ad01ae3a14773838d02da098c8714211905e19ec3ce85af0d2a082410580c1016e00b400e82111132210408781a3032638841228e1a84230824105805f018602dc04d80950116007404c802f012e0a640ef80751d463ba46f98ee11dd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15642f285a48e130ae46f040e181ca0384286cdd5008e341a262c163030e060c0c58dd119de36146f641c59a1a3782092c0cf01760f2c060c905010501e605d80cd024a01e486680c11a6904960608dd1017603340928d071f4e008428381f6824b03046e880cd084237c46ef850d059e43d2060c125056203046838079084204d403d8df11baa05e40bf8cef1bda167c6f285c508f210743888791071d049605d80cd03ee00840dd81251f4e341c210850d1be1049606681f7004202ec7d380788183011c6ea80bb018216342c98df11bca049409b808707aa37aa092c0bb1856378c15880471baa37a420f834301ce0e6c5ad838d1bc21e340c1818b1f8e33bc2e28dec818304646f7803b1bba081c5c68dd680f303046f78d0700be058c2c685931be2379420f80791ba2061c0c0818902f637846e98ded1baa09ac35e808f01be0aea03cc0c11bde16346f885931bca107c68381c500f237b40c5817f024907160608def019a07dc0dd8dd71bbe07142e082ea838b341c6ef82051bba0cec1978125838a375203ccde508f237c40b182b1024a1c443c88ce9072201e400880150eae09ac13284c51bc103066838163019a2e5c5c987cd0412082c6f68dd71bbe377487a82cf05960b1c15882d11ba237840608dd502f23e746e98cef04762cf473f87090e1e429c09790bb02922f5c6f384c1258a37c23e6c18902fe37440608dd48a1b375c10482051a8d10862108deb19fe04ec0bd8dd4884310846698dd48843033c66784211bde04d46e88ddf0d22343c6f280df02c6017c0c38de104d606046e9808f0e8e1f348a787cf21c243740c48ded0d7a23442e6850d07320f3c2dcc5b9071914366f68dd302c6033c25e84bb0a523eec28684c91bce2d141a784451cd1343e1e48c451f9a12f425d835709f211b2669cccf00be05e40bf817d1ba637b46f08d0f04d61af466944219bbe03341018dd9084237441678d8a884304d46ea80610842343e0718de899d311e41c7442182fa3784135817f1bda1af421081791ba6334e0478163057507160608def1a0e037c6f08163019a017c0e282b121ea23b46eb8ddb0b2616346f28df1083e34f48868d37074e37a20e2c0c11bde341c06f8de1038a375c1028ddd0c4637c45ad85931bc92d6e0b1826b083e2d6c23c8ded030a374c677808f0ead2d6e77f8cd30f1300441c841c5818237bc68380df0376164c6f2858d1be2107c6178ce91bc5030668380df019a03046f882091bae43d42cf82b11bca0eb43c48ded030a374c5ad87111f8e1e44377807d001220046f441c384163772060cd0701be070c6e981851bda10840e28163019a031c060805f172e2e4c1048dd71bbe06ec87a878905620b441638de50b3219840858ce51bc646cc7df93290dd11e2606f8479083a20146f441c39a0e1e240dd81c28f1307146838ccf01f2023c0b180cd02a90716683826504be376c6ee8e77038708246eb41af856207da08fc1c31bb602440dd8dd71ba2343c13d84791bda062c0d78b931a221e240e28de7023e37a20e2c0bf03e6070c0e2827b031615746b19285063d358e2f590588f13375c6e884791bda06bc01780290042034c2128de91bce047c36ccfa71a0d047e1a38065007e32b40a38789023e1b62688c1bb1bae00bc014859f1a2a34446f24d0f8386376c0dd8dd7005e00a41328df11a1e2ef46f684790b3e3792687c2651a2a37c2262cd0f1bb500ee079803b1f4d067649787ab0e2100ee6e880471baa358c6f7803b009a013c26285811bbe0b2c6f08de31bde37a41d8804701e609bc043819d079637942088343071a1e243c08366833b37a46ea8def004a01ac6f583d70a6204dc2cf8395134a21646f880d30a8e10540c2819d1ba50b5e1d380e30822019413790c51ba6023c2c6838d1be243746c582d71bc209ac0b790e09b1707dc01991b099af03d432247e780d60b543308351020e3dec2264223881e0d141f4404799ae37943f38def0446375c0238de899af20743f38def01e2377c11180871bae0f2c1038ddd22620cec168900305e520766ec87e71bde335c40e8ddc9b13188c6ee4d479a8e377213acde904ea376c048826f1bba09f46f8806104ae034406680e9082a0c0c8c487f9214e17fc30185d70d761af46f38ded0a4e130426c8dd319de05226bfc17300c20ae400790e12206049e889801303e1003e006800f024d35d613d8d6b99c237626b1c16702d2374416b8de09a2b16346f780bf017602f405b8d631a0e350c68a4d638b1a08246f74d61820a4aa25bfc32f16fd357e09a8132980f104c6034d599bbe41f46eb4d5181e60f343164d4f8b9a08926a5c7a50f4242fc9954d49803a026c05b80251bce37bc0418de9079a02d46f24d478c4637ba6a1c06701e6034a6a0c16904ba1f6269ec09104c643825f8c411081e104c20a8de51bce37b46f8809b1f1a2fc46ee4d3983f6377c1678dd899cb0d446724d359bbe0b3c6e84c1f81d20e6c69a40b59a5202d460f8ddc9a6b1e9444646e78c4637c205acd351bda30b46f180f301ce103c7398fa71bd6007c05a87a521ba1b9c8d78dd09a6b039c207852f08621e9486e822108e239cc6f54c1f881e039c03280930fee307c6f6816b180d307e60f816702ca3744697d0c51ba5307e3fb80650126103c073918919f21f643d08c1f01ce) (ReplayFast.packedGroup 6 0x74c6f086d31bbe0b3448546d38206374c0478291081a141c6ec806306060f943108033044a37c4206808f0522018c8a787cf199918862068033085610b42138de51bda379c26483470c41074e0818dd301ee074c369872119a610b42138ded2176379a669c1d30a0e37640838105005a2e5c5c985891bde32060098201040637746a18d0698774e145a2474982563792369c1d303c6040c6e9816f0a0e3764031808f020e04141488b9717261d1c6f484110b2a37920e9c1d303c714346f441d38026074c340910a83a737c40818dd302de0be42838dd900c6023c0838105052203dc01a801f00662e5c5c986610ab215441128ddb036a1d248908219044e175c6f38ccf0e8e1c840a481e30982375c7de81d31bda1b4c35e8a988e93023c14880f70e9243ac39091890292107c20d84c11bca3f7c6f345078a0e30ea2d0c5990b421982310cd4f07d9186e009910a8523095c019829103ee334c6f88c811bca188414880b301ee004c5cb8b9305620a942c686190c36280c6f78107089637442938ded0b8a1c443c88ce9074a37a2669c29104ae00cc0fb826b19a63782640c29119020714148826b19df167c6f84cd39a1a0a42640c29104ae30ee01981f68c430a4412b803303ee0a443108df104d60712615c3a71a52341a310cc2b0c42109c6f3842d1bda10ac6f2829104ae03dc0198013044a376c1318de1063e32dc1588c3b1ba130ae1488257004e00b4019801301a608946ed82631bc234546ac4a038b2e4d4a148cdd904b63774009802d04ae30ac1338de1004e034c1308ddb04d237c4019822514060a4430c8c809857376412d8ddd04ce378412b80131856347418d4c2b84d237c41308ddb04ae00cc30e82248bd31b2c32785e8985305dc48582cd1bc130460b58c069767175c6ed4015863a1aec301400582e601842868135000a2f5c374910d212e42bc090800d002a2eca5ebc50d00fa0e9c1de8de5178b164c6f7400582e601842868003001200140908711217e1e445d9c8011bca167c6f8841504d643825d5cde102e637440b78d2e971b004c09648d19bca0d0c2088399071a43743d288228f2b378c6f283430822019404d83990a1a004c21287951baa234403380f31a86457c1388ddb1bc205a445b8d3c91a3026c4688df10f2a37546f28de30732341c1ed82d786861044032850d185e0e3409a87911bbe374416b891d218a37641668dd304d237840478e2c8f2b004c02380f507b214f43ca81aa91a3109400982731a864df221cc3990a62143421c481f881e10c240ec42b002609cc6a1801d004a30446f744c58126207a210c27f008e3754033801301e60cbc6a493670639085606f813b00f906760ce817702d637846ea8d1d002630520cec41f04ca0244032850d06061e441d38013172e33a46e8812d22160a940838d3919ba437c6eb40c184ca0852057ceff071501e65db8355069a1012009c0791a0e004c1cc819d1bca033c05d80c080f3004c6f4819d1bca033c1dd83b311a237aa009cde9033a379403c8dd9002610546f880af1a0e080c0b1c58b1bdd04965f68de2815f37a4009840f1bce06746f280af1bd60f2c45940af80f237646f48013082637b40c58de1031237440bf8dd5030a33bc2868531026e30a45d98710802737a40b1881d1baa108468380131bc2061c0c1818b1ba233bc6f680af024a37ac2398123171a1c42092c4211a0e06740928de4815f06746f280791bb202ec09b8deb079628fc2fb8dd703f23772009cde90a1a108468380af103a375403c8dd900c6058c13380131ba206246038dec802701e46ec80631bd21434057816304ce4384889819d1bca0ae40f88013024a1d5c0c0c1371bd502be6f4850d033a379403c8dd9019e024c04780af1bce374c1aa8181030606146e88de11bda35fc2398fcd079637aa210c81d1baa37a428680791bb210840478003001a374c0c081831ba2378409a907f1851108603c8dd9084213125c6c7ab104510862108df100f237640ff8d88884337a4286819d1bca01e46ec806302c6033c210826921c244345f68de316b70d345d5481d9bd2143403c8dd902c620740bd817902fa341c6e88dd319de3784047826705721d5c0ff820308422cf66ee86e71bdd143607180e70a1913161018dee833b37a403c8dd900c6058c0ce8dd1030e06040c4817b1bc2374c6f68dd504ce023c07384c51a0e0e9c603493380fa00241c644c5898a2cf2384c39b178913166f4819d1ba206046e9808f02c601e46ec806302f6375407381871bc2099c0c48ded0732301a0cecde9082201e46ec806302c606746f584c51baa039c38484791bda062c0c28de11ba633bc13382b9011e43843ab90dd026a341c59e85b987320f442dc47099bd213146ea80e7082201e46ec806302c602ec4028d070e1237840c18dd3011e24cc87090dd071e0e6404349339bd213146ea87091bc2062c6f6852f0822039c03c8dd904b6377449983991f320e3a499cde9098a375420880e7100a17dc68347099bd213146ea841101ce01e46ec82671afd13166f4841100f2376440e817902fe05f46838dd31bda37840718479072d06766f4841100f2376423a819d1baa20740bc817d1a0e374c6f080e3072d06766f480e7033a04dc03c8dd9126613143844b3d8176021a468cc451bc51f367d582248e1f)) (q (ReplayFast.packedGroup 6 0x5b40e98ddd01c207e46eb80ad1bca0a4407b910308ea07fc1008deb041b341c7f18dee825f074c6ee81811bb2040c6e882b9025d074e0868df1030237640818dd102da023c0568de5052203dc013802d002609cc0f181d301a6350c07a8d071baa37a409a84111bbe3e6c3ab8ded05620ae45bf8de083a704346f881031ba205b404780ad1bca0184148840d084e10b41818de71bda37a43c8834708f230ac1c5412f836e03840868df1030237640818dd102da023c0568de500c20a44013802d0066004c1839189229e0e5c2178cf9025e11e423a8ddb1bda37ac310822501a617342f28de7068e0fb426082bd0a3e1aec29e8305064637520dbc0e1021a37c40c08dd9020637440b680ad1bca03dc01a801301a209fc13c8de11bb60ae40e9842f0292107420b84c11bda379c5a2861f0a4d04360c08dd9015a3794106810d030237640818dd104e2378415c81e3036d04360f180ad1bca06046ec810d041b33846ee410d820637440c08dd9036e377c15c8de1015a379420f816d0522023c030914f0f9e04340098836836f02b46f2841f020637440b68291011e01841818791229e41dc0c08dd901ee1d5c0f88ce1002e06c46ee838d1bae0e6403d88ad1a0d04360568de5083e06046ec8103028a37440b6808f00c20a4407b8b9505620a94086843b03c6453c1818757220641dc3c8847b19c207c400b81b1036e0e3439f8de900f60e941064307815a1d220c0c033030209ec180cd0d03ed070e36482bc8303078c0c08def0b0e16340e180ad1bca37c420f8103028a4d746e8816d011e018414880f7006a007c013802d00662e5c5c9830322061e4423c84751bda37ac1808ddd164a39cc6f482a526060b7c6838f7b0d2232b425d8de7079e1e52180cde1030237bc2c68df10b0e070c0568de5083e02b46f281031ba2023c0b680f70522440c23a8deb08f237b4030914f025e30d41838300885f02b46f281031ba2023c0b680f70522440c23a8deb08f237b4030914f025e2d5c61a8307864210bc6ea41c3815a37946f8841f020637440b6808f00c20a4407b80350066004c15885071bba03840fb88ed2312453c0688ddb214e1f3c0a484c10bd62d146f385d72176181460c8dec830337840568de50256040c05681450b5e060413e81e30b2e37440b6808f1bca018414880f7006a007c013802d0066004c5cb8b93229e0c0c3a3812f0f223f1c26385c51bda10b46f483a5071a0d1c6f381c30d76149c225930303ed070e1838ddb0bca454a0c0d35d0186168c32d810c815b040c6e880ad038637646ef82b91bc2060468382b10026186c37e8ddd065e0c5237ec1810db307fc683461b84e20b360ff8ddc8387060468380ad056200cc2c98b25038637ba0c0c0ad0562040c6e88033008e37540b382cd03023782166c2cd004e00b40098395079a35446f780d304e209ec6ee843984023762166c035003e344a143c0bf1f99060615c8dd9024b09d40fb40ad815a10a46f681031ba210340ba8de90a1a03dc14884231bce024c88184731bd61d5c03083030f56453c3e79077085637c405f801f072a020c68381351bbe37540928def0b261a446ec84bd0976372c0fd853f088e376c0ff8dd708da40fc6ee4125877a10dc2828602815b00d47e682cd1a0e02b46ec81251bba082c5e241258c360a1a056c2cd1a0e06047e386ef03fe04946ee80ad050d0b360c087110f56011c1e58dd51bd210e46f541258206080c6f783c9078a33fc0928de88303040c6e881810162059c1438dd51bba011c68386d9059906064108de10206374407b8027005a04840c08d0719fe04d41e48dd51bde3e3c37e48218206374407b802702e604840c08d0719fe04d41e48dd51bd237bc5f882870dfb080c6ec859f0c55060602383cb03023752143c1031ba2018414886fd04de09c41368dd91bc2376c0b98091050e078c8704723a102372a37ec1031ba20a4407b8027005a004c5cb8b9301a6350c06a80f51bd2341c6ea813502ce04843ab8fc7011e000c3778dd300fa042408583bd0b0a37ba36cc1031ba22e5c5c9817502ce05b46f68dd51ba630f408485a08c37333c677450784de131e01981ae850f444c6e54219841637ba0e9c723025e2f240da82b922420a1c5ab410383a6040c6f8827d1bb2007c05e8273020e37720d5c1ab1ba9041e0ff86d88207141c0e981031ba6023c083810505222e5c5c984c71bba09b41378ddb1bb2086437e8d07040637bc4108dd900c6107c0f191888433040c6e981d3098e37741368ddb04de37640da850701a20a4407b803521d6429c10c81490b9a175c2608b451bcd131e2638dd91bbe0b3c30d44c783a602f400f81ff19c208046838de5098e37ba283c1d301a2040c6e98027005a05940b78dd51bc2011c7c7827b1a0e3774166c1ff1bb1074e01682cd0a0e37640838105172e2e4c6408def03a620862c28de483a7074c6f085071bb2242c4108df0921700b42838dd9059a32046f78107020a2e5c5c985888e43178c61d42cd83a637842838dd900c6040c6e9808f052210340f182cd1bca1c84410cce112150b362838dd903c60b346ed840d017e074c6f080630206374c04782910852108c2158ded1bce37c40b884c906060f944108d0b1a0e07fc485cddf17d23772390cdf1085a109c6f68de70da705c42648c70859b) (q (ReplayFast.packedGroup 6 0x9a46ef833b065e37546f08169028e379c2128ded10461af415987a880f3011c683807900d6080c6ec4079804a011c683800f00262e5c5c98203041237646eb8ddf22c246140dd82d1081a0b1c0f18ce51bc601e46f28c2f01c2473c6ea407988461012023c01300ce011c6f7802500f237c408680b51bba09cc30880d2816b37a408680b51bca01e46f880471bde0094033801308220e94085827d01a6109c0818de70f4a0d1c45b410d816a379403c8df1008e37bc0128067001e2e5c5c980bd01e637746f48411074a04346ec859d040e375c6ef804d21ea06ec1638039140633941a0835b1bc60e346f390dd183d04360238def017e02f40128c80821737640238bd4809f013c7d340b5808e37bc03c8df1103a37742cf8438815f097c87040798bf21894023c0791be2011c2c58de4808f01e46f880b51bba1fdc6f4850d008e375400b8dd1002237ac7f18dd703f216346ec40118822059c09b83a308ea02bc00888f680f302d46ee87f71bd214340238dd5002e37440b38061082a01e46f2810b1bd604dc49784751a95042e6f2810b1bd102be09b83a3015d01e61e684c5079a01e46f4850d082a005c6e88061016a37743fb80471baa059c3fd40b58bee30b46f18de9008e37541e68de511a202d46f687951bcd01e603c8dec815f059c23a80ae820f1044083410b882239cc835810b1bba378c86e839b1389042e208906b1bc6041e1cd8b888207011c6ea8411085a37b4694852f0eb1038609a8d34815b377c002c2b1059e0b2c6e880051bc100ee2a9857e802f003c5c6401582d63e5a007c0ad1bca04ac6f480e11be200ec6ec800f1bda009c01680151baa011c7c682cd1a0d005600b80e11be204bc0f18015015a37940818dd100c20a4407b801f02ce201467690e11a0e04dc86e830481c3078c00a80ad1bca040c6e8801f01c237746f481071baa20147f38d06820f005c0078ded004e03846ee8de9002a040c6e8803b1bb2078c14880ad1bca35fc6f0802d008e3aa419986c31a0e1094998912d03f6379c3c78dd70f9e08ec5d985fe81c302b46f2803b1ad5005e00a803b1bb202b46f281031ba20a440f180171be235fc6f082711aea377200bc015007637640818dd1052203dc13f82791bc2376c0b982b917d500560f180ad1bca040c6e884751bd600ec6ec800f1bda04346e98027005a00540b381731baa3784023853d1a0e005c0ff8ddd1d520ccc86040178a7a02f406885d5061a44fa00ac03b1bb202b46f280e11bc20054138827f1bba33846f84015802a04bc0838df0802b040c6e8803b1bb2005c6ef82b101c237840568de508ea37ac0078ded00c20a4400983030ff2042c6ee8b7f065e00546f8410b83f207fc100820d1bad005e0568de50206374423a8deb001e005c6f640e1815a37940818dd108ea37ac01d8dd9001e37b415c801781c2042c6f8812f085a040c6e8829101ee1d5c03090e12226437401d8dd9015a379401681f11902005c0d88def071a375c03d8fe31a0d042e070803b1bb202b46f281031ba20184148810721c243748898ce103e2377400b81b1071a375c6f483a70bf6341a083c0ad007617e40078ded021a374c01a8027005a004c04880931bb6379c21284d9168a034c15e85e723bd03860708ddd017a00ec6ec801f020d038601d8dd902063744030829104da376c04890711b9500ee01d81031ba209ec6f0817304e900ee0868dd3021604245cb8b9302aa03846f480ad1bca040c6e880f7006600ec68383a7071e1e347e381f7056242b40e240e19bd2003c6f6810d1ba602b46f281031ba20a4423a8deb01c2046c0d78df10076341c09a8dd50a7a04940a38de6835f04346e9810b02122e5c5c98a0281c337a40868dd3021604245cb8b9301c2341c01d8155940637c201dc10d1ba6042c0568de5020600d400f8027005a00cc5cb8b9303ee4c0c2c38def00760a246ee40e1820637446f481e3052203dc01980e102aa05cc6f080330601060621686c90ba904962128fae81c302b46f283a7001e37b40868dd30026024c0018de700fa109426c86f10a3e1eac5e5400f8066003c6ec80e104f606bc0818dd102ea02b46f28479052203dc2e287110f220492070cde1015a379407b81031ba203842e287110f2205d423c8291024b078c3c4910281c3003c6ec82b1020637440ba80330249003e0818dd1001e0ae40708de0801f02b46f281031ba205d423c829101ee078c007910281c303846ee818103a613fc00982b11bbe0cbc18e923b05e1074e0568de50206374407b826d04e2376c6f082b90e4617120c0c0e11bba040c6e88175015a379423c829101ee004c13981e3025e440c0c082b91baa37841998c14825f00cc04880931bb604bc6f3418181c237740f181031ba205d40568de508f20a4407b8ced220604d46ef82b10572341c2108de081c3040c6e88175015a379423c8061052203dc00f80e103fe341c0238dd5030237c40e98ced060604dc3c883059bd616e482641d3806602440498ddb1bce06de2f29338830302b46708de4825f1794112410d815a37940818dd100c20a44047816d030237640e98ddd01c204346f68479083a0c0c3c88ce907220e641a18de303fe4cd4683410d815a3794095810d1be204bc6f086c903a637740db8013060a0ac418f4305811e06046ec81031ba2) (ReplayFast.packedGroup 6 0x1194183447b8122447204fc059013d0a2608e828888c717047414439882a46da217c4650225108e231811288433ae474681351af9107e0ea83fd8fe21ab43f1876507f9106e2fa81d70fbe1d741fed09f0ae102b6056865b118d0fee030805f02810fb627691cc872f128c6414391891a384a1c7cafb15e21234570438b8e0e17ba1adc03725290cf622183f71f3e11b2196c0f510750c8e33e8c0a863b0ddc2c04147884a051a006c41b00190c1e02c91e5070d0c161ac8fcc860702f45ed4301806600dc648838685af13c48ad42d1881613dc5a28404859f182487242cd883a14b4238838b220a12aa15cc41919f50ace17a8e9e852303f40bc903c851304f4964905a84eb16cc57a42738a6a46ac2654269964e2d3a0cec1d5033a0aba130c3f717c50866026904c841b3f7c3878e7e840f14740f8c18b1211078e27e8ba2838b07140f1889903da14bc76e41ed9dbe080c6bc41e3911e08240fe8d830a5e36020e2c1c51d6a3c142978f00838b07140e981fb1d8214bc79141d39ada14bc6e641c5a1b63c820d8c60d178506be30392308357156490241639652058c336866f145619a4366830b156e0be431a82ab0eba1dd48918324833b41742b941638c1e2ca20aac40b080e051e1a78b44826f00d4011810e825f3d1c09784a1094e2bfa099c5011f4904be7a38b2f1e8e126c5824125824a26a44c68483133104ae0c292c6824f395c70181391a41049609292d5130d049624c91428243194432f82de823f0a4c19e410d97ee0ecc6db40b580d602d2085cca70e65040e1ba8e1c81c3196c64f40b39f86495a058c5b3169902be0c58524815b0fdc2f740ab8cba193c16e4079882605dc3ec407184fe3e12023c0fd2079005e07280ae8027012c602400f81ce3002006c34519e900160068005017e02f405b800f1bb2096c1348c811679003e0078dd5001a02cc0238d070026378412e8ddd1bd202b40384013801a02cc009400f800a03d46ee800d04ba378412d8dd91a463562006c00d0256379400280bf017a02dc0078dd91bd210546f88c8102c5003e6f4812b1bca1054677400d801e00346ec80139a1a005c6e8800501aa02f40238d0703ee414c6eb8205041237746f780f50b2637a46ea8de5023e2012006c00f002e374400280d5017e02f405b80471a0e017c0ff8c8103f637746f78dd71bbe03d41978de91baa04d40b3800d0fb2438437490dd17da004c6f1800910022d6c6f2400d802e374400280f51baa059c0238d07026a02440478d090019004e00280d5017e011c6838bed00fa378c1dd83a71bd631146f2400f802e374400280d5008e341c02f8de102e6004c6ee80f51baa04d40078dd90572080c0fd8def0156375a007c0131bba003c6f08071808e341c8c28dd7007e001400b8dd101ea375409a8de902e6035402f88ed1bb634f48868bd68027003c0238d07040a07fc0098dd703763762009c005017a011c68381ff03ee3762007cde100f23764038808f1ba6003c009814c80e3005c6e88173000a03540238d0700be438486e8de9016201c46ee8de3041637bc2c981071bc901c60238d07000a02e405b800f172e2e4c0588ddd1bbe0b1c1688071016b06ec67240b1800a011c68380f5016901e615880171ba237840b9800501aa011c683805f00f207ec10181ff1bae37bc6ee80ab801a43840938756801b00146f480171ba203540238d07012200346ed8121207e3f1c6f186ef17d901e600b8dd1000a011c68381351baa03d41664005800a01e46ec80470db101e6002807904fa448a03ccde9000a011c6838219000a011c6838013172e2e4c2c98de5082216342c885871be2097c1028dd71bbe0cb483e90f5059e180c2ff8de1058e37442e686bd0cc205cc6f681471bce109426a857880e308146eb40059bba01e46f7800500e2164c6ec40719bd23774002806d0026040c0388415081e37c46f382730136034a038cddd00f237bc3738ddd0156376c1308de90a1a011c683805f0162024487091131b960ac4081800500da003c00980e11bce026c069827100e23782070c0ab1bb609846f4850d008e341c02f80e10163040c0558ddb036a377c6ee800500da01e46f7801301622eac138832f01a6188c14c809b1be2089c6f385d707f5040e0558ddb04c2011c6838ddf1bd214346ee800500be10342148423085637b46f38df101c230a40ba8dd081c3175c048904e8157011c6838ddf03f6375c6f4850d1bba001403680791bde017c009915f015640fc214842308560cec1978de31bda379c6f88dd51bc20ecc049826902d2301a002cde5008e341c6f4850d074e104400280e11bcd01c615c8132800b0014009809b22c237646f280471a0e07ec6eb807105262e747fd4071808e341c03c8def0c4637c46f481fb1bae2e5c5c980710d7209140f08577081501c60238d0703f6375c0558ddb033a37b420883a70a1a01e46f7801307fa378c1a18c2f00e233fc29c82d7035502ae13690ee800b379403c8def008e341c20680050c4637c46f481031bce10946f6819d0156376a081c0471a0e0e9c28680e18f0e32b2002c293000902d60568dd4800b01e46f786231be2011c6838de9074e1434998840d00be003c00980b51bb207b46eb8ddf06760cbc6ea8de1000a05a44768d5f1bb634dc8868d3c816b011c68383a7081a)))) (q (q (ReplayFast.packedGroup 6 0xfe61fc85708a5b2bbc59441f990b607e4523869f14c61a8452e889d0cfa006c304852d0f75112e27b83f7192a137c225814c8f77319c8ed849b852e18a20fcc1f912a61eec52f885b0936299433b86a90696123c52d47bb8c7243fa24dc6390c5e254c0fc938114bd07e60fc8a650d42297442d85110d3e298c3548953256229642218c9483f31a8452e84f310b6144435486390a8212bc4a98a5b248e296208acaa70a222aba065c6a11f2501ae00d8095258600e47bd836f093501a60f9930080cf3584096405d86860d92015c44f022900a6317863718b1006e02e801b1135009e40487af045d006e065806900360a4c27d880f1d3a009a00dc4fb0035009e03580670f76009c68d81f91a3d009e0fd82051c7d006e034802b00d6019c013801b0052077c08788511106239419a904310e62f1c7c348838036009c087802903be01a401585c910e62f1c5fc8e3490a3006c013810f0052077c31685c910e61eea407c06905ea00ac00d802918721ae23ddc06b00ce38c468c81ff1c651a363338cca80db047414e87ba80d301a403691830d19201627a8ca28d1b203c72180ca818f228475a8d6d03f63b02036c06d0d1a031c60a8e9d21d901b6402819300d91a36036880500d6019c4078193117d01b6065924d10a248e4034924d10a212cc346806c90c3064c63c485185e601a2425c29d248d01b6036806707b902e614e898a80d3233403680690172212c06584ad09f221445bf8b8c90a301a446680b906ea212a05cc44f00d2423c013801b017221844288115090e395a430d08f00d2218205cc481112a2182034c0c7017201a403380270036220c227811503463b22441c80500d601a40338027003623ec4968115024e3b24240818f11de3dfc409877b064e0be416d88831d1e047469f81fb1d1924b649688cc91f7233484788fb125b24b425680ca925b031c05c806900ce068c08548cd80ba226a402c8cd0b8620140368067003600a48bf81e4900b2014035806711c922be27c8540900b24b440288ae925b14a4065480585e6233403385cb096624ba37fc4f90dfd16a64028dc722363da2061c65d0ca6196432f85a92582030a3e6c2770f99201649688051b752eae2fc901097471aac8ad422f89e208ba2abc557037615ea5cec3c1173732fc2ed4b958bae3cb204bc09722e10a1e1a683c7050d0f4e1e98218886b2e5421a40158a5e0052417c66d105d2e5e2078431172b45f40504b8d895a240627c846e825f3dec2364125825e04921e9c3d3171a06ec48043d38b920f4a224c6a70cc2112c2248038920301340f2855112012e4e20a8436971b06ec026837703c92e2602681e487a701341e94213842615225bfcf030a912dbe02981e48ac31a7454f421b8ac2086c2f54b5b89e248ba5abc099222d2b060478b6e946711cc36c4015881e039c00a91d0944f49ac5a648918cce2e6a23fcf7d1f0619ca0c6c50108822b04448847f028a063c08c818c93b3127424c89d88f0f019c025904889131e1c244894f090e2512244c489094228ca3c3c943143e1254513436b86d61e1a5a3c09104b24382577d29d15de123c4bf4b3d89f618b420380ef16092ca694e899915be12945974b05880e3dac2014aff8a221eca574c5770c592b8e90c85bb048a18b2562cecf0a3d2ade18285ac94cf111c0874a359f6e196c64e49c58c121b2a0aac6b702a926362529280931719bc6a64835906a202242fc85f14cd261e36787d709fe40921a5c7d30eea066c80e834b0a6925f61798ec692e7455418d4777864e1ddc8ab496d8b6616dc554493182c63532497c06d07ba233213dc12104f60aea41ac7af1069242e2778a9091f326942f889a691ef25ec2f8897c91a326242f8898a916f012499a840a913346b4562488f85ea0bca444d14d049d18d631a8ac50326269a41dd22716391e9e3d38a988f9b194c32586590cbe1f3241bc65d0ca6196432f8fab269511f6220850b08f920be337866b1469209e5938b468023039c008482181ce24ba40ec67124b520161d2882e87e70fcc9a34801882a4b723c4c65b0f11057e278815e8ff707fc7c84417882e40e2384c4110e111fe62e088f88fef13f497141e9a14607a23f8c4f325111f8627e8cc68fab035c49847cf89ea31f23cac39b1e3d1e4615292aa8f1f13c464c478988924c7211bc5f5046d1e1e27b93208e930bd499344c7898e4c1a3a3c5f10fc11cfe27b92a685470a8c943473389e24882051c0a323250d5e1a6835708d91c8e56c8ae90a0a2b8a387c8b3080d04ae26c812a8dfb015c81046e7821e044c02c8cc08db305b464d46c384f2179463242bb8ca2422a0bbc1770d7a0aea086c10d17ee0eac1d1839d1b55043608686c3076a0ebc6da46c39ea20eec6d3410d821a3d4a356c8891e8518d60ca819912d91886338915124b5187e14b85c90c59186e30790e48c0b1f5470946038cf2471486a85ff975209f487a45ef8876465409045e98962330a2a1c17f0a85179e45984028b8b13c497045b9814a4bca086c10d1ec9047e17a811e8b3b16f474145918cbe0a8c0a6935882130424612457982d605a441345738a3617a22b8c0d30a3218742f4452d8a322fca286c377193d141e58384a11335131e2638491261d131e263849509422b32263c973090e25d2262d0ab0c59126e27e8466860f) (q (ReplayFast.packedGroup 6 0x3bc229ccfb51c16268a084c9390632183c30986110bf214a41cc86810d0616bc17988e103e6167c2cb810909fe243424085390a7a397c9a493510dc2215c32c82a505aa495435c90d312c6271c83581ac938f0f6c98d8ec88dc330c46548caf196a31fc0b4806501ce104421b809104c61b82084c3190c0e184c30889c709f6192c32c865f0a8a042426e92550d724014124815492fb19ac4be49c789f6009418c86110c261a0c17986810b5e15144e382df19ae18b24e3c0250b5e271c2a248e18d060bcc18c86130c1e238415289d326a20b6c0c492a493a70c6430786130d060bcc47082a509f6151498a91a705b5238634182f30632184c3088681004a16bc16e82e1030e04b486f862d1a8623824e3cad50c5925fe2d98aca92fb19b44bdc5b3166925de1a6920089c314940c284e0927325dc34182f3097a4a7449c49778d06243424082f30632183c13a866b12ee0a6c83649778c1e09d424085f91e5e0be472f84ff0c26184434080250b5e0b7c3168cd726e5215e17982df0312215c03345e384ea16dc2f1455b8b4e1694214855a92eb09345b78250918316dc2d988c092db008c8264939834e3b1c4b685b30b6e2bbc57542758b6e09d2196c62d065a4dca497c6830b6e16cc8614325a4460c92486c0250b5e49842628e4291f712a457045078a0e121c24a898e91ef13c4958469b91021bfc3af869a910718441ca85a690c3218459884a71335218624692e490bf0f84938442da13210b487247fd892a121c4c4475f895a330a2dcc69d0d3e2d421c7ca6505c70e3c4ff82e30b721d7c3b9c77312a51d7e64188110fae201c7c0880903f229843af8a5f17da49b44e382b314ba1ff465882f9031e211a3afc75f05662f5a3afc4f91906202433381f917d649b44e382f5194245ac53145b9898e16e2391c4f109de2b3a2dcc9ff05c60efc64142e385c627fa2afc4fd05ea3282171c2e3022a2b8408a849513010b8e08a8af50cde0b8c4048ad8871f04542af89ff071e16e44ff866f022a157c42f848124c213fc80982e310550e3e08a8723071e2182391caaf0e461204441875e918324345684883831e390a430caaf231a2bc242fca4723e2254a391caaf10c226022f1d0610e4516e652f888514b515c647692788abf217c52344e98bc630da187cc67061e182433386a309fa126c5d08bd4822b403408a42778c120bb491d411594ca2984274811504ee2272274d00714c109de304867d0ab2220c73c41158d4609dc08a81ab85ea224208ac1ab022a25fa193c4ef22d106ae0d58aa9200e17d42f889d311f62aaa103c7b3040e2b12176c5150b7106ae08a897b05da24e480386ab11ee06ac130897912ee066429684e912e90bb6497897a822b04545238193034e14b425e897c822b157c275827709f204545798ae705da110c2888af70fe223043e7937307c20c0c04b8c270da203d423685f90c5a0d7c2d78b9c822b157c27585290d760c9c55281150f650c9e2af84eb0ae2064c7bf88130ef6244c1934ad98b661a122afc55f14c2291c56c85f10356298a3e2c7c509a12b660fc819312262dca2afca6514c2157c0fc87ef0fbb20247bf8a5a8ae319f4307857115b11dce24a8a5a8abf157c44e4289832a123c14445dd8fba1dcc2ee4bed89de297a5f5c4eb14b92fa627e86670cc24b1422d84028da31b440be8c1297c702fc06781a28f370c2c3cd8bc497b74cbc81e8add8a2e1b3a33acaf312f6125456e406d8cea01b25ebc9ff2492271a153c2a706092ade32d865f156d04be14b88510c2a4bb200dc01b025d2d5e00d8b56812f006c04b44498036112237ec01b0df9164600d8590898b006c262438b80360e2a180c01b060106c600d81b080e3006c0384bd5803630fa5e5c01b26052f2600d8fb8921f006c4874bc58036476a30ac01b0c292f0e00d8f8c977b006c9964bb3803636325a5c01b19212b7e00d912895b7006c7544ad580363e3a569c01b18c52b3600d8c4e9317006c5de485180363fea069c01b01a500e600d80388c0b006c7bd43f98bea0fe22b9d159206913a6280860487f3075c5ad4277a01a13a413b8ad104c22b4c2f88851159e13bc566427789d2098442884f103f245244c5827715be2bdc21e85f1190909de278889b0be21ccc56d4261803618247ec83f707f209842b991e084c318241fb826121d2072c327827718cd2b365678ad503f244dc56645e3916616b21fcc01b01a202fc06783f885db182428885710bc60ad4328867f05da33444604adb89e207e45a58ada9653308426f4aef833625ea319cfc90c663182274d00d09d116e600d8c330a2e318c31486090b721852553c60f0c51262e263898a93bb0a4c7e0498b912a2bca497d36d114513a62748a5891f7182447d8628925b089499c82770d9923ee00d82950f66242473c8e7f084a33c245fc8bf015123be27f88cd8976498245fc0231f7922762fa85f113b9157e27d86090abe18a444e85151f9a19f4450c55926c522763048545056a1b2c33f8e269137475c57b41ab8d461824314891903563e1a274ca6514ba13a49588952910722cc9b148738036302c8f0485b9ec23d642648eac8bc713cc288865b0c9e136c2f1857090a313cc28892588e0f1c1c33047e989ea1fa2407d017204a0be427f82b48f77154c176470780361c1a2b8c5110d95) (ReplayFast.packedGroup 6 0x921bec3110c2e42f21b9c37306f90e4e1bf8fee870b3f7c1eb437d8aa20e1434d437997c61512012c0a323b200921b7c4f306a50096051927d00490db6606854486a7144c2a24335875a0e9469542478c5a0a4c3128665242248643088ae306e23e1c1239322804b0094341832d8976243218cc6e508a1009601291d901450b8610c93350b010b761bf8cc51f6d0b56931840485a716041b88b4a857716bc9ba42978a0a40920f9c73f0a49009634180a3052e484490c805b0aa21a0433280250b5e0dfc1b884b522924a545d981f307a6112401c87f50a3a4c6466e87e7034e14e473842478d5e300c4b9862d080e091c8464297a422486402d85510d0216bc1b8929503e64dd40ef42758cfe0c4c56e42638ffa41e458041f5831a2c120f4c9a5093226220e5c3350c5904a65138b3a8233072c2f640a38146044c08c40a3814604a408c4147804a16bc312862d0c222142094c5af0c4a1844316829702520c249ba802509fa051c895840a828f13f4333868100b2117c1b78e8717662fe450182dc825300942d7885126be034a08cc0a3004a16bc9ba85d3226618b431282970c22034c08c84fb033e151428992f3117e2cf208cc0a30b5e174c9ba81190c3604a413a90c9125e320c40585b70e46298444e86da8253028c2d791330c5a0a5c01286250c22034c184937503c2174c08c86830d0200942d784b9260a0e4c2cf826306f22ecc0a382e5025200e20c6c0bb256d046634085af0232201470e8e690c4a195c32d865f0ba62fa20a3c55d0319046605185af26ea174c0f48119028e13f43168297160904660f48119266a028c333861b0b5e07d445785e3253a20647a684fd17f218b20fac1e90b5e028c2e9937508c20dbc3168625052e18445a28b0483d316bc05181190c3609d4652848103d213fc64741e989ea1a9c2d780a30cce07342a2819f0659073634184bc831b07cc03481eb039905de34082dd05be07d409487308233040c0bb8119014616bc9ba81e10cce1a040c683090cce00942d7836d06fa116c8358bcb22ca300c83d88510e7105de08181190cce1a040bb818d900a49c473492310cae197c30392c482ef199c34080250b5e0db41be845b176619848b28e86828316cc4d841198cb60dd4734410b8cce1a9c2218660816302040f440ab86ea0f5a051c93901560c6430786110146042c0c580ab0632183c341893901461844085817f0dfe062427f897d0bf20bcc34082db26aa0b7c090859f0cb21cf424086891cbe20444bf88f30161042e293875f0a49028e341893901560c64307897d0c2618442fc82f30cce00942d780a305f2168c08c814103e60b4c18d81770c0a042c9094177804a16bc3168a03211a054c14285fb225d050608c8025127202ac34183190c22184c2d180a305f2183c4be85f905e616bc8688bff02160f74079862c82330094340893901561a0c18c86110c26168c05182f90c1e25f42fc82f30b5e0e4c2cf91c117fe0b8415d8bb308d6042e24086891e5e204c4bf88dd06a5028e18c89390156199c34085af0dc207cc2cb859f01461a9c22187cf09ea19841528adf06fa2ddc1ed40a3804a24e40558683063218442d182f30dc2167c0f9860f12fa17e42d780a30c0a04841be921302320f6c240806f0d1205dc40388110f721c5c2f7810b134623740a040a38d0224e405586830632184430985a30dc20bcc2cf85970c1e25f42fc82d505be1964152873d09021a240bb8809100e20443e387b90fae042c27e80b1014606342d98b428147009406980a323dd1cf633380250b5e0f5c909836d17950b5633382d514061abc743815316be11b2370c683127202ac18c86070c220bcc34085af05ba0b6c55984e3218a0e4c370446b86fa11ac1ef46e1987649c234dc6670c0a2f2a2d1c7b30d3511ae025846a872b3fac41541878ab2181c874410b9cbe142c2828a82821316cc58e40f981f216cc8f340f98b6648a2055c9390d021a0c2d78109015618441ca88830b4612e40c340ab8156042449c8683004a16bc370812509721cf416a82c705a63a4c4848525017605fc0c28ea7011e03e47a49305058e3b1c07382d31e720b54749817305620e4c2cf8bb31e9e105413587570216012c72b473d82121a0c25c81250dc202ac49c85af030e0bcc65c873d0d02242442b46e18156042434185af0dc21cf696d80ae8dc3242429281891df9166618880d284c70f7c14282d082ef16cc53d40ab8f6625f408486830972049449c86810b5e0bcc65c86891976204c3bd80ab1cfe181c43c862b1e9e07d42cc865f05aa0b4c5fd8e931e7208fc030826b1bee02340bb40ab8f6625f40848683024a1a24409877b09720bcc7a68f49082632e449c80250b5e02ac2cc883705aa0b4c7938e931e720244131806102e605dc2cf83dd24263d141428bb31bee0d0438241779e723d347a484130b5e18ac7a7931f050205dc4bf80e7065116662d7818703e632ec65c8681004a16642cf83dd07ae0d443c38e568b331a0465d8cb90b5e061c0f980250b460e4c72b93190f0e4c6c1ef41878b32165c1ee92131fce18aa055c1090d0612e417981251e9232ec65c8f4d0f6624e41cc8681056216bc78a80ab0b4a1e443099033106e3c9c6e5873d0f56208c763931505b605ec95240ab9e2a1a0432e80ab05c2061c09690df03fa))) (q (ReplayFast.packedGroup 6 0x2ce218fc6af1d0e102a0ffc1ff1155062e0c5831e8fcf02ec18f47b987423be23d3c5f318dd1c760b281670e3a419c39d479584de071a3c9c4c91b8104d671781351c1d1e4620e84131b691d9e01a83868ae3181c73c85711cfd1d7e30388a08e7b1cf43b3452d8ebe35f2252c52d253a12923c3c4f91fa504e678a81391d191d9e7a28d331b351d7e78783a71e251d5e0d086148a9b3bb41d38eee83cf15dc0f341ff8eae07fc2a647579e4a2e54798458f8b1e0c1211dc23b25651cfe6b98d77073635c22d4cb9b188101d603a85a88e471e7c3bf839b0f151c163828723077a0ec46c947239b3e0ecc7a046ad8d5a1c8c86b8d98894b1cfc252848b13311cfe4d48493165d1cf639e8d990746365239ec3ab16b104fe03d813e8e6316f484447239d120e6c6c9472181a243f2382cf4b1b320edc79f46e58dca1c6237fc2ed0a891b96420837f09fa4d0c20580530036486c05480bf168a3fca370d2611c86170c262421389f211bc4408b7f042640ea360c4a9092226522edc7df0fd60f0495c85da8c7713c42758b0a8abb0dd42ae461389d628da22bc63b08ad17be32993390f9a1b322aac4eb167515366cb8da10bae361a244c049185a09520dcc69f0aa903860dc80e10a9a253424a8a3085771a8c1ba855d112103860dc86830a9a12242f7854d057606e42408945092212344a080e1129117be2a682bb129606e424080f9128a19b42f8869f1a0645a41af84eb0bdd0aee2a681b90d0612240dc854d0576129c25484950902285c0708a2c857706e424a854d01f2284425484950902285c0c982bb09d6330c51542bb857617c434f916916e6244c417447f88fe1a1a070c37b01c233222a6c66f01f2214a0dcc0f90372184c4a68659142506e607c86130a9a06e44a5889524fa250a325c64b055d153607c854d0cb31a2c409877b10221c5c0c9884f24a6192e10281428a9b184c4fe41b98a9a17c40ea81b88c6713bc89c461381f20efe33783bf0d0917be66089468abb417c624870d110115562f992028a23481c4b58ac286a713cc1a942ed8a220bb223ec0e917250c06338847c805f00bc180435d8cb60d72034c55d00d105460c1815087e713dc1f9454f817e153a1eec55507b917b622287f68bc702343824591854a1642139c4e704e510e612f84388b8b03743ca456f8b7a180a180c02106010cf627b833c82d703946a0400f82d6003a1aec35d0e41153e0628bc886c30d842a7856e8b7318d42f8920712d62262250c9d513b2128c4f144878b72121c25089568b73255424a8a688b47194455b459f895212444cb449989d62d02235d2e925d50c9627789a4863b0e249bb42bb945e12544a54147853a0b8a084c66d0cde28ba07cc10901f2051c2d782bb0d6e18b4124837508150aee01280f90b5e4dd49b683170212051c973846b0d060bac6558890825347e40944141962e12649334109a6da04248ec814682130aec0848025105e16bc23586250bf20c72084c10912f617140a0431d8d063cbc360896510621dec18e42bb857603e218ec5af0649030e32580c285a30c741bb850d0c5a45dc2aa82d08b2f16cc13141e9941a07a229cca43093228a21a9c19f06a5149e29389bf0be22702293c5f30bea2912292c057007111ae01285b30f4d117e53c849512b50e167c589e50be62c6207cc14723b2051c07c83850b6613c427789e513e612b44864385828e16cc22f8385090211aa23fc8090eba495a1c2c5af070a243427784f11621117e01284f109de13ac23f8a410ebe28e207cc0f908be14e433785b30a4a12047454525828e16bc486838513e648844f2445f828e16bc2f985f508be07447478481121a0e145a49221163103e629385390cde051c2d792db0a4a3184240890d070a03e229cc0250b6626fa293c1470b5e4b6c29286db1ffa149c240838524ae117c29c847e870b0dd49388cc30709149e630866f0a4d14e634f80251bfa2d6a293c0251bfa31d2292c5b30b7111fe01285b31445117e01285b314890b8e278901e828f16bc0a380c905c50cb6308862a85c716dc012868305c501d603a87931b4e0ec46da43198b5e03220a3c45f004a3ec490c81cf028e0c642db8aa115ae285423f829d065a2eb218cc45f0b5e051c90c81cf1f62009418c849d090e18945518a1717562b82196c2010eb61d9c7f6431988be16bc1969219039e48441af8fb1048e00942db8723257e19ac6418319101218fc723432d865a1204341890d22910cb622f9219065a073c0128e8f14010cb622f9219039e0cb4240890d093a07e458989d50be62d6a196c45f2432073c908835f004a0cb429284f103f21a0c29c889a8a4b3a3c4dc432d8d06117c90c85af208a18941968025028e1a0c17584b524023d141d28f48828f16dc15d814714b111fe8f58a14828f16dc0a384810932243452f41478b5e117c90c921100b6077c0dd86250c2216dc0e7835f1f621994051864d0a4a18b427d81470a4e11fa292c0250e463a3c29245398be618ca292d0c90a4a282a293c51306d914964db85f3196511fe1b88b451679117e9b688c1004a20bc2d7847f0b6616dc57a8a1b05762aa434488130ef6117a23fc0250b6616dc50d89db08d70744747445f88fe17e491992fc88a30dfc2c043dd86e23fba1ebc0a5080d028e2a890d5069a4a52012c0a31f62) (q (ReplayFast.packedGroup 6 0x1c45ff8819217243dc20c86de801b089c3b788330c4e03042bb874d0efe0f9400642e18d4e1a940118035006e3f7c5de872284fb2c940fb827d0c510a2e011831f006e0b842d789a90d4e195432686a5137e0a2c04049bfa4aa0b824d4cb2522f607da170c9a900460c7c170838f0b821c2a18fc6a30092020c05f9055063d0b8653285c705c21c2a4d4c6a501f202e44ff496f8aa216f433c929521ea034413e8fcd238915b63d7875d1c3213c42b649658b8e18b249ac5c10c5907760128eba83b707740ed803891eb0ba433d82f289e7364478582031e750bf627984d905fa1512440ce770c4d21f60e889e490ef19e497d4777804a062a094c77702522cd2439c0f922d9213e246920a900716ec2b8430f89f618b431485af061d0a9e1538fcc8fef3e6408347f5881e20923f3c39b22491076857909708f2107447a8dfe81bf010403e90f301be3af23bbc1290fed1d9e8d8910b003e02ec7d3476582fa05fc8a5474791c6264a383c53d184a24e20f6c1ed1e0a37340fd8f228dff007c3b346e1850a2594043412181a619140be812085b719fc18582db2131182e328860a8d7f3954728839b1ca50c6e35384f723e909ee13d831a85a702a400f805305a51af62a990e88c930dc41c18bb28197110406545ed9ffe05821abcc1d203207f209bc13706ad150e09b85ec85ff150c4df4103895a040c42782fe8c1b1a7c4af460b8cb6197c8194459893e11622ccc69d14e9159634e8b62872b0e5440e455f959a094229ccef51dee0e9c39f449989ea126229bd0c708cd126622187f487fb075c1fe411987e2046223bc9a91cf10e2e35286fe870f1f5c0fe433380922ad4041401d803a00c41c3936086370c6c09042ff8ed6299c08142fd81ea025a15ac6050e0d081e32691a283e700dc8d4418585ea06120d8ccc3095a07ca0c5c5b303620ccc0c580e104c2081c35482ed056a34147e041b183620e2c9a282fd093211dc507866f20560a7434385651012200c545844115010bf633591571012201c40887271f021f5c29c855f0d7e13bc3bb819918ba46d417e82ff0d7a14dc43b88732049157e0c580b913f914e68ab88090eba4c4469d438b831614e2121c0a7070d06c60c580e10666052e35286071cfe18a448c823d1f0d02b661984fb07ee06147f8840700aa029412482430c5202b41c5814b03610cce199818b09d2038229cc18701c1062e2d9818a8a2b13ec1ba8881095a417c5c685490e1a40bc20243d786be1d1a187c5f90bb5062e0c5828f8be2401a0c5d1bf051e062c27e830f0cce3f5454e430f8316199c2af828e83170a3c0c589b91415062e4ee818b05ea3f6c0c291bf23ba0f5c337830e87af14e44b58a28861f47748df868710121d7453a896b20b614e20c2c4f707ee3a84324864709b6311c874818507ae06c20c5c9dd1fb631a40d0860d108e062c9b9428f851e0c3c45189b913810c3e199867d061d0cce8df89b906650a3e14785151146279c39989f48a2b46fc45187e713ee27aa199c8a313850a3e1478a0b0cde416c3b2881315621a12147c87d0d06166428a412f851e3f040cf8333025d145637088a3017224d495889ba851f4dcc27d86091f824dac28a849b051e034a2ccc35311f613ec1fb8ff10342182c3068b3d0b3225bc25d49f385ea3e2482f49e385de047a4f0c77d23a1276e1ba821293b317c490148fb86a630cc27d849b0c522c141f78850918f3a5c47d8dfa8c2713bc30941f387ee110c1ba87cf118e06140f9477783321dda0d0c19f0341084e256821293ab123440748378bf220da41ac835212121ce2518438908319fc13a86091fb221ca2b6c2af0ada485237fc559179513a673f88ed09d118be82d8a4088ef11dc31786391a991b8645188788d5313ec37f45ef98661b820e4c1c90bdd00a6354802886bb199c42042a5884e0d720bbc2a502ed1f1627587c480d7014403549d389e615224e3c0e71821178e20885e2861f3f6418749bf82f20b0a4dcc1d520551f9e27489211cfd1e1e3338786894f2cb424684a7132d0cfe05e87e7067d26de91b8e968f0f1a943c349a991661d7a109ccc104251b8e14086e2930303745cb48fb8bf24e1a24ac8fb092a12444c048fb91f6266a4ccc69d0d3e2cda4bfc69f14e125f6068903692f7110c4028c270fe90b6e98b91af05b525be1e7854892d7426c8ea868492cb03cc12a4757833e1d5a0d0c1a1036110d606e8434929b3cd479b83a71b21252635b8254928b16bc63980f8927313cc26e41fd891e40c20f6c1ed041207f46c147078d4a1c1a479d06b11e524be27b8c7a8b333ecc5668e4286270c4c2cc48f38d6e2dda460c2850bf60942274c6090cfa4b5c2ac84e88bbb177462046c78d8e1b24439430d861a4bba22fc8c108bd23865998b1a9183129c24689568dcb1fa437248bf8b5e2fbc07c455589de1552455c6a112b1220e27c8883115d1a5e2578696914343e469541eb83d641bc366489d82fa1b3a44dc40b00a202a420180bf23c522661a88e448ceb1a0c360867491070af437d487989e213ac4f04217842e052242bcbbf1a61214e1ba887e909f016402881ac826b04d4698484189fa328241bc69d256920c60ca8193158d20ae4d4819912dd209e35390508ffb1a8454247f7a3162d0a139c44104e51fd695084dc84d32c9c13488270a02) (ReplayFast.packedGroup 6 0x3c1c63285cd1245000678b80011e1e003c6fa81b71d7203c407a8015047e3c4200ac0f11afa03d478480151e26104c01180d508621e8c55c86f50ffe089c1158348836f02340328f130046271c00a8f130826008c0e48d7d01e63c2412c8f07069e1e943d190dd19f21bd40db8f11068e088415c83e708f23a9426090691d1906de06d8edb037a06da0e4cf130826008c06a81510f4a10c20a8c06f031e008c05d8150802b3c6c00a8f0901e635f407a8eb900463c4c05d88230f4a054688682d4802b02340328f130826008c06a825f08fa1e843ec8ac102ea07ea007c0011e1e019478b80231e2603bc0768f091d72003c7888093002a3c6c12f89c6802b3c441a380ed1d7203bc78480eb1afa01947898f17004617e400a81511e19005602087f50f4a1e8c00a930d040a1e0c67c825906ce177411141519e22024c0768eb901de3c240328f13004605440e48f0682a3015407780eb017a2ae41208c651fee15dc8c8400f9e26104c01180d5086e03b475c80eb1afa01947898413004603543d08283001d000678b800102a23c441148df5050703ac0778f0904be096478d8f07014a1b0c55c42299e2e3c4c20982830dee1be488687ab04523c2407a80f31afa0b961728e4085073c5c00081511e220d5405b82831afa03cc784825f04b23c6c78385e51fbe036c27b8edb1c8239f40de852485070a0c78480f507a63902141c2830ffd0f4e7898413004603545fa82e580de008c05d83d30fa905467898413004602ec1a787a50f46443467c81511e1203bc07a80f305ca37d21e9cb5d08410546789825d04be3c2c78d81511e1a162c3fd82871af905467b984c109920544752434f80463c4c06a843080033c4c78b8413000237d407580ef01da3c241148d7d00be3ae47898413004603543d0800f801e2b041a78420801f017c3d287a1221a003c001807c8453008c3ac8f1280033c4c78b84130046035404680011d1a01840ba8f9480033c4c78b841301aa000475c80f11afa017c1148ac1069f4314752423f9afa00f47848f13004602f44c0822704562ae4005ce751e0d00060468f131e2e104c01180bd031e08a43be800f00be00040058d7d01e63c2411f8f1113020fa411382310456173476d8c651e0d08fe02f8d7d11660f2c1e685470ece3c647d08025124d08a60118f1301aa4742011cf13017e0e640118f15075e0e8c7868ba51e1d059e720803586f23c42011cf13017e08a40118f19076200d2011c2290b1608a405f8f1b004600d66228f0c8047008c78b8f13082a03541d98d7d01e603ac0788f091bea3ae41f2852f25f1008e789841504520e6406a80bf017644544598f0d1e223f341d98093006a008c6be8fcb01e603ac0968eb91e1237d474683e504be01840b3919884533c4c06a852d1e1e03cc07580f100ca10441cd83a51e1237d475c8f0d1e3202341f286f504523c6c12f823f231108a60798f0900ca3c4c20880f11d7203ac6fa808d07ca1bcc0b58f0b0df21eac3be80d507e23c5c1148f11082e130429185291f5908a60798f0901e23ae40758df5011a05ac7858c6b18da0d3c1f58f0704520f4a1f8c0f31e1203ac6fa8f1301e23ae41f286f90f56104406a86ec87d717943e6870d0b1108a63a1808d1e2602fc12c822902ae003c2e68ea51e2e13645a243e581b60f4e7f18eda86f3055c75280fd1cb10dde8838ea486e3249406d822704563b6c1a4c6c31e0d0c7e21091b91c810b966be82d58faa094c210426582ae3a92129cb5d1c8108fe0b2816703f73a948628e8c83df1e8482541b58822038c21887a521ba443449941b397ce2f9435c4171a08a312c22640b18b7a02c2098c1d1237503a60e78944816319ec33186a7069247642a883830c92198422485570f11026635b92f306f20552040ce3d1a6207ec724407187e2101a021c6552302010c1ee857b1fde0ddc9bf86b100e2020c34a80bd07d60942038c6a70d4a499400380b120fa054a021c6af00e2010c2bb91fa80871a94038915300fe1b5c35886a70caa089c2bf837706e21224564874b0eaa018c04c82550e6a0204021909d0fe61e7c41981710261026635291530eaa018c04c83ff014a08fc00387970f3e1dc420780e904b648dc419858b13161e2c369881880e3195435886a3044e01c4129857f049a0ffc6169357000e02043b787970e96044418082f9196e188c0d981ef0dba1cec2eb826500c211ea038c6af0aee102c1e980a522ee1abc2bb93610caa089c20182e5063e0b5435386a51fbe43641f08ac90ede1dc43cf88bb21661d544198411036a109c038871b02de39321e9c65507a60b5418043d3a2ee089c35386a50d5e15dc2018fdf07c20b9418f90d907ca0f4c3b843e58caa0b521e9c76f0f3e044445d875508224b6218fd0cb07a620ca180c71d0e890b968bb923685ab143402442d389de416c0ca85ec83d71ed422b41c984b2271a0c4d15306fa07242169099125a07ac1728189037a211c566874885a317241bb82d105a60b52170cf790f920c02145cba308a909f628291ff103907ce3ae8c8a804300845fe40c18982147201bc3f11cf100c60ea81d113f100360118035006200dc35286a30d4e01cc18f828b04fa1d5403182e1000e1e5c040831720ae1c84992932f01261dc4190876f0b561ce40da81f3208a089c006827f1316))))) (q (q (q (ReplayFast.packedGroup 6 0x4694720400f8002003c1cc83b3010e35f2007cdf506be003c00b802300063ae400880dd0056089c4818c228057000c75c8b691e1600446be805f01ba492c21987a10056067c19c801101ba02346358c6d10a200d478d826b0fb201e40b9816f1e2e3a34752850f20d100d65e186b90a7e4982015c0031d72492c19c8c6b1afa31b45d8817b0272390421186b88047026c2024017801e35f46fa8f0900461e0c0078d7d1e1237d400b80238dee1e643d287ff01b62004113822b1db63c6c78381bd0d8609e410f8f110b9a088a00bcf091afa011404680031d7243743fd8ab91c82015c00b80231e1e469402f8e8d02720f2401584390b163c6a015c11b14b5008e720802b00b9005e720805f01f603f47468ea502da10e478d858b1e1e0d0c208838c801f003c0258e40802b1c4c0a14011882a104c78d8bc31e2d000e00080031afa2d9c720400f80023e9a005c10f00a2055c6fa400380de063c21080031bea4314132400380de063c7208c09084100060058e4100023ae400180bb02ae003a000ce41017602f405f8acd1bea03c46be803d01ea0004329865f00463c4c05b8c6b18da03fc0088015037e1bf41a088d703ca077c2b18577044e3c34611878506cd005607880f51571004607a80f100ae2ae2001c0030002197c9c28001017621b2001c003001737d472080511fc20002001c00100063ae405d815710da3a92001c0010cba194c05f80bb18d631b40788d7d00063c3400580670272175429e8e4108ca12e425b83cf11cd002e05b80bf017a2b6c78480bb159a37d40788d7d00461f5437586f5000202f449280db044e08ac76d8f07037e0872001c0b7017e02f456d8f0901762b346fa80f11afa0004329865f004603546358c6d0006249411382311c823b6c07f80570dfa2e641a085631e79000e0018ea5017602f405f8acd1bea3c4c04680f11afa017c05b8adb1e12000432e8653004631ac63680671d1a04e40b68e4108723c6c0c08f0b04ba002c11889a11db5002e7898023011a017c21c8f1b18da000432980bb0cba31ac0338e8d0b8a3c3c2c587fa8007309c7204001802a3c340058f15002e35f401a8df501da3ae409d8f130a6203bc784805f0002008c06a80bb016e31ac63680df1e1e10440758f1b04be11f400889170f423a34001803f02d61f648858e411db63c2c0b280fb05b23a941a886fd09ae011a075cf1301be3c3c20880351bea002c78a80171afa03b475c80ef1e12000401180bf01d6085400181071e161b240e189d3015d041e02f816b03dd03ae78980df1e1e104401a8df500163c5400b8d7d01da3ae437887ab2095037e00a8f0d002e00d46fa80ef017e0d347e683c511ad00560058f15002e35f401a8df501da3ae409d8f130a6203bc784800100460d7c00a80df0de21eac23e87f51e363c44459858b07bd00d600b8d7d001602ec08380eb1e1a02dc05f8001017a00d475c8adb1e12005c6be800b1e2a008c78987d5124a1ba43788227046208ac3be87ab1db63c1c5c88c651e3617342f282231e2103ae05b80bf000202f401a8eb915b63c2400b8d7d004603ac4928227046208ac76d8f0700b63fdc2bb87fa820f094c09c40eb802e35f400581391c8202ec5ae4035802e35f401e800b1e2a00040118f130a62085437887ab00463c4c06a80bb086239042078034802f002c78a800100463c4c06a80bb01d603c46fa8eb90a62005c78681571c823a941bc80471e22130420789e11ee5005e00b82871e1d005e78980f11d72002c78a800110421e8c67c80eb1bea03c475c8e41017604ac0ab84c1001f011c752400b9e2603540078f0f00163c343f387a521ba041a005c00b01e63c2400b8df51e26003c7878411004603540a88edb1206036a0a8c00b07a203cc00b8df5001e3c3c000802302a22ba408a415181e23ae47898411004603540c682bd0a52130421887a319f204aa005c0171bea003c7878001017e02f405b8d7d02a23ae456d8ab91d723c4c208802301aa240c05b80bf017a2b6c78487ff044e08ac00541519bea35f47898411004603540a887990f4a10c42948fd7098204ae05d841702cd005e007800101d603bc0768d7d1e120c7c00a8f0d00aa2ae41058f191c820f3c23280a503cd00560758d7d1e1e008c06a8041002a01f437486f1221a1eac78980ed1d7203bc784841100ca008c06a8c6b18da223421b8f110a5204ac752808f02ca05ac00b8b471e163c6c1f58f06802b03ac6be80ef1f223c22007c0bf18d631b400780151bea03ac07788d6802b000488a80231e26035400a8f0901ea03cc6be81c916da3c6c04e800118d631b42ca81b7080907263d2910d05c906de26a81ad1fad00566368c6b017e003c14080150796235a00ac3050b3618aa007c3c90b1d000678980bf18d631b478b80010a5e14ac75c8f1501e203d46be8f09001e3c3c3fd83c90b16168c2c2400f9e2e003c78880bb017a02fc789852f1d722b346fa808d01e235f402f80f51e12104c0118015044e08c41158edb1e0e1b0c6328f1b0b9a097c21c88290a1218043d44015817602f405f8f130a5e3ae45668df501e235f4209802301aa240c3ff400f9e2614bc75c80f51e1202ec05e80bf159a37d40788d7d0826008c1a3800f0ffe1bdc37990dd0efa088428083e6801f3c4c01180d5017a089c118822b1db6) (ReplayFast.packedGroup 6 0x6b2038c66509f632842a98071240a038a038c05309f61a943328c0d0aa64c2c802405380a6154c33284fb194201c4124917701de15fc1c180a880e3014c2a9930b0cca13ec5dc86a500e2036c069936b01c60a645fc80de81c7199427d8ca10aa6091c11e86230bd5037e2a981ad06fe143472187310975036e27d840707ee4dcc72181ad06fe154c28682bd0c1248b425d40538aa6014c64e850d0c5a171c25d8e4280a718b47e093730cca13ec65085771fe206b41258053057a02a206cc53f0a76498206bc8810a95035699b9072817b07540e889fa815700c4626402b83aa00aa041c4f112d501f60188bc680f3262c314406b87623492033c199214a1a2c17c89871021018602891f280bf12cc486405d835e15c202cc2190dc1015e1ee896e808f17049ba40458cf2170497d40418b8e21da01ec5bb26e900d614982f5061610b484c867f06fa0b3c423817f0312157a016c4110fed00ae0e8893c804738d472582051a41004e1dc8ec48023138428e400b89822d12004c62d115a15ea000c0011c81000e2e183de8003004c02f80011d1a03ec7898003208e35f4008803c800713e48d2854880033c4c0118d7d000200ac78780091e1a31ac6368047082a306c78d400180123c3402f8f150002000c1cc83b50069000e0168ea50006002c75c400380123c3402f8013000231ac63680031e2e05fc29d8f1315ca35f400880471bea10548588f1b174e2d5c961853700d5000e0168ea500be3c540098529000600042398a330e223f1c3e186ef0956113c02080030faa00f69618df4805b002402f802d05223304089402d805a017c2a38012805b002402f8013029e3324089402b80123c3402f8f15002614a4001839d0056113c27c8467020200b4746847512ce1efc84b90af083a088436c8f1706ee3c42016c013005613e4004805f08ce04042278f0d06863c541ce8003234a3ae416691af1e2d00ae0158df5005a0174746402d8002017c78a80091e1a0e741c4847514b62d9c1ec402b802649ec004cf1300123c3c02f8f15000600041d1802d0f4a44340158f1107fe37d43ea8040805b0024787805f1e2a0e8c20880130a52008c6be80e3086100ae02f8f15074643740228220801301640008009005a35f2004cf13001237d401580118006017c78a83bb0faa1bc43d586eb0dea035c00985290862104c20a840f1e2e3c6c788910701360dc47528f0902ae004475c400980be3c54001800121620ffc7898f11081e00f46be80e30776015c3d287a3221a33e469b807d1db600248bb824107d2235c2c581fe807b0164000802d878e020a015c34d00be3c54001800101ee03ec07e8e8d1d4a05b40168df5005600f409187110f56015c0448d7c80af3c4c02f8f15002614a407183bb00ad00ae1e383c51e3200ac989402d81f63a3407e8ea502da023c030802d069a017c78a8003000231ac636806707320f1c6be8f1301ae1f543748157215e3ae45198f1702fe10a460d80d31e36095c5ec406781f63a3407e8ea502da03dc02f8f15000600f40918fc70dde055c75c90f11afa1f541dd8f1280bf004c27d805f022612b423285e680bf00040098b671afa14a40018f0f1e2614b40da4047802614a4001804680af0ffc02b405d81f64b0a02bc81f1e21011e87986f10f562092009c013022500d69b78d7c8027000c78980131e2a011c02b803512f1012e8ae8158807b11cc01e403580963c3c01a834d1e26004c78a80470a5600f65db8f16806b01746be8f1300263c54023804b1e1e3c34660803d000643cc37887ab0fea00d202ec04700024dba02bc001075e0eec7868d7d00b2020a025c0131e2a3c4c1d18047008a296a023c0131e2a3c4c02383751e1a330402b8f0f008a012a02bc003079a35f487986f10f5600f42c58f1b082a2092025c01306ea3304786804707323c54789844f0006012c78783cd1afa43cc37787c1007a12aa025c3751e1a0e640098f151e26113c00183890e120f643c687c1095614c42958eb91e2e05fc7fc4047802602ac0098375198213f43b58651041a100a022c47108ea3c5c8dc8e8c807b14c42958eb91fd23c5a009cf13089e0004232845d1e1a00f4009804196ce35f2009c013000631ac63680e3008243cc37586f10f021eac02e836506d23c3c1a0834507923c4478c809b16da15ac78d8edb1836166c37e403d9e2611947868013089e000c000936f1afa010487986eb0f0201741b28f0f068a00d64598f10802700041cd83b31e1e004c6be402380022d9a00bc269031604a2001c0031e25003e089810f0202119a001c02300063ae400088170046003c0018eb918da05f400b81a701b2305c72040238002000c75c8023002e00d40d14017801e0a1400b8f0f00063ae40bd8e8d02fe3c5c23c8d7d0a5a04e47208113095a296a01ac00f00063ae401a902f1c8100d66368c6b0002000c75c8023033e3afa011c0031d7200040d2817d034e003c720811f205d005e0078285001e35f400b8e41006a302409c88b3004500d600780031d72390481780511afa005c000803502f61db47d189f3034900d60078d7d02720f2446b802ba2ee2392011c0510bfa100a00bc00f00063ae40008c6b18da390481784011d7e05ec2178138801f008c00b800f1e1a35f409c842f1c81008e0078f0d0002013a00bc0031d72)) (q (ReplayFast.packedGroup 6 0x7bc24080f923963f148b4835f0cd2332422281ff042612520ffcc0b168a303a092c1b703de03e49848ab10d42049413185f1083d04963418023024906de24081ff090203e434181b71986129457f820c836f1a0c09284c715fe141c0db91d904c506de34f81ef036d083624084431982330c7db835f0ee6125474086c083ff2ac42cf8cc30ee507be9a081eb03de07ee011867483df07ac24085ee83d713bc08341e78a2e22749b541a58c2a034c86786cc82df03c437d416b86c60a2a074c48b0ac903260b5895f0192257407f810701d213bc907416b823e009a064c0270b7a03244aa816b09022ea40e7855102de3fba0b5c8b9004d03fe01392f102d603fa0c2c5f507f905ae0e1802681ff008c4ae40eba01a009a074c0eb12ba0c6407440eb81d616d44a940eb804e29f4074c0e912ba03ac8ec895281d703a44ae8023004e0e640b540e9804e06fc2da895312ae4bc49b280e926da258a074c02725e2041c074895f0be219c441b901b004d03a627f85050f66258a013c957004e258c4b080eb01d2008c08381e71eee257c2fc8c9707c2069435e895881d303ac4b0895d01d2228c49b40e981fe257407580e910120a4c0c281eb061e257a0f5c0e910121ebc4ab89610f0e08bc4aa418581fe0a4c07580e9100e3e04013896312c2041c0f389b712be06144ac40ff81d603a440887d712ae2584013896312a203fc083845f052d03fe4ae80ff12be0a3c4b040ff92ba03fc0d78681029611da07fc18b12c103ae4b0802501fe008c4b08945039e117c0128e8f127d03a6013896322ae2582051c0250d0d015e33780a2804f009c4ae802300ad028e7fe880b23d603a4343405792c2041c02b873312a9015e4ab802712ba028c4b08a35039e041c8dd8390804f25844ab802700ae041c4ab91bd0721028e07584bc80af19b457f84f912b2015c240849112a6062c01286870a82202427f87c709d6217c9454057831619b4344880915fe25644558025114624dc27587ef0be221044af402792ae19b44aa8487004e1a22017c5510b7a0c342ce80570afa028c01781f683cf07ac2f8895d03ce1d7445841eb8b9a03e434f866b064d079e33585cd01f24722007c00f08dd070e0e181c9895e22e20e1c9530b6a25541b1819d89e20754157819d03d61d8a0dfc5af0ba506de2f88872836b154c1c941b18b1a17fa0d2c66d109d06167ed818483472bfc5ed410595fe09da04dc1050135068627a897a833f145c363418f80b6079a0c6c4ef251d06262de858080af16f402b418195f62bc43998ad682f71ccc52c4165943a29842dd817b1282008c50c82af0ec61f5c0b2417b839e2ea20b9c02522ad05960fe8a5a81af035c63941578526465a0a8cc6720523f02095c54d1add047e2e085d2814719e42de80a30af9046e73683b31cb9041e09c811b1522041c546811f25ce29b208fc11b1522041c546921106be3ec4549844f26ca05ca083c107140e16cc4dc411b8236041c08f812b1519046e2e18138820f05440b28a9114f2046c4ad8157020d05960a88a6d027205ec546816510124b5c549869d0ad905ee0a8936514da3ec49088a9306be05ce41e8a7882af07545464151827205445488157151a46f40b2c0250272455c96b8a9282af4b9c09c41518cf6400209cc15702a22a4495e816514da04e4908816f86be0b5a0b5c5c7249e047a0b3c43d238d05960e78165152223fc09c416582ae4d945368139257a25144b54157a4fa04e20a8c11b027304e44ad414f8c0e086a09dc1d5222104e652f8a8d02722a4425485b102761964527413b82722a4452f84a9151a062c2d881d50276273417a8035152619ac8ab8e1f10122a3c3d7835d029d04ee75d861b152504e609d8138829f29b49b2836308b104ee5468463025504e652f8a8d149e07544ad807b032644443898143092629e2095c18b15224c4409c8a5f0b6a04aa09cca7d14f229b49b2924712b504ae50392cd151e062c548812391be1fe208fc8b9242215bc1e1834d12de2ea208dca790b8e256c5d481cf0202041e53693650ae504062e380c881f70e9471240eb8962258407d802501d603fe0c5895c81f74b9c4ae80fb090203fc306895f0be218ca07fc0fb09021a2c40887d701fe040425684810cce13f4429927107ee041c63d8fc104920bda083c97113464092080c0fb09021a2c35d927103620f844ab88090f8e3de44ac40ff8d4a1204345880911220bd420d893681f712b407d80e3134a1ddc24084ad1326384c40487c701fe03ec07189a50cce13f493883e107ee040420d893a820326744c984eb2516268c9028c7a81ff156407dc4ad01f64b9c4d240fb895a264c336848101f21a1440489a709fa49a42ed40eb86f622fa071c37b0b7e2fba06fd2390b96036e47a8698815323b4829824c81370b248d84071a66615ea029c4c30c51008e90c805326e630cc27d8023015201c420381ad25e610942bb836f0c5a026c42882f68153014c9b980230cca209c9798071a2ee451a029c5bb00e21894899862d0a7e14f490c8665013640141b6917700a6102a04dc2450086410a038d2190cca498429d84c50c5a026c9ab8c0d0d72091499e4053a126001c2138e8680472ee42a9850d00a601c431686290b8e3b0c0d080a906fe15dc1798113004502a6029866509f632842a9857f1706) (q (ReplayFast.packedGroup 6 0x390a01dc03b0da9076e01d8cd4803300ec00c41b98076440a0cfc03b0dbd06460ea91110fb901e603c9372831b0e0430240ff8d7603ac1cc80f581ea24242e0908f01fe0b2c968417383e21eca07ac90901ea423a0afc15f032a064c55d415f92d206644ce415d8a862d1209dc6910d59041633b8c0b0d520bb4082809118661d949b880d281ff19dc3d9860f0b82156a07ac8b90d22398a075ca8b1f624b5c08a40b1909628da056c985144203d457e40a3833e2e2204bc5190a362142049c641055d02460528cbc811b0bcc046408f812e4dca046c113034e04dc71140718662069a025c4ef0322142429a403b809600ec4048071014619b44524071807620243ba87690096023403888c910f60a7448982c080e300ec046887b0eea01c445a92770046041a038c03b101249bc025403b81d601c488881cf027622d41bf803a81170a6c155407180e2012c07c88bd0116314a038c8bd009603e4038808b8fda202c05640718096023419080e100e218c431e80a310121d7415688b480e3024c04885e10bf222d4025808d06420384340808b0cca154490c85bb242201c42d28069102a1924224808f047618aa047c04b01f2024c0488fdf0b263ca202ec5af00ba03e2046c08d009603fc058804b02ba19bc335808e82bb023402586870b5e15c407c40b1912e012c04580b102ba062c45a415d811a012c07fc1731192186c44b40b18c3e172428693750aa60b42047c04b0316224c7d8888a811b225c40480b1011e03ac15988b50ea2023404880fe81d7227c39381e4811f20243f5808f116a314c0ae88bc811f1f1c047809301d6227a0aec35d0ea2023404882f501ff08dc43540b190121f1c393808f012602340588023020e057417a8035119232244548e9f01fd05763ae923f10d502c601e80b081ff057c44f40b190d6008c08381b9117a154c05840eb98a222a2058c75d0e4e023c046887b23d6057c0e78c9d113d02b6092868a809707d402580ad11860234058887118ba0664394872b1ffa1c543bc883905a64ab4433867b0c962634240900310dd02c602580ad1072012c056802310ea023c0468193242e0562025c1d11186023c04680b1023e076c0c9804a816302c4461828112c902c604680910ea608d2056c0ad11520634075808f011a02c446a88d30a0211042668195108902c605880eb1186023c049808d01fe241c22081fd0f8903fe275808f012631740cc87250e5640243bc8c77099d03ae07580ad09d622a2075c8c3015a023c04980ff09f212bc2a084ff01d61f2c26788a881d702c40c6872d112e023c046815d032603aa07fc08f012607fc392900901fe02b445441ff83fe0634047808d02be233a0ffc08f011a05740f28193109903fe62884d1088223c2058c0b1031a236c056891f011e024c046891108821f140c98864816302c4056808f012603fc48a81ff0e4a4024269890683ff02c407f818d11aa023c04680ad122a13ac0ae81fd8326215207fc0ad115207d4275808f011a07f43e5872d02ba064c07f41fd9186023c0498c5109a6133c27f928d11e102c60c680ad011e024c04680b1123e236c0cc87c508822442056c0ad11922bfc08388c30cee063427788a5112e317439380c9091e0d2a056c0ad016307d462e872d0fb622940fe883e815b02c40568106816322f434e88c3011e024c0468091016222d42f885df0f1e13bc44f81c9020d02c6461818d112e022c011810718ba1cac3bc9277016221ea0fac897031b063446188b9095e227c45c848103e9076e42e81db10b107d627881e50e523ff43d8913a83cb023c046815e83b702340488c530e9e08da0c6c1db020e22a441f84e70126023c0c684cf09fe3de4644808d122242640fa418d811e1f2c396818c83b707940ed88c283eb0b4c44341db83b60c6c27b83f7160a02ec0fa844a83b7041c049808d012222f427785df116a16740ed887a83cb041c46181e510f6439474182e70b1a0b6a0f2c08d03b70b4c41f41b7914238a20cfd19b04a9004e18b801282ff49cc0f2416f8a721cfc1d987b8826f20c4415412797a22f4c35c40fd929626c449e869d016500ae88c8195005503d69b28289109629b205bc195131902d60ea81b6813304dc7e6409785ea069c04b80b50a7a026422192750e0e0b0c01980fd0fd2079205ac097048a1ac417a81a70d6e199c07a81ff120211a4328865f088a111c2a086fb110605bc8d780b7016a076c093819f1c0d049e23484470d6e15048d782f501c20ba40bf8127136626bc4a79313259907fe04b82f5034e008c40640f5812e3294660837f1019025e17a830317c6069c04b80991c020b0c2898adb0a7a2b341278ca5044a00cc373409985ea03d404c81a682ff12bc34b888282df069c35b886902dd03d635882f506062f8c0d38667012a03b4566864502fa05fc07a888f0aba150c0538ec31f9a2d140ff837f115e116c106935517950836070838f129a45041dc41ff85ea303c0d340f585ea4a340d34097812e1eb407a888883f7003499141efa5fe2bfc58641b783a227ba092c0f9024a06dc0f781fb10c212042358a35039e4dea0fdc02303de06dc09286c113b61dca0f7c1b7024a07bc23592e7253907be0db81ef03f506de09281b7094e167c3b989db036e167c3b984a703df0aec09241b788be17c434f8125036e) (ReplayFast.packedGroup 6 0x15c032843d146e01b44ce4065815a463c04981d11379015e9b28b2115fa26448e991f6809f1aec34e93651612268c02789ed07f20404591404f86ae02c2026c2b101c206fc05c403f8502495201dc057007e199435a803b009a078461c81bd118100ee333811300761ad405e8255009e1994331807c809f00fc03280f10d66013a032c065007e1acc45b406580ca246c5f086650cce165c032891b17c202ac27f8667012217e435991790a920502032c03f07aa019205ec285007d02ae05586630cce12e4055891b0cce0244332866317c205ec8df814081571acc2a24057807618a201fc057007d019601d862c807f02ac01f804b00ca0eac1dd8cde815700ec316858b0c51019601f804b007618b43148b810746162c5bd40578076449a01fc03b0c5218b433186670b16015c02586630cce12ec494403b807e00ec09386650cc6199c48c81e102ca2d9401889d700af12ec5c2403f824e00fc45986b303021c3a01fc03b024e012c33286630cce015c66f83bd0776339c67184b51232188c29481e119d631540c88415007e10d202bc1270096198c33383a7037100ee332822703c2049c01d80f3022900ee11380ab0322015c09386650cc6188c2d7804b0c8e190c3338b5517022d945c78031082a024405e8b71032e16b45bd826f00ca0e8c8208f9d170a0cbc5b084b516ea039c2bc852904d600ea0c8c12700961acc0c88bb5074e1c3c5d74191824e1acc0d98191024e012c331866719be06e61d584bb19ed06ce093804b0cc6199c1d383bb032e12ec6714197824e1acc0c8c8b3030323f42014057824e012c0c08cfd177601248cf8b8b11fa015a0c0c1270096199433181911cfe03e40188b9f18b6012497b40ab832e089c0c0819104da049c35986650cc6199c0558f9d0a924d948a48b5318be08cc89c8030815702ac093804b189a32e424e9100832f049c8f64191824e191c32185af0ba64a6c529835a83031acc093809d03221c3c0c0804b0d2a065c1d38c8d045a316a0cbcb6b045a2d920c8c09d2289060662a822d190d05ee0f488e0824f170c09341658d6603cc027c285009e102a093c66702ca198c35986b5024e0bbc01281130365059633186650cce24640f0803102262f1a055c6650cc6078405541278d661ad43338113024d0456359833280af0ecc66c404b822a012c45c84af12a6296c52c8a570f6e015c74d4139870e1d8a08ac04b0202015c0258a61023e2fb408a85f114c504560fc922e80af012c0e788ff00ad035e2f883ec80af0754530404b94ca04e4011804b14c216ec02b84bd05b9015e06b8a648097015c53281f90ac6062c08a81f1100e20444058f810fae059436d85f111d22bb457c8a5b024a2214282881d233a012c29988d904d6065c0ed4165a682299202bca6500ae04e6530819112a5035e0bd813880af16ec02b855314ca07c4404875d22de15ea02bca650aa6015c64e81cf0ac63ec40b2902b0b5e15c202bc22b0ac63ec40b2805701ae073c2dd8c7281af008c53281b9007a2ab474740578ac63ec40b28a650046015c0c0882d0ce617e406b422b845629947d8856302ca19bc2d7847e845729947d8822b0ac60594117c5530af6073c01191491d1d08ae2b18fb102ca154c64e81cf072616bc81541b989423a3a0bac17508f206e2044c857066a0222114c6910b163992111c1d5012508862b382d6812319f404882210c321eec64b91d9044622cc83a422383ea0242110c091041b07d409d4091841a03e404892d7022a07bc014867d044229b40338a48841b08340f888130ef620443eb92d7022a0884014809103de29b44078a488443024496b811503de4d948eb420d8122062c1068a230e662902106c09125ae04540f7902c8233187408c41ef893a2f320f2c9090c1e0be4371862882a324f42f989ac81232bfc014867d0122083401281f11012204c3bd802303ca29240a88221070a07bc3f7422190f2228c31d41e5841a07940128082841b13a409d4091986608341be867d1816210413a8aff0122034a106c67d0276182417686ca827700a40704075827601d2103cc9d09fa1c641bf889a80533ec401442018d42218a04bc49d010500a696b92db0cfa186c30788a7041a0c8c014861b031615543fe88a70c1e19f42d7820d18d200dc8fe82008053183c3d980291c02025c314402995fe4d943d9851b0a323ec427b826101f2049401482070c1e4394100c18b02120804637420785ea4194103820d0c2a185c66d8bcf04410836366849b1789080607c83bf0a4d06c62f99257144900a6014897e8203476408041378d3a4aea080c101041a22e2044ce611a4e0ef473340018b764d3400081b1164a18aa000c03d01c204dc18b83b923b215442dd803d05d6000404484f280030bac79d8001052a080479541378f663ec457180230cca3a8428e4013826e004a110c29521f5087e2518497161d087612d819e820b2bfc082421b8ec61c5c05b416b83aa05aa10ac6a117bd036e06d923881af16ec06b421383ea0382106c023096d07fe1be80d317aa10b49984089947e02242bf41fd8106279a0fad22b03e9010e27d8043243d07d68dd81f183e200943459157024a06bc24a41f183e200940f2868a83e3009434581f125ae4a720f8c0250d16455c43041e58cfe302c24081250c123f64633862915aa)))) (q (q (ReplayFast.packedGroup 6 0x1afa075c8b90966012c33b86cf247601344b68074809b19dc351858b2402239c162804c80df012c8f2806f24024c6c475807481cf354c2648da881c704341ec804a80d7038c108806b1a55038e08d8d30807700ec49740df80760ad205fc03b16f902f601d82a6817300ec44c40b7807642da058c03b104d02be01d8794815b00ec9b440ab80760c12050c03b0b4101f601d858880ef00ec5e0406f80764c62036c03b0545018601d8fd280a300ec0e3404d80760d62021c03b1f0d008601d81c0802f00ec35c401380761982001ca7d23b2000c02680130052010a009c003020601340c5810900261554235801906ea13f400b868900422022026c0270206004c00c927107c2041c53f81950265010e0c5804d141100e601d8c7a80431d743e3862f08060f84265928b0c7e4e044ca4013a5ae008466184ad06ea201400188530b8600e4021912b26ea004a021c117093100e617f81a080430dd419e401381c20bc4009401b858e138a007c03b1941000e01c91d90006214c053837509fa100c9b0854300de003c3528559029e1a6a007c00f095a12c41428fdf168a0f6c06880cf081a109c7e8806d004211b493f801a804300ec1f082b108ba0084087822501ee010c17982f512ea2df419787f3022222ec2ec81750e75010e01d815324a2161c5e540398076000c42980a5014e13f41ba936108061a9c6618805088617a41b583ef095a0a8c01c81ab05e605dc189804280070dd4001880510a63fc428a806125ae44ac24c40038006150c4299271168a02fc858803b09fa000c42992710a862d1405f80cf012a07fc1ba806d00de29f4028846d0ca2195c03b862917422df416f407785e609ea028c051000649c431191a102b90146028828510a50146001837507b63f7c93840039cfe000c01d84fd06ea11b43f084030bca1a94490860b16fa18a2001c03b06ea13f4201936110a60fd4028838b10a60dd4142845d000501be32f8bb300a239a2021c4432046010c1618e7d029901b65ae812d088e11b2032c1d510f9016e382804a800301742a88000801313dc00c400180da0174341800101f20194025802303de48642dd92111896016c004835f03be06ec03b806f0d1501de02584f70f1224ac25a88b3057d01be40487af0eba202c0f78019087e29b410a81b1205a26ea036c80300b9019602e85bb007601749ad806508a23fd462581b500da196c32a864f0dfa1b92036c39300b9019602e8683000216ec0da405d8316013e025804f145e124402e8e12809f013c026405790121d7444a8056809f062c027805d90121d74904404f8316012c3608029105e013c3424057a0b6288a027c5b70095010e057818309b900961b1804a803303240218019009603ac35d89db009e010c02b8024809f009400c91bf01d5009600c804b00862a2401280de8033013c54481630952006402e8193210e1a2440488110eba1c5c325405d808600940118abc803312a4012818b0b6207c440488110fbe1c9c3ae841b22221c5c150829f03b200640c98a4c80330fec0a1813d00ee017400c83610d5605840ad80a102da085c379405d8dee1c7c3ff815902da052202bc02311ee2c2a027c8b90086009424084af009e064c524816b02022af2027c07b0076009402184af0226013c347869109020e640a187130eba0aac14d80570e6e345c5f183050111015e1cc8ec31cde38bc07d8e28809f0e647118be3009e34844348fcb120a1afa027c39900de3a645d28e6480870324083804300ca013c02581d5259602da027c043009e015c545802502be019434e867b034e172c800900314d6044c24081d507da0884717405781fe010a027c04301fe013c51b894700da28aa027c02502be2a2c027921d13461e72027c0250086040455e80ff15161a74957804f24862afa027c11f0087009452681071512010c027805d03e2204c3bd88110fae4b3c0cc8a77091a27548ce8a8a809f010c7d88a8b259e06643998a6b01c6012c251839710221f5c8ce8a768087010c399927d14d5010e01280e103e2202417d8a8713b22a12012c025020e010c02b8a89009e00a454580230156272a021c07d00862a1203ec03b00fa13ec17a8ca100ae2a2402781f110120a4c1878a868087010c03ec02500ae2a2401e8b3b005246fc545402580ae2a240148a8b223e013c02b8a89004a00a454591790bf231a403e89cb009e015c5448029151602ae0ee8a8480fb015c54481f5009d01960808a8480af118c027c057009e2a2202bc05700bb062c51c805d0171015e02b927d009e008c59f8b0f23b2012c10f8a3d053a0b8c1af921080af00a4545866b0d3a00f401191d90096015c07c807d01f2184c51b89bd1476128c3d3405780524764545804f00ae0dfc45f80b91409015e025802303de320c40487af00ae16bc032807d853a24c2032c8951441015e011804b03de2fbc117835f26f22882027c8b900ca12bc027804b0902015c5158afd053a040417183631645015e032804f00ae04040e1899e80af015c45c804f0096120403e810102d628e202bc8b900ca12bc027804b0902288402b898480fb13c4425406580ca013c0258a2b1642264410d905a80cb0194064806d85122812032c04f009622e42408a37133a015e82d811d0ec61c5c09f404f82ae22e425884b3073203ac24080ad009e) (q (ReplayFast.packedGroup 6 0x13940138003116e110c353806d02fe03941f987f11f9a3804025802f11f60d4c018885102de18b41c0859100f9009e278805c803f07840638081005634641018e30803b0a148358404802f2a9c00f92d702e61ecc00b86a301ea009c007801d1122023200ec6b7048a486400e8425080d0076569851f1c020072013d2d701ea183c4848aa704e2009c19586250b7600c40f086b7003e0a64079804b0d461c3c05f812a804f4b5c07a8909154e09c43d9860f002e1a8c448802709361e6c08c906f084a3ec402684b5229207840188ee2804f005c01d8909154e09c43d98fd70531007e30786290c1e0254312872f201a4b5c48481730f66005c351827101de034c214801f112200e425a840101c5007e13882490656410200bd36d002e007c014804d00460004553828125ae012c01e835f07821f943a0802700624b4a01ecc3309f606b4077867d1816079c0d2403583ae17c4680922506be1d840d687e30e020274620803f0471005e00f86a905da005c8a04029803e1824014800f0c521aa4176828d0da100a67ec80ad025e0bda00bc01702fa003c8ba8cf30cfe00a4605805715a500a6007817d2676005e31685bb0002005c0be800f267e003c0be80290c5a16bc00b8fc1062218a402681a9218217e436480ed006a093c4a4820f07ae102a01ac1cf179e16a41288e9507c22ca40aa4029862e0c5430b8628802f003c0be89730c523f0436280d90171003e1498fdb00ce003c017801721460294053807906623f2c0a94017801e00bc35282f5016200341498847000e468462181130e061cda007c00d00ce012c17a8027097e452402c811300f634b2006c2b300ce003400780350a3a038417a889105ea00f440c80290dc1003e033800d0566006417a82930642089c27c8c57001e1a34039807f00c60c2485080530092054c2908819221e0cc41658fdf0f220182006c2b305ea005c27c8c57001e1a340064063800e46842a19322801b013403389e3001a006417a82930642089c8518721015201245a281530ee21d543cb833104b6018c1f190f70602067a00bc2b30032019c17a829313c618a413f85230c1e184427e8017227a00348518c0300921482074c0e9009503c6011800180022a5a046c001011903ae000929e8063000401840e58002242a070c00104d1037e00085608157000494140a3800229fa04bc00114a9024600089e8811f000454f408b80022ce2041c001169d01be00089d080bb0004539405780022312027c00113e101360008a9a8083110c00c4029809222b40514001808200a40378001035e013a020c1f110121d740458001035e000401b86a50d0202ac3af80010296000446585590d021a94009843b03e220243e3802900de0104223810b09fa00642aa814f01be063402680a725be1022026c029000201bc27f89c5025101062ac86810d4a004c21d81f1030e006404888071f0220243e3806f1076231c083402981aa000602b8001009a0102000c05d005200f400081f110121d7402b802922de081a02bc05700030004014405783e220243ae923f0052017401e81f1101201349b280f90d0647640258b1503fa1a7c02b87ee80bb084c014405781f2025c4e485f314e101360118028808300a40018443039a3eda014c029008201740f888090eba01bc15781d1139d01060018029008207c409280f9010601bc09889e4808303e4092806f0212015c3424029808200a40378a98808301040378a94808301bc070804101ca03ac61980f1011e13fc02685f90c52092407b8fb281e303e434180f10c5217e4477917881e330cc1248fb301e203de21292f30a262b4a078c683119903ae07282f500821a0c0758c33224e092414682951f660fbc17e8ad30a260dbc1798121127103ae00c812501f2000c037883514dd039602080b1003203e48ab88071f02202403787c709d6080453d850b2516173c94b40e1809e0384033c293224d0106083804100321a9c07c812500ce0bd427b801680cf455c40887d700de29ec0378505204a2942020c0f922ae01bc0208a7a805304ec33f80910052019c27c82750173302c57f80391866055417b80a50349019e106802900de019c07c8ac3024a0792033c20d024a04ec01480f900de294433f8066800347640004089900a0062042c4070486100a03bc4db003101d6161801880df062c8de81f080d722cc90087cf247604a2030c7450e3a1dc43aa808501ca087202ac4850095013607c91788083139c34f8809100e1f1c3f78f811ef2173c40e402f89f6018200fc5c1117212bc089801f0966012c0178041222a0222020c11300d500be47980ac803f22e400f923b0cee12cc025804d20d600bc183804104524bea020c4fb0a8a30cc3ab923a805f007c45c84af096600bc020404d917248ec259804b009a1a442c586ad1d864dca026c01f0cee1b3c4738e6325f5007e91d86770d9e22e4259804b009a01bc348801f103601d200fc6771172007c32e84b3247612bc35181010dfe01dc0d18055054a3eca037c01f2476160c473401f917212cc33b86cf247612bc0828aff0d46007c03788e720d6063c311858d157101be34882c5002602e40b8857b0dfd007e3518677117212cc257923b00de1b3c026804b15fe01d407580f1058a004c826801f089903c645c84b3009619dc367923b009a) (ReplayFast.packedGroup 6 0xae0028045000100860008005008a0014000802114da292497a802d032600aa016c0010202070c4c4402b8002008453692f5020229a4537800103aa00ac0e14021800a29a452485290332008401d8113034e12dc715402180420a048934021800a29240cc83290eea1d740078020805700f4031900b055d008615781d514dd007e00b8b068027047c0004005800222e4009848100ee1a44173802b25e2001400f829d020200b416b82a914da00843ae8c8b160234040918b02803f007c016c001000a04040218046803f000403b82e70026001401592f126ca22e4240915b055e29b401089430272287a002c00100b60404149800500660abc000801f005a001401088b900ee1a440f9401f8002016c1498101000a00cc02880210d3a004c01592f126ca01dc1738b01143e277c2b380b2800b0004016805b0526040403b801f05ce44c42fd832f067600ac45c83cb050a004c0898065016a001471b8e3b1c6238e40288e1b02d2099c1a185e2805b000402d82930202007c2fd802b11720f2c14292f10026044c88c80051c7600b471c40658002016c149810100ee0b9c049918f1bf90086000801700564bc40098a6d00ee0b9c4c78a2905122c1a00fc35f003e016c000807705ce22e434880210d1e4614057843b03120194000801300564bc49b288b909020a4c8e381d11d210196000801300564bc49b2807705ce005c14988df0b3200cc1c2922e803f0004009802b25e201dc08988b90d22016c19d81010526007a02dc935000100ae015800080a3000403b81e10026044c45c86911c79011e000807705ce22e42408dfd028e00ca021c047000100ce00980648063027c018807f010500c66dc8db309923552015c013117212dc27d88b70056029402140218026044c39b80010d5e22e401083d116ed008600086b10d463a0c010802b8026044c39b40218bee021c761833e8027000445c80770102000445c80770d221a3c173805b08c2116c2588021218a247404d91b122162de401980cd0176033c0fd81f7174a004c2d382a51609008600088b9096201dc17381c9004201c47e8833703f6078a010c001002e016c45c80770d221a3c17381c9000212c499a846508b600ac4598c45069a445402e80c501a20084018813500c2040403540219032008402881ec8057000499a80c30c0601bc04e801303c200ac2ac808f0122018477d8d7b00f63c02048c32502a203f2047c0631a31020634893748043312c010890e80ef423c000405b8002170400088b90962206c00088b9096201dc347805a80ef000445c84b100ee1adc741808f0102033c459842900ba308402a4077800222e425880771121023e03b80bd0103012c040807d1ebd0206040804f80a6015c6da404b809601cc02c807f1b4d012e0278db1009636ea03ecf6900fa371a040cdab040608241058f1d1dee461479940778e161dfc02c879e80df0254385405580aa01bc03b808100a6020e0558d5681033d5c2648eaa80ef01cc02c80e680df01bc03980591b5d01be6e280531eb9015604f885b00f202c2027c07900f63d52026c1d50ae500e60cd8015a3a6005201bc56722b500c601890e7135500c62858030806b170400040318a06264a013c8b90001008e2e58000801f0404000400d83920006000927d009d000600b80df001e00340138001030a01ba007c001009e000c030400d809e000c0008061002e013c001800d004e025c051808f001e01340a58e79020e015401b80eb07c200ec139400fa41e0002006c017001a003c018804f0006008c01c40318172003c037800d004e008c05180351cf200c41f082af0eb640248e1808e806b00340268023006900de01b80768073009c026800100620202006c0bf009e49f400085f5001a013473c83e10072009c051808301950036027800d24fa00c40008003004e0206030920c80ef13f40208039002200e402ec04100ed00d601a8000809f017400b80df004e013c04086db0f6230740514081802e037c013804f020e1b6c0118ffd2482000202ac199020d013e04080010be20134063814b01a6020400085f501220094027805503aa0b5a063c081000217d40378017001e031a069c081000217c40d7804c818f028c047809700ba041c0cc8d448103008c06380a323b2017400b8107183a1ebc04780970fa60202063c0d5009a17cc05fc00f00dd0216459834d010902e601c8e7881633ac47ba84c91ee102b66958e6d00da3982055cdbd09923712054c77b2559029e01d92a2814b423c45c86910395027e6e687931ab5027604e8ecd1daa01b46b4409d813a01ec03f8d6c813b359c0398ed0812b1e2c03f879e811b359403682b680ef00bc03b408b807609f2041c0ab0106140404540818a0a00ec812404b8736012a03fc3a5009501f61d0804a80f70e9c02540798766012a039c3bd009501b61d6804a80cf0ea4025406380f6012a030c5b5009501661d8804a80af0e7c0254053876e012a01fc49f009500f6249804a8077122c025401989be006201cc3f7003100be27a8018805b0e6c0164029890600a2016c0dd005900a62768394804f039407884eb003203942b1802700060fcc22187f11f9a012c272802905de22dc017402989d600640728563004e000c1f984430fe23f3402584e5116e00a4179802f8e7a1ab404f8e648053))) (q (ReplayFast.packedGroup 5 0xec9b281668057005c59a4015807e005200ccb3501262d3200ac0630021002e05b800a802313c40c98014800f000c0104005a01e18dc31c90268007005c0018005001a011c08340058a5200cc0138481007a00440608019000a00b40158007001e020c03081d51ec23c1403c82191b9900b629480910a062a02015ced31dae0164765400789ce14a404780810882022c0748c930bf2173c61b8088800b009c230802b266a116c23280330022006429480c1007a00b404c80c5000a10ac003806900960dcc0bf81c4805b14a4060809d011e1404018814500b6029a00cc529018200f424083e11166006499a809d011e0204280844105c2324c02a807b03a50066459803d0032012443f4011804e00f4008805d116601d4862802d00660064232805301910046020802f004e00f429480110a5200b4013803d006600bc020806d003211947b683ff011900462a7801080db10a44598010806714a4019405380b606da023c4f9008e1522025c07d00ed006e00d8076807b014c03b400d806a003200cc3db00950036019800f004e017c00680710a7a14fc761803d116601b4042801880db009c01e806f00da3112037c02700be01c401e88b31d8614fc29e8019803205e4610406d80de0cb201ec05f00e200347618113007a016e02d807f00e6349a02dcd3100f6399a02ac07f00da3712018c03100aa3dd40368f66809f019c02d8a6c809701dc07180530096013a04ac07701c6014c1ed408f8076064c047408d811a381202ac03100f601cc7b18f6f09923aba00cc0550031024e0cd8c1d0ae600543db8205015102462808106809f013c048407d858e0282027c04f00f902466d58f5f00da3d42002c00512f900068848000811f00143a34089800a18d2043c0050b71020e00285108103001446e407190860002037c005266101ae000800525f5019e259800080cb1a4c000405f8cf2000202dc4b10001015e0028a4880a71a440004051800a2b2a023c4af0001010e0028a50807b000401e85cb000239b401e805f002e010c00281a711ba38a2021c0050002011c021803d00ee008421e805126ca23d4801848108a61ebc3e99293020d0146000800501b600f201bc569006d011e000803d020239b40218bdd008e014424084b326ca29b459581d5006e403a028c001221200f2023c0050a52069c00288e31c5101169788000808700043f0803d800201dc01e8e6d0d2222e201ec043007a393c0228e5b00a617dc69540458b5e010c1a692010c49010e2d78e61015a019c02b8e6b20d6396a01ec03d1cb6014c7378d2a807b25dc91a403b800a292a019c005034d00b699a85750111) (q (ReplayFast.packedGroup 4 0x12001c0110026005c4cd8003166e266406b4021802a007e0008481003d004600780150046005c022802500222d3401089b1005630740cd91e8802300540078025008a07ac0008481000e007c01391d300221dd4104820b0ae64ab45954027802a003c012804503d6000424080230082006401d4011802a003c01180010902011400981eb001a00b40024007802a001c2408000800f003c0128015001e001c014802700ce07ac01e8011009e066c00c803b03aa00346ae880d1a2d00660cd85050a6a21243e882811f021882008c0110051001e00a800f0052009c00b806703d6001c02880190041001e0078025000e00540148027002e019c0f5803100722cc2018c015004e019c0f5804d005300540078027002e019c00f89b1133600cc11189aa803f0054033801f001e1a740f58013006200a447c80048053005493480288063003c4ca9245132d00a600a86710a0a00a440e835f105a02543de831c803f0054007806703d600f40278031002600fc09b4015801e0052001c003003d01060018a6c807f000c468403b80062c0201ac003160500ce001898e8063000c4c1402f80062c7a010c00314dd0056001802500420054064402d8006044c0438e2e804b000c02b804303aa017c01a8065090200b40128061033900b60018057008a) (ReplayFast.packedGroup 3 0xc00a8001050a008c1e5805f00d6006c001801500020f44009805f081600742e886af00160022001c003004200540078007000a0094001869d0022008c009804503d60004240819b003200d42f88b86800f0054007800500061a740088023002601140f5800109020034003801707d9001600780150022008c009804503d60004240800d0082001400bc0370059001e00a801f000700540088017008a07ac00189ab008201345984003802a00440098017008a07ac0018007136a01340174007802a003c0128011002e01140f580070d3e17c43f78775004e00cc956820b241d009e00a8011008a07ac2f880010902)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37822 : (runProg 6 (evenMask 217) (s37822,get4 s37822 0) p37822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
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
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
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
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h10 h14 h20 h26 h28 h29 h30 h64 h76 h78 h84 h90 h93 h102 h104 h107 h115 h120 h128
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u51 := (R u115 Z2613 115)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s37822 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3833,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z977 20),(R (R Z5421 u29 29) u93 93),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u102 Z1968 102),(R Z6216 u104 104),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2849 u56 56),(R Z7042 u10 10),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R Z189 u76 76),Z4322,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1182,(R (R (R Z5558 u29 29) u93 93) u107 107),Z1182,Z1182⟩,⟨Z2242,(R Z6456 u28 28),Z2242,Z2242⟩,⟨(R u121 (R u115 Z3059 115) 121),Z7200,(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4590 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1574 u29 29),(R Z5755 u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2402,(R Z6688 u104 104),Z2402,Z2402⟩,⟨Z3386,(R Z7559 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z742 71),(R Z4848 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1756 102),(R Z6010 u104 104),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2612 u118 118),(R Z6813 u104 104),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1073 u93 93),Z5465,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u7 Z1997 7),Z6280,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u115 Z2868 115),(R Z7071 u10 10),(R u115 Z2868 115),(R u115 Z2868 115)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4384 u29 29) u93 93),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5588,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2258,Z6520,Z2258,Z2258⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7290,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z514,Z4648,Z514,Z514⟩,⟨Z1606,(R Z5789 u107 107),Z1606,Z1606⟩,⟨(R Z2450 u107 107),(R (R Z6738 u10 10) u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3446,(R Z7625 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z804,(R Z4879 u76 76),Z804,Z804⟩,⟨Z1822,Z6048,Z1822,Z1822⟩,⟨(R u115 Z2659 115),(R Z6847 u28 28),(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z3996 u29 29) u76 76) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,Z5488,Z1108,Z1108⟩,⟨(R u57 Z2095 57),Z6340,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u57 Z2948 57) u58 58),(R (R Z7097 u10 10) u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4414 u29 29) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1363 u28 28),Z5631,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,(R Z6568 u28 28),Z2295,Z2295⟩,⟨(R Z3233 u64 64),Z7421,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4801 u76 76),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1659,Z5822,Z1659,Z1659⟩,⟨(R (R Z2501 u104 104) u128 128),Z6755,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3515,(R Z7746 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z847 65),Z5218,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1844,(R Z6104 u10 10),Z1844,Z1844⟩,⟨(R u120 (R u115 Z2697 115) 120),Z6872,(R u120 (R u115 Z2697 115) 120),(R u120 (R u115 Z2697 115) 120)⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4042 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5526 u29 29) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2173,Z6392,Z2173,Z2173⟩,⟨(R u121 Z2964 121),(R (R Z7153 u10 10) u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4484,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1391,(R Z5679 u107 107),Z1391,Z1391⟩,⟨Z2346,(R Z6636 u104 104),Z2346,Z2346⟩,⟨Z3328,Z7501,Z3328,Z3328⟩⟩,⟨⟨(R (R u14 (R Z678 u10 10) 14) u30 30),(R (R (R Z4824 u29 29) u76 76) u93 93),(R (R u14 (R Z678 u10 10) 14) u30 30),(R (R u14 (R Z678 u10 10) 14) u30 30)⟩,⟨Z1715,Z5970,Z1715,Z1715⟩,⟨(R u121 Z2551 121),Z6782,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3568,Z7815,Z3568,Z3568⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5269,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1871,(R Z6154 u10 10),Z1871,Z1871⟩,⟨Z2745,(R Z6892 u10 10),Z2745,Z2745⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3859,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z986 20),(R (R Z5425 u29 29) u93 93),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6232,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u120 Z2853 120),(R (R Z7048 u10 10) u104 104),(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4342,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1206 u56 56),(R (R Z5564 u29 29) u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2246,Z6468,Z2246,Z2246⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7213,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4596 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1585,Z5761,Z1585,Z1585⟩,⟨Z2411,Z6714,Z2411,Z2411⟩,⟨Z3424,(R Z7578 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z749 71),(R Z4862 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,Z6020,Z1765,Z1765⟩,⟨(R u115 Z2644 115),Z6823,(R u115 Z2644 115),(R u115 Z2644 115)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,Z5472,Z1077,Z1077⟩,⟨(R u71 Z2021 71),Z6296,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R Z7077 u10 10) u104 104),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4391 u29 29) u93 93),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5592,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2262,(R Z6534 u28 28),Z2262,Z2262⟩,⟨(R u62 Z3182 62),Z7367,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z531,Z4668,Z531,Z531⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5795 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z6742 u10 10),Z2454,Z2454⟩,⟨Z3454,Z7676,Z3454,Z3454⟩⟩,⟨⟨(R Z808 u78 78),(R Z4887 u76 76),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1826,(R Z6064 u28 28),Z1826,Z1826⟩,⟨(R u115 Z2663 115),Z6857,(R u115 Z2663 115),(R u115 Z2663 115)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4004 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1116,(R (R Z5511 u29 29) u93 93),Z1116,Z1116⟩,⟨(R u121 Z2126 121),Z6356,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2952 121),(R Z7105 u10 10),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4419 u29 29) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1370,Z5637,Z1370,Z1370⟩,⟨Z2310,(R Z6584 u104 104),Z2310,Z2310⟩,⟨Z3257,(R Z7450 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R Z625 u29 29),(R Z4806 u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u1 Z1674 1),Z5839,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6760,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3522,(R (R Z7759 u28 28) u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5225 u29 29) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1852,(R Z6116 u10 10),Z1852,Z1852⟩,⟨(R u120 Z2704 120),Z6878,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4197 u29 29) u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5542 u29 29) u93 93) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2185,Z6408,Z2185,Z2185⟩,⟨Z3018,(R Z7157 u10 10),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z344 7),Z4497,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5686,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2354 62),Z6648,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3351,Z7515,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z713 7),(R Z4830 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1738 u38 38),Z5980,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2573,(R Z6788 u104 104),Z2573,Z2573⟩,⟨Z3574,(R Z7825 u104 104),Z3574,Z3574⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5275,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1894 u38 38),(R Z6168 u10 10),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2766 u118 118),(R (R Z6896 u10 10) u104 104),(R Z2766 u118 118),(R Z2766 u118 118)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3863,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1030,(R Z5434 u107 107),Z1030,Z1030⟩,⟨(R u7 Z1984 7),Z6248,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u115 Z2857 115) 120),(R Z7056 u10 10),(R u120 (R u115 Z2857 115) 120),(R u120 (R u115 Z2857 115) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4366,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1222,(R (R Z5570 u29 29) u93 93),Z1222,Z1222⟩,⟨Z2250,Z6484,Z2250,Z2250⟩,⟨Z3117,Z7225,Z3117,Z3117⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4619 u107 107),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1597,Z5768,Z1597,Z1597⟩,⟨Z2430,Z6728,Z2430,Z2430⟩,⟨Z3430,(R Z7591 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u14 Z762 14),(R (R Z4868 u76 76) u107 107),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R Z1791 u51 51),Z6028,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u115 Z2648 115),(R Z6839 u28 28),(R u115 Z2648 115),(R u115 Z2648 115)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3886,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,(R Z5477 u107 107),Z1088,Z1088⟩,⟨(R Z2052 u38 38),(R Z6310 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2939 57),(R Z7082 u10 10),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4396 u29 29) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1341,(R Z5608 u107 107),Z1341,Z1341⟩,⟨Z2282,(R Z6544 u28 28),Z2282,Z2282⟩,⟨(R u126 Z3199 126),(R Z7390 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4730,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1638,(R Z5801 u107 107),Z1638,Z1638⟩,⟨Z2472,(R Z6746 u10 10),Z2472,Z2472⟩,⟨Z3471,(R Z7696 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z814 1),(R Z4893 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1830,Z6076,Z1830,Z1830⟩,⟨Z2680,Z6861,Z2680,Z2680⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4014 u76 76) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1126 u118 118),(R (R Z5515 u29 29) u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2157 u58 58),Z6368,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z2956 121),(R (R Z7129 u10 10) u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4434 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1376,Z5666,Z1376,Z1376⟩,⟨Z2320,Z6604,Z2320,Z2320⟩,⟨(R Z3261 u128 128),Z7472,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R Z4813 u29 29) u76 76) u93 93),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u65 Z1694 65),Z5859,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u115 Z2535 115) 121),Z6770,(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,⟨Z3528,(R Z7798 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R Z5233 u29 29) u93 93),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1859,(R (R Z6130 u10 10) u28 28),Z1859,Z1859⟩,⟨Z2723,(R Z6884 u10 10),Z2723,Z2723⟩,Z3758⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4227,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u71 Z1163 71),(R (R Z5547 u29 29) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2194,Z6424,Z2194,Z2194⟩,⟨(R u57 Z3030 57),(R Z7167 u10 10),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4555 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5692,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6664,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3359,(R Z7527 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),(R Z4837 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1744 102),(R Z5990 u28 28),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2582 u58 58),Z6798,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3611,(R Z7835 u104 104),Z3611,Z3611⟩⟩,⟨⟨(R Z943 u51 51),(R Z5283 u107 107),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u102 Z1900 102),Z6184,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u62 Z2777 62),(R Z6900 u10 10),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1049 u29 29),Z5447,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1992 7),Z6264,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u115 Z2862 115),(R Z7066 u10 10),(R u115 Z2862 115),(R u115 Z2862 115)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4372 u29 29) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1229 u84 84),(R (R Z5576 u29 29) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2254,Z6500,Z2254,Z2254⟩,⟨(R Z3123 u128 128),Z7262,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z493,Z4628,Z493,Z493⟩,⟨(R Z1602 u93 93),Z5775,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2441,(R Z6734 u10 10),Z2441,Z2441⟩,⟨Z3439,(R Z7595 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u14 Z774 14),(R (R Z4874 u76 76) u107 107),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1818,Z6036,Z1818,Z1818⟩,⟨(R u115 Z2655 115),(R (R Z6843 u28 28) u104 104),(R u115 Z2655 115),(R u115 Z2655 115)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3983 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1102 u30 30),Z5482,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2056 u38 38) u56 56),Z6324,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u57 Z2944 57),(R Z7088 u10 10),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4405 u29 29) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1358,(R Z5623 u107 107),Z1358,Z1358⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6554 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z7413 u28 28),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨Z555,(R Z4772 u76 76),Z555,Z555⟩,⟨Z1646,(R Z5816 u107 107),Z1646,Z1646⟩,⟨Z2481,Z6750,Z2481,Z2481⟩,⟨Z3503,(R Z7737 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z827 1),Z5210,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1835,Z6092,Z1835,Z1835⟩,⟨(R (R Z2687 u51 51) u56 56),Z6866,(R (R Z2687 u51 51) u56 56),(R (R Z2687 u51 51) u56 56)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4027 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R (R Z5522 u29 29) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2162 u10 10) u58 58),Z6380,(R (R Z2162 u10 10) u58 58),(R (R Z2162 u10 10) u58 58)⟩,⟨(R u121 Z2960 121),(R Z7145 u10 10),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4466,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1386,(R Z5672 u107 107),Z1386,Z1386⟩,⟨Z2336,Z6622,Z2336,Z2336⟩,⟨Z3319,Z7490,Z3319,Z3319⟩⟩,⟨⟨(R (R u14 (R Z673 u10 10) 14) u30 30),(R (R (R Z4818 u29 29) u76 76) u93 93),(R (R u14 (R Z673 u10 10) 14) u30 30),(R (R u14 (R Z673 u10 10) 14) u30 30)⟩,⟨(R u65 Z1701 65),(R Z5959 u10 10),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u115 Z2544 115) 121),Z6776,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,⟨Z3551,Z7806,Z3551,Z3551⟩⟩,⟨⟨(R u26 Z884 26),Z5251,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1866 u104 104),(R Z6144 u10 10),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2738,(R Z6888 u10 10),Z2738,Z2738⟩,Z3763⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4314 u29 29) u93 93),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u71 Z1171 71),(R (R (R Z5552 u29 29) u93 93) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,Z6444,Z2207,Z2207⟩,⟨(R u121 (R u115 Z3046 115) 121),Z7189,(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4576,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,Z5704,Z1553,Z1553⟩,⟨(R u126 Z2386 126),(R Z6676 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3380,(R Z7547 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z733 71),(R Z4842 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1751 102),Z6000,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2607 u118 118),Z6803,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3618⟩,⟨⟨(R u20 Z971 20),Z5301,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1911,Z6200,Z1911,Z1911⟩,⟨Z2825,(R Z7017 u104 104),Z2825,Z2825⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3835,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z980 20),(R (R (R Z5422 u29 29) u93 93) u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6220,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R (R Z2850 u51 51) u56 56),(R (R Z7043 u10 10) u28 28),(R (R Z2850 u51 51) u56 56),(R (R Z2850 u51 51) u56 56)⟩⟩,⟨⟨(R Z190 u84 84),Z4330,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z1183 20),(R (R Z5559 u29 29) u93 93),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2243,Z6460,Z2243,Z2243⟩,⟨Z3071,Z7202,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),(R Z4592 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1577 u29 29),(R Z5757 u107 107),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2404,Z6704,Z2404,Z2404⟩,⟨Z3388,Z7563,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4859 u76 76) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1757 102),(R Z6012 u104 104),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u115 Z2640 115),Z6815,(R u115 Z2640 115),(R u115 Z2640 115)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1074 u93 93),Z5467,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2016 71),Z6284,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 Z2911 120),(R (R Z7072 u10 10) u28 28),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u102 Z286 102),(R (R (R Z4386 u29 29) u93 93) u107 107),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u121 Z1276 121),(R Z5589 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2259,Z6524,Z2259,Z2259⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7309,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z515,Z4652,Z515,Z515⟩,⟨Z1614,(R Z5790 u107 107),Z1614,Z1614⟩,⟨Z2451,(R Z6739 u10 10),Z2451,Z2451⟩,⟨Z3447,Z7630,Z3447,Z3447⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z4882 u76 76),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1823,Z6052,Z1823,Z1823⟩,⟨(R u115 Z2660 115),Z6850,(R u115 Z2660 115),(R u115 Z2660 115)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3998 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1110,Z5493,Z1110,Z1110⟩,⟨(R u121 Z2115 121),Z6344,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2949 121),(R Z7100 u10 10),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4415 u29 29) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1364 u28 28),Z5632,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2299,Z6572,Z2299,Z2299⟩,⟨(R Z3234 u64 64),Z7442,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R Z4803 u76 76),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R u1 Z1663 1),Z5827,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2503 u128 128),Z6756,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3517,(R (R Z7749 u28 28) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z849 65),Z5221,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1846,(R Z6108 u10 10),Z1846,Z1846⟩,⟨(R u120 (R u115 Z2698 115) 120),(R Z6874 u104 104),(R u120 (R u115 Z2698 115) 120),(R u120 (R u115 Z2698 115) 120)⟩,Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4046 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5528 u29 29) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2175,Z6396,Z2175,Z2175⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7154 u10 10),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4486,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1392,Z5680,Z1392,Z1392⟩,⟨Z2347,Z6638,Z2347,Z2347⟩,⟨Z3333,Z7508,Z3333,Z3333⟩⟩,⟨⟨Z705,(R (R (R Z4825 u29 29) u76 76) u93 93),Z705,Z705⟩,⟨Z1726,Z5972,Z1726,Z1726⟩,⟨Z2560,(R Z6783 u28 28),Z2560,Z2560⟩,⟨Z3569,Z7821,Z3569,Z3569⟩⟩,⟨⟨(R Z913 u84 84),Z5270,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1885,(R Z6160 u10 10),Z1885,Z1885⟩,⟨Z2757,(R Z6893 u10 10),Z2757,Z2757⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3860,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z989 20),(R (R Z5427 u29 29) u93 93),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6236,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u120 Z2854 120),(R Z7049 u10 10),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z194,Z4347,Z194,Z194⟩,⟨Z1210,(R (R Z5565 u29 29) u93 93),Z1210,Z1210⟩,⟨Z2247,Z6472,Z2247,Z2247⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7216,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4614 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1586,Z5762,Z1586,Z1586⟩,⟨Z2413,Z6715,Z2413,Z2413⟩,⟨Z3425,(R Z7588 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z751 71),(R Z4864 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1787,Z6022,Z1787,Z1787⟩,⟨(R u115 Z2645 115),Z6826,(R u115 Z2645 115),(R u115 Z2645 115)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1079,(R Z5473 u107 107),Z1079,Z1079⟩,⟨(R u71 Z2022 71),Z6300,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z7078 u10 10),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4392 u29 29) u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),Z5594,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨Z2264,(R Z6536 u28 28),Z2264,Z2264⟩,⟨(R u62 Z3191 62),(R Z7372 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z540 u76 76),Z4670,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1634,(R Z5796 u107 107),Z1634,Z1634⟩,⟨Z2459,(R (R Z6743 u10 10) u104 104),Z2459,Z2459⟩,⟨Z3456,(R Z7688 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z809 u76 76),(R Z4888 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1827,Z6068,Z1827,Z1827⟩,⟨(R u115 Z2664 115),(R Z6858 u104 104),(R u115 Z2664 115),(R u115 Z2664 115)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4010 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1119,(R (R (R Z5512 u29 29) u93 93) u107 107),Z1119,Z1119⟩,⟨(R u121 Z2128 121),Z6360,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2953 121),(R (R Z7118 u10 10) u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4420 u29 29) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1372,Z5642,Z1372,Z1372⟩,⟨Z2316,Z6592,Z2316,Z2316⟩,⟨(R Z3258 u128 128),Z7465,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z638,(R Z4807 u76 76),Z638,Z638⟩,⟨(R u1 Z1675 1),Z5841,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2507,Z6761,Z2507,Z2507⟩,⟨Z3524,(R (R Z7761 u28 28) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5227 u29 29) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1853,(R Z6120 u10 10),Z1853,Z1853⟩,⟨(R u120 Z2709 120),Z6879,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3741⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4199 u29 29) u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5543 u29 29) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2186,(R Z6410 u28 28),Z2186,Z2186⟩,⟨(R u57 Z3019 57),(R (R Z7163 u10 10) u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4506,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5687,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6650,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3352,Z7516,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z714 7),(R Z4832 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u102 Z1739 102),Z5982,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2576,Z6790,Z2576,Z2576⟩,⟨Z3579,Z7827,Z3579,Z3579⟩⟩,⟨⟨Z917,Z5276,Z917,Z917⟩,⟨(R Z1895 u38 38),Z6172,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R Z2767 u118 118),(R Z6897 u10 10),(R Z2767 u118 118),(R Z2767 u118 118)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3864,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1044 u29 29),Z5439,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1986 7),Z6252,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u115 Z2858 115) 120),(R Z7061 u10 10),(R u120 (R u115 Z2858 115) 120),(R u120 (R u115 Z2858 115) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4367,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1223 120),(R (R Z5571 u29 29) u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2251,Z6488,Z2251,Z2251⟩,⟨(R Z3118 u128 128),(R Z7253 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z4620 u107 107),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1598,Z5770,Z1598,Z1598⟩,⟨Z2431,(R Z6731 u10 10),Z2431,Z2431⟩,⟨Z3433,(R (R Z7592 u28 28) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u14 Z770 14),(R (R Z4869 u76 76) u107 107),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u115 Z1794 115),(R Z6030 u10 10),(R u115 Z1794 115),(R u115 Z1794 115)⟩,⟨(R u115 Z2649 115),(R Z6840 u28 28),(R u115 Z2649 115),(R u115 Z2649 115)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3918 u29 29) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,(R Z5479 u107 107),Z1095,Z1095⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6312 u28 28),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z2940 57),(R Z7084 u10 10),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4397 u29 29) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1352,Z5610,Z1352,Z1352⟩,⟨Z2285,(R Z6548 u28 28),Z2285,Z2285⟩,⟨(R u126 Z3205 126),Z7398,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4732,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1640,(R Z5805 u107 107),Z1640,Z1640⟩,⟨(R Z2475 u64 64),(R Z6747 u10 10),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3472,(R Z7707 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z817 1),(R Z4899 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,Z6080,Z1831,Z1831⟩,⟨(R u20 Z2681 20),Z6863,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4022 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1127 u118 118),(R (R Z5517 u29 29) u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2159 u10 10) u58 58),Z6372,(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,⟨(R u121 Z2957 121),(R (R Z7130 u10 10) u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4435 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1378,Z5668,Z1378,Z1378⟩,⟨Z2321,Z6608,Z2321,Z2321⟩,⟨Z3263,(R Z7480 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z4814 u29 29) u76 76) u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u65 Z1695 65),Z5939,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2538 121),Z6771,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3530,Z7799,Z3530,Z3530⟩⟩,⟨⟨(R u20 Z877 20),Z5235,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1860,(R (R Z6132 u10 10) u28 28),Z1860,Z1860⟩,⟨Z2729,(R Z6885 u10 10),Z2729,Z2729⟩,Z3759⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4230,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u71 Z1165 71),(R (R Z5549 u29 29) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2196,Z6428,Z2196,Z2196⟩,⟨(R u57 Z3031 57),(R Z7170 u10 10),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4562,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5696,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2377 126),Z6668,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3372,(R Z7529 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R Z4839 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,(R Z5992 u28 28),Z1746,Z1746⟩,⟨(R Z2584 u58 58),Z6799,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3613,(R Z7844 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u115 Z958 115),Z5292,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨(R u102 Z1902 102),Z6188,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u62 Z2781 62),Z6948,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1056,Z5448,Z1056,Z1056⟩,⟨(R u7 Z1993 7),Z6268,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u115 Z2863 115),(R Z7068 u10 10),(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4374 u29 29) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,(R (R Z5582 u29 29) u93 93),Z1235,Z1235⟩,⟨Z2255,Z6508,Z2255,Z2255⟩,⟨Z3124,Z7274,Z3124,Z3124⟩⟩,⟨⟨Z500,Z4644,Z500,Z500⟩,⟨(R Z1603 u93 93),Z5777,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2443,(R Z6735 u10 10),Z2443,Z2443⟩,⟨Z3441,(R Z7596 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z777,(R (R Z4875 u76 76) u107 107),Z777,Z777⟩,⟨Z1819,Z6040,Z1819,Z1819⟩,⟨(R u115 Z2656 115),(R Z6844 u28 28),(R u115 Z2656 115),(R u115 Z2656 115)⟩,Z3666⟩⟩,⟨⟨⟨Z35,(R Z3990 u76 76),Z35,Z35⟩,⟨Z1103,Z5484,Z1103,Z1103⟩,⟨Z2083,Z6328,Z2083,Z2083⟩,⟨(R u57 Z2945 57),(R (R Z7090 u10 10) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4406 u29 29) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1359,Z5625,Z1359,Z1359⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6556 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3211,Z7416,Z3211,Z3211⟩⟩,⟨⟨Z564,(R Z4777 u76 76),Z564,Z564⟩,⟨Z1649,Z5817,Z1649,Z1649⟩,⟨Z2484,Z6751,Z2484,Z2484⟩,⟨Z3505,(R Z7739 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z840 65),Z5212,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1836,Z6094,Z1836,Z1836⟩,⟨(R u120 (R u115 Z2693 115) 120),Z6867,(R u120 (R u115 Z2693 115) 120),(R u120 (R u115 Z2693 115) 120)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4028 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5523 u29 29) u93 93) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2164,(R Z6382 u104 104),Z2164,Z2164⟩,⟨(R u121 Z2961 121),(R (R Z7147 u10 10) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4467,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1388,(R Z5673 u107 107),Z1388,Z1388⟩,⟨Z2342,Z6628,Z2342,Z2342⟩,⟨Z3321,(R Z7491 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R u14 (R Z675 u10 10) 14) u30 30),(R (R (R Z4819 u29 29) u76 76) u93 93),(R (R u14 (R Z675 u10 10) 14) u30 30),(R (R u14 (R Z675 u10 10) 14) u30 30)⟩,⟨(R u65 Z1703 65),(R Z5960 u10 10),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u115 Z2547 115) 121),Z6777,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,⟨Z3563,(R Z7808 u104 104),Z3563,Z3563⟩⟩,⟨⟨Z897,Z5252,Z897,Z897⟩,⟨(R Z1867 u104 104),(R Z6148 u10 10),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2740,(R Z6889 u10 10),Z2740,Z2740⟩,Z3764⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4315 u29 29) u93 93),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u71 Z1172 71),(R (R (R Z5553 u29 29) u93 93) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2209,Z6448,Z2209,Z2209⟩,⟨(R u121 Z3048 121),(R Z7192 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4582,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1558,Z5707,Z1558,Z1558⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6680 u104 104),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3382,Z7550,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z736 71),(R Z4843 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1752,Z6002,Z1752,Z1752⟩,⟨(R Z2608 u118 118),Z6804,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3619⟩,⟨⟨(R u20 Z973 20),Z5302,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1923,Z6204,Z1923,Z1923⟩,⟨Z2839,(R Z7037 u10 10),Z2839,Z2839⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z982 20),(R (R Z5423 u29 29) u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6224,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R Z2851 u51 51),(R Z7045 u10 10),(R Z2851 u51 51),(R Z2851 u51 51)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4334 u107 107),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u20 Z1187 20),(R (R Z5560 u29 29) u93 93),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2244,Z6464,Z2244,Z2244⟩,⟨(R (R Z3092 u58 58) u64 64),Z7204,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4594 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1578,(R Z5759 u107 107),Z1578,Z1578⟩,⟨Z2407,Z6708,Z2407,Z2407⟩,⟨Z3390,Z7564,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z746 71),(R Z4860 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,Z6014,Z1758,Z1758⟩,⟨(R u115 Z2642 115),Z6818,(R u115 Z2642 115),(R u115 Z2642 115)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1075 u93 93),Z5469,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2018 71),Z6288,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z7075 u10 10),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u102 Z289 102),(R (R (R Z4387 u29 29) u93 93) u107 107),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u121 Z1277 121),Z5590,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2260,Z6528,Z2260,Z2260⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7322 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z518,Z4660,Z518,Z518⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5792 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2452 u107 107),(R Z6740 u10 10),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3451,(R Z7633 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z4883 u76 76),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1824,Z6056,Z1824,Z1824⟩,⟨(R u115 Z2661 115),Z6853,(R u115 Z2661 115),(R u115 Z2661 115)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3999 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1113,Z5495,Z1113,Z1113⟩,⟨(R u121 Z2117 121),Z6348,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2950 121),(R (R Z7102 u10 10) u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4416 u29 29) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1368,Z5634,Z1368,Z1368⟩,⟨Z2304,Z6576,Z2304,Z2304⟩,⟨Z3255,(R Z7444 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z599,(R (R Z4804 u76 76) u107 107),Z599,Z599⟩,⟨(R u1 Z1666 1),Z5834,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6757,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3519,(R Z7750 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5222 u29 29) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1847,(R Z6112 u10 10),Z1847,Z1847⟩,⟨(R u115 Z2700 115),(R Z6875 u104 104),(R u115 Z2700 115),(R u115 Z2700 115)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4047 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5530 u29 29) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,Z6400,Z2177,Z2177⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7155 u10 10),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4488,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1393,Z5683,Z1393,Z1393⟩,⟨Z2348,Z6644,Z2348,Z2348⟩,⟨Z3337,(R Z7512 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z707 7),(R Z4828 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1734 u38 38),Z5974,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2567,Z6784,Z2567,Z2567⟩,⟨Z3570,(R Z7823 u104 104),Z3570,Z3570⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5271,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1888,(R Z6162 u10 10),Z1888,Z1888⟩,⟨Z2761,(R Z6894 u10 10),Z2761,Z2761⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z5429 u29 29) u93 93),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1977,Z6240,Z1977,Z1977⟩,⟨(R u120 Z2855 120),(R Z7050 u10 10),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4362,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1212 120),(R (R Z5566 u29 29) u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2248,(R Z6474 u104 104),Z2248,Z2248⟩,⟨Z3106,(R Z7217 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z436,(R Z4616 u107 107),Z436,Z436⟩,⟨Z1588,Z5764,Z1588,Z1588⟩,⟨Z2425,Z6724,Z2425,Z2425⟩,⟨Z3427,(R Z7589 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z754,(R Z4866 u76 76),Z754,Z754⟩,⟨(R Z1788 u51 51),Z6024,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R u115 Z2646 115),(R Z6829 u28 28),(R u115 Z2646 115),(R u115 Z2646 115)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3883,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,(R Z5474 u107 107),Z1082,Z1082⟩,⟨(R u71 Z2023 71),Z6304,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z7079 u10 10),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4393 u29 29) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),Z5596,(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58)⟩,⟨Z2279,(R Z6540 u28 28),Z2279,Z2279⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7375,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4686,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1635,(R Z5798 u107 107),Z1635,Z1635⟩,⟨Z2461,(R Z6744 u10 10),Z2461,Z2461⟩,⟨Z3458,(R Z7691 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z4890 u76 76),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1828,Z6072,Z1828,Z1828⟩,⟨(R u115 Z2665 115),Z6859,(R u115 Z2665 115),(R u115 Z2665 115)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4011 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1124 u118 118),(R (R Z5513 u29 29) u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2131 u107 107),(R Z6362 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2954 121),(R Z7121 u10 10),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4422,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1373,(R Z5663 u107 107),Z1373,Z1373⟩,⟨Z2318,Z6596,Z2318,Z2318⟩,⟨(R Z3259 u128 128),(R Z7469 u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4809 u76 76),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u65 Z1689 65),Z5842,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),Z6762,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3525,(R Z7763 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z859,(R (R Z5228 u29 29) u93 93),Z859,Z859⟩,⟨Z1854,(R Z6124 u10 10),Z1854,Z1854⟩,⟨Z2719,Z6881,Z2719,Z2719⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4200 u29 29) u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5544 u29 29) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2187,(R Z6412 u28 28),Z2187,Z2187⟩,⟨(R u57 Z3021 57),(R (R Z7165 u10 10) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4510,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5689,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u62 Z2360 62),Z6652,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3353,(R Z7524 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z716 7),(R Z4834 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1740,Z5984,Z1740,Z1740⟩,⟨Z2579,Z6791,Z2579,Z2579⟩,⟨Z3609,Z7828,Z3609,Z3609⟩⟩,⟨⟨(R u20 Z919 20),(R Z5277 u107 107),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1897,Z6176,Z1897,Z1897⟩,⟨(R Z2769 u118 118),(R Z6898 u10 10),(R Z2769 u118 118),(R Z2769 u118 118)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1046,Z5444,Z1046,Z1046⟩,⟨(R u7 Z1987 7),(R Z6256 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2859 120),(R Z7062 u10 10),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4370 u29 29) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1224 120),(R (R Z5573 u29 29) u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2252,Z6492,Z2252,Z2252⟩,⟨(R Z3119 u128 128),(R Z7254 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4623,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1600 u93 93),Z5772,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2435,(R Z6732 u10 10),Z2435,Z2435⟩,⟨Z3434,(R Z7593 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u14 Z771 14),(R (R Z4870 u76 76) u107 107),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u115 Z1797 115),(R Z6031 u10 10),(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u115 Z2651 115),(R Z6841 u28 28),(R u115 Z2651 115),(R u115 Z2651 115)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3939 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1097 u30 30),(R Z5480 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2054 u38 38) u56 56),Z6316,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z2941 57),(R (R Z7085 u10 10) u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4399 u29 29) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1353,Z5615,Z1353,Z1353⟩,⟨(R Z2289 u107 107),(R (R Z6550 u28 28) u104 104),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u126 Z3206 126),Z7409,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z551,(R Z4769 u76 76),Z551,Z551⟩,⟨Z1643,(R Z5806 u107 107),Z1643,Z1643⟩,⟨(R Z2477 u64 64),Z6748,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3500,(R Z7734 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z823 1),(R Z4900 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,(R Z6082 u104 104),Z1833,Z1833⟩,⟨(R u20 Z2682 20),(R Z6864 u104 104),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4023 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1128 u118 118),(R (R Z5519 u29 29) u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2160 u10 10) u58 58),Z6374,(R (R Z2160 u10 10) u58 58),(R (R Z2160 u10 10) u58 58)⟩,⟨(R u121 Z2958 121),(R (R (R Z7132 u10 10) u28 28) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z334,Z4443,Z334,Z334⟩,⟨Z1381,Z5670,Z1381,Z1381⟩,⟨Z2332,(R Z6612 u104 104),Z2332,Z2332⟩,⟨Z3317,(R Z7481 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4816 u29 29) u76 76) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1698 65),Z5954,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),Z6772,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3531,Z7801,Z3531,Z3531⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z5248,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1864,(R Z6136 u10 10),Z1864,Z1864⟩,⟨Z2732,(R Z6886 u10 10),Z2732,Z2732⟩,Z3760⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4231,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u71 Z1167 71),(R (R Z5550 u29 29) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,(R Z6432 u104 104),Z2198,Z2198⟩,⟨(R u57 Z3034 57),Z7179,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4564,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u126 Z1541 126),Z5697,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2380 126),Z6672,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3373,Z7539,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4840 u76 76) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1749 102),Z5994,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R Z2585 u58 58),Z6800,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3615,(R Z7846 u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u115 Z961 115),Z5294,(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R u102 Z1903 102),Z6192,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u62 Z2790 62),(R Z6961 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1070 u93 93),Z5453,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1995 7),Z6272,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2865,(R Z7069 u10 10),Z2865,Z2865⟩⟩,⟨⟨Z247,(R (R Z4376 u29 29) u93 93),Z247,Z247⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5583 u29 29) u93 93),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2256,Z6512,Z2256,Z2256⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7276,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z503,Z4646,Z503,Z503⟩,⟨Z1604,Z5778,Z1604,Z1604⟩,⟨(R Z2448 u107 107),(R Z6736 u10 10),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3443,(R Z7607 u104 104),Z3443,Z3443⟩⟩,⟨⟨Z783,(R Z4876 u76 76),Z783,Z783⟩,⟨Z1820,Z6044,Z1820,Z1820⟩,⟨(R u115 Z2657 115),(R Z6845 u28 28),(R u115 Z2657 115),(R u115 Z2657 115)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z3994 u29 29) u76 76) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1104,Z5486,Z1104,Z1104⟩,⟨(R u57 Z2086 57),(R Z6332 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2946 57),(R Z7093 u10 10),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4407 u29 29) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1360,Z5626,Z1360,Z1360⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6560 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3231,(R Z7418 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R Z4778 u76 76),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R Z1654 u128 128),Z5819,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2487,Z6752,Z2487,Z2487⟩,⟨Z3506,(R Z7741 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z843 65),Z5214,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1837,Z6100,Z1837,Z1837⟩,⟨(R u115 Z2694 115),(R Z6869 u104 104),(R u115 Z2694 115),(R u115 Z2694 115)⟩,Z3719⟩⟩,⟨⟨⟨Z88,(R Z4035 u76 76),Z88,Z88⟩,⟨(R u7 Z1137 7),(R (R Z5524 u29 29) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2166,(R Z6384 u104 104),Z2166,Z2166⟩,⟨(R u121 Z2962 121),(R Z7150 u10 10),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4478 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1389,(R Z5674 u107 107),Z1389,Z1389⟩,⟨Z2344,Z6632,Z2344,Z2344⟩,⟨Z3322,(R Z7496 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R (R (R Z4820 u29 29) u76 76) u93 93),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R u65 Z1704 65),Z5964,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u115 Z2548 115) 121),Z6779,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,⟨Z3564,(R Z7809 u104 104),Z3564,Z3564⟩⟩,⟨⟨Z909,Z5254,Z909,Z909⟩,⟨(R Z1869 u104 104),(R (R Z6151 u10 10) u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2741,(R Z6890 u10 10),Z2741,Z2741⟩,Z3775⟩⟩,⟨⟨⟨Z163,(R (R Z4316 u29 29) u93 93),Z163,Z163⟩,⟨(R u71 Z1174 71),(R (R (R Z5555 u29 29) u93 93) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2210,Z6452,Z2210,Z2210⟩,⟨(R u121 (R u115 Z3055 115) 121),Z7195,(R u121 (R u115 Z3055 115) 121),(R u121 (R u115 Z3055 115) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4584,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1560,(R Z5753 u107 107),Z1560,Z1560⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6682 u104 104),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3384,Z7553,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z739 71),(R Z4845 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1753,Z6004,Z1753,Z1753⟩,⟨Z2610,(R Z6808 u28 28),Z2610,Z2610⟩,Z3620⟩,⟨⟨(R u20 Z974 20),(R (R Z5418 u29 29) u93 93),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u102 Z1955 102),Z6208,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2840,(R Z7038 u10 10),Z2840,Z2840⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z983 20),(R (R Z5424 u29 29) u93 93),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6228,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u120 (R u115 Z2852 115) 120),(R Z7046 u10 10),(R u120 (R u115 Z2852 115) 120),(R u120 (R u115 Z2852 115) 120)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4335 u107 107),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u20 Z1193 20),(R (R Z5562 u29 29) u93 93),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2245,Z6466,Z2245,Z2245⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7205 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4595 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1579 u29 29),(R Z5760 u107 107),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2408,(R Z6713 u10 10),Z2408,Z2408⟩,⟨Z3422,(R Z7568 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z748 71),(R Z4861 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1762,Z6016,Z1762,Z1762⟩,⟨(R u115 Z2643 115),(R Z6819 u28 28),(R u115 Z2643 115),(R u115 Z2643 115)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,Z5471,Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z6292,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z7076 u10 10),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u102 Z292 102),(R (R (R Z4388 u29 29) u93 93) u107 107),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5591,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2261,Z6532,Z2261,Z2261⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7358 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z519,Z4665,Z519,Z519⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5794 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2453 u107 107),(R Z6741 u10 10),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3452,(R Z7648 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z4885 u76 76),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1825,Z6060,Z1825,Z1825⟩,⟨(R u115 Z2662 115),Z6856,(R u115 Z2662 115),(R u115 Z2662 115)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4002 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R (R Z5509 u29 29) u93 93),Z1114,Z1114⟩,⟨(R u121 Z2119 121),Z6352,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2951 121),(R Z7104 u10 10),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4418 u29 29) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1369,Z5636,Z1369,Z1369⟩,⟨Z2308,Z6580,Z2308,Z2308⟩,⟨Z3256,(R Z7449 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u14 Z606 14),(R Z4805 u76 76),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u1 Z1672 1),Z5837,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6758,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3521,(R Z7751 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5223 u29 29) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1848,(R Z6114 u10 10),Z1848,Z1848⟩,⟨(R u120 Z2703 120),(R Z6876 u104 104),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4195,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5531 u29 29) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2183,Z6404,Z2183,Z2183⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7156 u10 10),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4490,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1427,Z5685,Z1427,Z1427⟩,⟨(R u62 Z2351 62),Z6646,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3339,Z7513,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4829 u76 76) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1735 u38 38),Z5976,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2572,Z6786,Z2572,Z2572⟩,⟨Z3572,(R Z7824 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R Z915 u90 90),Z5273,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1893 u38 38),(R Z6164 u10 10),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2764,(R Z6895 u10 10),Z2764,Z2764⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3862,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,(R (R Z5430 u29 29) u93 93),Z1023,Z1023⟩,⟨(R u7 Z1981 7),Z6244,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R u115 Z2856 115) 120),(R Z7051 u10 10),(R u120 (R u115 Z2856 115) 120),(R u120 (R u115 Z2856 115) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4364,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1217 120),(R (R Z5568 u29 29) u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2249,(R Z6476 u104 104),Z2249,Z2249⟩,⟨Z3107,Z7224,Z3107,Z3107⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4618 u107 107),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1589,Z5766,Z1589,Z1589⟩,⟨Z2429,Z6725,Z2429,Z2429⟩,⟨Z3428,(R Z7590 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z758,(R Z4867 u76 76),Z758,Z758⟩,⟨(R Z1790 u51 51),Z6026,(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R u115 Z2647 115),Z6832,(R u115 Z2647 115),(R u115 Z2647 115)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3885,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1086,(R Z5475 u107 107),Z1086,Z1086⟩,⟨(R Z2024 u104 104),Z6308,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z2938 57),(R Z7080 u10 10),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4394 u29 29) u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),Z5597,(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨Z2280,(R Z6542 u28 28),Z2280,Z2280⟩,⟨(R u126 Z3198 126),Z7381,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4716,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1637,(R Z5800 u107 107),Z1637,Z1637⟩,⟨Z2463,(R Z6745 u10 10),Z2463,Z2463⟩,⟨Z3469,(R Z7695 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z811,(R Z4892 u76 76),Z811,Z811⟩,⟨Z1829,Z6074,Z1829,Z1829⟩,⟨Z2666,Z6860,Z2666,Z2666⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4012 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1125 u118 118),(R (R Z5514 u29 29) u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2136,(R Z6364 u28 28),Z2136,Z2136⟩,⟨(R u121 Z2955 121),(R (R Z7123 u10 10) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4431,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1375,Z5665,Z1375,Z1375⟩,⟨Z2319,Z6600,Z2319,Z2319⟩,⟨(R Z3260 u128 128),Z7470,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4811 u76 76),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1692 65),Z5852,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2515 57),Z6767,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3527,(R Z7765 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z864,(R (R Z5229 u29 29) u93 93),Z864,Z864⟩,⟨Z1858,(R Z6128 u10 10),Z1858,Z1858⟩,⟨Z2722,Z6882,Z2722,Z2722⟩,Z3756⟩⟩,⟨⟨⟨Z141,Z4207,Z141,Z141⟩,⟨(R u71 Z1161 71),(R (R Z5545 u29 29) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2188,Z6416,Z2188,Z2188⟩,⟨(R u57 Z3022 57),(R (R Z7166 u10 10) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4554 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5691,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6656 u104 104),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3355,(R (R Z7526 u28 28) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z719 7),(R Z4836 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u102 Z1743 102),Z5988,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2581 u58 58),(R Z6796 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3610,Z7830,Z3610,Z3610⟩⟩,⟨⟨(R u20 Z922 20),(R Z5279 u107 107),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u102 Z1899 102),Z6180,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2770 u118 118),(R Z6899 u10 10),(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1047 u29 29),(R Z5445 u107 107),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1990 7),Z6260,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2860 120),(R Z7064 u10 10),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4371 u29 29) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1228 120),(R (R Z5575 u29 29) u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2253,(R Z6496 u28 28),Z2253,Z2253⟩,⟨(R Z3120 u128 128),(R Z7255 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),Z4624,(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R Z1601 u93 93),Z5773,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2437,(R Z6733 u10 10),Z2437,Z2437⟩,⟨Z3437,(R Z7594 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u14 Z773 14),(R (R Z4872 u76 76) u107 107),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R Z1813 u107 107),(R Z6032 u10 10),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u115 Z2652 115),(R Z6842 u28 28),(R u115 Z2652 115),(R u115 Z2652 115)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3982 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1101 u30 30),Z5481,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2055 u56 56),Z6320,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2943 57),(R Z7086 u10 10),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4400 u29 29) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1355,(R Z5617 u107 107),Z1355,Z1355⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R Z6552 u28 28) u104 104),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R u126 Z3209 126),Z7412,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z553,(R (R (R Z4770 u29 29) u76 76) u93 93),Z553,Z553⟩,⟨Z1644,(R Z5813 u107 107),Z1644,Z1644⟩,⟨(R Z2478 u64 64),Z6749,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3501,(R (R Z7736 u28 28) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5208 u29 29) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1834,(R Z6084 u104 104),Z1834,Z1834⟩,⟨(R u20 Z2686 20),Z6865,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4026 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,(R (R Z5520 u29 29) u93 93),Z1129,Z1129⟩,⟨(R (R Z2161 u10 10) u58 58),Z6376,(R (R Z2161 u10 10) u58 58),(R (R Z2161 u10 10) u58 58)⟩,⟨(R u121 Z2959 121),(R (R Z7133 u10 10) u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4464,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1384,Z5671,Z1384,Z1384⟩,⟨Z2334,Z6620,Z2334,Z2334⟩,⟨Z3318,Z7486,Z3318,Z3318⟩⟩,⟨⟨(R u14 Z654 14),(R (R (R (R Z4817 u29 29) u76 76) u93 93) u107 107),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u65 Z1700 65),Z5956,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),(R Z6774 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3550,(R Z7803 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u26 Z882 26),(R Z5249 u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1865 u104 104),(R Z6140 u10 10),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2735,(R Z6887 u10 10),Z2735,Z2735⟩,Z3762⟩⟩,⟨⟨⟨Z159,(R (R Z4313 u29 29) u93 93),Z159,Z159⟩,⟨(R u71 Z1169 71),(R (R (R Z5551 u29 29) u93 93) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2204,Z6440,Z2204,Z2204⟩,⟨(R u121 Z3045 121),Z7185,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z387,Z4568,Z387,Z387⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),Z5703,(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6674 u104 104),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3375,(R Z7541 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),(R Z4841 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u102 Z1750 102),Z5996,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2602,(R Z6801 u104 104),Z2602,Z2602⟩,⟨Z3616,Z7849,Z3616,Z3616⟩⟩,⟨⟨(R Z964 u84 84),Z5297,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1905 102),(R Z6196 u28 28),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2795 u38 38) u56 56),(R Z6997 u28 28),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1072,(R Z5464 u107 107),Z1072,Z1072⟩,⟨(R u7 Z1996 7),(R Z6276 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2866,(R Z7070 u10 10),Z2866,Z2866⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4383 u29 29) u93 93),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5586 u29 29) u93 93),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2257,(R Z6516 u104 104),Z2257,Z2257⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7283 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z506,Z4647,Z506,Z506⟩,⟨(R Z1605 u93 93),Z5785,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2449 u107 107),(R Z6737 u10 10),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3445,(R Z7623 u104 104),Z3445,Z3445⟩⟩,⟨⟨Z794,(R Z4877 u76 76),Z794,Z794⟩,⟨Z1821,Z6046,Z1821,Z1821⟩,⟨(R u115 Z2658 115),(R Z6846 u28 28),(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z3995 u29 29) u76 76) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,Z5487,Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z6336,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),(R Z7096 u10 10),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4408 u29 29) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1361,Z5628,Z1361,Z1361⟩,⟨(R Z2294 u76 76),(R Z6564 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R Z3232 u64 64),Z7420,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),(R (R (R Z4799 u29 29) u76 76) u93 93),(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨(R Z1656 u128 128),Z5821,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2493,(R Z6754 u28 28),Z2493,Z2493⟩,⟨Z3508,(R (R Z7743 u28 28) u104 104),Z3508,Z3508⟩⟩,⟨⟨(R u65 Z845 65),Z5216,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1838,(R Z6103 u10 10),Z1838,Z1838⟩,⟨(R u115 Z2695 115),Z6871,(R u115 Z2695 115),(R u115 Z2695 115)⟩,Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4036 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5525 u29 29) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,Z6386,Z2171,Z2171⟩,⟨(R u121 Z2963 121),(R Z7152 u10 10),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4480 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1390,(R Z5678 u107 107),Z1390,Z1390⟩,⟨Z2345,(R Z6634 u104 104),Z2345,Z2345⟩,⟨Z3326,Z7498,Z3326,Z3326⟩⟩,⟨⟨(R (R u14 (R Z677 u10 10) 14) u30 30),(R (R (R Z4822 u29 29) u76 76) u93 93),(R (R u14 (R Z677 u10 10) 14) u30 30),(R (R u14 (R Z677 u10 10) 14) u30 30)⟩,⟨Z1712,Z5968,Z1712,Z1712⟩,⟨(R u121 Z2550 121),Z6780,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3566,(R Z7810 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5268 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1870 u104 104),(R (R Z6152 u10 10) u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2744,(R (R Z6891 u10 10) u28 28),Z2744,Z2744⟩,Z3776⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4318,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1175 71),(R (R (R Z5557 u29 29) u93 93) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2212,(R Z6454 u28 28),Z2212,Z2212⟩,⟨(R u121 Z3057 121),Z7198,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4586,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1563,(R Z5754 u107 107),Z1563,Z1563⟩,⟨Z2401,(R Z6684 u104 104),Z2401,Z2401⟩,⟨Z3385,(R Z7557 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z740 71),(R Z4847 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1755 102),Z6008,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2611 u118 118),Z6811,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3632⟩,⟨⟨(R u20 Z976 20),(R (R Z5419 u29 29) u93 93),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u102 Z1957 102),Z6212,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2848 u51 51) u56 56),(R Z7040 u10 10),(R (R Z2848 u51 51) u56 56),(R (R Z2848 u51 51) u56 56)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37822 ok37822)
